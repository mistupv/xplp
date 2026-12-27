:- encoding(utf8).
/*  slpdnf.pl -- SLPDNF-resolution (Section 3.3 of the paper)

    Part of xPLP, a prototype for explaining queries in probabilistic logic
    programs (see README.md).

    This extends the SLDNF interpreter of sldnf.pl: nodes are pairs
    <Q, C>, where C is a choice expression, and

      - a derived atom is resolved as in SLDNF (C does not change);
      - a probabilistic atom is resolved with each alternative h_i of each
        probabilistic clause c, and C' = simp(C ∧ (c,theta,i)) ≠ ⊥;
      - a ground negative literal \+ a is resolved by building the
        (subsidiary) tree for <a, ⊤>, whose successful leaves compute
        C1,...,Cn; then C_a = simp(¬(C1 ∨ ... ∨ Cn)) and
        C' = simp(C ∧ C_a) ≠ ⊥ (if n = 0, then C_a = ⊤);
      - a nonground negative literal is not selected: the selection rule
        takes the leftmost literal that is either positive or ground; if
        there is none, the node flounders.

    Atomic choices refer to ground clauses (c,theta,i). The paper assumes
    that the program is grounded in a preprocessing stage (Section 3);
    here, as suggested in footnote 5 of the paper, the grounding is done
    lazily: when the clause instance is not ground right after unifying the
    selected atom with h_i (e.g., because of variables that only occur in
    the body), the atomic choice is kept as a pending choice and added to C
    as soon as it becomes ground (pending choices are never selected).
    Since conjunction is commutative (up to ~), this only changes the step
    in which an atomic choice is added.

    A tree that flounders or reaches the maximum depth is incomplete, i.e.,
    some proofs may be missing. Then, no probability is given for the query;
    moreover, a negative literal whose subsidiary tree is incomplete raises
    an error, since its choice expression would not be correct.

    Main predicates (see README.md):

      load_lpad(+File)          load a program
      proofs(+Q)                print the proofs of Q with their choice
                                expressions and probabilities
      prob(+Q, -P)              success probability of Q
      expl(+Q, -K)              expl_P(Q) = mins(U gamma(C)) for ground Q
      print_expl(+Q)
      tree(+Q)                  print the SLPDNF-tree for Q (main tree and
                                subsidiary trees)
      explain(+Q)               print the proofs of Q as AND-trees,
                                from highest to lowest probability
                                (Section 4)
      explain_nl(+Q)            the same, in natural language, using the
                                annotations of the program (Section 4)
*/

:- module(slpdnf,
          [ load_lpad/1,
            load_lpad_string/1,
            list_lpad/0,
            proofs/1,                 % +Query
            proofs/2,                 % +Query, -Proofs
            prob/2,                   % +Query, -P
            expl/2,                   % +Query, -K
            print_expl/1,             % +Query
            tree/1,                   % +Query
            explain/1,                % +Query
            explain_nl/1,             % +Query
            explanations/3,           % +Query, -Expls, -PQ
            slpdnf_leaves/2,          % +Query, -Leaves
            complete/0,
            set_slpdnf_option/2       % +Option, +Value
          ]).

:- reexport(lpad, [load_lpad/1, load_lpad_string/1, list_lpad/0]).
:- use_module(lpad).
:- use_module(choice).
:- use_module(nlg).
:- use_module(library(lists)).
:- use_module(library(apply)).
:- use_module(library(pairs)).

:- dynamic option_value/2, sub_done/3, sub_running/1, goal_dnf_/2.

option_value(max_depth, 10000).
option_value(label_form, cases).
option_value(label_context, true).

%!  set_slpdnf_option(+Option, +Value)
%
%   Options: merge(Bool) and ascii(Bool) (see choice.pl),
%   max_depth(N), the maximum length of a derivation (default 10000), and
%   (experimental) how the labels C_a of negative literals are presented
%   in explanations:
%     label_form(F)     duals (C_a as computed), irredundant (an irredundant
%                       cover) or cases (a case split on the "context",
%                       then an irredundant cover); see choice.pl.
%                       Default: cases.
%     label_context(B)  if true, each label is first simplified relative to
%                       the rest of the proof (choice.pl, restrict/3).
%                       Default: true.

set_slpdnf_option(max_depth, N) :- !,
    must_be(positive_integer, N),
    retractall(option_value(max_depth, _)),
    assertz(option_value(max_depth, N)).
set_slpdnf_option(label_form, F) :- !,
    must_be(oneof([duals, irredundant, cases]), F),
    retractall(option_value(label_form, _)),
    assertz(option_value(label_form, F)).
set_slpdnf_option(label_context, B) :- !,
    must_be(boolean, B),
    retractall(option_value(label_context, _)),
    assertz(option_value(label_context, B)).
set_slpdnf_option(nl_chance, V) :- !,
    set_nl_option(chance, V).
set_slpdnf_option(Opt, Val) :-
    set_choice_option(Opt, Val).

/*  Nodes

    nd(q(Query, RootIds), Goals, C, Trace)

    Goals is a list of g(Id, Lit), where Lit is pos(A), neg(A) or ch(AC) (a
    pending atomic choice). Ids identify the literals, so that each proof
    can be shown as an AND-tree. Trace is a list of
    rs(Id, Lit, How, ChildIds) records, one per resolved literal.
*/

root_node(Query, nd(q(Query, Ids), Goals, top, [])) :-
    body_literals(Query, Lits),
    maplist(new_goal, Lits, Goals),
    maplist(goal_id, Goals, Ids).

new_goal(Lit, g(Id, Lit)) :-
    flag(slpdnf_goal_id, Id, Id + 1).

goal_id(g(Id, _), Id).

%!  step(+Node, -Edge, -Child)
%
%   One SLPDNF step from Node. The selection rule takes the leftmost literal
%   that is positive or ground (a nonground negative literal is delayed).
%   Child is a node, pruned (the new choice expression is ⊥) or
%   floundered(Lit).

step(nd(Q, Gs, C, Tr), Edge, Child) :-
    select_goal(Gs, Pre, g(Id, Lit), Post),
    step(Lit, Id, Q, Pre, Post, C, Tr, Edge, Child).

select_goal(Gs, Pre, G, Post) :-
    append(Pre, [G|Post], Gs),
    G = g(_, Lit),
    selectable(Lit), !.

selectable(pos(_)).
selectable(neg(A)) :- ground(A).

%   No literal of Gs can be selected: the reason is a nonground negative
%   literal, or a pending atomic choice that did not become ground.
flounders(Gs, Why) :-
    \+ select_goal(Gs, _, _, _),
    (   member(g(_, neg(A)), Gs) -> Why = neg(A) ; Why = pending_choices ).

% probabilistic or derived atom
step(pos(A), Id, Q, Pre, Post, C, Tr, Edge, Child) :-
    program_atom(A), !,
    rule(A, Body, Kind),
    maplist(new_goal, Body, BGs),
    maplist(goal_id, BGs, BIds),
    (   Kind = n
    ->  How = clause, Extra = []
    ;   Kind = p(K, I, Vars),
        How = prob(ac(K, Vars, I)),
        new_goal(ch(ac(K, Vars, I)), ChG),
        Extra = [ChG]
    ),
    append([Pre, Extra, BGs, Post], Gs1),
    absorb(Gs1, C, ACs, Gs2, C1),
    Edge = res(A, How, ACs),
    (   C1 == bot
    ->  Child = pruned
    ;   Child = nd(Q, Gs2, C1, [rs(Id, pos(A), How, BIds)|Tr])
    ).
% built-in atom
step(pos(A), Id, Q, Pre, Post, C, Tr, Edge, Child) :-
    builtin_atom(A), !,
    catch(call(A), E, true),
    (   var(E)
    ->  append(Pre, Post, Gs1),
        absorb(Gs1, C, ACs, Gs2, C1),
        Edge = builtin(A, ACs),
        (   C1 == bot
        ->  Child = pruned
        ;   Child = nd(Q, Gs2, C1, [rs(Id, pos(A), builtin, [])|Tr])
        )
    ;   E = error(instantiation_error, _)
    ->  Edge = builtin(A, []), Child = floundered(pos(A))
    ;   throw(E)
    ).
% undefined predicate (lpad:load_lpad/1 warns about it): no steps
step(pos(_), _, _, _, _, _, _, _, _) :- !,
    fail.
% negative literals
step(neg(A), Id, Q, Pre, Post, C, Tr, Edge, Child) :-
    builtin_atom(A), !,
    \+ call(A),
    append(Pre, Post, Gs),
    Edge = neg_builtin(A),
    Child = nd(Q, Gs, C, [rs(Id, neg(A), builtin, [])|Tr]).
step(neg(A), Id, Q, Pre, Post, C, Tr, Edge, Child) :-
    subsidiary(A, SubId, Cs),
    or_list(Cs, D),
    simp(neg(D), Ca),
    simp(and(C, Ca), C1),
    append(Pre, Post, Gs),
    Edge = neg(A, SubId, Ca),
    (   C1 == bot
    ->  Child = pruned
    ;   Child = nd(Q, Gs, C1, [rs(Id, neg(A), neg(Ca, SubId), [])|Tr])
    ).

%   absorb(+Gs0, +C0, -ACs, -Gs, -C): add the ground pending choices to C.
absorb(Gs0, C0, ACs, Gs, C) :-
    partition(ground_choice, Gs0, Chs, Gs),
    (   Chs == []
    ->  ACs = [], C = C0
    ;   maplist([g(_, ch(AC)), AC]>>true, Chs, ACs),
        and_list(ACs, A),
        simp(and(C0, A), C)
    ).

ground_choice(g(_, ch(AC))) :- ground(AC).

%!  subsidiary(+A, -SubId, -Cs)
%
%   The choice expressions of the successful leaves of the (subsidiary)
%   tree for <A, ⊤>. Trees are computed once per (ground) atom and query.
%   An error is raised if the tree is incomplete.

subsidiary(A, SubId, Cs) :-
    sub_done(A, SubId-_, Cs), !.
subsidiary(A, _, _) :-
    sub_running(A), !,
    throw(error(slpdnf(negative_loop(A)), _)).
subsidiary(A, SubId, Cs) :-
    flag(slpdnf_sub_id, SubId, SubId + 1),
    asserta(sub_running(A)),
    root_node(A, Root),
    flag(slpdnf_notes, N0, N0),
    findall(C, solve(Root, nd(_, _, C, _)), Cs),
    flag(slpdnf_notes, N1, N1),
    retract(sub_running(A)),
    (   N1 =:= N0
    ->  assertz(sub_done(A, SubId-Root, Cs))
    ;   incomplete_error(neg(A))
    ).

incomplete_error(L) :-
    findall(N, note_(N), Ns),
    throw(error(slpdnf(incomplete(L, Ns)), _)).

%!  solve(+Node, -Leaf)
%
%   Depth-first traversal of the SLPDNF-tree rooted at Node; Leaf is a
%   successful leaf.

solve(Node, Leaf) :-
    option_value(max_depth, Max),
    solve(Node, 0, Max, Leaf).

solve(Node, D, Max, Leaf) :-
    Node = nd(_, Gs, _, _),
    (   Gs == []
    ->  Leaf = Node
    ;   flounders(Gs, Why)
    ->  note(floundered(Why)), fail
    ;   D >= Max
    ->  note(depth_exceeded(Max)), fail
    ;   D1 is D + 1,
        step(Node, _, Child),
        (   Child = nd(_, _, _, _)
        ->  solve(Child, D1, Max, Leaf)
        ;   Child = floundered(L)
        ->  note(floundered(L)), fail
        )
    ).

note(N) :-
    flag(slpdnf_notes, K, K + 1),
    (   note_(N) -> true ; assertz(note_(N)) ).

:- dynamic note_/1.

start :-
    retractall(sub_done(_,_,_)),
    retractall(sub_running(_)),
    retractall(note_(_)),
    retractall(goal_dnf_(_,_)),
    flag(slpdnf_notes, _, 0),
    flag(slpdnf_sub_id, _, 1),
    flag(slpdnf_goal_id, _, 1).

report :-
    forall(note_(N), print_message(warning, slpdnf(N))).

%!  complete
%
%   The main tree of the last query is complete: no derivation floundered or
%   reached the maximum depth.

complete :-
    \+ note_(_).

:- multifile prolog:message//1.
prolog:message(slpdnf(floundered(L))) -->
    [ 'SLPDNF: ' ], reason(floundered(L)),
    [ '; some proofs may be missing' ].
prolog:message(slpdnf(depth_exceeded(M))) -->
    [ 'SLPDNF: ' ], reason(depth_exceeded(M)),
    [ '; some proofs may be missing' ].
prolog:message(error(slpdnf(incomplete(neg(A), Ns)), _)) -->
    [ 'SLPDNF: \\+ ~p cannot be evaluated, since the tree for ~p is not complete: '-[A, A] ],
    reasons(Ns).
prolog:message(error(slpdnf(incomplete(query, Ns)), _)) -->
    [ 'SLPDNF: the probability of the query cannot be computed, since its tree is not complete: ' ],
    reasons(Ns).
prolog:message(error(slpdnf(negative_loop(A)), _)) -->
    [ 'SLPDNF: ~p depends negatively on itself (the program is not sound)'-[A] ].

reasons([]) --> [ 'unknown reason' ].
reasons([N]) --> !, reason(N).
reasons([N|Ns]) --> reason(N), [ ', ' ], reasons(Ns).

reason(floundered(pending_choices)) --> !,
    [ 'floundering (some clause instance does not become ground)' ].
reason(floundered(L)) -->
    { L = neg(A) -> format(string(S), "\\+ ~p", [A]) ; L = pos(A), format(string(S), "~p", [A]) },
    [ 'floundering (~w is not ground)'-[S] ].
reason(depth_exceeded(M)) -->
    [ 'maximum depth (~w) exceeded'-[M] ].

%!  slpdnf_leaves(+Query, -Leaves)
%
%   All the successful leaves of the main tree for Query, as
%   leaf(Answer, C, Trace, RootIds), where Answer is the instance of Query
%   (computed answer).

slpdnf_leaves(Query, Leaves) :-
    start,
    root_node(Query, Root),
    findall(leaf(Q, C, Tr, Ids),
            solve(Root, nd(q(Q, Ids), _, C, Tr)),
            Leaves),
    report.

%!  proofs(+Query, -Proofs)
%
%   Proofs is a list of Answer-C pairs, one per successful SLPDNF-derivation.

proofs(Query, Proofs) :-
    slpdnf_leaves(Query, Leaves),
    maplist([leaf(Q, C, _, _), Q-C]>>true, Leaves, Proofs).

%!  proofs(+Query)
%
%   Print the proofs of Query.

proofs(Query) :-
    slpdnf_leaves(Query, Leaves),
    length(Leaves, N),
    \+ \+ ( numbervars(Query, 0, _),
            format("~w proof(s) of ~p~n", [N, Query]) ),
    forall(nth1(I, Leaves, leaf(Q, C, _, _)),
           ( ce_prob(C, P),
             ce_string(C, S),
             \+ \+ ( numbervars(Q, 0, _),
                     format("~n[~w] ~p~n    C = ~w~n    P(C) = ~15g~n", [I, Q, S, P]) ) )),
    (   ground(Query), complete
    ->  maplist([leaf(_, C, _, _), C]>>true, Leaves, Cs),
        or_list(Cs, D),
        ce_prob(D, PQ),
        format("~nP(~p) = ~15g~n", [Query, PQ])
    ;   true
    ).

%!  prob(+Query, -P)
%
%   Success probability of a ground query: P(C1 ∨ ... ∨ Cn), where the Ci
%   are the choice expressions of its proofs. An error is raised if the
%   SLPDNF-tree is incomplete.

prob(Query, P) :-
    must_be(ground, Query),
    slpdnf_leaves(Query, Leaves),
    ( complete -> true ; incomplete_error(query) ),
    maplist([leaf(_, C, _, _), C]>>true, Leaves, Cs),
    or_list(Cs, D),
    ce_prob(D, P).

%!  expl(+Query, -K)
%
%   expl_P(Q) = mins(U {gamma(C) | C in the successful leaves}).

expl(Query, K) :-
    must_be(ground, Query),
    slpdnf_leaves(Query, Leaves),
    maplist([leaf(_, C, _, _), G]>>gamma(C, G), Leaves, Gs),
    append(Gs, K0),
    mins(K0, K).

print_expl(Query) :-
    expl(Query, K),
    length(K, N),
    format("expl(~p): ~w composite choice(s)~n", [Query, N]),
    forall(member(Kappa, K),
           ( cc_string(Kappa, S),
             format("  ~w~n", [S]) )).

/*  Printing SLPDNF-trees */

%!  tree(+Query)
%
%   Print the SLPDNF-tree for Query: the main tree and the subsidiary trees.
%   Edges are labeled with the atomic choices added in the step (if any),
%   and with C_a for negative literals; success leaves show their choice
%   expression. Branches pruned because the new choice expression is ⊥ are
%   shown as such.

tree(Query) :-
    start,
    root_node(Query, Root),
    build(Root, 0, T),
    format("Main tree for ~p:~n", [Query]),
    print_tree(T),
    print_subsidiary_trees,
    report.

build(Node, D, t(Node, Status, Kids)) :-
    option_value(max_depth, Max),
    Node = nd(_, Gs, _, _),
    (   Gs == []
    ->  Status = success, Kids = []
    ;   flounders(Gs, _)
    ->  Status = floundered, Kids = []
    ;   D >= Max
    ->  Status = depth_exceeded, Kids = []
    ;   findall(E-Ch, step(Node, E, Ch), ECs),
        D1 is D + 1,
        maplist(build_kid(D1), ECs, Kids),
        (   ECs == [] -> Status = failed ; Status = open )
    ).

build_kid(D, E-Ch, E-K) :-
    (   Ch = nd(_, _, _, _)
    ->  build(Ch, D, K)
    ;   K = Ch
    ).

print_subsidiary_trees :-
    findall(SubId-(A-Root), sub_done(A, SubId-Root, _), Subs0),
    keysort(Subs0, Subs),
    forall(member(SubId-(A-Root), Subs),
           ( build(Root, 0, T),
             format("~nTree T~w for ~p:~n", [SubId, A]),
             print_tree(T) )).

print_tree(t(Node, Status, Kids)) :-
    print_node(Node, Status),
    print_kids(Kids, "").

print_kids([], _).
print_kids([E-K|Ks], Prefix) :-
    (   Ks == []
    ->  branch(last, B), branch(blank, Next)
    ;   branch(mid, B), branch(bar, Next)
    ),
    format("~w~w", [Prefix, B]),
    print_edge(E),
    string_concat(Prefix, Next, Prefix1),
    (   K = t(Node, Status, Kids)
    ->  print_node(Node, Status),
        print_kids(Kids, Prefix1)
    ;   K == pruned
    ->  ce_string(bot, Bot),
        format("~w (pruned)~n", [Bot])
    ;   K = floundered(_)
    ->  format("floundered~n")
    ),
    print_kids(Ks, Prefix).

branch(Kind, S) :-
    (   choice_option(ascii, true)
    ->  branch_ascii(Kind, S)
    ;   branch_unicode(Kind, S)
    ).

branch_unicode(mid,   "├── ").
branch_unicode(last,  "└── ").
branch_unicode(bar,   "│   ").
branch_unicode(blank, "    ").
branch_ascii(mid,   "|-- ").
branch_ascii(last,  "`-- ").
branch_ascii(bar,   "|   ").
branch_ascii(blank, "    ").

print_edge(res(_, How, ACs)) :- !,
    (   ACs == [], How = prob(_)
    ->  format("[pending choice] ")
    ;   ACs == []
    ->  true
    ;   and_list(ACs, A),
        ce_string(A, S),
        format("[~w] ", [S])
    ).
print_edge(builtin(_, ACs)) :- !,
    (   ACs == [] -> true
    ;   and_list(ACs, A), ce_string(A, S), format("[~w] ", [S])
    ).
print_edge(neg_builtin(_)) :- !.
print_edge(neg(_, SubId, Ca)) :- !,
    ce_string(Ca, S),
    format("[T~w: ~w] ", [SubId, S]).
print_edge(_).

print_node(nd(_, Gs, C, _), Status) :-
    \+ \+ ( numbervars(Gs, 0, _, [singletons(false)]),
            print_goals(Gs) ),
    (   Status == success
    ->  ce_string(C, S),
        format("   success, C = ~w~n", [S])
    ;   Status == open
    ->  nl
    ;   format("   ~w~n", [Status])
    ).

print_goals(Gs) :-
    partition([g(_, ch(_))]>>true, Gs, Chs, Lits),
    (   Lits == []
    ->  (   choice_option(ascii, true) -> write('[]') ; write('□') )
    ;   maplist([g(_, L), L]>>true, Lits, Ls),
        print_lit_list(Ls)
    ),
    (   Chs == []
    ->  true
    ;   maplist([g(_, ch(AC)), AC]>>true, Chs, ACs),
        and_list(ACs, A),
        ce_string(A, S),
        format("  {pending: ~w}", [S])
    ).

print_lit_list([L]) :- !, print_literal(L).
print_lit_list([L|Ls]) :- print_literal(L), write(', '), print_lit_list(Ls).

print_literal(pos(A)) :- print(A).
print_literal(neg(A)) :-
    (   choice_option(ascii, true) -> write('\\+ ') ; write('¬') ),
    print(A).

/*  Explanations (Section 4)

    explanations(+Query, -Expls, -PQ) computes the explanations of Query as
    data, from highest to lowest probability; explain/1 and explain_nl/1
    print them, and api.pl converts them to JSON for the web interface.

      Expls  list of expl(Answer, P, C, AndTree, NLTree), where Answer is
             the computed instance of Query (a string), P the probability
             of the proof, C its choice expression (a string), and
      AndTree  list of and(Lit, Label, Children): the AND-tree, where Label
             is q(C_a) (a string) for negative literals and none otherwise;
      NLTree list of nl(Sentence, Reasons), where Reasons is [] (no
             reasons), and(Nodes) (the sentence holds because all the Nodes
             hold) or or(Groups) (because, for some group, all its sentences
             hold; an empty group, always the last one, reads "or just by
             chance"; a sentence but(S) reads "but S"); hidden predicates
             are omitted;
      PQ     the probability of Query if it is ground and its SLPDNF-tree
             is complete (see complete/0), none otherwise.
*/

%!  explanations(+Query, -Expls, -PQ)

explanations(Query, Expls, PQ) :-
    sorted_leaves(Query, Leaves),
    ( complete -> Complete = true ; Complete = false ),
    maplist(explanation, Leaves, Expls),
    (   ground(Query), Complete == true
    ->  maplist([leaf(_, C, _, _), C]>>true, Leaves, Cs),
        or_list(Cs, D),
        ce_prob(D, PQ)
    ;   PQ = none
    ).

explanation(leaf(Q0, C, Tr0, Ids), expl(Answer, P, CS, AndTree, NLTree)) :-
    ce_prob(C, P),
    ce_string(C, CS),
    copy_term(Q0-Tr0, Q-Tr),
    numbervars(Q-Tr, 0, _, [singletons(false)]),
    format(string(Answer), "~p", [Q]),
    proof_labels(Tr, Labels),
    shown_labels(Tr, Labels, QLabels),
    maplist(and_node(Tr, QLabels), Ids, AndTree),
    proof_cases(Tr, Labels, Cases),
    visible(Ids, Tr, Vis),
    maplist(nl_node(Tr, QLabels-Cases), Vis, NLTree).

and_node(Tr, QLabels, Id, and(LS, Label, Kids)) :-
    memberchk(rs(Id, Lit, How, KidIds), Tr),
    with_output_to(string(LS0), print_literal(Lit)),
    (   twin_clause(Lit, How, K)
    ->  format(string(LS), "~w (c~w)", [LS0, K])
    ;   LS = LS0
    ),
    (   How = neg(_, _)
    ->  memberchk(Id-QCa, QLabels),
        ce_string(QCa, Label)
    ;   Label = none
    ),
    maplist(and_node(Tr, QLabels), KidIds, Kids).

nl_node(Tr, QLabels-Cases, Id, nl(S, Reasons)) :-
    memberchk(rs(Id, Lit, How, Kids), Tr),
    literal_sentence(Lit, S1),
    (   twin_clause(Lit, How, K)
    ->  format(string(S0), "~w (rule c~w)", [S1, K])
    ;   S0 = S1
    ),
    (   How = neg(_, _)
    ->  Lit = neg(A),
        (   memberchk(Id-Gs, Cases)
        ->  maplist(case_sentences(A), Gs, SGroups0),
            exclude(==([]), SGroups0, SGroups1),
            dedup(SGroups1, SGroups),
            Chance = false
        ;   memberchk(Id-QE, QLabels),
            label_groups(QE, A, Groups0, Chance),
            exclude(==([]), Groups0, Groups),
            maplist(group_sentences, Groups, SGroups)
        ),
        %   an empty group at the end reads "or just by chance"
        (   SGroups == [], Chance == true
        ->  string_concat(S0, " (no reason other than chance)", S),
            Reasons = []
        ;   S = S0,
            (   SGroups == []
            ->  Reasons = []
            ;   Chance == true
            ->  append(SGroups, [[]], SGroups2),
                Reasons = or(SGroups2)
            ;   Reasons = or(SGroups)
            )
        )
    ;   S = S0,
        visible(Kids, Tr, Vis),
        (   Vis == []
        ->  Reasons = []
        ;   maplist(nl_node(Tr, QLabels-Cases), Vis, Nodes),
            Reasons = and(Nodes)
        )
    ).

%!  twin_clause(+Lit, +How, -K)
%
%   Lit is an atom that has been resolved with the probabilistic clause c_K,
%   and there is another clause (or alternative) with the same ground head
%   and body. Then, the proofs with both clauses only differ in their atomic
%   choices, so the clause is shown in the explanation.

twin_clause(pos(A), prob(ac(K, V, I)), K) :-
    pc(K, Vars0, _, Body0, _),
    copy_term(Vars0-Body0, V-Body),
    rule(A, Body1, Kind),
    \+ ( Kind = p(K1, I1, _), K1 == K, I1 == I ),
    Body1 = Body, !.

visible(Ids, Tr, Vis) :-
    exclude([Id]>>( memberchk(rs(Id, Lit, _, _), Tr),
                    hidden_literal(Lit) ),
            Ids, Vis).

%!  proof_labels(+Tr, -Labels)
%
%   Labels is a list Id-E with the label E of each negative literal of the
%   proof with trace Tr, according to the options label_form and
%   label_context. If label_context is true, the labels are processed in
%   order; the context of each one is the conjunction of the atomic choices
%   of the positive steps and the (current) labels of the other negative
%   literals, so that the conjunction of all of them is not changed.

proof_labels(Tr, Labels) :-
    reverse(Tr, Steps),
    findall(Id-Ca, member(rs(Id, neg(_), neg(Ca, _), _), Steps), Negs),
    findall(AC, member(rs(_, pos(_), prob(AC), _), Steps), ACs),
    option_value(label_form, Form),
    option_value(label_context, Ctx),
    (   Form == duals, Ctx == false
    ->  Labels = Negs
    ;   Ctx == true
    ->  foldl(context_label(ACs), Negs, Negs, Negs1),
        maplist(form_label(Form), Negs1, Labels)
    ;   maplist([Id-Ca, Id-nf(T)]>>nf(Ca, T), Negs, Negs1),
        maplist(form_label(Form), Negs1, Labels)
    ).

%   Negs0 holds the current labels: choice expressions, or choice DNFs
%   (nf(T)) for those already restricted.
context_label(ACs, Id-Ca, Negs0, Negs) :-
    findall(E, ( member(Id1-L, Negs0), Id1 \== Id, label_expr(L, E) ), Es),
    append(ACs, Es, CtxEs),
    and_list(CtxEs, CtxE),
    nf(CtxE, CtxT),
    nf(Ca, T),
    restrict(CtxT, T, T1),
    selectchk(Id-_, Negs0, Rest),
    Negs = [Id-nf(T1)|Rest].

label_expr(nf(T), E) :- !, render(T, E).
label_expr(E, E).

form_label(Form, Id-L, Id-E) :-
    (   L = nf(T) -> true ; nf(L, T) ),
    (   Form == irredundant -> irredundant(T, T1)
    ;   Form == cases -> cases(T, T1)
    ;   T1 = T
    ),
    render(T1, E).

%!  shown_labels(+Tr, +Labels, -QLabels)
%
%   QLabels is a list Id-QE with the labels of proof_labels/2 as they are
%   shown in the AND-tree (see choice:q/4). An atomic choice (c,theta,i) says
%   that the ground clause c theta selects its i-th head H, even if the body
%   of c theta is false. Hence, it is only written as H if c theta is the only
%   clause with this head and, moreover, the worlds of the label (modulo its
%   context) do not change if the atomic choice is replaced by "H is true";
%   otherwise, it is written as H_c ("clause c selects H"), and its negation
%   as ¬_c H.

shown_labels(Tr, Labels, QLabels) :-
    findall(AC, member(rs(_, pos(_), prob(AC), _), Tr), ACs),
    maplist(shown_label(Tr, ACs, Labels), Labels, QLabels).

shown_label(Tr, ACs, Labels, Id-L, Id-QE) :-
    memberchk(rs(Id, neg(A), _, _), Tr),
    heads_only(L, L1),
    findall(AC, ( choice_in(L1, AC), conditional_choice(A, AC) ), Xs0),
    sort(Xs0, Xs),
    (   Xs == []
    ->  Marked = []
    ;   findall(E, ( member(Id1-E, Labels), Id1 \== Id ), Es),
        append(ACs, Es, CtxEs),
        and_list(CtxEs, CtxE),
        nf(CtxE, Ctx),
        foldl(read_choice(Ctx), Xs, L1-[], _-Marked)
    ),
    q(L, A, Marked, QE).

%   AC would be written as an atom, but its clause has a body that may be
%   false.
conditional_choice(A, ac(K, V, I)) :-
    clause_instance(K, V, Heads, _),
    nth1(I, Heads, H),
    H \== A,
    only_clause(K, I, H),
    \+ body_dnf(K-V, [[]]).

read_choice(Ctx, AC, L0-X0, L-X) :-
    AC = ac(K, V, I),
    clause_instance(K, V, Heads, _),
    nth1(I, Heads, H),
    (   atom_dnf(H, D),
        render(D, E),
        replace_choice(L0, AC, E, L1),
        nf(L0, N0),
        nf(L1, N1),
        included(Ctx, N0, N1),
        included(Ctx, N1, N0)
    ->  L-X = L1-X0
    ;   L-X = L0-[AC|X0]
    ).

%   Write the atomic choices on "none" as in q/4, i.e., as the conjunction of
%   the negations of the other ones.
heads_only(ac(K, V, I), E) :- !,
    clause_instance(K, V, Heads, _),
    (   nth1(I, Heads, _)
    ->  E = ac(K, V, I)
    ;   findall(neg(ac(K, V, J)), nth1(J, Heads, _), Es),
        and_list(Es, E)
    ).
heads_only(neg(A), neg(B)) :- !, heads_only(A, B).
heads_only(and(A1, A2), and(B1, B2)) :- !, heads_only(A1, B1), heads_only(A2, B2).
heads_only(or(A1, A2), or(B1, B2)) :- !, heads_only(A1, B1), heads_only(A2, B2).
heads_only(E, E).

choice_in(ac(K, V, I), ac(K, V, I)).
choice_in(neg(E), AC) :- choice_in(E, AC).
choice_in(and(E1, E2), AC) :- ( choice_in(E1, AC) ; choice_in(E2, AC) ).
choice_in(or(E1, E2), AC) :- ( choice_in(E1, AC) ; choice_in(E2, AC) ).

replace_choice(AC0, AC, E, E) :- AC0 == AC, !.
replace_choice(neg(A), AC, E, neg(B)) :- !, replace_choice(A, AC, E, B).
replace_choice(and(A1, A2), AC, E, and(B1, B2)) :- !,
    replace_choice(A1, AC, E, B1),
    replace_choice(A2, AC, E, B2).
replace_choice(or(A1, A2), AC, E, or(B1, B2)) :- !,
    replace_choice(A1, AC, E, B1),
    replace_choice(A2, AC, E, B2).
replace_choice(E0, _, _, E0).

%!  proof_cases(+Tr, +Labels, -Cases)
%
%   With option nl_chance(but), Cases is a list Id-Gs with the alternatives
%   Gs of the explanation of each negative literal \+ a of the proof (see
%   state_conditions/4 and nl_groups/5). The labels are processed in order;
%   the context of each one is the conjunction of the atomic choices of the
%   positive steps and the (current) labels or alternatives of the other
%   negative literals, so that the conjunction of all of them is not changed.

proof_cases(Tr, Labels, Cases) :-
    (   nl_chance(but)
    ->  reverse(Tr, Steps),
        findall(Id-A, member(rs(Id, neg(A), neg(_, _), _), Steps), Negs),
        findall(AC, member(rs(_, pos(_), prob(AC), _), Steps), ACs),
        findall(Id-E, ( member(Id-_, Negs), memberchk(Id-E, Labels) ), Cur0),
        foldl(state_label(ACs), Negs, Cur0-[], _-Cases)
    ;   Cases = []
    ).

state_label(ACs, Id-A, Cur0-Cases0, Cur-[Id-Gs|Cases0]) :-
    findall(E, ( member(Id1-E, Cur0), Id1 \== Id ), Es),
    append(ACs, Es, CtxEs),
    and_list(CtxEs, CtxE),
    nf(CtxE, Ctx),
    memberchk(Id-L0, Cur0),
    nf(L0, L),
    state_conditions(A, Ctx, L, Cs),
    nl_groups(A, Ctx, L, Cs, Gs),
    groups_expr(Gs, GsE),
    selectchk(Id-_, Cur0, Rest),
    Cur = [Id-GsE|Rest].

/*  Stating the conditions of the rules that did not trigger

    In the label L of a negative literal \+ a, a negated atomic choice on a
    ground clause c theta for a (with h_i theta = a, read ¬_c a) means that
    c theta did not conclude a; when c has conditions to be stated (see
    nlg:silent_clause/1), this is read as "but rule c did not trigger", which
    presupposes that its conditions hold. state_conditions(+A, +Ctx, +L, -Cases)
    rewrites the terms of L as a list of cases case(T, S), where S is a
    list of ground clauses K-V whose conditions are stated: the worlds of a
    case are [[T /\ B_1 /\ ... /\ B_n]], with B_i the choice DNF of the body
    of the i-th clause of S, and [[Ctx /\ (Case_1 \/ ... \/ Case_m)]] =
    [[Ctx /\ L]]. For each case and each such negated atomic choice whose
    clause has not been considered yet:

    (1) the case is split into the part where the body B of the clause holds
        and the part where it does not;
    (2) in the first part, the conditions are stated (the clause is added
        to S), and the other choice literals of the case are removed as long
        as the case still implies [[L]] (modulo Ctx);
    (3) in the second part, the clause is irrelevant: its negated atomic
        choice is removed (if the result still implies [[L]] modulo Ctx;
        otherwise, it is kept but not considered again).

    If B is not available, because the SLPDNF-tree for the body is not
    complete or is too large, the conditions of the clause are not stated.
    Finally, the cases that are inconsistent with Ctx or covered by the
    other ones (modulo Ctx) are removed.
*/

state_conditions(A, Ctx, L, Cases) :-
    findall(case(T, [], []), member(T, L), W0),
    state_loop(W0, A, Ctx, L, [], Cases0),
    prune_cases(Ctx, Cases0, Cases).

state_loop([], _, _, _, Acc, Cases) :-
    reverse(Acc, Cases).
state_loop([case(T, S, Skip)|W], A, Ctx, L, Acc, Cases) :-
    (   member(Lit, T),
        Lit = Key-_,
        \+ memberchk(Key, S),
        \+ memberchk(Key, Skip),
        trigger_literal(Lit, A),
        body_dnf(Key, B)
    ->  selectchk(Lit, T, R0),
        %   (1)-(2): the body holds
        S1 = [Key|S],
        minimize_case(R0, Lit, S1, Ctx, L, R),
        msort([Lit|R], T1),
        New1 = [case(T1, S1, Skip)],
        %   (1)-(3): the body does not hold
        render(B, BE),
        nf(neg(BE), NB),
        findall(Case,
                ( member(NBc, NB),
                  term_conj(R0, NBc, T2),
                  \+ has_empty_literal(T2),
                  (   sound_case(T2, S, Ctx, L)
                  ->  Case = case(T2, S, Skip)
                  ;   term_conj([Lit], T2, T3),
                      Case = case(T3, S, [Key|Skip])
                  ) ),
                New2),
        append([New1, New2, W], W1),
        state_loop(W1, A, Ctx, L, Acc, Cases)
    ;   state_loop(W, A, Ctx, L, [case(T, S, Skip)|Acc], Cases)
    ).

%   Lit is a negated atomic choice ¬(c,theta,j) with h_j theta = A, where c
%   is a rule with conditions to be stated.
trigger_literal((K-V)-Set, A) :-
    \+ silent_clause(K),
    pc_nalts(K, N),
    numlist(1, N, All),
    ord_subtract(All, Set, [J]),
    pc(K, Vars0, Heads0, _, _),
    copy_term(Vars0-Heads0, V-Heads),
    nth1(J, Heads, H),
    H == A.

%   The choice DNF of the body of the ground clause K-V (see goal_dnf/2).
body_dnf(K-V, B) :-
    pc(K, Vars0, _, Body0, _),
    copy_term(Vars0-Body0, V-Body),
    (   Body == []
    ->  B0 = [[]]
    ;   maplist(lit_goal, Body, Gs),
        and_goals(Gs, Q),
        goal_dnf(Q, B0)
    ),
    B = B0.

lit_goal(pos(X), X).
lit_goal(neg(X), \+ X).

and_goals([G], G) :- !.
and_goals([G|Gs], (G, R)) :- and_goals(Gs, R).

%   The choice DNF of the worlds of a case.
case_dnf(T, S, D) :-
    maplist(body_dnf, S, Bs),
    maplist(render, Bs, BEs),
    render([T], TE),
    and_list([TE|BEs], E),
    nf(E, D).

%   [[Ctx /\ case]] ⊆ [[Ctx /\ L]]
sound_case(T, S, Ctx, L) :-
    case_dnf(T, S, D),
    included(Ctx, D, L).

%   [[Ctx /\ D]] ⊆ [[Ctx /\ L]], for the choice DNFs Ctx, D and L
included(Ctx, D, L) :-
    forall(( member(C, Ctx), member(K, D) ),
           ( term_conj(C, K, CK),
             ( has_empty_literal(CK) -> true ; covers(CK, L) ) )).

minimize_case(R0, Lit, S, Ctx, L, R) :-
    foldl(try_drop_lit(Lit, S, Ctx, L), R0, R0, R).

try_drop_lit(Lit, S, Ctx, L, X, R0, R) :-
    selectchk(X, R0, R1),
    msort([Lit|R1], T),
    (   sound_case(T, S, Ctx, L)
    ->  R = R1
    ;   R = R0
    ).

%   Remove the cases inconsistent with Ctx and those covered by the others
%   (modulo Ctx), trying first the ones with fewer stated conditions.
prune_cases(Ctx, Cases0, Cases) :-
    maplist([case(T, S, _), case(T, S)]>>true, Cases0, Cases1),
    sort(Cases1, Cases2),
    include([case(T, S)]>>( case_dnf(T, S, D),
                            member(C, Ctx), member(K, D),
                            term_conj(C, K, CK),
                            \+ has_empty_literal(CK) ), Cases2, Cases3),
    map_list_to_pairs([case(T, S), N]>>length(S, N), Cases3, P),
    keysort(P, PS),
    pairs_values(PS, Order),
    foldl(drop_covered_case(Ctx), Order, Cases3, Cases4),
    %   keep the original order
    include([X]>>memberchk(X, Cases4), Cases3, Cases5),
    order_cases(Cases0, Cases5, Cases).

order_cases(Cases0, Kept, Cases) :-
    findall(case(T, S),
            ( member(case(T, S, _), Cases0), memberchk(case(T, S), Kept) ),
            Cs0),
    dedup(Cs0, Cases).

drop_covered_case(Ctx, Case, Cs0, Cs) :-
    selectchk(Case, Cs0, Rest),
    Case = case(T, S),
    case_dnf(T, S, D),
    findall(K, ( member(case(T1, S1), Rest), case_dnf(T1, S1, D1), member(K, D1) ), RestD),
    (   included(Ctx, D, RestD)
    ->  Cs = Rest
    ;   Cs = Cs0
    ).

/*  Reading the choice literals

    In a case (T, S), a choice literal of T, e.g., (c,theta,i), only says that
    the ground clause c theta selects its i-th head H. This is not the same as
    saying that H is true, which is what the explanation "\+ a because H"
    suggests: H may be true because of another clause, in worlds where a is
    also true. Hence, each choice literal has a list of possible readings,
    each one with the choice DNF of the worlds where it holds:

      (c,theta,i)    H                               (H is true)
                     rule c concluded that H         (c selects H, and its body
                                                     is true)
                     rule c selected H
      ¬(c,theta,i)   it is not the case that H       (H is false)
                     rule c did not conclude that H  (c does not select H, or
                                                     its body is false)
                     rule c did not select H

    The last reading of each list is the exact one. The items ¬_c a on the
    atom a itself are not replaced, and read "rule c did not conclude that a"
    (see case_sentences/3). nl_groups(+A, +Ctx, +L,
    +Cases, -Groups) starts with the exact readings, and replaces each of them
    by the first one of its list that preserves the worlds of the label, i.e.,
    [[Ctx /\ L']] = [[Ctx /\ L]], where L' is the disjunction of the new
    alternatives. Finally, if a literal H or ¬H of an alternative already
    implies L (modulo Ctx), the other ones are removed, as well as the
    alternatives covered by the other ones. Therefore, the final sentences
    represent exactly the same worlds of the proof as its label.

    Groups is a list of grp(Items, S, F), where Items is a list of
    it(ChoiceLit, D, Reading), with the choice DNF D of the reading, S are the
    clauses whose conditions are stated, and F is the choice DNF of the
    conditions of S and the choice literals on these clauses.
*/

nl_groups(A, Ctx, L, Cases, Groups) :-
    maplist(case_group(A), Cases, Gs0),
    length(Gs0, N),
    numlist(1, N, Is),
    foldl(read_group(A, Ctx, L), Is, Gs0, Gs1), !,
    maplist(sufficient_item(Ctx, L), Gs1, Gs2),
    foldl(drop_covered_group(Ctx), Gs2, Gs2, Groups).
nl_groups(_, _, _, [], []).

%   If an item H or ¬H already implies the label (modulo Ctx), it is enough.
sufficient_item(Ctx, L, grp(Items, S, F), G) :-
    (   member(It, Items),
        It = it(_, D, R),
        ( R = atom(_) ; R = neg(atom(_)) ),
        included(Ctx, D, L)
    ->  G = grp([It], [], [[]])
    ;   G = grp(Items, S, F)
    ).

%   Remove the alternatives covered by the other ones (modulo Ctx).
drop_covered_group(Ctx, G, Gs0, Gs) :-
    (   selectchk(G, Gs0, Rest),
        Rest \== [],
        group_dnf(G, D),
        findall(X, ( member(G1, Rest), group_dnf(G1, D1), member(X, D1) ), U),
        included(Ctx, D, U)
    ->  Gs = Rest
    ;   Gs = Gs0
    ).

case_group(A, case(T, S), grp(Items, S, F)) :-
    partition([Key-_]>>memberchk(Key, S), T, T2, T1),
    case_dnf(T2, S, F),
    maplist(literal_items(A), T1, Itss),
    append(Itss, Items).

%   The items of a choice literal, with their exact readings. If it contains
%   the "none" alternative or, in a clause without this alternative, all the
%   alternatives (more than one) but one, it is written as the conjunction of
%   the negations of the heads that it does not contain; otherwise, as the
%   disjunction of its heads.
literal_items(A, Key-Set, Items) :-
    Key = K-V,
    pc_nalts(K, N),
    numlist(1, N, All),
    ord_subtract(All, Set, Out),
    clause_instance(K, V, Heads, _),
    (   (   pc_null(K)
        ->  ord_memberchk(N, Set)
        ;   Out = [_], Set = [_,_|_]
        )
    ->  maplist([J, neg(J)]>>true, Out, Lits)
    ;   Lits = [pos(Set)]
    ),
    maplist(exact_item(A, Key, All, Heads), Lits, Items).

clause_instance(K, V, Heads, Body) :-
    pc(K, Vars0, Heads0, Body0, _),
    copy_term(Vars0-(Heads0-Body0), V-(Heads-Body)).

exact_item(A, Key, All, Heads, neg(J), it(Key-neg(J), [[Key-Set]], R)) :-
    Key = K-V,
    ord_subtract(All, [J], Set),
    nth1(J, Heads, H),
    extra_theta(K, V, J, Th),
    ( H == A -> R = negc(K, Th, atom(H)) ; R = notsel(K, Th, atom(H)) ).
exact_item(_, Key, _, Heads, pos(Set), it(Key-pos(Set), [[Key-Set]], selected(K, Th, E))) :-
    Key = K-V,
    heads_expr(Set, Heads, E),
    Set = [I|_],
    extra_theta(K, V, I, Th).
heads_expr(Is, Heads, E) :-
    maplist([I, atom(H)]>>nth1(I, Heads, H), Is, As),
    or_list(As, E).

read_group(A, Ctx, L, I, Gs0, Gs) :-
    nth1(I, Gs0, grp(Items, _, _)),
    length(Items, M),
    findall(J, between(1, M, J), Js),
    foldl(read_item(A, Ctx, L, I), Js, Gs0, Gs).

read_item(A, Ctx, L, I, J, Gs0, Gs) :-
    nth1(I, Gs0, G0, Rest),
    G0 = grp(Items0, S, F),
    nth1(J, Items0, It0, ItsR),
    (   other_reading(A, It0, It),
        nth1(J, Items, It, ItsR),
        G = grp(Items, S, F),
        group_dnf(G, D),
        included(Ctx, D, L),
        group_dnf(G0, D0),
        findall(X, ( member(G1, [G|Rest]), group_dnf(G1, D1), member(X, D1) ), U),
        included(Ctx, D0, U)
    ->  nth1(I, Gs, G, Rest)
    ;   Gs = Gs0
    ).

%   The readings of an item, in order, except the exact one.
other_reading(A, it(Key-neg(J), _, _), it(Key-neg(J), D, neg(atom(H)))) :-
    Key = K-V,
    clause_instance(K, V, Heads, _),
    nth1(J, Heads, H),
    H \== A,
    atom_dnf(H, DH),
    render(DH, E),
    nf(neg(E), D).
other_reading(_, it(Key-neg(J), Ex, notsel(K, Th, H)), it(Key-neg(J), D, negc(K, Th, H))) :-
    body_dnf(Key, B),
    render(B, BE),
    render(Ex, E),
    nf(or(E, neg(BE)), D).
other_reading(A, it(Key-pos(Set), _, _), it(Key-pos(Set), D, E)) :-
    Key = K-V,
    clause_instance(K, V, Heads, _),
    heads_expr(Set, Heads, E),
    findall(D1, ( member(I, Set), nth1(I, Heads, H), H \== A, atom_dnf(H, D1) ), Ds),
    length(Set, N), length(Ds, N),
    append(Ds, D).
other_reading(_, it(Key-pos(Set), Ex, selected(K, Th, E)), it(Key-pos(Set), D, sel(K, Th, E))) :-
    body_dnf(Key, B),
    group_dnf(grp([it(_, Ex, _)], [], B), D).

%   The choice DNF of the worlds of an alternative.
group_dnf(grp(Items, _, F), D) :-
    findall(E, ( member(it(_, D1, _), Items), render(D1, E) ), Es),
    render(F, FE),
    and_list([FE|Es], E1),
    nf(E1, D).

%!  atom_dnf(+H, -D)
%
%   D is the choice DNF of the worlds where the ground atom H is true (see
%   goal_dnf/2).

atom_dnf(H, D) :-
    goal_dnf(H, D).

%!  goal_dnf(+Q, -D)
%
%   D is the choice DNF of the worlds where the ground query Q is true, i.e.,
%   of the successful leaves of its SLPDNF-tree. It fails if this tree is not
%   complete or is too large. This is possible even if the SLPDNF-tree for the
%   query being explained is complete, since Q may not occur in this tree, or
%   only with a choice expression that prunes some branches.

goal_dnf(Q, D) :-
    goal_dnf_(Q, R), !,
    R = dnf(D).
goal_dnf(Q, D) :-
    flag(slpdnf_notes, N0, N0),
    findall(N, note_(N), Notes),
    (   catch(call_with_inference_limit(goal_leaves(Q, Cs), 2000000, LR),
              error(slpdnf(_), _), fail),
        LR \== inference_limit_exceeded,
        flag(slpdnf_notes, N0, N0)
    ->  or_list(Cs, E),
        nf(E, D0),
        R = dnf(D0)
    ;   R = none
    ),
    retractall(sub_running(_)),
    retractall(note_(_)),
    forall(member(N, Notes), assertz(note_(N))),
    assertz(goal_dnf_(Q, R)),
    R = dnf(D).

goal_leaves(Q, Cs) :-
    root_node(Q, Root),
    findall(C, solve(Root, nd(_, _, C, _)), Cs).

groups_expr(Gs, E) :-
    findall(KE, ( member(G, Gs), group_dnf(G, D), render(D, KE) ), KEs),
    or_list(KEs, E).

%   The sentences of an alternative: the readings of its choice literals and,
%   then, for each clause whose conditions are stated, its (visible) body
%   literals and "but rule c did not trigger". The items ¬_c a of the
%   probabilistic facts are omitted if there is nothing else to say.
case_sentences(A, grp(Items, S, _), Ss) :-
    findall(R, member(it(_, _, R), Items), Rs0),
    dedup(Rs0, Rs1),
    exclude(hidden_reading, Rs1, Rs2),
    partition(own_choice(A), Rs2, Own, Rs),
    maplist(item_sentence, Rs, Ss0),
    foldl(stated_sentences(A), S, Ss0, Ss1),
    exclude(silent_choice, Own, Own1),
    (   Ss1 == [], Own1 == []
    ->  Ss = []
    ;   maplist([negc(K, Th, H), trigger(K, Th, H)]>>true, Own, Ts0),
        dedup(Ts0, Ts),
        group_sentences(Ts, TSs),
        (   TSs = [T|TSs1], S == [], Ss1 \== []
        ->  append(Ss1, [but(T)|TSs1], Ss)
        ;   append(Ss1, TSs, Ss)
        )
    ).

own_choice(A, negc(_, _, atom(H))) :- H == A.

silent_choice(negc(K, _, _)) :- silent_clause(K).

hidden_reading(atom(H)) :- hidden_literal(pos(H)).
hidden_reading(neg(atom(H))) :- hidden_literal(neg(H)).
hidden_reading(negc(_, _, atom(H))) :- hidden_literal(neg(H)).
hidden_reading(notsel(_, _, atom(H))) :- hidden_literal(neg(H)).
hidden_reading(sel(_, _, atom(H))) :- hidden_literal(pos(H)).
hidden_reading(selected(_, _, atom(H))) :- hidden_literal(pos(H)).

stated_sentences(A, K-V, Ss0, Ss) :-
    clause_instance(K, V, Heads, Body),
    exclude([Lit]>>( hidden_literal(Lit) ; Lit = pos(X), builtin_atom(X) ; Lit = neg(X), builtin_atom(X) ), Body, Vis),
    maplist(literal_sentence, Vis, BSs),
    (   Heads = [_]
    ->  format(string(TS), "rule c~w did not trigger", [K])
    ;   item_sentence(negc(K, atom(A)), TS)
    ),
    append(Ss0, BSs, Ss1),
    (   Ss1 == [] -> append(Ss1, [TS], Ss) ; append(Ss1, [but(TS)], Ss) ).

dedup(L0, L) :-
    foldl([X, A0, A]>>( memberchk(X, A0) -> A = A0 ; append(A0, [X], A) ), L0, [], L).

%   The successful leaves, from highest to lowest probability.
sorted_leaves(Query, Leaves) :-
    slpdnf_leaves(Query, Leaves0),
    map_list_to_pairs([leaf(_, C, _, _), NP]>>(ce_prob(C, P), NP is -P),
                      Leaves0, Pairs),
    keysort(Pairs, Sorted),                   % stable: ties keep their order
    pairs_values(Sorted, Leaves).

%!  explain(+Query)
%
%   Print each proof of Query as an AND-tree, together with its
%   probability, from highest to lowest probability (Section 4). Only the
%   edges of negative literals \+ a are labeled, with q(C_a), where the
%   negated atomic choices of clauses with head a are written as ¬_c a.

explain(Query) :-
    explanations(Query, Expls, PQ),
    length(Expls, N),
    \+ \+ ( numbervars(Query, 0, _),
            format("~w proof(s) of ~p~n", [N, Query]) ),
    forall(nth1(I, Expls, expl(_, P, _, AndTree, _)),
           ( format("~nProof ~w (probability ~15g):~n", [I, P]),
             forall(member(T, AndTree), print_and_tree(T, 1)) )),
    print_query_probability(Query, N, PQ).

print_query_probability(Query, N, PQ) :-
    (   PQ \== none, N > 0
    ->  format("~nP(~p) = ~15g~n", [Query, PQ])
    ;   true
    ).

print_and_tree(and(LS, Label, Kids), Depth) :-
    Ind is 3 * Depth,
    format("~t~*|~w", [Ind, LS]),
    (   Label == none
    ->  true
    ;   (   choice_option(ascii, true) -> Arrow = '<=' ; Arrow = '⇐' ),
        format("   ~w  ~w", [Arrow, Label])
    ),
    nl,
    D1 is Depth + 1,
    forall(member(K, Kids), print_and_tree(K, D1)).

/*  Explanations in natural language (Section 4) */

%!  explain_nl(+Query)
%
%   Print each proof of Query in natural language (cf. Figure 4 (c)), from
%   highest to lowest probability, using the annotations of the program
%   (see nlg.pl). Hidden predicates are omitted.

explain_nl(Query) :-
    explanations(Query, Expls, _),
    length(Expls, N),
    \+ \+ ( numbervars(Query, 0, _),
            format("~w explanation(s) of ~p~n", [N, Query]) ),
    forall(nth1(I, Expls, expl(_, P, _, _, NLTree)),
           ( format("~nExplanation ~w (probability ~15g):~n", [I, P]),
             print_nl_nodes(NLTree, 1) )).

print_nl_nodes(Nodes, Depth) :-
    forall(nth1(J, Nodes, Node),
           ( J =:= 1 -> print_nl_node(Node, Depth, "")
           ; print_nl_node(Node, Depth, "and ") )).

print_nl_node(nl(S, Reasons), Depth, Prefix) :-
    Ind is 3 * Depth,
    (   Reasons == []
    ->  format("~t~*|~w~w~n", [Ind, Prefix, S])
    ;   format("~t~*|~w~w because~n", [Ind, Prefix, S]),
        D1 is Depth + 1,
        (   Reasons = and(Nodes)
        ->  print_nl_nodes(Nodes, D1)
        ;   Reasons = or(Groups),
            print_nl_groups(Groups, D1)
        )
    ).

print_nl_groups(Groups, Depth) :-
    Ind is 3 * Depth,
    forall(nth1(K, Groups, G),
           ( (   G == []
             ->  format("~t~*|or just by chance~n", [Ind])
             ;   K > 1
             ->  format("~t~*|or because~n", [Ind])
             ;   true
             ),
             forall(nth1(J, G, S0),
                    ( (   S0 = but(S) -> Pre = "but "
                      ;   S = S0, ( J =:= 1 -> Pre = "" ; Pre = "and " )
                      ),
                      format("~t~*|~w~w~n", [Ind, Pre, S]) )) )).
