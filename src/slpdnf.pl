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
      - a nonground negative literal flounders.

    Atomic choices refer to ground clauses (c,theta,i). The paper assumes
    that the program is grounded in a preprocessing stage (Section 3);
    here, as suggested in footnote 5 of the paper, the grounding is done
    lazily: when the clause instance is not ground right after unifying the
    selected atom with h_i (e.g., because of variables that only occur in
    the body), the atomic choice is kept as a pending choice and added to C
    as soon as it becomes ground. The selection rule is leftmost (pending
    choices are never selected); since conjunction is commutative (up to
    ~), this only changes the step in which an atomic choice is added.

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
            set_slpdnf_option/2       % +Option, +Value
          ]).

:- reexport(lpad, [load_lpad/1, load_lpad_string/1, list_lpad/0]).
:- use_module(lpad).
:- use_module(choice).
:- use_module(nlg).
:- use_module(library(lists)).
:- use_module(library(apply)).
:- use_module(library(pairs)).

:- dynamic option_value/2, sub_done/3, sub_running/1.

option_value(max_depth, 10000).

%!  set_slpdnf_option(+Option, +Value)
%
%   Options: merge(Bool) and ascii(Bool) (see choice.pl), and
%   max_depth(N), the maximum length of a derivation (default 10000).

set_slpdnf_option(max_depth, N) :- !,
    must_be(positive_integer, N),
    retractall(option_value(max_depth, _)),
    assertz(option_value(max_depth, N)).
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
%   One SLPDNF step from Node (leftmost selection rule). Child is a node,
%   pruned (the new choice expression is ⊥) or floundered(Lit).

step(nd(Q, Gs, C, Tr), Edge, Child) :-
    select_goal(Gs, Pre, g(Id, Lit), Post),
    step(Lit, Id, Q, Pre, Post, C, Tr, Edge, Child).

select_goal(Gs, Pre, G, Post) :-
    append(Pre, [G|Post], Gs),
    G \= g(_, ch(_)), !.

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
step(neg(A), _, _, _, _, _, _, Edge, Child) :-
    \+ ground(A), !,
    Edge = flounder,
    Child = floundered(neg(A)).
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

subsidiary(A, SubId, Cs) :-
    sub_done(A, SubId-_, Cs), !.
subsidiary(A, _, _) :-
    sub_running(A), !,
    throw(error(slpdnf(negative_loop(A)), _)).
subsidiary(A, SubId, Cs) :-
    flag(slpdnf_sub_id, SubId, SubId + 1),
    asserta(sub_running(A)),
    root_node(A, Root),
    findall(C, solve(Root, nd(_, _, C, _)), Cs),
    retract(sub_running(A)),
    assertz(sub_done(A, SubId-Root, Cs)).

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
    ;   \+ select_goal(Gs, _, _, _)
    ->  note(floundered(pending_choices)), fail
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
    (   note_(N) -> true ; assertz(note_(N)) ).

:- dynamic note_/1.

start :-
    retractall(sub_done(_,_,_)),
    retractall(sub_running(_)),
    retractall(note_(_)),
    flag(slpdnf_sub_id, _, 1),
    flag(slpdnf_goal_id, _, 1).

report :-
    forall(note_(N), print_message(warning, slpdnf(N))).

:- multifile prolog:message//1.
prolog:message(slpdnf(floundered(L))) -->
    [ 'SLPDNF: floundering (~p); results may be incomplete'-[L] ].
prolog:message(slpdnf(depth_exceeded(M))) -->
    [ 'SLPDNF: maximum depth (~w) exceeded; results may be incomplete'-[M] ].
prolog:message(error(slpdnf(negative_loop(A)), _)) -->
    [ 'SLPDNF: ~p depends negatively on itself (the program is not sound)'-[A] ].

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
    (   ground(Query)
    ->  maplist([leaf(_, C, _, _), C]>>true, Leaves, Cs),
        or_list(Cs, D),
        ce_prob(D, PQ),
        format("~nP(~p) = ~15g~n", [Query, PQ])
    ;   true
    ).

%!  prob(+Query, -P)
%
%   Success probability of a ground query: P(C1 ∨ ... ∨ Cn), where the Ci
%   are the choice expressions of its proofs.

prob(Query, P) :-
    must_be(ground, Query),
    slpdnf_leaves(Query, Leaves),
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
    ;   \+ select_goal(Gs, _, _, _)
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
             hold); hidden predicates are omitted;
      PQ     the probability of Query if it is ground, none otherwise.
*/

%!  explanations(+Query, -Expls, -PQ)

explanations(Query, Expls, PQ) :-
    sorted_leaves(Query, Leaves),
    maplist(explanation, Leaves, Expls),
    (   ground(Query)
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
    maplist(and_node(Tr), Ids, AndTree),
    visible(Ids, Tr, Vis),
    maplist(nl_node(Tr), Vis, NLTree).

and_node(Tr, Id, and(LS, Label, Kids)) :-
    memberchk(rs(Id, Lit, How, KidIds), Tr),
    with_output_to(string(LS), print_literal(Lit)),
    (   How = neg(Ca, _)
    ->  Lit = neg(A),
        q(Ca, A, QCa),
        ce_string(QCa, Label)
    ;   Label = none
    ),
    maplist(and_node(Tr), KidIds, Kids).

nl_node(Tr, Id, nl(S, Reasons)) :-
    memberchk(rs(Id, Lit, How, Kids), Tr),
    literal_sentence(Lit, S),
    (   How = neg(Ca, _)
    ->  Lit = neg(A),
        q(Ca, A, QE),
        label_groups(QE, Groups0),
        exclude(==([]), Groups0, Groups),
        maplist(maplist(item_sentence), Groups, SGroups),
        (   SGroups == [] -> Reasons = [] ; Reasons = or(SGroups) )
    ;   visible(Kids, Tr, Vis),
        (   Vis == []
        ->  Reasons = []
        ;   maplist(nl_node(Tr), Vis, Nodes),
            Reasons = and(Nodes)
        )
    ).

visible(Ids, Tr, Vis) :-
    exclude([Id]>>( memberchk(rs(Id, Lit, _, _), Tr),
                    hidden_literal(Lit) ),
            Ids, Vis).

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
           ( (   K > 1
             ->  format("~t~*|or because~n", [Ind])
             ;   true
             ),
             forall(nth1(J, G, S),
                    ( ( J =:= 1 -> Pre = "" ; Pre = "and " ),
                      format("~t~*|~w~w~n", [Ind, Pre, S]) )) )).
