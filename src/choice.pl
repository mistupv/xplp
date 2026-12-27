:- encoding(utf8).
/*  choice.pl -- Choice expressions (Section 3.2 of the paper)

    Part of xPLP, a prototype for explaining queries in probabilistic logic
    programs (see README.md).

    Atomic choices
      ac(K, Vals, I) represents the atomic choice (c_K, theta, i), where
      theta is the grounding substitution of clause c_K, given by the list
      Vals of values for the clause variables (lpad:pc/5 gives their names).
      The pair K-Vals identifies the ground clause c_K theta.

    Choice expressions
      top | bot | ac(K,Vals,I) | neg(E) | and(E1,E2) | or(E1,E2)

    Choice DNFs (Definition 3.14)
      A choice literal for a ground clause K-Vals is a set S of alternatives
      (an ordered list of indices); it holds in a world when the alternative
      selected for the ground clause belongs to S. A choice term is an
      ordered list of Key-S pairs (at most one per ground clause) and
      represents their conjunction; a choice DNF is a list of choice terms
      and represents their disjunction. nf/2, red/2 and render/2 follow
      Definition 3.14 of the paper, so that simp(C) = render(nf(C)).
      (These are the signed literals and signed normal forms of signed
      logic, where each ground clause is a multi-valued variable.)

    Options (set_choice_option/2)
      merge(Bool)  if true, red/2 also merges two choice terms that only
                   differ in the choice literal for one ground clause
                   (t+{S1}, t+{S2} becomes t+{S1 u S2}). This is not part of
                   the paper's definition.
                   Default: false.
      ascii(Bool)  print choice expressions in ASCII. Default: false.
*/

:- module(choice,
          [ simp/2,                   % +E, -SimpE
            nf/2,                     % +E, -NF
            red/2,                    % +NF0, -NF
            render/2,                 % +NF, -E
            and_list/2,               % +Es, -E
            or_list/2,                % +Es, -E
            gamma/2,                  % +E, -K
            duals/2,                  % +K, -Duals
            mins/2,                   % +K, -MinK
            ce_prob/2,                % +E, -P
            nf_prob/2,                % +NF, -P
            equivalent/2,             % +E1, +E2
            q/2,                      % +E, -QE
            q/3,                      % +E, +A, -QE
            q/4,                      % +E, +A, +X, -QE
            ce_string/2,              % +E, -String
            ac_string/2,              % +AC, -String
            cc_string/2,              % +Composite, -String
            only_clause/3,            % +K, +I, +H
            extra_theta/4,            % +K, +V, +I, -String
            set_choice_option/2,      % +Option, +Value
            choice_option/2,          % ?Option, ?Value
            covers/2,                 % +Term, +NF
            irredundant/2,            % +NF, -NF1
            cases/2,                  % +NF, -NF1
            restrict/3,               % +CtxNF, +NF, -NF1
            term_conj/3,              % +Term1, +Term2, -Term
            has_empty_literal/1       % +Term
          ]).

:- use_module(lpad).
:- use_module(library(lists)).
:- use_module(library(apply)).
:- use_module(library(ordsets)).
:- use_module(library(pairs)).

:- dynamic option_value/2.

option_value(merge, false).
option_value(ascii, false).

set_choice_option(Opt, Val) :-
    must_be(oneof([merge, ascii]), Opt),
    must_be(boolean, Val),
    retractall(option_value(Opt, _)),
    assertz(option_value(Opt, Val)).

choice_option(Opt, Val) :-
    option_value(Opt, Val).

alts(K, All) :-
    pc_nalts(K, N),
    numlist(1, N, All).

and_list([], top).
and_list([E], E) :- !.
and_list([E|Es], and(E, R)) :- and_list(Es, R).

or_list([], bot).
or_list([E], E) :- !.
or_list([E|Es], or(E, R)) :- or_list(Es, R).

%!  simp(+E, -S)
%
%   The simplification function of Definition 3.14 (Proposition 3.15).

simp(E, S) :-
    nf(E, T),
    render(T, S).

%!  nf(+E, -T)
%
%   The choice DNF of a choice expression.

nf(E, _) :-
    var(E), !,
    throw(error(instantiation_error, nf/2)).
nf(bot, []) :- !.
nf(top, [[]]) :- !.
nf(ac(K,V,I), [[(K-V)-[I]]]) :- !.
nf(or(A,B), T) :- !,
    nf(A, TA),
    nf(B, TB),
    append(TA, TB, T0),
    red(T0, T).
nf(and(A,B), T) :- !,
    nf(A, TA),
    nf(B, TB),
    nf_conj(TA, TB, T0),
    red(T0, T).
nf(neg(A), T) :- !,
    nf(A, TA),
    % neg(t1) ⊓ ... ⊓ neg(tm); applying red to the intermediate results
    % does not change the final result (red commutes with ⊓).
    foldl(conj_negt, TA, [[]], T).
nf(E, _) :-
    throw(error(type_error(choice_expression, E), nf/2)).

conj_negt(Term, Acc0, Acc) :-
    negt(Term, NT),
    nf_conj(Acc0, NT, Acc1),
    red(Acc1, Acc).

%   T1 ⊓ T2
nf_conj(T1, T2, T) :-
    findall(T12, ( member(A, T1), member(B, T2), term_conj(A, B, T12) ), T).

term_conj([], B, B) :- !.
term_conj(A, [], A) :- !.
term_conj([KA-SA|RA], [KB-SB|RB], T) :-
    compare(O, KA, KB),
    (   O = (=)
    ->  ord_intersection(SA, SB, S),
        T = [KA-S|T1],
        term_conj(RA, RB, T1)
    ;   O = (<)
    ->  T = [KA-SA|T1],
        term_conj(RA, [KB-SB|RB], T1)
    ;   T = [KB-SB|T1],
        term_conj([KA-SA|RA], RB, T1)
    ).

%   neg(t) = { {alts(c theta) \ S} | S in t }
negt(Term, NT) :-
    findall([Key-C],
            ( member(Key-S, Term),
              Key = K-_,
              alts(K, All),
              ord_subtract(All, S, C) ),
            NT).

%!  red(+T0, -T)
%
%   (1) remove trivial choice literals, (2) remove choice terms with an
%   empty choice literal, (3) remove subsumed choice terms (and duplicates);
%   optionally, merge choice terms.

red(T0, T) :-
    red_basic(T0, T1),
    (   option_value(merge, true)
    ->  merge_fix(T1, T)
    ;   T = T1
    ).

red_basic(T0, T) :-
    maplist(drop_trivial, T0, T1),
    exclude(has_empty_literal, T1, T2),
    sort(T2, T3),
    include(not_subsumed(T3), T3, T).

drop_trivial(Term0, Term) :-
    exclude(trivial_literal, Term0, Term).

trivial_literal((K-_)-S) :-
    alts(K, All),
    S == All.

has_empty_literal(Term) :-
    memberchk(_-[], Term).

not_subsumed(Ts, T) :-
    \+ ( member(T1, Ts),
         T1 \== T,
         subsumes_t(T1, T) ).

%   subsumes_t(+T1, +T): every choice literal Key-S of T1 has a choice
%   literal Key-S2 in T with S2 ⊆ S (hence [[T]] ⊆ [[T1]]).
subsumes_t(T1, T) :-
    forall(member(Key-S, T1),
           ( memberchk(Key-S2, T),
             ord_subset(S2, S) )).

merge_fix(T0, T) :-
    (   select(A, T0, R1),
        member(B, R1),
        merge_terms(A, B, M)
    ->  selectchk(B, R1, R2),
        red_basic([M|R2], T1),
        merge_fix(T1, T)
    ;   T = T0
    ).

merge_terms([], [], _) :- !, fail.               % identical terms
merge_terms([K-S1|R1], [K-S2|R2], [K-S|R]) :-
    (   S1 == S2
    ->  S = S1,
        merge_terms(R1, R2, R)
    ;   R1 == R2,
        ord_union(S1, S2, S),
        R = R1
    ).

%!  render(+T, -E)
%
%   Write a choice DNF as a choice expression: a choice literal S is written as
%   (c,theta,i) if S = {(c,theta,i)}, as ¬(c,theta,i) if S is the complement
%   of {(c,theta,i)}, and as the disjunction of its elements otherwise.
%   For clauses with two alternatives where the second one is the implicit
%   "none" alternative, {(c,theta,2)} is written as ¬(c,theta,1).

render([], bot) :- !.
render(Ts, E) :-
    maplist(render_term, Ts, Es),
    or_list(Es, E).

render_term(Lits, E) :-
    maplist(render_literal, Lits, Es),
    and_list(Es, E).

render_literal((K-V)-S, E) :-
    alts(K, All),
    length(All, N),
    (   S = [I]
    ->  (   N =:= 2, I =:= 2, pc_null(K)
        ->  E = neg(ac(K,V,1))
        ;   E = ac(K,V,I)
        )
    ;   ord_subtract(All, S, [J])
    ->  E = neg(ac(K,V,J))
    ;   maplist([I,ac(K,V,I)]>>true, S, As),
        or_list(As, E)
    ).

%!  equivalent(+E1, +E2)
%
%   E1 ~ E2, i.e., they represent the same worlds.

equivalent(E1, E2) :-
    nf(and(E1, neg(E2)), []),
    nf(and(E2, neg(E1)), []).

%!  gamma(+E, -K)
%
%   The set of composite choices of a choice expression (Definition 3.8).
%   Sets are represented as ordered lists.

gamma(bot, []) :- !.
gamma(top, [[]]) :- !.
gamma(ac(K,V,I), [[ac(K,V,I)]]) :- !.
gamma(neg(E), D) :- !,
    gamma(E, KE),
    duals(KE, D).
gamma(and(A,B), K) :- !,
    gamma(A, KA),
    gamma(B, KB),
    findall(U, ( member(X, KA), member(Y, KB), ord_union(X, Y, U) ), K0),
    sort(K0, K).
gamma(or(A,B), K) :-
    gamma(A, KA),
    gamma(B, KB),
    ord_union(KA, KB, K).

%!  duals(+K, -D)
%
%   duals(K) = mins(hits(ol(K))) (Definition 3.4).

duals(K, D) :-
    maplist(complement_cc, K, OlK),
    foldl(extend_hitting_sets, OlK, [[]], Hs),
    mins(Hs, D).

complement_cc(Kappa, Ol) :-
    findall(ac(K,V,J),
            ( member(ac(K,V,I), Kappa),
              alts(K, All),
              member(J, All),
              J =\= I ),
            Ol0),
    sort(Ol0, Ol).

%   Hitting sets (Definition 3.3), keeping a partial set when it already
%   hits the new set. Like hits/1 in the paper, this does not generate all
%   the hitting sets, but it generates all the minimal ones, which is all
%   that mins/2 keeps.
extend_hitting_sets(Set, Hs0, Hs) :-
    findall(H,
            ( member(H0, Hs0),
              (   member(X, Set), ord_memberchk(X, H0)
              ->  H = H0
              ;   member(X, Set),
                  ord_add_element(H0, X, H)
              ) ),
            Hs1),
    sort(Hs1, Hs).

%!  mins(+K, -M)
%
%   Remove inconsistent and redundant composite choices.

mins(K0, M) :-
    sort(K0, K),
    include(minimal_consistent(K), K, M).

minimal_consistent(K, Kappa) :-
    consistent(Kappa),
    \+ ( member(K1, K),
         K1 \== Kappa,
         ord_subset(K1, Kappa) ).

consistent(Kappa) :-
    \+ ( member(ac(K,V,I), Kappa),
         member(ac(K,V,J), Kappa),
         I \== J ).

%!  ce_prob(+E, -P)
%
%   Probability of a choice expression, i.e., the sum of the probabilities
%   of the worlds it represents (computed by Shannon expansion on the
%   ground clauses of its choice DNF). By Theorem 4.3, this is the
%   probability of trc(C) in trp(P).

ce_prob(E, P) :-
    nf(E, T),
    nf_prob(T, P).

nf_prob([], 0.0) :- !.
nf_prob(T, 1.0) :- memberchk([], T), !.
nf_prob(T, P) :-
    T = [[Key-_|_]|_],
    Key = K-_,
    pc_probs(K, Ps, _),
    foldl(shannon(T, Key), Ps, 1-0.0, _-P).

shannon(T, Key, Pi, I-Acc0, I1-Acc) :-
    I1 is I + 1,
    (   Pi =:= 0
    ->  Acc = Acc0
    ;   findall(T1, ( member(Term, T), condition(Key, I, Term, T1) ), TI0),
        sort(TI0, TI),
        nf_prob(TI, PI),
        Acc is Acc0 + Pi * PI
    ).

condition(Key, I, Term, T1) :-
    (   selectchk(Key-S, Term, Rest)
    ->  ord_memberchk(I, S),
        T1 = Rest
    ;   T1 = Term
    ).

%!  q(+E, -QE)
%!  q(+E, +A, -QE)
%!  q(+E, +A, +X, -QE)
%
%   Replace each atomic choice (c,theta,i) by the corresponding head h_i
%   theta (Section 4). The "none" alternative is replaced by the conjunction
%   of the negated heads of the clause, and its negation by their
%   disjunction. Atoms are wrapped as atom(H).
%
%   This is only possible if the ground clause c theta is the only one with
%   the head H = h_i theta: otherwise, H may be true because of another
%   clause. If there are other ones, (c,theta,i) is written as sel(c, H)
%   ("clause c selects H", printed as H_c) and ¬(c,theta,i) as negc(c, H)
%   ("clause c does not select H", printed as ¬_c H).
%   In q/3, A is the atom whose negation is being explained (the label of
%   the edge from \+ A): the atomic choices for A are always written in
%   this way. If c has variables that do not occur in its head h_i, several
%   instances of c may have the head H; then, we use sel(c, theta, H) and
%   negc(c, theta, H), printed as H_c{X/t,...} and ¬_c{X/t,...} H.
%   Moreover, c theta also selects a head when its body is false. In q/4, X
%   is the list of atomic choices that must be written as sel or negc for
%   this reason (see slpdnf:shown_labels/3).

q(E, Q) :-
    q(E, '$none', Q).

q(E, A, Q) :-
    q(E, A, [], Q).

q(top, _, _, top) :- !.
q(bot, _, _, bot) :- !.
q(ac(K,V,I), A, X, Q) :- !,
    clause_heads(K, V, Heads),
    (   nth1(I, Heads, H)
    ->  pos_head(K, V, I, A, X, H, Q)
    ;   findall(N, ( nth1(J, Heads, H), neg_head(K, V, J, A, X, H, N) ), Ns),
        and_list(Ns, Q)
    ).
q(neg(ac(K,V,I)), A, X, Q) :- !,
    clause_heads(K, V, Heads),
    (   nth1(I, Heads, H)
    ->  neg_head(K, V, I, A, X, H, Q)
    ;   findall(P, ( nth1(J, Heads, H), pos_head(K, V, J, A, X, H, P) ), Ps),
        or_list(Ps, Q)
    ).
q(neg(E), A, X, neg(Q)) :- !, q(E, A, X, Q).
q(and(E1,E2), A, X, and(Q1,Q2)) :- !, q(E1, A, X, Q1), q(E2, A, X, Q2).
q(or(E1,E2), A, X, or(Q1,Q2)) :- q(E1, A, X, Q1), q(E2, A, X, Q2).

clause_heads(K, V, Heads) :-
    pc(K, Vars, Heads, _, _),
    Vars = V.

pos_head(K, V, I, A, X, H, Q) :-
    (   plain_head(K, V, I, A, X, H)
    ->  Q = atom(H)
    ;   head_determines_instance(K, I)
    ->  Q = sel(K, atom(H))
    ;   Q = sel(K, V, atom(H))
    ).

plain_head(K, V, I, A, X, H) :-
    H \== A,
    only_clause(K, I, H),
    \+ memberchk(ac(K,V,I), X).

neg_head(K, V, I, A, X, H, Q) :-
    (   plain_head(K, V, I, A, X, H)
    ->  Q = neg(atom(H))
    ;   head_determines_instance(K, I)
    ->  Q = negc(K, atom(H))
    ;   Q = negc(K, V, atom(H))
    ).

%!  only_clause(+K, +I, +H)
%
%   The instance of clause c_K whose I-th head is the ground atom H is the
%   only ground clause (and the only alternative) with this head.

only_clause(K, I, H) :-
    head_determines_instance(K, I),
    findall(x, rule(H, _, _), [x]).

%!  head_determines_instance(+K, +I)
%
%   All the variables of clause c_K occur in its I-th head.

head_determines_instance(K, I) :-
    pc(K, Vars, Heads, _, _),
    nth1(I, Heads, H),
    term_variables(Vars, Vs),
    term_variables(H, HVs),
    forall(member(X, Vs), ( member(Y, HVs), X == Y )).

%!  ce_string(+E, -S)
%
%   Write a choice expression using the notation of the paper.

ce_string(E, S) :-
    with_output_to(string(S),
                   \+ \+ ( numbervars(E, 0, _, [singletons(false)]),
                           pp(E, 0) )).

sym(neg, U, A) :- sym_(neg, U, A).
sym(and, U, A) :- sym_(and, U, A).
sym(or,  U, A) :- sym_(or,  U, A).
sym(top, U, A) :- sym_(top, U, A).
sym(bot, U, A) :- sym_(bot, U, A).

sym_(neg, '\u00AC', '~').
sym_(and, ' \u2227 ', ' /\\ ').
sym_(or,  ' \u2228 ', ' \\/ ').
sym_(top, '\u22A4', top).
sym_(bot, '\u22A5', bot).

symbol(Op, S) :-
    sym(Op, U, A),
    (   option_value(ascii, true) -> S = A ; S = U ).

prec(or(_,_), 1) :- !.
prec(and(_,_), 2) :- !.
prec(_, 3).

pp(E, Ctx) :-
    prec(E, P),
    (   P < Ctx
    ->  write('('), pp_(E), write(')')
    ;   pp_(E)
    ).

pp_(top) :- !, symbol(top, S), write(S).
pp_(bot) :- !, symbol(bot, S), write(S).
pp_(ac(K,V,I)) :- !, write_ac(ac(K,V,I)).
pp_(atom(A)) :- !, print(A).
pp_(neg(E)) :- !, symbol(neg, S), write(S), pp(E, 3).
pp_(negc(K, E)) :- !, symbol(neg, S), format("~w_c~w ", [S, K]), pp(E, 3).
pp_(negc(K, V, E)) :- !,
    symbol(neg, S),
    pc(K, _, _, _, Names),
    format("~w_c~w{", [S, K]),
    write_theta(Names, V),
    write('} '),
    pp(E, 3).
pp_(sel(K, E)) :- !, pp(E, 3), format("_c~w", [K]).
pp_(sel(K, V, E)) :- !,
    pc(K, _, _, _, Names),
    pp(E, 3),
    format("_c~w{", [K]),
    write_theta(Names, V),
    write('}').
pp_(and(A,B)) :- !, pp(A, 2), symbol(and, S), write(S), pp(B, 2).
pp_(or(A,B)) :- pp(A, 1), symbol(or, S), write(S), pp(B, 1).

write_ac(ac(K,V,I)) :-
    pc(K, _, _, _, Names),
    format("(c~w,{", [K]),
    write_theta(Names, V),
    format("},~w)", [I]).

write_theta([], []) :- !.
write_theta([N], [V]) :- !, format("~w/~p", [N, V]).
write_theta([N|Ns], [V|Vs]) :- format("~w/~p,", [N, V]), write_theta(Ns, Vs).

%!  extra_theta(+K, +V, +I, -S)
%
%   S describes the values of the variables of clause c_K that do not occur
%   in its I-th head, e.g., "Y = p2" (an empty string if there are none).

extra_theta(K, V, I, S) :-
    pc(K, Vars, Heads, _, Names),
    nth1(I, Heads, H),
    term_variables(H, HVs),
    findall(B, ( nth1(J, Vars, X), var(X),
                 \+ ( member(Y, HVs), X == Y ),
                 nth1(J, V, T), nth1(J, Names, N),
                 format(string(B), "~w = ~p", [N, T]) ),
            Bs),
    atomic_list_concat(Bs, ', ', S0),
    atom_string(S0, S).

ac_string(AC, S) :-
    with_output_to(string(S),
                   \+ \+ ( numbervars(AC, 0, _, [singletons(false)]),
                           write_ac(AC) )).

%!  cc_string(+Kappa, -S)
%
%   Write a composite choice (a set of atomic choices).

cc_string(Kappa, S) :-
    maplist(ac_string, Kappa, Ss),
    atomic_list_concat(Ss, ',', A),
    format(string(S), "{~w}", [A]).


/*  Alternative forms of choice DNFs (experimental)

    The following functions return choice DNFs that are equivalent to the
    given one (so that they are simplification functions in the sense of
    Definition 3.13 when composed with nf/2), and are used to present the
    labels of negative literals in explanations (see slpdnf.pl, options
    label_form and label_context):

      irredundant(T, T1)   T1 is an irredundant subset of T: every choice
                           term covered by the remaining ones is removed
                           (longest and least probable terms first).
      cases(T, T1)         T1 is obtained by Shannon expansion (a reduced
                           decision tree) on the ground clauses whose
                           choice literals differ among the terms of T (the
                           "context"); the remaining terms of each case are
                           given as an irredundant cover.
      restrict(Ctx, T, T1) [[Ctx /\ T1]] = [[Ctx /\ T]], where T1 is
                           obtained from T by removing the terms that are
                           inconsistent with Ctx, removing choice literals
                           (as long as the equality holds) and removing
                           redundant terms (modulo Ctx).
*/

%!  covers(+Cube, +T)
%
%   [[Cube]] ⊆ [[T]], where Cube is a choice term and T a choice DNF.

covers(Cube, T) :-
    findall(R, ( member(Term, T), restrict_term(Cube, Term, R) ), Rs0),
    sort(Rs0, Rs),
    covers_(Cube, Rs).

covers_(_, Rs) :-
    memberchk([], Rs), !.
covers_(_, []) :- !,
    fail.
covers_(Cube, Rs) :-
    Rs = [[Key-_|_]|_],
    (   memberchk(Key-D, Cube) -> true ; Key = K-_, alts(K, D) ),
    forall(member(V, D),
           ( findall(R1,
                     ( member(R, Rs),
                       (   selectchk(Key-S, R, R0)
                       ->  ord_memberchk(V, S), R1 = R0
                       ;   R1 = R
                       ) ),
                     Rs1),
             set_literal(Cube, Key, [V], Cube1),
             covers_(Cube1, Rs1) )).

%   restrict_term(+Cube, +Term, -R): Term is consistent with Cube and R
%   contains the choice literals of Term not implied by Cube (intersected
%   with those of Cube).
restrict_term(Cube, Term, R) :-
    term_conj(Term, Cube, TC),
    \+ has_empty_literal(TC),
    findall(Key-S,
            ( member(Key-S0, Term),
              (   memberchk(Key-SC, Cube)
              ->  \+ ord_subset(SC, S0),
                  ord_intersection(S0, SC, S)
              ;   S = S0
              ) ),
            R).

set_literal(Cube, Key, S, Cube1) :-
    (   selectchk(Key-_, Cube, Rest) -> true ; Rest = Cube ),
    msort([Key-S|Rest], Cube1).

%!  irredundant(+T, -T1)

irredundant(T, T1) :-
    irredundant_ctx([[]], T, T1).

irredundant_ctx(Ctx, T, T1) :-
    map_list_to_pairs(removal_key, T, Pairs),
    keysort(Pairs, Sorted),
    pairs_values(Sorted, Order),
    foldl(drop_if_covered(Ctx), Order, T, T1).

removal_key(Term, k(NL, P)) :-
    length(Term, L), NL is -L,
    nf_prob([Term], P).

drop_if_covered(Ctx, Term, T0, T) :-
    selectchk(Term, T0, Rest),
    (   forall(member(C, Ctx),
               ( term_conj(C, Term, CT),
                 ( has_empty_literal(CT) -> true ; covers(CT, Rest) ) ))
    ->  T = Rest
    ;   T = T0
    ).

%!  cases(+T, -T1)

cases(T0, T) :-
    red_basic(T0, T1),
    context_keys(T1, CK),
    cases(T1, CK, T).

%   The ground clauses that occur with different choice literals in T.
context_keys(T, CK) :-
    findall(Key, ( member(Term, T), member(Key-_, Term) ), Keys0),
    sort(Keys0, Keys),
    include([Key]>>( findall(S, ( member(Term, T), memberchk(Key-S, Term) ), Ss0),
                     sort(Ss0, [_,_|_]) ),
            Keys, CK).

cases(T0, CK, T) :-
    red_basic(T0, T1),
    (   T1 == []
    ->  T = []
    ;   memberchk([], T1)
    ->  T = [[]]
    ;   \+ split_key(T1, CK, _)
    ->  irredundant(T1, T)
    ;   split_key(T1, CK, Key),
        Key = K-_,
        alts(K, All),
        findall(S, ( member(Term, T1), memberchk(Key-S, Term) ), Ss0),
        sort(Ss0, Ss),
        blocks(All, Ss, Blocks),
        findall(R-B,
                ( member(B, Blocks),
                  cofactor(T1, Key, B, TB),
                  cases(TB, CK, R0),
                  msort(R0, R),
                  R \== [] ),
                RBs),
        group_blocks(RBs, Groups),
        findall(Term,
                ( member(R-G, Groups),
                  member(Term0, R),
                  (   G == All
                  ->  Term = Term0
                  ;   msort([Key-G|Term0], Term)
                  ) ),
                T)
    ).

%   The ground clause to split on: one of the context CK (the ground clauses
%   whose choice literals differ among the terms of the original DNF) that
%   occurs in T; if several, the one with more different choice literals in
%   T, then the most frequent one, then the first. When there is none,
%   cases/3 returns an irredundant cover of the remaining terms.
split_key(T, CK, Key) :-
    findall(Key0, ( member(Term, T), member(Key0-_, Term), ord_memberchk(Key0, CK) ), Keys0),
    sort(Keys0, Keys),
    findall(s(ND, NF, Key1),
            ( member(Key1, Keys),
              findall(S, ( member(Term, T), memberchk(Key1-S, Term) ), Ss),
              length(Ss, F), NF is -F,
              sort(Ss, Ds), length(Ds, D), ND is -D ),
            Scores),
    msort(Scores, [s(_, _, Key)|_]).

%   The coarsest partition of All such that each S in Ss is a union of blocks.
blocks(All, Ss, Blocks) :-
    findall(Sig-V,
            ( member(V, All),
              findall(B, ( member(S, Ss), ( ord_memberchk(V, S) -> B = 1 ; B = 0 ) ), Sig) ),
            Pairs),
    keysort(Pairs, Sorted),
    group_pairs_by_key(Sorted, Groups),
    pairs_values(Groups, Blocks).

cofactor(T, Key, B, TB) :-
    findall(R,
            ( member(Term, T),
              (   selectchk(Key-S, Term, R0)
              ->  ord_subset(B, S), R = R0
              ;   R = Term
              ) ),
            TB).

group_blocks(RBs, Groups) :-
    msort(RBs, Sorted),
    group_pairs_by_key(Sorted, Gs),
    findall(R-G, ( member(R-Bs, Gs), ord_union(Bs, G) ), Groups0),
    %   keep the order of the first block of each group
    map_list_to_pairs([_-G, F]>>(G = [F|_]), Groups0, P),
    keysort(P, PS),
    pairs_values(PS, Groups).

%!  restrict(+Ctx, +T, -T1)

restrict(Ctx, T0, T) :-
    include([Term]>>( member(C, Ctx),
                      term_conj(C, Term, CT),
                      \+ has_empty_literal(CT) ), T0, T1),
    ctx_keys(Ctx, CK),
    maplist(expand_term(Ctx, CK, T0), T1, T2),
    red_basic(T2, T3),
    irredundant_ctx(Ctx, T3, T).

ctx_keys(Ctx, Keys) :-
    findall(Key, ( member(C, Ctx), member(Key-_, C) ), Ks),
    sort(Ks, Keys).

%   Remove choice literals from Term while [[Ctx /\ Term]] ⊆ [[Ctx /\ T0]];
%   literals on ground clauses that occur in the context are tried first.
expand_term(Ctx, CK, T0, Term, Term1) :-
    partition([Key-_]>>ord_memberchk(Key, CK), Term, InCtx, Others),
    append(InCtx, Others, Cands),
    foldl(try_drop(Ctx, T0), Cands, Term, Term1).

try_drop(Ctx, T0, Lit, Term, Term1) :-
    selectchk(Lit, Term, Smaller),
    (   forall(member(C, Ctx),
               ( term_conj(C, Smaller, CT),
                 ( has_empty_literal(CT) -> true ; covers(CT, T0) ) ))
    ->  Term1 = Smaller
    ;   Term1 = Term
    ).
