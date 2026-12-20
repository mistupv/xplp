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

    Choice DNFs (Definition 3.13)
      A choice literal for a ground clause K-Vals is a set S of alternatives
      (an ordered list of indices); it holds in a world when the alternative
      selected for the ground clause belongs to S. A choice term is an
      ordered list of Key-S pairs (at most one per ground clause) and
      represents their conjunction; a choice DNF is a list of choice terms
      and represents their disjunction. nf/2, red/2 and render/2 follow
      Definition 3.13 of the paper, so that simp(C) = render(nf(C)).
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
            ce_string/2,              % +E, -String
            ac_string/2,              % +AC, -String
            cc_string/2,              % +Composite, -String
            set_choice_option/2,      % +Option, +Value
            choice_option/2           % ?Option, ?Value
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
%   The simplification function of Definition 3.13 (Proposition 3.14).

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
%   The set of composite choices of a choice expression (Definition 3.7).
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
%
%   Replace each atomic choice (c,theta,i) by the corresponding head h_i
%   theta (Section 4). The "none" alternative is replaced by the conjunction
%   of the negated heads of the clause, and its negation by their
%   disjunction. Atoms are wrapped as atom(H).
%   In q/3, A is the atom whose negation is being explained (the label of
%   the edge from \+ A): a negated atomic choice ¬(c,theta,i) with
%   h_i theta = A is written as negc(c, A) ("clause c does not select A"),
%   printed as ¬_c A.

q(E, Q) :-
    q(E, '$none', Q).

q(top, _, top) :- !.
q(bot, _, bot) :- !.
q(ac(K,V,I), A, Q) :- !,
    clause_heads(K, V, Heads),
    (   nth1(I, Heads, H)
    ->  Q = atom(H)
    ;   maplist(neg_head(K, A), Heads, Ns),
        and_list(Ns, Q)
    ).
q(neg(ac(K,V,I)), A, Q) :- !,
    clause_heads(K, V, Heads),
    (   nth1(I, Heads, H)
    ->  neg_head(K, A, H, Q)
    ;   maplist([H1, atom(H1)]>>true, Heads, As),
        or_list(As, Q)
    ).
q(neg(E), A, neg(Q)) :- !, q(E, A, Q).
q(and(E1,E2), A, and(Q1,Q2)) :- !, q(E1, A, Q1), q(E2, A, Q2).
q(or(E1,E2), A, or(Q1,Q2)) :- q(E1, A, Q1), q(E2, A, Q2).

clause_heads(K, V, Heads) :-
    pc(K, Vars, Heads, _, _),
    Vars = V.

neg_head(K, A, H, Q) :-
    (   H == A
    ->  Q = negc(K, atom(H))
    ;   Q = neg(atom(H))
    ).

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
