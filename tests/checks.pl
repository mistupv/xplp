:- encoding(utf8).
/*  checks.pl -- Checks used by run_tests.pl and random_tests.pl

    check_ok(+Q)           SLPDNF against the enumeration of the possible
                           worlds: P(Q) and Theorem 3.18, world by world
                           (see brute.pl).
    labels_ok(+Q)          The simplified labels of the negative literals and
                           the alternatives of the natural language
                           explanations preserve the choice expression of
                           each proof (Proposition 4.7).
    sentences_ok(+Q, +Max) The labels of the AND-tree and the sentences of the
                           natural language explanations (before omitting
                           any item) are true exactly in the worlds of the
                           proof (only if there are at most Max relevant
                           worlds).
    random_program_check(+Seed, +Max, ?Q, :Goal)
                           Goal succeeds for every ground atom Q of a random
                           program with at most Max relevant worlds.
    random_program_check(+Seed, +Max, ?Q, :Goal, -N)
                           N is the number of these atoms.
*/

:- module(checks,
          [ approx/2,
            check_ok/1,
            labels_ok/1,
            sentences_ok/2,
            random_program_check/4,
            random_program_check/5
          ]).

:- use_module('../src/slpdnf').
:- use_module('../src/brute').
:- use_module('../src/choice').
:- use_module('../src/lpad').
:- use_module(random_lpad).
:- use_module(library(lists)).
:- use_module(library(apply)).
:- use_module(library(pairs)).

:- meta_predicate
    random_program_check(+, +, ?, 0),
    random_program_check(+, +, ?, 0, -).

approx(X, Y) :- abs(X - Y) < 1.0e-9.

check_ok(Q) :-
    check_query(Q, result(_, PB, PS, Bad)),
    Bad == 0,
    approx(PB, PS).

%   The labels of negative literals, in every presentation mode, keep the
%   choice expression of each proof (label_form and label_context).
labels_ok(Q) :-
    slpdnf_leaves(Q, Leaves),
    forall(member(leaf(_, C, Tr, _), Leaves),
           ( slpdnf:proof_labels(Tr, Labels),
             findall(AC, member(rs(_, pos(_), prob(AC), _), Tr), ACs),
             pairs_values(Labels, Ls),
             append(ACs, Ls, Es),
             and_list(Es, E),
             equivalent(E, C),
             %   the cases of the natural language explanations (nl_chance(but))
             slpdnf:proof_cases(Tr, Labels, Cases),
             findall(CE, ( member(_-Gs, Cases), slpdnf:groups_expr(Gs, CE) ), CEs),
             findall(L, ( member(Id-L, Labels), \+ memberchk(Id-_, Cases) ), Ls2),
             append([ACs, CEs, Ls2], Es2),
             and_list(Es2, E2),
             equivalent(E2, C) )).

%   The labels of the AND-tree and the sentences of the natural language
%   explanations are true exactly in the worlds of the proof: this is checked
%   in every world, where the truth of the atoms is computed with the SLDNF
%   interpreter (see brute.pl). It is checked for the readings of the items,
%   i.e., before omitting those that are hidden or just a matter of chance.
sentences_ok(Q, MaxWorlds) :-
    slpdnf_leaves(Q, Leaves),
    forall(member(leaf(_, C, Tr, _), Leaves),
           ( slpdnf:proof_labels(Tr, Labels),
             findall(AC, member(rs(_, pos(_), prob(AC), _), Tr), ACs),
             slpdnf:proof_cases(Tr, Labels, Cases),
             findall(A-Gs, ( member(Id-Gs, Cases),
                             memberchk(rs(Id, neg(A), _, _), Tr) ), Negs),
             slpdnf:shown_labels(Tr, Labels, QLabels),
             pairs_values(QLabels, QEs),
             findall(H, ( member(_-Gs, Negs), member(G, Gs), group_atom(G, H)
                        ; member(QE, QEs), label_atom(QE, H) ), Hs0),
             sort(Hs0, Hs),
             foldl([H, Q0, (Q0, H)]>>true, Hs, Q, QHs),
             brute:relevant_clauses(QHs, Insts),
             foldl([inst(K,_), N0, N1]>>(pc_nalts(K, M), N1 is N0*M), Insts, 1, N),
             (   N > MaxWorlds
             ->  true
             ;   forall(brute:world(Insts, S, _),
                        ( findall((K-V)-I, member(ac(K,V,I), S), W),
                          eval_ce(C, W, B),
                          (   subset(ACs, S),
                              forall(member(A-Gs, Negs),
                                     ( member(G, Gs), group_true(A, S, G) ))
                          ->  B == true
                          ;   B == false
                          ),
                          (   subset(ACs, S),
                              forall(member(QE, QEs), label_true(S, QE))
                          ->  B == true
                          ;   B == false
                          ) ))
             ) )).

group_atom(grp(Items, _, _), H) :-
    member(it(_, _, R), Items),
    reading_atom(R, H).

reading_atom(atom(H), H).
reading_atom(neg(E), H) :- reading_atom(E, H).
reading_atom(or(E1, E2), H) :- ( reading_atom(E1, H) ; reading_atom(E2, H) ).

%   The atoms and the truth of a label as it is shown in the AND-tree.
label_atom(atom(H), H).
label_atom(neg(E), H) :- label_atom(E, H).
label_atom(and(E1, E2), H) :- ( label_atom(E1, H) ; label_atom(E2, H) ).
label_atom(or(E1, E2), H) :- ( label_atom(E1, H) ; label_atom(E2, H) ).

label_true(_, top) :- !.
label_true(_, atom(H)) :- !, lits_true([pos(H)]).
label_true(S, neg(E)) :- !, \+ label_true(S, E).
label_true(S, and(E1, E2)) :- !, label_true(S, E1), label_true(S, E2).
label_true(S, or(E1, E2)) :- !, ( label_true(S, E1) -> true ; label_true(S, E2) ).
label_true(S, sel(K, atom(H))) :- !, selects(S, K, _, H).
label_true(S, sel(K, V, atom(H))) :- !, selects(S, K, V, H).
label_true(S, negc(K, E)) :- !, \+ label_true(S, sel(K, E)).
label_true(S, negc(K, V, E)) :- !, \+ label_true(S, sel(K, V, E)).

selects(S, K, V, H) :-
    member(ac(K, V, I), S),
    slpdnf:clause_instance(K, V, Heads, _),
    nth1(I, Heads, H1),
    H1 == H, !.

group_true(A, S, grp(Items, Stated, _)) :-
    forall(member(It, Items), item_true(A, S, It)),
    forall(member(K-V, Stated),
           ( slpdnf:clause_instance(K, V, Heads, Body),
             lits_true(Body),
             memberchk(ac(K, V, I), S),
             \+ ( nth1(I, Heads, H), H == A ) )), !.

item_true(_, _, it(_, _, atom(H))) :- lits_true([pos(H)]).
item_true(_, _, it(_, _, or(E1, E2))) :-
    ( item_true(_, _, it(_, _, E1)) ; item_true(_, _, it(_, _, E2)) ), !.
item_true(_, _, it(_, _, neg(atom(H)))) :- lits_true([neg(H)]).
item_true(A, S, it((K-V)-neg(J), _, R)) :-
    ( R = negc(_, _, _) ; R = notsel(_, _, _) ), !,
    memberchk(ac(K, V, I), S),
    (   I =\= J
    ->  true
    ;   R = negc(_, _, atom(H)),               % c did not conclude H
        H \== A,
        slpdnf:clause_instance(K, V, _, Body),
        \+ lits_true(Body)
    ).
item_true(_, S, it((K-V)-pos(Set), _, R)) :-
    memberchk(ac(K, V, I), S), memberchk(I, Set),
    (   R = sel(_, _, _)
    ->  slpdnf:clause_instance(K, V, _, Body), lits_true(Body)
    ;   R = selected(_, _, _)
    ).

lits_true(Lits) :-
    sldnf:sldnf_solve(brute:world_clause, Lits), !.

random_program_check(Seed, Max, Q, Goal) :-
    random_program_check(Seed, Max, Q, Goal, _).

random_program_check(Seed, Max, Q, Goal, N) :-
    tmp_file(lpad, File0),
    atom_concat(File0, '.pl', File),
    random_program(File, Seed),
    setup_call_cleanup(true, load_lpad(File), delete_file(File)),
    findall(Q1, ( member(P, [q0,q1,r0,r1,r2,s0,s1,s2,t0,t1]),
                  member(X, [a, b]),
                  Q1 =.. [P, X],
                  world_count(Q1, W),
                  W =< Max ),
            Qs),
    length(Qs, N),
    forall(member(Q, Qs), Goal).
