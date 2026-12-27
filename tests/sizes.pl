:- encoding(utf8).
/*  sizes.pl -- The size of the explanations of negative literals (Section 5)

    Run from the root of the repository with:

        swipl tests/sizes.pl [N]

    For each negative literal \+ a that occurs in a proof of a query, it
    prints

      Duals     the number of composite choices of duals(K), i.e., the number
                of alternatives without choice expressions
      Terms     the number of terms of the choice DNF of C_a
      Label     the number of terms of the simplified label of the edge from
                \+ a in the AND-tree
      Sentence  the number of alternatives in natural language
                (before omitting any item: a literal that is shown without
                reasons counts as one alternative)

    Then, it prints the total numbers for the queries (and their negations)
    of N random programs (200 by default; the same ones as in
    random_tests.pl). If the numbers are not the same in all the proofs of a
    query, they are shown for each proof.
*/

:- use_module('../src/slpdnf').
:- use_module('../src/choice').
:- use_module(checks).
:- use_module(library(lists)).
:- use_module(library(apply)).

:- set_prolog_flag(verbose, silent).

item(covid_ann,  covid(p1),                     protected(p1)).
item(alarm,      calls(john),                   alarm).
item(alarm,      \+ calls(mary),                calls(mary)).
item(alarm,      (calls(john), \+ calls(mary)), calls(mary)).
item(loan,       approved(ann),                 risky(ann)).
item(loan,       \+ approved(ann),              approved(ann)).
item(power_grid, outage(h1),                    powered(h1)).

:- initialization(main, main).

main :-
    current_prolog_flag(argv, Argv),
    (   Argv = [A|_], atom_number(A, N) -> true ; N = 200 ),
    source_file(main, File),
    file_directory_name(File, Dir),
    line(['Program', 'Query', 'Literal', 'Duals', 'Terms', 'Label', 'Sentence']),
    forall(item(Ex, Q, H), row(Dir, Ex, Q, H)),
    random_totals(N).

line(L) :-
    format("~w~t~12|~q~t~44|~q~t~62|~t~w~70|~t~w~78|~t~w~86|~t~w~96|~n", L).

row(Dir, Ex, Q, H) :-
    atomic_list_concat([Dir, '/../examples/', Ex, '.pl'], F),
    load_lpad(F),
    findall(S, ( sizes(Q, H0, S), H0 == H ), Ss),
    sort(Ss, Distinct),
    forall(member(sizes(D, T, L, G), Distinct),
           line([Ex, Q, \+ H, D, T, L, G])).

%   sizes(+Q, -A, -Sizes): for each negative literal \+ A in a proof of Q
sizes(Q, A, sizes(D, T, L, G)) :-
    slpdnf_leaves(Q, Leaves),
    member(leaf(_, _, Tr, _), Leaves),
    slpdnf:proof_labels(Tr, Labels),
    slpdnf:proof_cases(Tr, Labels, Cases),
    member(Id-Gs, Cases),
    memberchk(rs(Id, neg(A), neg(Ca, _), _), Tr),
    nf(Ca, NF),
    minimal_duals(NF, D),
    length(NF, T),
    memberchk(Id-Lab, Labels),
    nf_length(Lab, L),
    length(Gs, G).

%   The label is a disjunction of terms, where a disjunction of atomic
%   choices of the same ground clause is a single choice literal.
nf_length(E, N) :-
    disjuncts(E, Ds, []),
    maplist([D, K]>>( D = ac(C, V, _) -> K = C-V ; K = D ), Ds, Ks),
    sort(Ks, Ks1),
    length(Ks1, N).

disjuncts(or(A, B)) --> !, disjuncts(A), disjuncts(B).
disjuncts(E) --> [E].

%   The minimal duals are the minimal composite choices that select one
%   element of each choice literal of some term of the choice DNF.
minimal_duals(NF, N) :-
    findall(K, ( member(T, NF), maplist(select_choice, T, K0), sort(K0, K) ), Ks),
    mins(Ks, M),
    length(M, N).

select_choice((C-V)-S, ac(C, V, I)) :- member(I, S).

random_totals(N) :-
    set_choice_option(merge, false),
    forall(member(K, [literals, duals, terms, label, sentence]), nb_setval(K, 0)),
    forall(between(1, N, Seed),
           random_program_check(Seed, 20000, Q, ( add_sizes(Q), add_sizes(\+ Q) ))),
    maplist(nb_getval, [literals, duals, terms, label, sentence], [NL, D, T, L, G]),
    format("~nRandom programs: ~w; negative literals: ~w~n", [N, NL]),
    (   NL > 0
    ->  maplist([X, Y]>>(Y is X / NL), [D, T, L, G], Avg),
        format("Average: duals ~2f, terms ~2f, label ~2f, sentence ~2f~n", Avg)
    ;   true
    ).

add_sizes(Q) :-
    forall(sizes(Q, _, sizes(D, T, L, G)),
           maplist([K, X]>>( nb_getval(K, V0), V is V0 + X, nb_setval(K, V) ),
                   [literals, duals, terms, label, sentence], [1, D, T, L, G])).
