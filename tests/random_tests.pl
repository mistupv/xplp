:- encoding(utf8).
/*  random_tests.pl -- The tests with random programs of Section 5 of the paper

    Run from the root of the repository with:

        swipl tests/random_tests.pl [N [M]]

    It checks

      - N random programs (1000 by default): for each query (a ground atom),
        the probability and the worlds computed by SLPDNF-resolution are
        compared with those obtained by enumerating all the worlds;
      - M random programs (200 by default): for each query and its negation,
        the labels and the alternatives of the natural language explanations
        preserve the choice expression of each proof and, if there are at
        most 2000 worlds, the labels shown in the AND-trees and the sentences
        (before omitting any item) are true exactly in the worlds of the
        proof.

    Only the queries with at most 20000 worlds (considering only the ground
    clauses that are relevant for the query) are checked. The programs with
    seeds 1, 2, ... are always the same (for the same version of SWI-Prolog).
*/

:- use_module(checks).
:- use_module('../src/choice').
:- use_module(library(lists)).

:- set_prolog_flag(verbose, silent).

:- initialization(main, main).

main :-
    current_prolog_flag(argv, Argv),
    arg_number(1, Argv, 1000, N),
    arg_number(2, Argv, 200, M),
    set_choice_option(merge, false),
    run('Worlds', N, 1, Q1, check_ok(Q1)),
    run('Explanations', M, 2, Q2,
        ( labels_ok(Q2), labels_ok(\+ Q2),
          sentences_ok(Q2, 2000), sentences_ok(\+ Q2, 2000) )).

arg_number(I, Argv, Default, N) :-
    (   nth1(I, Argv, A), atom_number(A, N) -> true ; N = Default ).

run(What, N, Factor, Q, Goal) :-
    flag(queries, _, 0),
    flag(failed, _, 0),
    forall(between(1, N, Seed),
           (   random_program_check(Seed, 20000, Q, Goal, K)
           ->  flag(queries, T, T + K*Factor)
           ;   flag(failed, F, F + 1),
               format("~w: random program ~w FAILED~n", [What, Seed])
           )),
    flag(queries, Queries, Queries),
    flag(failed, Failed, Failed),
    format("~w: ~w programs, ~w queries, ~w programs failed~n",
           [What, N, Queries, Failed]).
