:- encoding(utf8).
/*  timing.pl -- Running times of xPLP for some queries (Section 5)

    Run from the root of the repository with:

        swipl tests/timing.pl [N]

    For each query, it prints the number of possible worlds, the number of
    proofs, the probability of the query, and the CPU time (in ms, average
    of N runs, 50 by default) to compute (1) the proofs with their choice
    expressions, (2) the probability of the query (including the proofs),
    and (3) all the explanations in natural language, with their
    probabilities, from scratch.
*/

:- use_module('../src/slpdnf').
:- use_module('../src/brute').
:- use_module(library(lists)).
:- use_module(library(apply)).

:- set_prolog_flag(verbose, silent).

query(covid_ann,   covid(p1)).
query(covid_ann,   \+ covid(p1)).
query(alarm,       calls(john)).
query(alarm,       (calls(john), \+ calls(mary))).
query(smokers,     smokes(angelika)).
query(smokers,     \+ asthma(angelika)).
query(loan,        approved(ann)).
query(loan,        \+ approved(bob)).
query(power_grid,  outage(h1)).
query(power_grid,  powered(h1)).

:- initialization(main, main).

main :-
    current_prolog_flag(argv, Argv),
    (   Argv = [A|_], atom_number(A, N) -> true ; N = 50 ),
    source_file(main, File),
    file_directory_name(File, Dir),
    format("~w~t~12|~w~t~42|~t~w~56|~t~w~64|~t~w~76|~t~w~86|~t~w~96|~t~w~106|~n",
           ['Program', 'Query', 'Worlds', 'Proofs', 'P(Q)', 'proofs', 'P(Q)', 'NL']),
    forall(query(Ex, Q), row(Dir, N, Ex, Q)).

row(Dir, N, Ex, Q) :-
    atomic_list_concat([Dir, '/../examples/', Ex, '.pl'], F),
    load_lpad(F),
    world_count(Q, W),
    proofs(Q, Ps), length(Ps, NP),
    prob(Q, P),
    time_ms(N, proofs(Q, _), T1),
    time_ms(N, prob(Q, _), T2),
    time_ms(N, with_output_to(string(_), explain_nl(Q)), T3),
    format("~w~t~12|~q~t~42|~t~D~56|~t~d~64|~t~6f~76|~t~2f~86|~t~2f~96|~t~2f~106|~n",
           [Ex, Q, W, NP, P, T1, T2, T3]).

time_ms(N, Goal, Ms) :-
    ignore(once(Goal)),                                    % warm up
    statistics(cputime, T0),
    forall(between(1, N, _), once(Goal)),
    statistics(cputime, T1),
    Ms is 1000*(T1-T0)/N.
