:- encoding(utf8).
/*  sldnf.pl -- A standard SLDNF interpreter (the starting point)

    Part of xPLP, a prototype for explaining queries in probabilistic logic
    programs (see README.md).

    A "vanilla" meta-interpreter implementing SLDNF-resolution with the
    leftmost selection rule and a depth-first traversal of the SLDNF-tree.
    A ground negative literal \+ A succeeds iff the (subsidiary) SLDNF-tree
    for A is finitely failed; a nonground negative literal flounders.

    Queries are lists of literals pos(A) / neg(A) (see lpad:body_literals/2).
    The program is given by a clause provider: call(Prov, A, Body) must
    enumerate (fresh variants of) the clauses Head :- Body whose head
    unifies with A, binding A accordingly. By default, the normal clauses
    of the loaded program are used. The module brute uses another provider
    to evaluate queries in the possible worlds of an LPAD.

    slpdnf.pl extends this interpreter with choice expressions.
*/

:- module(sldnf,
          [ sldnf/1,                  % +Query
            sldnf_solve/2             % :Provider, +Lits
          ]).

:- use_module(lpad).

:- meta_predicate sldnf_solve(3, +).

%!  sldnf(+Query)
%
%   Solve a query (a Prolog conjunction) against the normal clauses of the
%   loaded program. Probabilistic clauses are ignored.

sldnf(Query) :-
    body_literals(Query, Lits),
    sldnf_solve(normal_clause, Lits).

normal_clause(A, Body) :-
    lpad:rule(A, Body, n).

%!  sldnf_solve(:Prov, +Lits)
%
%   SLDNF-resolution with the leftmost selection rule.

sldnf_solve(_, []).
sldnf_solve(Prov, [L|Ls]) :-
    solve_literal(L, Prov, Ls).

solve_literal(pos(A), Prov, Ls) :-
    (   program_atom(A)
    ->  call(Prov, A, Body),                  % resolution step
        append(Body, Ls, Gs),
        sldnf_solve(Prov, Gs)
    ;   builtin_atom(A)
    ->  call(A),
        sldnf_solve(Prov, Ls)
    ;   fail                                  % undefined predicate
    ).
solve_literal(neg(A), Prov, Ls) :-
    (   ground(A)
    ->  \+ sldnf_solve(Prov, [pos(A)]),       % finitely failed subsidiary tree
        sldnf_solve(Prov, Ls)
    ;   throw(error(floundering(\+ A), _))
    ).
