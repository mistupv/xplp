:- encoding(utf8).
/*  brute.pl -- A brute-force possible-worlds checker (for testing)

    Part of xPLP, a prototype for explaining queries in probabilistic logic
    programs (see README.md).

    For a ground query Q, this module

      1. computes the ground probabilistic clauses that are relevant for Q
         (by grounding the program over its constants and following the
         dependencies of Q; clauses whose positive body cannot be true in
         any world are discarded);
      2. enumerates all the selections s for these clauses and decides
         whether omega_s |= Q using the standard SLDNF interpreter
         (sldnf.pl) on the world omega_s;
      3. compares the result with SLPDNF: P(Q) and, for every world, the
         statement of Theorem 3.18 (omega_s |= Q iff kappa ⊆ s for some
         kappa in expl_P(Q)).

    Only for function-free programs with a small number of relevant
    ground clauses.
*/

:- module(brute,
          [ brute_prob/2,             % +Query, -P
            world_count/2,            % +Query, -N
            check_query/1,            % +Query
            check_query/2             % +Query, -Result
          ]).

:- use_module(lpad).
:- use_module(sldnf).
:- use_module(choice).
:- use_module(slpdnf).
:- use_module(library(lists)).
:- use_module(library(apply)).
:- use_module(library(ordsets)).
:- use_module(library(aggregate)).

:- dynamic world_rule/2.

%!  brute_prob(+Query, -P)
%
%   P(Query) by enumeration of the (relevant) possible worlds.

brute_prob(Query, P) :-
    relevant_clauses(Query, Insts),
    aggregate_all(sum(PW),
                  ( world(Insts, _, PW),
                    holds(Query) ),
                  P).

%!  world_count(+Query, -N)
%
%   Number of (relevant) worlds that brute_prob/2 would enumerate.

world_count(Query, N) :-
    relevant_clauses(Query, Insts),
    foldl([inst(C,_), N0, N1]>>(pc_nalts(C, A), N1 is N0 * A), Insts, 1, N).

%!  check_query(+Query)
%
%   Compare SLPDNF with the possible-worlds semantics for Query.

check_query(Query) :-
    check_query(Query, R),
    R = result(NW, PB, PS, Bad),
    format("~p: ~w worlds, P(brute force) = ~15g, P(SLPDNF) = ~15g, Theorem 3.18 fails in ~w world(s)~n",
           [Query, NW, PB, PS, Bad]).

check_query(Query, result(NW, PB, PS, Bad)) :-
    must_be(ground, Query),
    relevant_clauses(Query, Insts),
    slpdnf:expl(Query, K),
    slpdnf:prob(Query, PS),
    findall(PW-Ok,
            ( world(Insts, S, PW),
              ( holds(Query) -> T = true ; T = false ),
              ( member(Kappa, K), ord_subset(Kappa, S) -> E = true ; E = false ),
              ( T == E -> Ok = ok ; Ok = bad ) ),
            Ws),
    length(Ws, NW),
    aggregate_all(count, member(_-bad, Ws), Bad),
    brute_prob_(Query, Insts, PB),
    check_expl_relevant(K, Insts).

brute_prob_(Query, Insts, P) :-
    aggregate_all(sum(PW), ( world(Insts, _, PW), holds(Query) ), P).

check_expl_relevant(K, Insts) :-
    forall(( member(Kappa, K), member(ac(C,V,_), Kappa) ),
           (   memberchk(inst(C,V), Insts)
           ->  true
           ;   print_message(warning, format("Atomic choice on a non-relevant clause: ~w", [ac(C,V)]))
           )).

holds(Query) :-
    body_literals(Query, Lits),
    sldnf_solve(world_clause, Lits), !.

world_clause(A, Body) :-
    rule(A, Body, n).
world_clause(A, Body) :-
    world_rule(A, Body).

%   world(+Insts, -Selection, -P): assert the rules of a world.
world(Insts, S, P) :-
    select_alternatives(Insts, S0, 1.0, P),
    sort(S0, S),
    retractall(world_rule(_,_)),
    forall(( member(ac(C,V,I), S),
             pc(C, Vars, Heads, Body, _),
             Vars = V,
             nth1(I, Heads, H) ),
           assertz(world_rule(H, Body))).

select_alternatives([], [], P, P).
select_alternatives([inst(C,V)|Is], [ac(C,V,I)|S], P0, P) :-
    pc_probs(C, Ps, _),
    nth1(I, Ps, Pi),
    Pi > 0,
    P1 is P0 * Pi,
    select_alternatives(Is, S, P1, P).

/*  Relevant ground clauses */

relevant_clauses(Query, Insts) :-
    constants(Query, U),
    upper_model(U, M),
    body_literals(Query, Lits),
    lits_atoms(Lits, As0),
    sort(As0, As),
    closure(As, [], U, M, [], Insts0),
    sort(Insts0, Insts).

%   The constants of the program and the query (the Herbrand universe).
constants(Query, U) :-
    body_literals(Query, QLits),
    findall(C,
            (   rule(H, B, _),
                ( A = H ; member(L, B), lit_atom(L, A) ),
                arg_constant(A, C)
            ;   member(L, QLits), lit_atom(L, A),
                arg_constant(A, C)
            ),
            Cs),
    sort(Cs, U).

lit_atom(pos(A), A).
lit_atom(neg(A), A).

arg_constant(A, C) :-
    compound(A),
    A =.. [_|Args],
    member(C, Args),
    (   compound(C)
    ->  throw(error(brute(not_function_free(C)), _))
    ;   atomic(C)
    ).

%   Ground instances of a clause (all the assignments of its variables).
ground_instance(U, Head, Body, Kind) :-
    rule(Head, Body, Kind),
    term_variables(Head-Body-Kind, Vs),
    maplist([V]>>member(V, U), Vs).

%   An upper bound of the atoms true in some world (negation ignored).
upper_model(U, M) :-
    findall(H-Pos, ( ground_instance(U, H, B, _), positive_atoms(B, Pos) ), Rules),
    fixpoint(Rules, [], M).

fixpoint(Rules, M0, M) :-
    findall(H, ( member(H-Pos, Rules),
                 \+ ord_memberchk(H, M0),
                 forall(member(A, Pos), ord_memberchk(A, M0)) ),
            New0),
    sort(New0, New),
    (   New == []
    ->  M = M0
    ;   ord_union(M0, New, M1),
        fixpoint(Rules, M1, M)
    ).

positive_atoms(Body, Pos) :-
    \+ ( member(pos(A), Body),
         \+ program_atom(A),
         \+ builtin_holds(A) ),
    findall(A, ( member(pos(A), Body), program_atom(A) ), Pos0),
    sort(Pos0, Pos).

builtin_holds(A) :-
    builtin_atom(A),
    catch(\+ \+ call(A), _, true).

lits_atoms(Lits, As) :-
    findall(A, ( member(L, Lits), ( L = pos(A) ; L = neg(A) ), program_atom(A) ), As).

%   closure(+Todo, +Done, +U, +M, +Insts0, -Insts)
closure([], _, _, _, Insts, Insts).
closure([A|As], Done, U, M, Insts0, Insts) :-
    (   ord_memberchk(A, Done)
    ->  closure(As, Done, U, M, Insts0, Insts)
    ;   ord_add_element(Done, A, Done1),
        findall(Kind-B,
                ( ground_instance(U, A, B, Kind),
                  positive_atoms(B, Pos),
                  forall(member(P, Pos), ord_memberchk(P, M)) ),
                KBs),
        findall(inst(C,V), member(p(C,_,V)-_, KBs), New),
        append(New, Insts0, Insts1),
        findall(X, ( member(_-B, KBs), lits_atoms(B, Xs), member(X, Xs) ), Xs1),
        append(Xs1, As, As1),
        closure(As1, Done1, U, M, Insts1, Insts)
    ).
