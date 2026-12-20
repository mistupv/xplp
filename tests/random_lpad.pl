:- encoding(utf8).
/*  random_lpad.pl -- Random choice expressions and random LPADs (for testing)

    random_program(+File, +Seed): write a random acyclic (hence sound) LPAD
    over unary predicates and the constants a, b. Predicates are arranged in
    levels; clause bodies only refer to predicates of lower levels, start
    with dom(X) (so that the clauses are range-restricted) and may contain
    an extra variable Y (to exercise pending atomic choices).

    random_expr(+Keys, +Depth, -E): a random choice expression over the
    ground clauses Keys (a list of K-Vals).
*/

:- module(random_lpad,
          [ random_program/2,         % +File, +Seed
            random_expr/3,            % +Keys, +Depth, -E
            eval_ce/3                 % +E, +World, -Bool
          ]).

:- use_module(library(random)).
:- use_module(library(lists)).
:- use_module(library(apply)).
:- use_module('../src/lpad').

levels([[q0,q1], [r0,r1,r2], [s0,s1,s2], [t0,t1]]).

random_program(File, Seed) :-
    set_random(seed(Seed)),
    levels(Levels),
    setup_call_cleanup(
        open(File, write, S),
        ( format(S, "dom(a).~ndom(b).~n", []),
          forall(nth0(L, Levels, Preds),
                 level_clauses(S, L, Levels, Preds)) ),
        close(S)).

level_clauses(S, L, Levels, Preds) :-
    lower_preds(L, Levels, Lower),
    random_between(2, 3, NC),
    findall(Hs, ( between(1, NC, _), random_clause(S, Preds, Lower, Hs) ), Hss),
    append(Hss, Defined),
    forall(( member(P, Preds), \+ memberchk(P, Defined) ),
           format(S, "~w(X):0.5 :- dom(X).~n", [P])).

lower_preds(L, Levels, Lower) :-
    findall(P, ( nth0(L1, Levels, Ps), L1 < L, member(P, Ps) ), Lower).

random_clause(S, Preds, Lower, Heads) :-
    random_heads(Preds, HPs),
    pairs_keys(HPs, Heads),
    random_body(Lower, Body),
    write_clause(S, HPs, Body).

random_heads(Preds, HPs) :-
    random(R),
    (   R < 0.2
    ->  random_member(P, Preds), HPs = [P-1.0]          % normal clause
    ;   length(Preds, NP),
        random_between(1, NP, N),
        random_permutation(Preds, Perm),
        length(Hs, N), append(Hs, _, Perm),
        random(R2),
        (   R2 < 0.3
        ->  random_probs(N, 1.0, Ps)                   % no null alternative
        ;   random_between(3, 9, T), Tot is T / 10,
            random_probs(N, Tot, Ps)
        ),
        pairs_keys_values(HPs, Hs, Ps)
    ).

random_probs(N, Tot, Ps) :-
    length(Ws, N),
    maplist([W]>>random_between(1, 5, W), Ws),
    sum_list(Ws, Sum),
    maplist([W, P]>>(P is round(1000 * Tot * W / Sum) / 1000), Ws, Ps0),
    fix_sum(Ps0, Tot, Ps).

fix_sum(Ps0, Tot, Ps) :-
    sum_list(Ps0, S0),
    (   abs(S0 - Tot) < 1.0e-9
    ->  Ps = Ps0
    ;   Ps0 = [P1|Rest],
        P1a is P1 + (Tot - S0),
        Ps = [P1a|Rest]
    ).

random_body([], ['dom(X)']) :- !.
random_body(Lower, Body) :-
    random_between(0, 2, N),
    random(R),
    (   R < 0.3, N > 0
    ->  UseY = true, Pre = ['dom(X)', 'dom(Y)']
    ;   UseY = false, Pre = ['dom(X)']
    ),
    length(Lits, N),
    maplist(random_literal(Lower, UseY), Lits),
    append(Pre, Lits, Body).

random_literal(Lower, UseY, Lit) :-
    random_member(P, Lower),
    random(R1),
    (   UseY == true, R1 < 0.5 -> Arg = 'Y'
    ;   R1 < 0.8 -> Arg = 'X'
    ;   random_member(Arg, [a, b])
    ),
    random(R2),
    (   R2 < 0.35
    ->  format(atom(Lit), "\\+ ~w(~w)", [P, Arg])
    ;   format(atom(Lit), "~w(~w)", [P, Arg])
    ).

write_clause(S, [P-1.0], Body) :- !,
    format(S, "~w(X) :- ", [P]),
    write_body(S, Body).
write_clause(S, HPs, Body) :-
    foldl([H-P, Sep0, '; ']>>format(S, "~w~w(X):~w", [Sep0, H, P]), HPs, '', _),
    format(S, " :- ", []),
    write_body(S, Body).

write_body(S, Lits) :-
    atomic_list_concat(Lits, ', ', A),
    format(S, "~w.~n", [A]).

%!  random_expr(+Keys, +Depth, -E)

random_expr(Keys, D, E) :-
    random(R),
    (   ( D =< 0 ; R < 0.25 )
    ->  random(R1),
        (   R1 < 0.05 -> E = top
        ;   R1 < 0.1 -> E = bot
        ;   random_member(K-V, Keys),
            pc_nalts(K, N),
            random_between(1, N, I),
            E = ac(K, V, I)
        )
    ;   D1 is D - 1,
        random_member(Op, [neg, and, and, or, or]),
        (   Op == neg
        ->  random_expr(Keys, D1, A), E = neg(A)
        ;   random_expr(Keys, D1, A),
            random_expr(Keys, D1, B),
            E =.. [Op, A, B]
        )
    ).

%!  eval_ce(+E, +World, -Bool)
%
%   World is a list of (K-V)-I (the alternative selected for each ground
%   clause).

eval_ce(top, _, true).
eval_ce(bot, _, false).
eval_ce(ac(K,V,I), W, B) :-
    memberchk((K-V)-J, W),
    ( I =:= J -> B = true ; B = false ).
eval_ce(neg(E), W, B) :-
    eval_ce(E, W, B0),
    ( B0 == true -> B = false ; B = true ).
eval_ce(and(E1,E2), W, B) :-
    eval_ce(E1, W, B1),
    eval_ce(E2, W, B2),
    ( B1 == true, B2 == true -> B = true ; B = false ).
eval_ce(or(E1,E2), W, B) :-
    eval_ce(E1, W, B1),
    eval_ce(E2, W, B2),
    ( ( B1 == true ; B2 == true ) -> B = true ; B = false ).
