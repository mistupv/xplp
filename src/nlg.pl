:- encoding(utf8).
/*  nlg.pl -- Natural language sentences from program annotations (Section 4)

    Part of xPLP, a prototype for explaining queries in probabilistic logic
    programs (see README.md).

    Sentences are built from the annotations read by lpad:load_lpad/1:

      %!read p(A1,...,An) as: "sentence"
      %!read \+ p(A1,...,An) as: "sentence"
      %!hide p/n

    Each variable Ai of an annotation is replaced by the corresponding
    argument wherever it occurs as a whole word in the sentence.

      - p(t1,...,tn): the sentence of the positive annotation (or the atom
        itself if there is none).
      - \+ p(t1,...,tn): the sentence of the negative annotation; otherwise
        "it is not the case that" followed by the positive sentence;
        otherwise "not p(t1,...,tn)".
      - ¬_c a (clause c does not select a, see Section 4): "rule c did not
        conclude that" followed by the positive sentence of a.
      - a_c (clause c selects a): "rule c concluded that" followed by the
        positive sentence of a (or "rule c selected ..." if the body of c
        may be false, see slpdnf.pl, nl_groups/5).
      - a disjunction of atoms inside a conjunction (e.g., from a choice
        literal with several alternatives): "either S1 or S2 ...".
      - the "none" alternative of a clause, which has no annotation, is
        described by the negations of the other heads ("A is not red and
        A is not green ...").

    Hidden predicates are omitted from the explanations.
*/

:- module(nlg,
          [ literal_sentence/2,       % +Lit, -Sentence
            label_groups/4,           % +QE, +A, -Groups, -Chance
            item_sentence/2,          % +Item, -Sentence
            group_sentences/2,        % +Items, -Sentences
            hidden_literal/1,         % +Lit
            set_nl_option/2,          % +Option, +Value
            nl_chance/1,              % ?Mode
            chance_clause/1,          % +K
            silent_clause/1           % +K
          ]).

:- use_module(lpad).
:- use_module(choice).
:- use_module(library(lists)).
:- use_module(library(apply)).

:- dynamic nl_option/2.

nl_option(chance, but).

%!  set_nl_option(+Option, +Value)
%
%   How the items ¬_c a of the label of a negative literal \+ a are read
%   (in such an alternative, the conditions of c hold but c did not conclude
%   a, just by chance: it selected another alternative, e.g., none):
%
%   chance(but) (default): as "but rule c did not trigger" (or "but rule c
%   did not conclude that ..." if c has several heads), after the other
%   items of the alternative and the conditions of c (its body), e.g., "the
%   alarm did not go off because there was a burglary and there was an
%   earthquake but rule c3 did not trigger" (see slpdnf.pl,
%   state_conditions/4).
%   chance(drop): the alternatives that contain them, for the rules c whose
%   body depends on probabilistic choices, are omitted; the explanation then
%   ends with "or just by chance" or, if all of them are omitted, \+ a is
%   followed by "(no reason other than chance)". The items ¬_c a of the
%   other clauses are omitted (see chance_clause/1).
%   chance(keep): as "rule c did not conclude that ...".
%
%   With but and keep, the items ¬_c a where c has no conditions to be
%   stated (e.g., a probabilistic fact) are omitted (see silent_clause/1).

nl_chance(V) :-
    nl_option(chance, V).

set_nl_option(chance, V) :-
    must_be(oneof([but, drop, keep]), V),
    retractall(nl_option(chance, _)),
    assertz(nl_option(chance, V)).

%!  literal_sentence(+Lit, -S)
%
%   Lit is pos(A) or neg(A).

literal_sentence(pos(A), S) :- pos_sentence(A, S).
literal_sentence(neg(A), S) :- neg_sentence(A, S).

pos_sentence(A, S) :-
    (   annotated(pos, A, S0)
    ->  S = S0
    ;   format(string(S), "~p", [A])
    ).

neg_sentence(A, S) :-
    (   annotated(neg, A, S0)
    ->  S = S0
    ;   annotated(pos, A, P)
    ->  format(string(S), "it is not the case that ~w", [P])
    ;   format(string(S), "not ~p", [A])
    ).

annotated(Kind, A, S) :-
    annotation(Kind, Pattern, VN, Text),
    subsumes_term(Pattern, A), !,
    Pattern = A,
    substitute(Text, VN, S).

%   Replace the annotation variables (as whole words) by their values.
substitute(Text, VN, S) :-
    string_chars(Text, Cs),
    subst(Cs, VN, Out),
    string_chars(S, Out).

subst([], _, []).
subst([C|Cs], VN, Out) :-
    (   word_char(C)
    ->  word([C|Cs], W, Rest),
        atom_chars(Name, W),
        (   memberchk(Name=Val, VN)
        ->  format(chars(VC), "~p", [Val])
        ;   VC = W
        ),
        append(VC, Out1, Out),
        subst(Rest, VN, Out1)
    ;   Out = [C|Out1],
        subst(Cs, VN, Out1)
    ).

word([C|Cs], [C|W], Rest) :-
    word_char(C), !,
    word(Cs, W, Rest).
word(Cs, [], Cs).

word_char(C) :-
    char_type(C, csym).

%!  hidden_literal(+Lit)
%
%   The predicate of Lit has been hidden with %!hide.

hidden_literal(pos(A)) :- hidden_atom(A).
hidden_literal(neg(A)) :- hidden_atom(A).

hidden_atom(A) :-
    callable(A),
    functor(A, N, Ar),
    hidden(N/Ar).

%!  label_groups(+QE, +A, -Groups, -Chance)
%
%   Split the label q(C_a) of a negative literal \+ A into a list of
%   alternatives (disjuncts), each one a list of items (conjuncts). Hidden
%   items are removed, as well as the items ¬_c a where c is, in effect, a
%   probabilistic fact (see silent_clause/1): that clause c did not
%   conclude a is just a matter of probability, and needs no explanation
%   (e.g., "there was no earthquake" rather than "there was no earthquake
%   because rule c2 did not conclude that there was an earthquake").

%   Chance is true if some alternative was omitted because of option
%   chance(drop) (see set_nl_option/2), so that the explanation can say that
%   the literal may also hold just by chance. This predicate is used with
%   options keep and drop; for but (the default), see slpdnf.pl, nl_groups/5.

label_groups(QE, A, Groups, Chance) :-
    or_items(QE, Ds),
    maplist(and_items, Ds, Groups0),
    (   nl_option(chance, drop)
    ->  partition(chance_group(A), Groups0, Dropped, Groups1),
        ( Dropped == [] -> Chance = false ; Chance = true )
    ;   Groups1 = Groups0,
        Chance = false
    ),
    maplist(exclude(hidden_item), Groups1, Groups2),
    maplist(omit_chance_items(A), Groups2, Groups).

%   With options but and keep, the items ¬_c a of the probabilistic facts are
%   only omitted if the alternative has no other items: otherwise, the other
%   items would be shown as the only reason (e.g., for a:0.5. a:0.3 :- d.,
%   "a is false because d is false" is wrong if the first clause selects a).
omit_chance_items(A, G0, G) :-
    (   \+ nl_option(chance, drop),
        member(I, G0),
        \+ chance_item(A, I)
    ->  G = G0
    ;   exclude(chance_item(A), G0, G)
    ).

%   An alternative with some ¬_c a where c is a rule whose body depends on
%   probabilistic choices (for probabilistic facts, see chance_item/1).
chance_group(A, Group) :-
    member(negc(K, atom(H)), Group),
    H == A,
    \+ chance_clause(K), !.

chance_item(A, negc(K, atom(H))) :-
    H == A,
    (   nl_option(chance, drop)
    ->  chance_clause(K)
    ;   silent_clause(K)
    ).

%!  silent_clause(+K)
%
%   Clause c_K has no conditions to be stated: its body does not depend on
%   probabilistic choices and all its literals are hidden (e.g., it is a
%   probabilistic fact, or 0.3::stress(X) :- person(X) with "%!hide
%   person/1"). The items ¬_c a are then omitted. Otherwise, e.g., for
%   0.9::covid(X) :- pcr(X) with pcr/1 defined by facts, omitting them would
%   hide a relevant reason: "the PCR test of p2 was positive but rule c1 did
%   not trigger".

silent_clause(K) :-
    chance_clause(K),
    pc(K, _, _, Body, _),
    forall(member(L, Body), unstated_literal(L)).

unstated_literal(L) :-
    (   hidden_literal(L)
    ->  true
    ;   ( L = pos(A) ; L = neg(A) ),
        builtin_atom(A)
    ).

%!  chance_clause(+K)
%
%   The body of probabilistic clause c_K does not depend on probabilistic
%   choices (e.g., a probabilistic fact, or 0.3::stress(X) :- person(X)
%   with person/1 defined by facts). Hence, when an instance of c_K occurs
%   in a label, its body is true and whether it concludes its head is only
%   a matter of probability.

chance_clause(K) :-
    pc(K, _, _, Body, _),
    forall(member(L, Body),
           ( ( L = pos(A) ; L = neg(A) ),
             \+ prob_dependent(A, []) )).

%   prob_dependent(+A, +Visited): the truth of A may depend on probabilistic
%   choices (A is the head of a probabilistic clause, or of a normal clause
%   whose body contains such an atom).
prob_dependent(A, Visited) :-
    program_atom(A),
    functor(A, N, Ar),
    \+ memberchk(N/Ar, Visited),
    functor(G, N, Ar),
    rule(G, Body, Kind),
    (   Kind = p(_, _, _)
    ->  true
    ;   member(L, Body),
        ( L = pos(B) ; L = neg(B) ),
        prob_dependent(B, [N/Ar|Visited])
    ), !.

or_items(or(A, B), L) :- !,
    or_items(A, LA),
    or_items(B, LB),
    append(LA, LB, L).
or_items(E, [E]).

and_items(and(A, B), L) :- !,
    and_items(A, LA),
    and_items(B, LB),
    append(LA, LB, L).
and_items(top, []) :- !.
and_items(negc(K, _, E), [negc(K, E)]) :- !.
and_items(sel(K, _, E), [sel(K, E)]) :- !.
and_items(E, [E]).

hidden_item(atom(H)) :- hidden_atom(H).
hidden_item(neg(atom(H))) :- hidden_atom(H).
hidden_item(negc(_, atom(H))) :- hidden_atom(H).
hidden_item(sel(_, atom(H))) :- hidden_atom(H).

%!  group_sentences(+Items, -Sentences)
%
%   The sentences of an alternative (a conjunction of items) of a label.
%   With option chance(but), the items trigger(c, _, a) (¬_c a, where a is the
%   atom whose negation is explained) go last, the first of them as but(S)
%   ("but ...") unless it is the only kind of item.

group_sentences(Items, Ss) :-
    (   nl_option(chance, but)
    ->  partition([I]>>( I = trigger(_, _, _) ), Items, Cs, Others),
        maplist(item_sentence, Others, S1),
        maplist(trigger_sentence, Cs, S2),
        (   S1 \== [], S2 = [F|Rest]
        ->  append(S1, [but(F)|Rest], Ss)
        ;   append(S1, S2, Ss)
        )
    ;   maplist(item_sentence, Items, Ss)
    ).

trigger_sentence(trigger(K, Th, H), S) :-
    (   pc(K, _, [_], _, _)
    ->  (   Th == ""
        ->  format(string(S), "rule c~w did not trigger", [K])
        ;   format(string(S), "rule c~w (with ~w) did not trigger", [K, Th])
        )
    ;   item_sentence(negc(K, Th, H), S)
    ).

%!  item_sentence(+Item, -S)

item_sentence(atom(H), S) :- !,
    pos_sentence(H, S).
item_sentence(neg(atom(H)), S) :- !,
    neg_sentence(H, S).
item_sentence(negc(K, atom(H)), S) :- !,
    pos_sentence(H, P),
    format(string(S), "rule c~w did not conclude that ~w", [K, P]).
item_sentence(negc(K, "", E), S) :- !,
    item_sentence(negc(K, E), S).
item_sentence(negc(K, Th, atom(H)), S) :- !,
    pos_sentence(H, P),
    format(string(S), "rule c~w (with ~w) did not conclude that ~w", [K, Th, P]).
item_sentence(notsel(K, Th, atom(H)), S) :- !,
    pos_sentence(H, P),
    (   Th == ""
    ->  format(string(S), "rule c~w did not select \"~w\"", [K, P])
    ;   format(string(S), "rule c~w (with ~w) did not select \"~w\"", [K, Th, P])
    ).
item_sentence(sel(K, E), S) :- !,                % from a label, see and_items/2
    item_sentence(selected(K, "", E), S).
item_sentence(sel(K, "", E), S) :- !,
    item_sentence(E, P),
    format(string(S), "rule c~w concluded that ~w", [K, P]).
item_sentence(sel(K, Th, E), S) :- !,
    item_sentence(E, P),
    format(string(S), "rule c~w (with ~w) concluded that ~w", [K, Th, P]).
item_sentence(selected(K, Th, E), S) :- !,
    item_sentence(E, P),
    (   Th == ""
    ->  format(string(S), "rule c~w selected \"~w\"", [K, P])
    ;   format(string(S), "rule c~w (with ~w) selected \"~w\"", [K, Th, P])
    ).
item_sentence(or(A, B), S) :- !,
    or_items(or(A, B), Is),
    maplist(item_sentence, Is, Ss),
    atomic_list_concat(Ss, ' or ', J),
    format(string(S), "either ~w", [J]).
item_sentence(and(A, B), S) :- !,
    and_items(and(A, B), Is),
    maplist(item_sentence, Is, Ss),
    atomic_list_concat(Ss, ' and ', S0),
    atom_string(S0, S).
item_sentence(neg(E), S) :- !,
    item_sentence(E, S0),
    format(string(S), "it is not the case that (~w)", [S0]).
item_sentence(E, S) :-
    ce_string(E, S).
