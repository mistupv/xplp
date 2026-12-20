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
      - a disjunction of atoms inside a conjunction (e.g., from a choice
        literal with several alternatives): "either S1 or S2 ...".
      - the "none" alternative of a clause, which has no annotation, is
        described by the negations of the other heads ("A is not red and
        A is not green ...").

    Hidden predicates are omitted from the explanations.
*/

:- module(nlg,
          [ literal_sentence/2,       % +Lit, -Sentence
            label_groups/2,           % +QE, -Groups
            item_sentence/2,          % +Item, -Sentence
            hidden_literal/1          % +Lit
          ]).

:- use_module(lpad).
:- use_module(choice).
:- use_module(library(lists)).
:- use_module(library(apply)).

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

%!  label_groups(+QE, -Groups)
%
%   Split the label q(C_a) of a negative literal into a list of
%   alternatives (disjuncts), each one a list of items (conjuncts). Hidden
%   items are removed.

label_groups(QE, Groups) :-
    or_items(QE, Ds),
    maplist(and_items, Ds, Groups0),
    maplist(exclude(hidden_item), Groups0, Groups).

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
and_items(E, [E]).

hidden_item(atom(H)) :- hidden_atom(H).
hidden_item(neg(atom(H))) :- hidden_atom(H).
hidden_item(negc(_, atom(H))) :- hidden_atom(H).

%!  item_sentence(+Item, -S)

item_sentence(atom(H), S) :- !,
    pos_sentence(H, S).
item_sentence(neg(atom(H)), S) :- !,
    neg_sentence(H, S).
item_sentence(negc(K, atom(H)), S) :- !,
    pos_sentence(H, P),
    format(string(S), "rule c~w did not conclude that ~w", [K, P]).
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
