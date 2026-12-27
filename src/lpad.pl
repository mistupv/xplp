:- encoding(utf8).
/*  lpad.pl -- Reading Logic Programs with Annotated Disjunctions (LPADs)

    Part of xPLP, a prototype for explaining queries in probabilistic logic
    programs (see README.md).

    The parser is the standard Prolog reader (read_term/3). Probabilistic
    clauses can be written using either LPAD syntax or ProbLog syntax
    (both can be mixed; the operator :: is declared below):

        h1:p1 ; ... ; hn:pn :- Body.        (n >= 1)
        h1:p1 ; ... ; hn:pn.                (probabilistic fact)
        p1::h1 ; ... ; pn::hn :- Body.      (ProbLog syntax)
        p1::h1 ; ... ; pn::hn.

    Normal clauses and facts are written as usual. Bodies are conjunctions
    of literals; negation is written \+ A (or not(A)). Atoms whose predicate
    is not defined in the program but is a Prolog built-in or library
    predicate (e.g., =, \=, is, <, member/2) are executed directly.

    Probabilistic clauses are numbered c1, c2, ... in order of appearance.
    When p1 + ... + pn < 1, an implicit alternative (the head "none" of the
    paper) with probability 1 - (p1 + ... + pn) is added as alternative n+1.
    A probabilistic clause with a single head and probability 1 is stored
    as a normal clause.

    Stored information (module lpad):

      rule(Head, BodyLits, Kind)
          One fact per normal clause (Kind = n) and per head alternative i
          of a probabilistic clause c_k (Kind = p(K, I, Vars), where Vars is
          the list of variables of the clause, in order of appearance).
          BodyLits is a list of pos(A) / neg(A) literals.

      pc(K, Vars, Heads, BodyLits, Names)
          Template of probabilistic clause c_K: Heads is the list of
          (non-null) heads, Names the source names of Vars.

      pc_probs(K, Probs, Null)
          Probabilities of all the alternatives of c_K (including the null
          alternative, if any, as the last element); Null = true/false.

      defined(Name/Arity)
          Predicates defined in the program.

    Annotations for natural language explanations (in comments):

      %!read p(A1,...,An) as: "sentence"
      %!read \+ p(A1,...,An) as: "sentence"     (optional negative form)
      %!hide p/n                                (also p/n, q/m, ...)

    are stored as annotation(Kind, Atom, VarNames, Sentence), with Kind =
    pos or neg, and hidden(Name/Arity).
*/

:- module(lpad,
          [ load_lpad/1,              % +File
            load_lpad_string/1,       % +Text
            clear_lpad/0,
            body_literals/2,          % +Body, -Lits
            program_atom/1,           % +Atom
            builtin_atom/1,           % +Atom
            pc_nalts/2,               % +K, -N
            pc_null/1,                % +K
            pc_alt_prob/3,            % +K, +I, -P
            pc/5,                     % ?K, ?Vars, ?Heads, ?Body, ?Names
            pc_probs/3,               % ?K, ?Probs, ?Null
            pc_line/2,                % ?K, ?Line
            rule/3,                   % ?Head, ?Body, ?Kind
            annotation/4,             % ?Kind, ?Atom, ?VarNames, ?Sentence
            hidden/1,                 % ?Name/Arity
            list_lpad/0
          ]).

:- use_module(library(lists)).
:- use_module(library(apply)).
:- use_module(library(readutil)).

:- op(600, xfx, user:(::)).                 % ProbLog syntax: p::h

:- dynamic rule/3, pc/5, pc_probs/3, pc_line/2, defined/1, pc_counter/1,
           annotation/4, hidden/1.

%!  clear_lpad
%
%   Remove the currently loaded program.

clear_lpad :-
    retractall(rule(_,_,_)),
    retractall(pc(_,_,_,_,_)),
    retractall(pc_probs(_,_,_)),
    retractall(pc_line(_,_)),
    retractall(defined(_)),
    retractall(annotation(_,_,_,_)),
    retractall(hidden(_)),
    retractall(pc_counter(_)),
    assertz(pc_counter(0)).

%!  load_lpad(+File)
%
%   Read the LPAD in File (replacing the current program).

load_lpad(File) :-
    absolute_file_name(File, Path, [extensions(['',pl,lpad,cpl]), access(read)]),
    read_file_to_string(Path, Text, [encoding(utf8)]),
    load_text(Text),
    aggregate_all(count, pc(_,_,_,_,_), NP),
    aggregate_all(count, rule(_,_,n), NN),
    print_message(informational, format("Loaded ~w: ~w probabilistic and ~w normal clauses",
                                        [Path, NP, NN])).

%!  load_lpad_string(+Text)
%
%   Load the LPAD given as a string (used by the web interface).

load_lpad_string(Text) :-
    load_text(Text).

load_text(Text) :-
    clear_lpad,
    setup_call_cleanup(
        open_string(Text, S),
        read_clauses(S),
        close(S)),
    setup_call_cleanup(
        open_string(Text, S2),
        read_annotations(S2, 1),
        close(S2)),
    warn_undefined.

%   read_annotations(+Stream, +Line): read the %!read and %!hide comments.
read_annotations(S, N) :-
    read_line_to_string(S, Line),
    (   Line == end_of_file
    ->  true
    ;   catch(annotation_line(Line),
              E,
              print_message(warning,
                            format("Line ~w: wrong annotation (~p)", [N, E]))),
        N1 is N + 1,
        read_annotations(S, N1)
    ).

annotation_line(Line0) :-
    normalize_space(string(Line), Line0),
    (   string_concat("%!read ", Rest, Line)
    ->  read_annotation(Rest)
    ;   string_concat("%!hide ", Rest, Line)
    ->  term_string(T, Rest),
        hide_list(T)
    ;   true
    ).

read_annotation(Rest) :-
    (   sub_string(Rest, B, _, A, " as:")
    ->  sub_string(Rest, 0, B, _, TermStr),
        sub_string(Rest, _, A, 0, SentStr0),
        term_string(T, TermStr, [variable_names(VN)]),
        normalize_space(string(SentStr), SentStr0),
        (   string_concat("\"", S1, SentStr),
            string_concat(Sentence, "\"", S1)
        ->  true
        ;   throw(sentence_must_be_quoted)
        ),
        (   T = (\+ Atom)
        ->  Kind = neg
        ;   Atom = T, Kind = pos
        ),
        check_atom(Atom),
        assertz(annotation(Kind, Atom, VN, Sentence))
    ;   throw(missing_as)
    ).

hide_list((A, B)) :- !,
    hide_list(A),
    hide_list(B).
hide_list(N/A) :-
    atom(N), integer(A), !,
    assertz(hidden(N/A)).
hide_list(T) :-
    throw(not_a_predicate_indicator(T)).

%   Warn (once per predicate) about atoms in clause bodies whose predicate
%   is neither defined in the program nor a built-in; they simply fail.
warn_undefined :-
    findall(N/Ar,
            ( rule(_, Lits, _),
              member(L, Lits),
              ( L = pos(A) ; L = neg(A) ),
              \+ program_atom(A),
              \+ builtin_atom(A),
              functor(A, N, Ar) ),
            PIs0),
    sort(PIs0, PIs),
    forall(member(PI, PIs),
           print_message(warning, format("~w is used but not defined (it fails)", [PI]))).

read_clauses(S) :-
    read_term(S, T, [variable_names(VN), term_position(Pos)]),
    (   T == end_of_file
    ->  true
    ;   stream_position_data(line_count, Pos, Line),
        pc_counter(K0),
        catch(add_clause(T, VN),
              E,
              throw(error(lpad_syntax(E), context(line(Line), _)))),
        pc_counter(K),
        (   K > K0
        ->  assertz(pc_line(K, Line))           % clause c_K starts at Line
        ;   true
        ),
        read_clauses(S)
    ).

add_clause((:- Directive), _) :- !,
    (   Directive = op(P, T, N)
    ->  op(P, T, N)
    ;   print_message(warning, format("Directive ignored: ~q", [Directive]))
    ).
add_clause((Head :- Body), VN) :- !,
    add_clause(Head, Body, VN).
add_clause(Head, VN) :-
    add_clause(Head, true, VN).

add_clause(Head, Body, VN) :-
    body_literals(Body, Lits),
    (   prob_head(Head, HPs)
    ->  add_prob_clause(Head, HPs, Body, Lits, VN)
    ;   check_atom(Head),
        assert_defined(Head),
        assertz(rule(Head, Lits, n))
    ).

%   prob_head(+Head, -HeadProbs): Head is an annotated disjunction.
prob_head(H:P, [H-P]) :- !.
prob_head(P::H, [H-P]) :- !.
prob_head((A;B), HPs) :-
    prob_head(A, HA),
    prob_head(B, HB),
    append(HA, HB, HPs).

add_prob_clause(Head, HPs, Body, Lits, VN) :-
    pairs_keys_values(HPs, Heads, PExprs),
    maplist(check_atom, Heads),
    maplist(eval_prob(Head), PExprs, Ps),
    sum_list(Ps, Sum),
    (   Sum > 1 + 1.0e-9
    ->  throw(error(domain_error(probabilities_sum_at_most_1, Head), _))
    ;   true
    ),
    maplist(assert_defined, Heads),
    (   Heads = [H], Ps = [P], abs(P - 1) =< 1.0e-9
    ->  assertz(rule(H, Lits, n))               % a certain clause
    ;   retract(pc_counter(K0)), K is K0 + 1, assertz(pc_counter(K)),
        term_variables(Head-Body, Vars),
        maplist(var_name(VN), Vars, Names0),
        fresh_names(Names0, 1, Names),
        (   Sum < 1 - 1.0e-9
        ->  Null = true, PNull is 1 - Sum, append(Ps, [PNull], AllPs)
        ;   Null = false, AllPs = Ps
        ),
        assertz(pc(K, Vars, Heads, Lits, Names)),
        assertz(pc_probs(K, AllPs, Null)),
        forall(nth1(I, Heads, Hi),
               assertz(rule(Hi, Lits, p(K, I, Vars))))
    ).

eval_prob(Head, Expr, P) :-
    (   catch(P0 is Expr, _, fail), P0 >= 0, P0 =< 1
    ->  P is float(P0)
    ;   throw(error(domain_error(probability, Expr), context(Head, _)))
    ).

var_name(VN, V, Name) :-
    (   member(Name0=V0, VN), V0 == V
    ->  Name = Name0
    ;   Name = '_'
    ).

fresh_names([], _, []).
fresh_names([N|Ns], I, [M|Ms]) :-
    (   N == '_'
    ->  format(atom(M), '_~w', [I]), I1 is I + 1
    ;   M = N, I1 = I
    ),
    fresh_names(Ns, I1, Ms).

check_atom(A) :-
    (   callable(A), \+ A = (_,_), \+ A = (_;_), \+ A = (\+ _)
    ->  true
    ;   throw(error(type_error(atom, A), _))
    ).

assert_defined(H) :-
    functor(H, N, A),
    (   defined(N/A) -> true ; assertz(defined(N/A)) ).

%!  body_literals(+Body, -Lits)
%
%   Convert a clause body (or a query) into a list of literals
%   pos(A) and neg(A).

body_literals(B, _) :-
    var(B), !,
    throw(error(instantiation_error, body_literals/2)).
body_literals(true, []) :- !.
body_literals((A,B), Lits) :- !,
    body_literals(A, LA),
    body_literals(B, LB),
    append(LA, LB, Lits).
body_literals(\+ A, [neg(A)]) :- !, check_atom(A).
body_literals(not(A), [neg(A)]) :- !, check_atom(A).
body_literals(B, _) :-
    ( B = (_;_) ; B = (_->_) ; B = (_*->_) ), !,
    throw(error(domain_error(conjunction_of_literals, B), _)).
body_literals(A, [pos(A)]) :-
    check_atom(A).

%!  program_atom(+A)
%
%   A is an atom of a predicate defined in the program.

program_atom(A) :-
    functor(A, N, Ar),
    defined(N/Ar).

%!  builtin_atom(+A)
%
%   A is not defined in the program but is a built-in or library predicate.

builtin_atom(A) :-
    \+ program_atom(A),
    catch(predicate_property(user:A, defined), _, fail).

%   Information on probabilistic clauses.

pc_nalts(K, N) :-
    pc_probs(K, Ps, _),
    length(Ps, N).

pc_null(K) :-
    pc_probs(K, _, true).

pc_alt_prob(K, I, P) :-
    pc_probs(K, Ps, _),
    nth1(I, Ps, P).

%!  list_lpad
%
%   Print the loaded program (probabilistic clauses with their labels).

list_lpad :-
    forall(pc(K, Vars, Heads, Lits, Names),
           ( pc_probs(K, Ps, Null),
             copy_term(Vars-Heads-Lits, Vars1-Heads1-Lits1),
             maplist([V,N]>>(V='$VAR'(N)), Vars1, Names),
             format("(c~w) ", [K]),
             print_heads(Heads1, Ps),
             (   Null == true
             ->  last(Ps, PN), format(" [none:~4f]", [PN])
             ;   true
             ),
             print_body(Lits1), nl )),
    forall(rule(H, Lits, n),
           ( copy_term(H-Lits, H1-Lits1),
             numbervars(H1-Lits1, 0, _),
             format("      ~p", [H1]), print_body(Lits1), nl )).

print_heads([H], [P|_]) :- !,
    format("~p:~w", [H, P]).
print_heads([H|Hs], [P|Ps]) :-
    format("~p:~w ; ", [H, P]),
    print_heads(Hs, Ps).

print_body([]) :- !, write('.').
print_body(Lits) :-
    write(' :- '),
    print_lits(Lits),
    write('.').

print_lits([L]) :- !, print_lit(L).
print_lits([L|Ls]) :- print_lit(L), write(', '), print_lits(Ls).

print_lit(pos(A)) :- print(A).
print_lit(neg(A)) :- write('\\+ '), print(A).

:- initialization(clear_lpad).
