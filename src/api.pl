:- encoding(utf8).
/*  api.pl -- A JSON interface to the SLPDNF prototype (used by web/)

    Part of xPLP, a prototype for explaining queries in probabilistic logic
    programs (see README.md).

    The web interface runs SWI-Prolog in the browser (WebAssembly) and
    calls the two predicates below; they can also be used from a terminal:

      api_load(+ProgramText, -JSON)
          Load a program (a string). JSON contains the number of
          probabilistic and normal clauses, the loaded clauses (with their
          labels c1, c2, ...), the lines of the text where the clauses c1,
          c2, ... start, and the warnings, or an error message.

      api_explain(+QueryText, -JSON)
          Explain a query (a string, e.g., "covid(p1)"). JSON contains the
          probability of the query (if it is ground) and its explanations,
          from highest to lowest probability, in natural language and as
          AND-trees (see slpdnf:explanations/3), and the warnings. If the
          computation is not complete (floundering or maximum depth), then
          "complete" is false and the probability is null.

    Both return a JSON string. Computations are limited to a number of
    inferences (see api_inference_limit/1); at most max_explanations/1
    explanations are returned.
*/

:- module(api,
          [ api_load/2,               % +Text, -JSON
            api_explain/2             % +Text, -JSON
          ]).

:- use_module(slpdnf).
:- use_module(lpad).
:- use_module(library(lists)).
:- use_module(library(apply)).
:- use_module(library(aggregate)).

:- dynamic captured/1.

api_inference_limit(100000000).
max_explanations(100).

%!  api_load(+Text, -JSON)

api_load(Text, JSON) :-
    run(load_program(Text), Result),
    json_string(Result, JSON).

load_program(Text, json([ok=true, probabilistic=NP, normal=NN,
                          clauses=Clauses, lines=Lines])) :-
    load_lpad_string(Text),
    aggregate_all(count, lpad:pc(_,_,_,_,_), NP),
    aggregate_all(count, lpad:rule(_,_,n), NN),
    with_output_to(string(Listing), list_lpad),
    split_string(Listing, "\n", "", Lines0),
    exclude(==(""), Lines0, Clauses),
    findall(L, pc_line(_, L), Lines).

%!  api_explain(+Text, -JSON)

api_explain(Text, JSON) :-
    run(explain_query(Text), Result),
    json_string(Result, JSON).

explain_query(Text, json([ ok=true, query=QS, probability=PQJ,
                           total=N, complete=Complete, explanations=Es ])) :-
    parse_query(Text, Query),
    copy_term(Query, Q1),
    numbervars(Q1, 0, _),
    format(string(QS), "~p", [Q1]),
    explanations(Query, Expls, PQ),
    ( complete -> Complete = true ; Complete = false ),
    length(Expls, N),
    max_explanations(Max),
    take(Max, Expls, Expls1),
    maplist(expl_json, Expls1, Es),
    (   PQ == none -> PQJ = null ; PQJ = PQ ).

parse_query(Text0, Query) :-
    normalize_space(string(Text1), Text0),
    (   string_concat(Text2, ".", Text1) -> true ; Text2 = Text1 ),
    (   Text2 == ""
    ->  throw(error(format("Empty query", []), _))
    ;   term_string(Query, Text2)
    ).

take(N, L, P) :-
    length(L, Len),
    (   Len =< N -> P = L ; length(P, N), append(P, _, L) ).

expl_json(expl(Answer, P, C, AndTree, NLTree),
          json([ answer=Answer, probability=P, choice=C,
                 nl=NL, andtree=AT ])) :-
    maplist(nl_json, NLTree, NL),
    maplist(and_json, AndTree, AT).

nl_json(nl(S, Reasons), json([text=S|Rest])) :-
    (   Reasons == []
    ->  Rest = []
    ;   Reasons = and(Nodes)
    ->  maplist(nl_json, Nodes, NJ),
        Rest = [and=NJ]
    ;   Reasons = or(Groups),
        maplist(maplist(group_item_json), Groups, GJ),
        Rest = [or=GJ]
    ).

%   a sentence, or {"but": sentence} for a sentence read as "but ..."
group_item_json(but(S), json([but=S])) :- !.
group_item_json(S, S).

and_json(and(LS, Label, Kids), json([lit=LS, label=LJ, children=KJ])) :-
    (   Label == none -> LJ = null ; LJ = Label ),
    maplist(and_json, Kids, KJ).

/*  Running a request: inference limit, warnings and errors */

run(Goal, Result) :-
    retractall(captured(_)),
    api_inference_limit(Limit),
    setup_call_cleanup(
        asserta((user:message_hook(_, Kind, Lines) :-
                     api:capture(Kind, Lines)), Ref),
        catch(call_with_inference_limit(call(Goal, R0), Limit, LR),
              E, true),
        erase(Ref)),
    findall(W, captured(W), Ws),
    (   nonvar(E)
    ->  message_string(E, Msg),
        Result = json([ok=false, error=Msg, warnings=Ws])
    ;   LR == inference_limit_exceeded
    ->  format(string(Msg), "Resource limit exceeded (~D inferences)", [Limit]),
        Result = json([ok=false, error=Msg, warnings=Ws])
    ;   var(LR)
    ->  Result = json([ok=false, error="The query failed", warnings=Ws])
    ;   R0 = json(Pairs),
        append(Pairs, [warnings=Ws], Pairs1),
        Result = json(Pairs1)
    ).

capture(Kind, Lines) :-
    memberchk(Kind, [warning, error]),
    message_lines_string(Lines, S),
    (   captured(S) -> true ; assertz(captured(S)) ).

message_string(error(syntax_error(What), Context), S) :-
    syntax_error_position(Context, Pos), !,
    (   catch(message_to_codes(error(syntax_error(What), _), Codes), _, fail)
    ->  string_codes(M, Codes)
    ;   format(string(M), "Syntax error: ~w", [What])
    ),
    format(string(S), "~w: ~w", [Pos, M]).
message_string(E, S) :-
    (   catch(message_to_codes(E, Codes), _, fail)
    ->  string_codes(S, Codes)
    ;   format(string(S), "~p", [E])
    ).

syntax_error_position(stream(_, Line, LinePos, _), Pos) :-
    integer(Line), !,
    Col is LinePos + 1,
    format(string(Pos), "Line ~w, column ~w", [Line, Col]).
syntax_error_position(string(_, _), "In the query").

message_to_codes(E, Codes) :-
    phrase('$messages':translate_message(E), Lines),
    message_lines_string(Lines, S),
    string_codes(S, Codes).

message_lines_string(Lines, S) :-
    with_output_to(string(S0), print_message_lines(current_output, '', Lines)),
    normalize_space(string(S), S0).

/*  A minimal JSON writer: json(Pairs) objects, lists, strings, numbers,
    true, false and null. */

json_string(T, S) :-
    with_output_to(string(S), json_write(T)).

json_write(json(Pairs)) :- !,
    write('{'),
    json_pairs(Pairs),
    write('}').
json_write(L) :-
    is_list(L), !,
    write('['),
    json_elems(L),
    write(']').
json_write(true) :- !, write(true).
json_write(false) :- !, write(false).
json_write(null) :- !, write(null).
json_write(N) :-
    number(N), !,
    (   integer(N) -> write(N) ; format("~15g", [N]) ).
json_write(S) :-
    (   string(S) ; atom(S) ), !,
    json_quoted(S).
json_write(T) :-
    format(string(S), "~p", [T]),
    json_quoted(S).

json_pairs([]).
json_pairs([K=V|Ps]) :-
    json_quoted(K),
    write(':'),
    json_write(V),
    (   Ps == [] -> true ; write(','), json_pairs(Ps) ).

json_elems([]).
json_elems([X|Xs]) :-
    json_write(X),
    (   Xs == [] -> true ; write(','), json_elems(Xs) ).

json_quoted(S) :-
    atom_codes(S, Cs),
    put_char('"'),
    maplist(json_char, Cs),
    put_char('"').

json_char(0'") :- !, write('\\"').
json_char(0'\\) :- !, write('\\\\').
json_char(0'\n) :- !, write('\\n').
json_char(0'\r) :- !, write('\\r').
json_char(0'\t) :- !, write('\\t').
json_char(C) :-
    C < 0x20, !,
    format("\\u~|~`0t~16r~4+", [C]).
json_char(C) :-
    put_code(C).
