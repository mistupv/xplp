:- encoding(utf8).
/*  run_tests.pl -- Tests for the SLPDNF prototype

    Run from the root of the repository with:

        swipl tests/run_tests.pl

    Units:
      paper   the examples of the paper (probabilities, choice expressions,
              expl, the labels of Figure 3, Example 3.16, the labels of
              the AND-trees in Section 4)
      selection  delayed negative literals and floundering
      simp    properties (S1) and (S2) of simp (Definition 3.13) and
              omega_gamma(C) = [[C]] (Lemmas 3.9 and 3.10) on random choice
              expressions, checked by evaluating them in every world
      worlds  SLPDNF against brute-force enumeration of the possible worlds
              (P(Q) and Theorem 3.18, world by world) on the examples and on
              random acyclic programs; the labels and the sentences of the
              explanations are also checked in every world

    For the tests with more random programs of Section 5 of the paper, see
    random_tests.pl.
*/

:- use_module('../src/slpdnf').
:- use_module('../src/brute').
:- use_module('../src/choice').
:- use_module('../src/lpad').
:- use_module(random_lpad).
:- use_module(checks).
:- use_module('../src/nlg').
:- use_module('../src/api').
:- use_module(library(plunit)).
:- use_module(library(random)).
:- use_module(library(lists)).
:- use_module(library(apply)).
:- use_module(library(ordsets)).
:- use_module(library(aggregate)).

:- set_prolog_flag(verbose, silent).

test_dir(Dir) :-
    source_file(test_dir(_), F),
    file_directory_name(F, Dir).

example(Name) :-
    test_dir(Dir),
    atomic_list_concat([Dir, '/../examples/', Name, '.pl'], File),
    load_lpad(File).

label_of(Atom, S) :-                       % C_a for \+ Atom, as a string
    proofs(Atom, Ps),
    pairs_values(Ps, Cs),
    or_list(Cs, D),
    simp(neg(D), Ca),
    ce_string(Ca, S).

:- begin_tests(paper).

test(example_3_1) :-
    example(covid_pos),
    prob(covid(p1), P),
    approx(P, 0.936).

test(running_example_probabilities) :-
    example(covid),
    proofs(covid(p1), [_-C1, _-C2]),
    ce_prob(C1, P1), approx(P1, 0.9),
    ce_prob(C2, P2), approx(P2, 0.147168),
    prob(covid(p1), P), approx(P, 0.9147168).

test(running_example_c2) :-             % equation (c2) in Section 4
    example(covid),
    proofs(covid(p1), [_, _-C2]),
    A1 = ac(1,[p2],1), A2 = ac(2,[p1,p2],1),
    N3 = neg(ac(3,[p1],1)), N4 = neg(ac(4,[p1],1)),
    A5 = ac(5,[p1],1), N6 = neg(ac(6,[p1],1)),
    and_list([A2,A1,N3,N4], T1),
    and_list([A2,A1,N3,A5,N6], T2),
    equivalent(C2, or(T1, T2)),
    gamma(C2, G), length(G, 9).

test(figure_3_labels) :-
    example(covid),
    label_of(young(p1), S1),
    S1 == "¬(c6,{X/p1},1)",
    label_of(vulnerable(p1), S2),
    S2 == "¬(c5,{X/p1},1) ∨ (c6,{X/p1},1)",
    label_of(protected(p1), S3),
    S3 == "¬(c3,{X/p1},1) ∧ ¬(c4,{X/p1},1) ∨ ¬(c3,{X/p1},1) ∧ (c5,{X/p1},1) ∧ ¬(c6,{X/p1},1)".

test(example_3_5_duals) :-
    example(covid),
    expl(protected(p1), K),
    K == [ [ac(3,[p1],1)],
           [ac(4,[p1],1), ac(5,[p1],2)],
           [ac(4,[p1],1), ac(6,[p1],1)] ].

test(expl_covid) :-
    example(covid),
    expl(covid(p1), K),
    length(K, 10).

test(example_3_15) :-
    example(covid),
    K2 = or(and(ac(5,[p1],1), ac(6,[p1],2)), and(ac(5,[p1],1), ac(6,[p1],3))),
    nf(K2, T),
    T == [[(5-[p1])-[1], (6-[p1])-[2]], [(5-[p1])-[1], (6-[p1])-[3]]],
    simp(neg(K2), S),
    S == or(neg(ac(5,[p1],1)), ac(6,[p1],1)),
    gamma(S, G),
    G == [[ac(5,[p1],2)], [ac(6,[p1],1)]].              % duals(K2)

and_tree_label(Query, A, S) :-                 % q(C_a) for \+ A in some proof
    slpdnf_leaves(Query, Leaves),
    once(( member(leaf(_, _, Tr, _), Leaves),
           memberchk(rs(_, neg(A), neg(Ca, _), _), Tr) )),
    q(Ca, A, QCa),
    ce_string(QCa, S).

test(section_4_labels) :-
    example(covid),
    and_tree_label((person(p1), \+ vulnerable(p1)), vulnerable(p1), S1),
    S1 == "¬_c5 vulnerable(p1) ∨ young(p1)",
    and_tree_label(covid(p1), protected(p1), S2),
    S2 == "¬ffp2(p1) ∧ ¬vaccinated(p1) ∨ ¬ffp2(p1) ∧ vulnerable(p1) ∧ ¬young(p1)",
    example(two_rules),
    and_tree_label(q, a, S3),
    S3 == "¬_c1 a ∧ ¬_c2 a ∨ ¬_c1 a ∧ ¬d ∨ ¬_c2 a ∧ ¬b ∨ ¬b ∧ ¬d",
    prob(q, P), approx(P, 0.553).

%   A clause c with several instances for the same atom: ¬_c{X/t,...} a.
test(clause_instances, [setup(tmp_instances(F)), cleanup(delete_file(F))]) :-
    load_lpad(F),
    and_tree_label(\+ s(p1), s(p1), S),
    once(sub_string(S, _, _, _, "¬_c2{X/p1,Y/p2} s(p1) ∧ ¬_c2{X/p1,Y/p3} s(p1)")).

test(explanations_sorted) :-
    example(covid),
    with_output_to(string(Out), explain(covid(X))),
    % derivation order: 0.9 (p1), 0.147168 (p1), 0.9 (p2); sorted: 0.9, 0.9, 0.147168
    aggregate_all(max(B), sub_string(Out, B, _, _, "probability 0.9)"), B1),
    once(sub_string(Out, B2, _, _, "probability 0.147168)")),
    B1 < B2,
    var(X).

test(nonground_query) :-
    example(covid_pos),
    proofs(covid(X), Ps),
    findall(X, member(covid(X)-_, Ps), Xs),
    Xs == [p1, p2, p1].

:- end_tests(paper).

/*  Natural language explanations */

nl_output(Example, Query, Out) :-
    example(Example),
    with_output_to(string(Out), explain_nl(Query)).

:- begin_tests(nl).

test(figure_4c) :-
    nl_output(covid_ann, covid(p1), Out),
    Expected = "Explanation 2 (probability 0.147168):
   p1 has covid-19 because
      p1 had contact with p2
      and p2 has covid-19 because
         the PCR test of p2 was positive
      and p1 was not protected because
         p1 didn't wear an FFP2 mask
         and p1 was not vaccinated
         or because
         p1 didn't wear an FFP2 mask
         and p1 is vulnerable
         and p1 is not young
",
    once(sub_string(Out, _, _, _, Expected)).

test(hidden_and_negc, [cleanup(set_slpdnf_option(nl_chance, but))]) :-
    set_slpdnf_option(nl_chance, keep),
    nl_output(covid_ann, protected(p1), Out),
    once(sub_string(Out, _, _, _, "p1 wore an FFP2 mask\n")),
    \+ sub_string(Out, _, _, _, "person"),
    once(sub_string(Out, _, _, _, "rule c5 did not conclude that p1 is vulnerable")).

%   nl_chance(but) (default): "but rule c did not trigger"; probabilistic
%   facts have no reasons.
test(chance_but) :-
    nl_output(alarm, calls(john), Out1),
    once(sub_string(Out1, _, _, _, "the alarm did not go off because\n         there was a burglary\n         and there was an earthquake\n         but rule c3 did not trigger\n         or because\n")),
    nl_output(alarm, \+ earthquake, Out2),
    once(sub_string(Out2, _, _, _, "   there was no earthquake\n")),
    \+ sub_string(Out2, _, _, _, "because"),
    %   the conditions of the rules that did not trigger are stated
    nl_output(alarm, \+ calls(mary), Out3),
    once(sub_string(Out3, _, _, _, "mary did not call because\n      the alarm went off\n      but rule c6 did not trigger\n      or because\n      the alarm did not go off\n      but rule c7 did not trigger\n")),
    nl_output(covid_ann, protected(p1), Out4),
    once(sub_string(Out4, _, _, _, "p1 is not vulnerable because\n         p1 is not young\n         but rule c5 did not trigger\n         or because\n         p1 is young\n")).

%   ¬_c a is omitted only if c is a probabilistic fact or a rule with a
%   deterministic and hidden body; otherwise, its conditions are stated.
test(chance_reason) :-
    nl_output(covid_ann, \+ covid(p2), Out),
    once(sub_string(Out, _, _, _, "p2 does not have covid-19 because\n      the PCR test of p2 was positive\n      but rule c1 did not trigger\n")).

%   An atom H is only used to describe the choice of a clause if this
%   preserves the worlds of the proof; otherwise, the clause is mentioned.
nl_text(Program, Query, Out) :-
    load_lpad_string(Program),
    with_output_to(string(Out), explain_nl(Query)).

test(clause_identity) :-
    nl_text("a:0.5 ; b:0.5.\nb:0.6.\n", \+ a, Out1),
    once(sub_string(Out1, _, _, 0, "   not a because\n      rule c1 concluded that b\n")),
    and_tree_text("a:0.5 ; b:0.5.\nb:0.6.\n", \+ a, T1),
    once(sub_string(T1, _, _, _, "¬a   ⇐  b_c1\n")),
    nl_text("a:0.5 ; b:0.5.\n", \+ a, Out2),
    once(sub_string(Out2, _, _, 0, "   not a because\n      b\n")).

test(clause_identity_negated) :-
    P = "d:0.7.\nd:0.2.\na :- d.\n",
    nl_text(P, \+ a, Out1),
    once(sub_string(Out1, _, _, 0, "   not a because\n      not d\n")),
    and_tree_text(P, \+ a, T1),
    once(sub_string(T1, _, _, _, "¬a   ⇐  ¬_c1 d ∧ ¬_c2 d\n")),
    %   the first clause is a relevant reason too
    nl_text("a:0.5.\nd:0.6.\na:0.3 :- d.\n", \+ a, Out2),
    once(sub_string(Out2, _, _, _, "   not a because\n      not d\n      but rule c1 did not trigger\n")).

%   A choice literal with all the heads of a clause, but not "none".
test(disjunction_of_heads) :-
    P = "b:0.3 ; c:0.3.\na :- \\+ b, \\+ c.\n",
    nl_text(P, \+ a, Out),
    once(sub_string(Out, _, _, 0, "   not a because\n      either b or c\n")).

%   Two proofs that only differ in the clause used for an atom.
test(twin_clauses) :-
    nl_text("a:0.5.\na:0.4.\n", a, Out),
    once(sub_string(Out, _, _, _, "(probability 0.5):\n   a (rule c1)\n")),
    once(sub_string(Out, _, _, _, "(probability 0.4):\n   a (rule c2)\n")).

and_tree_text(Program, Query, Out) :-
    load_lpad_string(Program),
    with_output_to(string(Out), explain(Query)).

%   nl_chance(drop): the cases where a rule did not conclude the atom by
%   chance are omitted.
test(chance_cases, [ setup(set_slpdnf_option(nl_chance, drop)),
                     cleanup(set_slpdnf_option(nl_chance, but)) ]) :-
    nl_output(covid_ann, protected(p1), Out1),
    once(sub_string(Out1, _, _, _, "p1 is not vulnerable because\n         p1 is young\n")),
    \+ sub_string(Out1, _, _, _, "rule c5"),
    nl_output(alarm, calls(john), Out2),
    once(sub_string(Out2, _, _, _, "the alarm did not go off because\n         there was no burglary\n         and there was no earthquake\n         or just by chance\n")),
    nl_output(alarm, \+ calls(mary), Out4),
    once(sub_string(Out4, _, _, _, "mary did not call (no reason other than chance)\n")),
    nl_output(alarm, \+ earthquake, Out3),
    once(sub_string(Out3, _, _, _, "   there was no earthquake\n")),
    \+ sub_string(Out3, _, _, _, "because").

test(none_alternative) :-
    nl_output(colors_ann, mild(b1), Out),
    once(sub_string(Out, _, _, _,
         "b1 is green\n         or because\n         b1 is not red\n         and b1 is not green\n         and b1 is not blue\n")).

test(fallbacks, [setup(tmp_program(F)), cleanup(delete_file(F))]) :-
    load_lpad(F),
    with_output_to(string(Out), explain_nl(r)),
    once(sub_string(Out, _, _, _, "it is not the case that p holds")),
    once(sub_string(Out, _, _, _, "not s")),
    item_sentence(or(atom(p), atom(s)), S),
    S == "either p holds or s".

test(wrong_annotation, [setup(tmp_bad(F)), cleanup(delete_file(F))]) :-
    setup_call_cleanup(                       % silence the expected warning
        asserta((user:message_hook(_, warning, _) :- true), Ref),
        load_lpad(F),
        erase(Ref)),
    \+ lpad:annotation(_, bad(_), _, _).

%   A clause also selects a head when its body is false: then, the atomic
%   choice cannot be written as the atom itself (here, l and r are false when
%   b is false).
test(selected_but_not_derived) :-
    P = "b:0.5.\nl:0.5 ; r:0.5 :- b.\nx:0.5.\na :- l, x.\na :- r, \\+ x.\n",
    and_tree_text(P, \+ a, T),
    once(sub_string(T, _, _, _, "¬b ∧ l_c2 ∧ x ∨ l_c2 ∧ ¬x ∨ ¬b ∧ r_c2 ∧ ¬x ∨ r_c2 ∧ x")),
    sentences_ok(\+ a, 100),
    labels_ok(\+ a),
    %   the body always holds, or it holds in the context of the label
    and_tree_text("d.\nl:0.5 ; r:0.5 :- d.\na :- l.\n", \+ a, T1),
    once(sub_string(T1, _, _, _, "⇐  r")),
    and_tree_text("b:0.5.\nl:0.5 ; r:0.5 :- b.\na :- b, l.\n", (b, \+ a), T2),
    once(sub_string(T2, _, _, _, "⇐  r")).

%   The tree of an atom (or of a body) that is only needed to read a choice
%   may be infinite: then, the exact reading is used, and the conditions of
%   the clause are not stated.
test(incomplete_auxiliary_trees) :-
    P = "a:0.5 ; b:0.5.\nb:0.6 :- \\+ p.\np :- p.\n",
    nl_text(P, \+ a, Out),
    once(sub_string(Out, _, _, 0, "   not a because\n      rule c1 concluded that b\n")),
    \+ slpdnf:atom_dnf(b, _),
    \+ slpdnf:body_dnf(2-[], _),
    slpdnf:atom_dnf(a, _).

:- end_tests(nl).

tmp_program(F) :-
    tmp_file(nl, F0), atom_concat(F0, '.pl', F),
    setup_call_cleanup(open(F, write, S),
        format(S, "%!read p as: \"p holds\"~np:0.5.~ns:0.5.~nr :- \\+ p, \\+ s.~n", []),
        close(S)).

tmp_instances(F) :-
    tmp_file(nl, F0), atom_concat(F0, '.pl', F),
    setup_call_cleanup(open(F, write, S),
        format(S, "i(p2):0.6; i(p3):0.3.~ns(X):0.4 :- m(X,Y), i(Y).~nm(p1,p2).~nm(p1,p3).~n", []),
        close(S)).

tmp_bad(F) :-
    tmp_file(nl, F0), atom_concat(F0, '.pl', F),
    setup_call_cleanup(open(F, write, S),
        format(S, "%!read bad(A) \"missing as\"~nbad(a).~n", []),
        close(S)).

/*  JSON API (used by the web interface) */

:- begin_tests(api).

example_text(Name, Text) :-
    test_dir(Dir),
    atomic_list_concat([Dir, '/../examples/', Name, '.pl'], File),
    read_file_to_string(File, Text, []).

test(load_and_explain) :-
    example_text(covid_ann, T),
    api_load(T, J1),
    sub_string(J1, 0, _, _, "{\"ok\":true,\"probabilistic\":6,\"normal\":8,\"clauses\":[\"(c1) covid(X):0.9"),
    api_explain("covid(p1).", J2),
    once(sub_string(J2, _, _, _, "\"probability\":0.9147168,\"total\":2")),
    once(sub_string(J2, _, _, _,
         "{\"text\":\"p1 was not protected\",\"or\":[[\"p1 didn't wear an FFP2 mask\",\"p1 was not vaccinated\"],")),
    once(sub_string(J2, _, _, _, "\"label\":\"¬ffp2(p1) ∧ ¬vaccinated(p1) ∨ ")).

%   The lines where the clauses c1, c2, ... start (shown in the web page).
test(clause_lines) :-
    api_load("% x\na:0.5. 0.2::b.\n\nc :- a.\n  d(X):0.1 :-\n    e(X).\ne(1).\n", J),
    once(sub_string(J, _, _, _, "\"lines\":[2,2,5]")).

test(nonground_query) :-
    example_text(covid_ann, T),
    api_load(T, _),
    api_explain("covid(X)", J),
    once(sub_string(J, _, _, _, "\"query\":\"covid(A)\",\"probability\":null,\"total\":3")).

test(errors) :-
    api_load("p :- q(.", J1),
    J1 == "{\"ok\":false,\"error\":\"Line 1, column 8: Syntax error: Unexpected end of clause\",\"warnings\":[]}",
    api_load("p :- \\+ q.", J2),
    once(sub_string(J2, _, _, _, "\"warnings\":[\"q/0 is used but not defined (it fails)\"]")),
    api_explain("p(", J3),
    once(sub_string(J3, _, _, _, "\"ok\":false,\"error\":\"In the query: Syntax error")),
    api_explain("", J4),
    once(sub_string(J4, _, _, _, "\"ok\":false")).

test(depth_limit) :-
    api_load("p :- p.", _),
    api_explain("p", J),
    once(sub_string(J, _, _, _, "maximum depth")),
    once(sub_string(J, _, _, _, "\"probability\":null,\"total\":0,\"complete\":false")),
    api_load("p :- p. q :- \\+ p.", _),
    api_explain("q", J2),
    once(sub_string(J2, _, _, _, "\"ok\":false,\"error\":\"SLPDNF: \\\\+ p cannot be evaluated")).

:- end_tests(api).

/*  Selection rule and floundering */

:- begin_tests(selection).

%   A nonground negative literal is delayed.
test(delayed_negation) :-
    load_lpad_string("dom(a).\nr(a):0.5.\nq :- \\+ r(X), dom(X).\n"),
    prob(q, P1), approx(P1, 0.5),
    prob(\+ q, P2), approx(P2, 0.5).

%   No probability is given if the computation is not complete.
test(floundering, [error(slpdnf(incomplete(neg(q), [floundered(neg(r(_)))])))]) :-
    load_lpad_string("r(a):0.5.\nq :- \\+ r(X).\n"),
    prob(\+ q, _).

test(floundering_main, [error(slpdnf(incomplete(query, [floundered(neg(r(_)))])))]) :-
    load_lpad_string("r(a):0.5.\nq :- \\+ r(X).\n"),
    silently(prob(q, _)).

test(depth, [error(slpdnf(incomplete(neg(p), [depth_exceeded(_)])))]) :-
    load_lpad_string("p :- p.\nq :- \\+ p.\n"),
    prob(q, _).

%   The new simplification function detects this inconsistency, which was
%   not detected by the rewrite rules of the conference paper.
test(pruned_loop) :-
    load_lpad_string("a:0.3 ; b:0.3 ; c:0.4.\np :- \\+ a, \\+ b, \\+ c, p.\n"),
    prob(p, P), approx(P, 0.0).

silently(Goal) :-
    setup_call_cleanup(
        asserta((user:message_hook(_, warning, _) :- true), Ref),
        Goal,
        erase(Ref)).

:- end_tests(selection).

/*  simp on random expressions */

alts_keys([1-[1], 1-[2], 2-[1], 3-[1], 4-[1], 4-[2]]).

all_worlds(Keys, W) :-
    maplist([K-V, (K-V)-I]>>(pc_nalts(K, N), between(1, N, I)), Keys, W).

selection(W, S) :-
    maplist([(K-V)-I, ac(K,V,I)]>>true, W, S0),
    sort(S0, S).

simp_ok(Seed) :-
    set_random(seed(Seed)),
    alts_keys(Keys),
    random_expr(Keys, 4, E),
    simp(E, S),
    forall(all_worlds(Keys, W),
           ( eval_ce(E, W, B), eval_ce(S, W, B) )),           % (S1)
    (   \+ ( all_worlds(Keys, W), eval_ce(E, W, true) )
    ->  S == bot                                              % (S2)
    ;   true
    ),
    gamma(E, G),                                              % Lemmas 3.9, 3.10
    forall(all_worlds(Keys, W),
           ( selection(W, Sel),
             eval_ce(E, W, B),
             ( member(Kappa, G), ord_subset(Kappa, Sel) -> B == true ; B == false ) )).

:- begin_tests(simp, [setup(example_alts), cleanup(set_choice_option(merge, false))]).

example_alts :-
    test_dir(Dir),
    atomic_list_concat([Dir, '/alts.pl'], File),
    load_lpad(File).

test(random_expressions, [forall(between(1, 300, Seed))]) :-
    set_choice_option(merge, false),
    simp_ok(Seed).

test(random_expressions_merge, [forall(between(1, 300, Seed))]) :-
    set_choice_option(merge, true),
    simp_ok(Seed).

test(merge_examples) :-
    set_choice_option(merge, true),
    simp(or(ac(1,[1],1), ac(1,[1],2)), S1), S1 == top,
    simp(or(ac(3,[1],1), ac(3,[1],2)), S2), S2 == neg(ac(3,[1],3)),
    set_choice_option(merge, false),
    simp(or(ac(1,[1],1), ac(1,[1],2)), S3), S3 == or(ac(1,[1],1), ac(1,[1],2)).

test(not_alpha1_and_not_alpha2) :-              % the example after Prop. 3.15
    simp(and(neg(ac(3,[1],1)), neg(ac(3,[1],2))), S1), S1 == ac(3,[1],3),
    simp(and(and(neg(ac(3,[1],1)), neg(ac(3,[1],2))), neg(ac(3,[1],3))), S2), S2 == bot.

:- end_tests(simp).

/*  SLPDNF vs possible worlds */

:- begin_tests(worlds, [cleanup(set_choice_option(merge, false))]).

test(examples, [forall(member(Ex-Q,
        [ covid_pos-covid(p1), covid_pos-covid(p2), covid_pos-flu(p1),
          covid-covid(p1), covid-covid(p2), covid-flu(p1),
          covid-protected(p1), covid-vulnerable(p1),
          covid-(covid(p1), \+ flu(p1)),
          covid-(flu(p1), \+ vaccinated(p1)),
          covid-(\+ protected(p1), \+ young(p1)),
          covid-(person(p3), \+ covid(p3)),               % n = 0
          two_rules-q, two_rules-a,
          alarm-calls(john), alarm-(\+ calls(mary)), alarm-alarm,
          smokers-smokes(angelika), smokers-smokes(joris),
          smokers-(\+ asthma(angelika)),
          loan-approved(ann), loan-approved(bob), loan-(\+ approved(bob)),
          power_grid-outage(h1), power_grid-outage(h2),
          power_grid-powered(h1) ]))]) :-
    example(Ex),
    check_ok(Q).

test(random_programs, [forall(between(1, 100, Seed))]) :-
    set_choice_option(merge, false),
    random_program_check(Seed, 20000, Q, check_ok(Q)).

test(random_programs_merge, [forall(between(1, 100, Seed))]) :-
    set_choice_option(merge, true),
    random_program_check(Seed, 20000, Q, check_ok(Q)).

%   The labels and the sentences of the explanations of random programs, for
%   positive and negated queries.
test(random_labels, [forall(between(1, 40, Seed))]) :-
    set_choice_option(merge, false),
    random_program_check(Seed, 20000, Q,
                         ( labels_ok(Q), labels_ok(\+ Q),
                           sentences_ok(Q, 2000), sentences_ok(\+ Q, 2000) )).

test(label_modes, [forall(( member(Ex-Q,
        [ alarm-calls(john), alarm-(\+ calls(mary)),
          alarm-(calls(john), \+ calls(mary)),
          smokers-(smokes(joris), \+ smokes(angelika)),
          loan-approved(ann), power_grid-(powered(h1), outage(h2)),
          covid-(\+ protected(p1), \+ young(p1)), covid-covid(p1) ]),
        member(F, [duals, irredundant, cases]),
        member(B, [false, true]) )),
        cleanup(( set_slpdnf_option(label_form, cases),
                  set_slpdnf_option(label_context, true) ))]) :-
    example(Ex),
    set_slpdnf_option(label_form, F),
    set_slpdnf_option(label_context, B),
    labels_ok(Q),
    sentences_ok(Q, 2000).

:- end_tests(worlds).

:- initialization(main, main).

main :-
    (   run_tests
    ->  format("~nAll tests passed~n"), halt(0)
    ;   format("~nSome tests FAILED~n"), halt(1)
    ).
