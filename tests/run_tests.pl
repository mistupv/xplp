:- encoding(utf8).
/*  run_tests.pl -- Tests for the SLPDNF prototype

    Run from the root of the repository with:

        swipl tests/run_tests.pl

    Units:
      paper   the examples of the paper (probabilities, choice expressions,
              expl, the labels of Figure 3, Example 3.16, the labels of
              the AND-trees in Section 4)
      simp    properties (S1) and (S2) of simp (Definition 3.13) and
              omega_gamma(C) = [[C]] (Lemmas 3.9 and 3.10) on random choice
              expressions, checked by evaluating them in every world
      worlds  SLPDNF against brute-force enumeration of the possible worlds
              (P(Q) and Theorem 3.18, world by world) on the examples and on
              random acyclic programs
*/

:- use_module('../src/slpdnf').
:- use_module('../src/brute').
:- use_module('../src/choice').
:- use_module('../src/lpad').
:- use_module(random_lpad).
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

approx(X, Y) :- abs(X - Y) < 1.0e-9.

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
    once(sub_string(J, _, _, _, "maximum depth")).

:- end_tests(api).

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

check_ok(Q) :-
    check_query(Q, result(_, PB, PS, Bad)),
    Bad == 0,
    approx(PB, PS).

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

%   The labels of negative literals, in every presentation mode, keep the
%   choice expression of each proof (label_form and label_context).
labels_ok(Q) :-
    slpdnf_leaves(Q, Leaves),
    forall(member(leaf(_, C, Tr, _), Leaves),
           ( slpdnf:proof_labels(Tr, Labels),
             findall(AC, member(rs(_, pos(_), prob(AC), _), Tr), ACs),
             pairs_values(Labels, Ls),
             append(ACs, Ls, Es),
             and_list(Es, E),
             equivalent(E, C),
             %   the cases of the natural language explanations (nl_chance(but))
             slpdnf:proof_cases(Tr, Labels, Cases),
             findall(CE, ( member(_-Cs, Cases), slpdnf:cases_expr(Cs, CE) ), CEs),
             findall(L, ( member(Id-L, Labels), \+ memberchk(Id-_, Cases) ), Ls2),
             append([ACs, CEs, Ls2], Es2),
             and_list(Es2, E2),
             equivalent(E2, C) )).

random_program_ok(Seed, Merge) :-
    set_choice_option(merge, Merge),
    tmp_file(lpad, File0),
    atom_concat(File0, '.pl', File),
    random_program(File, Seed),
    load_lpad(File),
    forall(( member(P, [q0,q1,r0,r1,r2,s0,s1,s2,t0,t1]),
             member(X, [a, b]),
             Q =.. [P, X],
             world_count(Q, N),
             N =< 20000 ),
           check_ok(Q)),
    delete_file(File).

test(random_programs, [forall(between(1, 100, Seed))]) :-
    random_program_ok(Seed, false).

test(random_programs_merge, [forall(between(1, 100, Seed))]) :-
    random_program_ok(Seed, true).

%   The labels of random programs, for positive and negated queries.
test(random_labels, [forall(between(1, 40, Seed))]) :-
    set_choice_option(merge, false),
    tmp_file(lpad, File0),
    atom_concat(File0, '.pl', File),
    random_program(File, Seed),
    load_lpad(File),
    forall(( member(P, [q0,q1,r0,r1,r2,s0,s1,s2,t0,t1]),
             member(X, [a, b]),
             Q =.. [P, X],
             world_count(Q, N),
             N =< 20000 ),
           ( labels_ok(Q), labels_ok(\+ Q) )),
    delete_file(File).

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
    labels_ok(Q).

:- end_tests(worlds).

:- initialization(main, main).

main :-
    (   run_tests
    ->  format("~nAll tests passed~n"), halt(0)
    ;   format("~nSome tests FAILED~n"), halt(1)
    ).
