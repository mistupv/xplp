# xPLP: explaining queries in probabilistic logic programs

xPLP explains the answers to queries in probabilistic logic programs (LPADs) with
negation. It implements SLPDNF-resolution and the algebra of choice expressions of
the paper "Explaining Explanations in Probabilistic Logic Programming: An Algebra
of Choice Expressions" by Germán Vidal. This paper is an extended and revised
version of "Explaining Explanations in Probabilistic Logic Programming", APLAS 2024,
LNCS 15194, pp. 130–152 ([doi:10.1007/978-981-97-8943-6_7](https://doi.org/10.1007/978-981-97-8943-6_7)).

The repository contains:

- **A Prolog implementation** (`src/`, `tests/`, `examples/`) of SLPDNF-resolution in
  SWI-Prolog. For each query, it computes the proofs with their choice expressions,
  the explanations and the probability of the query, and shows the explanations as
  AND-trees and in natural language.
- **A web interface** (`web/`): a single web page that runs the Prolog
  implementation in the browser (SWI-Prolog compiled to WebAssembly).
- **A Lean 4 formalization** (`lean4/`) of the results of the paper: the
  possible-world semantics and the Boolean algebra of choice expressions, the
  correctness of the simplification function, the soundness and completeness of
  SLPDNF-resolution (for ground programs), and the results on probabilities and on
  the labels of the explanations. The development contains no `sorry` and no `axiom`.

## Repository layout

| Path | Contents |
|---|---|
| `paper/` | The paper (to be added) |
| `src/` | Prolog implementation (SWI-Prolog) |
| `tests/` | plunit tests of the Prolog implementation |
| `examples/` | Example programs (LPADs) used by the tool, the web interface and the tests |
| `web/` | Web interface |
| `lean4/` | Lake project with the Lean 4 formalization (`lean4/XPLP/`) |

## Prolog implementation (`src/`, `tests/`, `examples/`)

The implementation follows Sections 3 and 4 of the paper. It needs SWI-Prolog 9 or
later (it was tested with SWI-Prolog 9.0.4 and 10.0.2).

### Files

| File | Contents |
|------|----------|
| `src/lpad.pl` | Reads LPADs with the standard Prolog reader (`read_term/3`) and stores probabilistic and normal clauses. |
| `src/sldnf.pl` | A standard SLDNF interpreter (vanilla meta-interpreter, leftmost selection rule). This is the starting point. |
| `src/choice.pl` | Choice expressions (Section 3.2): `nf`, `red`, `simp`, `gamma`, `duals`, `mins`, the probability of a choice expression and `q` (Section 4). |
| `src/slpdnf.pl` | SLPDNF-resolution (Section 3.3): proofs, `expl`, probabilities, printing of SLPDNF-trees and of proofs as AND-trees and in natural language (Section 4). |
| `src/nlg.pl` | Sentences for natural language explanations, from the annotations of the program. |
| `src/api.pl` | A JSON interface (`api_load/2`, `api_explain/2`), used by the web interface. |
| `src/brute.pl` | A possible-worlds checker used for testing: it enumerates the worlds and compares them with SLPDNF (P(Q) and Theorem 3.18, world by world). |
| `examples/covid_pos.pl` | Example 3.1 of the paper (no negation). |
| `examples/covid.pl` | The running example (Examples 3.6 and 3.17). |
| `examples/two_rules.pl` | The example of Section 4 that motivates the notation ¬_c a. |
| `examples/covid_ann.pl` | The running example with annotations for natural language explanations. |
| `examples/colors_ann.pl` | A clause with four alternatives, with annotations. |
| `examples/alarm.pl` | Pearl's burglary alarm, from the ProbLog tutorial (ProbLog syntax), with annotations. |
| `examples/smokers.pl` | Friends and smokers, from the ProbLog tutorial (ProbLog syntax), with annotations. |
| `examples/loan.pl` | A toy model of loan decisions, with annotations. |
| `examples/power_grid.pl` | A small power distribution network (explanations of outages), with annotations. |
| `tests/run_tests.pl` | The tests (see [Tests](#tests)). |
| `tests/random_lpad.pl` | Random programs and random choice expressions for the tests. |
| `tests/alts.pl` | Clauses with 2, 3 and 4 alternatives, used to test `simp`. |
| `tests/checks.pl` | The checks used by `run_tests.pl` and `random_tests.pl`. |
| `tests/random_tests.pl` | The tests with random programs of Section 5 of the paper. |
| `tests/timing.pl` | Running times for some queries (Table 1 in Section 5 of the paper): `swipl tests/timing.pl`. |
| `tests/sizes.pl` | The size of the explanations of negative literals (Table 2 in Section 5 of the paper): `swipl tests/sizes.pl`. |

### How to run

From the root of the repository:

```
$ swipl src/slpdnf.pl
?- load_lpad('examples/covid.pl').
?- proofs(covid(p1)).        % proofs with their choice expressions and probabilities
?- tree(covid(p1)).          % the SLPDNF-tree (main tree and subsidiary trees)
?- explain(covid(p1)).       % proofs as AND-trees, from highest to lowest probability (Section 4)
?- explain_nl(covid(p1)).    % the same, in natural language (needs annotations)
?- print_expl(covid(p1)).    % expl_P(Q)
?- prob(covid(p1), P).       % success probability
?- list_lpad.                % the loaded program, with clause labels c1, c2, ...
```

Queries are Prolog conjunctions, possibly with negation (`\+ A`) and variables
(e.g., `proofs(covid(X))`).

Other predicates: `proofs(Q, Proofs)` (a list of `Answer-C` pairs), `expl(Q, K)`,
`slpdnf_leaves(Q, Leaves)`, `explanations(Q, Expls, P)` (the explanations as
data, used by `explain/1`, `explain_nl/1` and the web interface), and
`load_lpad_string(Text)` (load a program given as a string).

For the running example, `tree(covid(p1))` prints:

```
Main tree for covid(p1):
covid(p1)
├── [(c1,{X/p1},1)] pcr(p1)
│   └── □   success, C = (c1,{X/p1},1)
└── [pending choice] contact(p1,A), covid(A), ¬protected(p1)  {pending: (c2,{X/p1,Y/A},1)}
    └── [(c2,{X/p1,Y/p2},1)] covid(p2), ¬protected(p1)
        ├── [(c1,{X/p2},1)] pcr(p2), ¬protected(p1)
        │   └── ¬protected(p1)
        │       └── [T1: ¬(c3,{X/p1},1) ∧ ¬(c4,{X/p1},1) ∨ ¬(c3,{X/p1},1) ∧ (c5,{X/p1},1) ∧ ¬(c6,{X/p1},1)] □   success, C = ...
        └── [pending choice] contact(p2,A), covid(A), ¬protected(p2), ¬protected(p1)  {pending: (c2,{X/p2,Y/A},1)}   failed

Tree T1 for protected(p1):
...
```

and `explain(covid(p1))` prints (cf. Figure 4 (b) of the paper):

```
Proof 2 (probability 0.147168):
   covid(p1)
      contact(p1,p2)
      covid(p2)
         pcr(p2)
      ¬protected(p1)   ⇐  ¬ffp2(p1) ∧ ¬vaccinated(p1) ∨ ¬ffp2(p1) ∧ vulnerable(p1) ∧ ¬young(p1)

P(covid(p1)) = 0.9147168
```

The JSON interface used by the web page can also be called from a terminal:

```
$ swipl src/api.pl
?- read_file_to_string('examples/covid_ann.pl', T, []), api_load(T, J1), api_explain("covid(p1)", J2).
```

### Natural language explanations

`explain_nl/1` prints the proofs of a query in natural language (cf. Figure 4 (c)
of the paper), using annotations in the comments of the program:

```
%!read covid(A) as: "A has covid-19"
%!read contact(A,B) as: "A had contact with B"
%!read \+ ffp2(A) as: "A didn't wear an FFP2 mask"
%!hide person/1
```

* `%!read p(A1,...,An) as: "..."` gives the sentence for p(t1,...,tn): each
  variable Ai is replaced by ti wherever it occurs as a whole word.
* `%!read \+ p(A1,...,An) as: "..."` (optional) gives the sentence for the
  negated atom. Without it, the sentence is "it is not the case that ..."
  followed by the positive sentence.
* `%!hide p/n` (or `p/n, q/m, ...`) omits the literals of p/n from the
  explanations (e.g., `person/1`). The AND-trees of `explain/1` are not
  affected.
* ¬_c a is read as "rule c did not conclude that ...". When c is a rule
  whose body depends on probabilistic choices, an alternative with ¬_c a
  says that the conditions of c hold but c did not conclude a, just by
  chance (it selected another alternative, e.g., `none`). By default
  (option `nl_chance(but)`), such an item is read as "but rule c did not
  trigger" (or "but rule c did not conclude that ..." if c has several
  heads), preceded by the conditions of c (its body literals). To this end,
  each alternative is split into the part where the body of c holds, where
  the conditions are stated and the other choices are removed as long as
  the alternative still implies the label, and the part where it does not,
  where c is irrelevant; then, duplicate and redundant alternatives are
  removed (see `state_conditions/4` in `src/slpdnf.pl`). E.g., in
  `examples/alarm.pl`, "the alarm did not go off because there was a
  burglary and there was an earthquake but rule c3 did not trigger, or
  because ..., or because there was no burglary and there was no
  earthquake", and "mary did not call because the alarm went off but rule
  c6 did not trigger, or because the alarm did not go off but rule c7 did
  not trigger"; in `examples/covid_ann.pl`, "p1 is not vulnerable because
  p1 is not young but rule c5 did not trigger, or because p1 is young".
  With `nl_chance(drop)`, these alternatives are omitted and
  the explanation ends with "or just by chance" (or, if all of them are
  omitted, the literal is followed by "(no reason other than chance)");
  with `nl_chance(keep)`, they are read as "rule c did not conclude that
  ...". With `but` and `keep`, ¬_c a is only omitted when it is the only
  item of its alternative and c is, in effect,
  a probabilistic fact: its body is empty, or it does not depend on
  probabilistic choices and only contains hidden predicates or built-ins
  (e.g., `0.2::earthquake.` or `0.3::stress(X) :- person(X).` with
  `person/1` defined by facts and hidden): the explanation of
  `\+ earthquake` is just "there was no earthquake". Otherwise, by default, the
  conditions of c are stated; e.g., the explanation of `\+ covid(p2)` in
  `examples/covid_ann.pl` is "p2 does not have covid-19 because the PCR
  test of p2 was positive but rule c1 did not trigger". The AND-trees of
  `explain/1` are not affected.
* An atomic choice (c,θ,i) only says that the ground clause cθ selects its
  head h_iθ, but h_iθ may also be true because of another clause, or false
  because the body of cθ is false. Hence, a choice (c,θ,i) of a label is only
  read as "h_iθ" if this preserves the worlds of the proof; otherwise, the
  clause is mentioned: "rule c concluded that ..." (c selects h_iθ and its
  body is true) if this preserves the worlds of the proof, and "rule c
  selected ..." in any other case. Similarly, ¬(c,θ,i) is read as the negation
  of h_iθ, "rule c did not conclude that ...", or "rule c did not select ...".
  For instance, for `a:0.5 ; b:0.5. b:0.6.`, "a is false
  because rule c1 concluded that b" (both a and b can be true), but for
  `d:0.7. d:0.2. a :- d.`, "a is false because d is false". If one of these
  literals already implies the label, the other ones are omitted. This is
  checked with the choice expressions of the proofs of h_iθ and of the body
  of cθ (see `nl_groups/5` in `src/slpdnf.pl`). If their SLPDNF-trees are not
  complete, these readings are not used and the conditions of c are not
  stated.
* The sentences represent exactly the worlds of each proof (cf. Proposition
  4.7 of the paper) before omitting any item, i.e., the items ¬_c a mentioned
  above and the predicates hidden with `%!hide`. An explanation with hidden
  predicates may thus hold in more worlds than the proof.
* If a proof uses a clause c and there is another clause with the same ground
  head and body, both proofs look the same, so the clause is also shown:
  "a (rule c1)".
* The `none`
  alternative has no annotation: it is read as the negations of the other
  heads of the clause.
* Atoms without annotations are printed as they are.

With `examples/covid_ann.pl`, `explain_nl(covid(p1))` prints:

```
Explanation 2 (probability 0.147168):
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
```

### Syntax of programs

Probabilistic clauses can be written using either LPAD syntax (`h:p`) or
ProbLog syntax (`p::h`), which can be mixed in the same program. Both are valid
Prolog syntax (xPLP declares the operator `::`):

```
covid(X):0.4 ; flu(X):0.3 :- contact(X,Y), covid(Y), \+ protected(X).
0.8::vaccinated(X) :- person(X). % ProbLog syntax
heads:0.5.                       % probabilistic fact (or 0.5::heads.)
protected(X) :- ffp2(X).         % normal clause
```

* Probabilistic clauses are labeled c1, c2, ... in order of appearance. The web
  interface shows these labels next to the clauses once the program is loaded.
* If the probabilities of a clause add up to less than 1, an extra
  alternative (`none` in the paper) is added as the last one: for c1 above,
  (c1,θ,2) is the `none` alternative.
* A clause with a single head and probability 1 is a normal clause.
* ProbLog-specific constructs (`query/1` and `evidence/2` declarations,
  flexible probabilities, learnable parameters, ...) are not supported;
  `query/1` and `evidence/2` facts are read as ordinary facts.
* Negation is written `\+ A` (or `not(A)`). Predicates that are not defined
  in the program but are Prolog built-in or library predicates (`=`, `\=`,
  `is`, `<`, `member/2`, ...) are executed directly. Disjunctions and
  if-then-else are not allowed in clause bodies.
* An atomic choice (c_k,θ,i) is printed with θ given by the source names of
  the clause variables, e.g., `(c2,{X/p1,Y/p2},1)`.

### Correspondence with the paper

* **Choice expressions.** `top`, `bot`, `ac(K,Vals,I)` (the atomic choice
  (c_K,θ,i), where `Vals` are the values of the clause variables),
  `neg(E)`, `and(E1,E2)`, `or(E1,E2)`.
* **Simplification.** `simp(E) = render(nf(E))` exactly as in Definition 3.14
  (choice literals, choice terms and choice DNFs, with `⊓`, `neg` and `red`).
  A choice literal S is written as
  (c,θ,i) if S = {(c,θ,i)}, as ¬(c,θ,i) if S is the complement of
  {(c,θ,i)}, and as a disjunction otherwise. For clauses with two
  alternatives whose second alternative is `none`, {(c,θ,2)} is written as
  ¬(c,θ,1). This choice reproduces the labels of Figure 3.
* **SLPDNF steps.** Derived atoms are resolved as in SLDNF. Probabilistic
  atoms are resolved with each alternative of each probabilistic clause and
  C' = simp(C ∧ (c,θ,i)). Steps with C' = ⊥ are pruned (`tree/1` shows them).
  A ground negative literal ¬a builds the subsidiary tree for ⟨a,⊤⟩, with
  successful leaves C1,...,Cn, and gives C_a = simp(¬(C1 ∨ ... ∨ Cn)) and
  C' = simp(C ∧ C_a). When n = 0, C_a = ⊤. Subsidiary trees are computed once
  per atom and query.
* **Selection rule.** The leftmost literal that is positive or ground is
  selected, i.e., nonground negative literals are delayed. If only nonground
  negative literals remain, the derivation flounders.
* **Incomplete computations.** If a derivation flounders or reaches the
  maximum depth, some proofs may be missing. Then, a warning is printed and
  the probability of the query is not given (`prob/2` raises an error). If
  this happens in the subsidiary tree of a negative literal ¬a, an error is
  raised, since C_a would not be correct.
* **Lazy grounding.** An atomic choice must refer to a *ground* clause
  cθ ∈ G(P). The paper assumes that the program is grounded in a
  preprocessing stage (Section 3). As suggested in the paper, the
  implementation grounds lazily instead. If the clause instance is not ground
  after unifying the selected atom with its head (e.g., Y in c2 above), the
  atomic choice is kept as pending and is added to C as soon as it becomes
  ground (normally after a few more steps). Pending choices are never
  selected. Since ∧ is commutative (up to ∼), this only changes the step
  where the atomic choice is added. In Figure 3 it appears in the first
  step because the paper resolves with ground instances directly.
  For range-restricted programs, every pending choice eventually becomes
  ground in successful derivations. Otherwise, a derivation may flounder.
* **Explanations.** `expl(Q, K)` computes
  expl_P(Q) = mins(⋃ γ(C)) over the successful leaves. Here γ follows
  Definition 3.8, with duals = mins(hits(ol(K))) (Definitions 3.3 and 3.4).
  The hitting sets are generated keeping a partial set when it already hits
  the next set: like `hits` in the paper, this does not produce all the
  hitting sets, but it produces all the minimal ones.
* **Probabilities.** P(C) is computed from the choice DNF of C by Shannon
  expansion on the ground clauses. P(Q) = P(C1 ∨ ... ∨ Cn) for the
  successful leaves. By Theorem 4.3, this is the probability of trc(C)
  in trp(P), i.e., the same value computed with the transformation of
  Definition 4.2 (e.g., 0.147168 and 0.9147168 for the running example).
* **AND-trees.** `explain/1` follows Section 4: proofs are shown from
  highest to lowest probability, and only negative literals ¬a are
  labeled, with q(C_a). In q(C_a), a negated atomic choice ¬(c,θ,i) with
  h_iθ = a is written as ¬_c a ("clause c does not select a"). For example,
  the label of ¬vulnerable(p1) is ¬_c5 vulnerable(p1) ∨ young(p1). If c
  has variables that do not occur in h_i, several instances of c may have
  the head a, so the instance is also shown, e.g.,
  ¬_c2{X/p1,Y/p2} covid(p1). The same notation is used for any other atom h
  that occurs in the head of several ground clauses: ¬_c h for ¬(c,θ,i), and
  h_c ("clause c selects h") for (c,θ,i). It is also used if there is only one
  clause with head h but its body may be false, unless replacing the choice by
  "h is true" preserves the worlds of the label in its context. E.g., for
  `b:0.5. l:0.5 ; r:0.5 :- b. x:0.5. a :- l, x. a :- r, \+ x.`, the label of
  ¬a contains l_c2 ∧ ¬x: when b is false, clause c2 may select l, but l is
  false. If two proofs only differ in the
  clause used for a positive atom (same ground head and body), the clause is
  shown next to the atom. The
  `none` alternative is written as the conjunction of the negated heads of
  the clause, and its negation as their disjunction.

### Options

```
?- set_slpdnf_option(merge, true).    % red also merges terms (see below); default false
?- set_slpdnf_option(ascii, true).    % ASCII output (~, /\, \/); default false
?- set_slpdnf_option(max_depth, N).   % maximum derivation length; default 10000
?- set_slpdnf_option(label_form, F).  % duals, irredundant or cases; default cases
?- set_slpdnf_option(label_context, B). % default true
?- set_slpdnf_option(nl_chance, V).  % but, drop or keep (natural language, see above); default but
```

The last two options only affect how the labels C_a of negative literals
are presented in explanations (AND-trees, natural language, web interface);
the SLPDNF-trees, the choice expressions of the proofs and the
probabilities do not change. `label_form(duals)` shows C_a as computed
(all its minimal duals, i.e., all the prime implicants of the negation),
which may include terms that merge several cases, e.g., "there was a
burglary and rule c3 did not conclude that the alarm went off and rule c4
did not conclude that the alarm went off" (`examples/alarm.pl`), which does
not say whether there was an earthquake.
`label_form(irredundant)` removes the terms covered by the other ones;
`label_form(cases)` first splits on the ground clauses that occur with
different choice literals in C_a (the "context", e.g., whether there was a
burglary or an earthquake) and gives an irredundant cover in each case.
With `label_context(true)`, each label is first simplified relative to the
rest of the proof: C_a is replaced by some L with [[Ctx ∧ L]] = [[Ctx ∧ C_a]],
where Ctx is the conjunction of the other choices of the proof. For instance,
in the explanations of `calls(john), \+ calls(mary)` where the alarm went
off, mary did not call just "because rule c6 did not conclude that mary
called". The defaults are `cases` and `true`; `duals` and `false` give the
labels of the paper.

With `merge(true)`, `red` also replaces two choice terms that only differ
in the choice literal for one ground clause, t ∪ {S1} and t ∪ {S2}, by
t ∪ {S1 ∪ S2}.
This is not part of the paper's definition, but it preserves (S1) and (S2)
and gives simpler expressions. For example, (c,θ,1) ∨ (c,θ,2) becomes ⊤ for a
clause with two alternatives, and ¬(c,θ,3) for one with three.

### Tests

From the root of the repository:

```
$ swipl tests/run_tests.pl
```

* `api`: the JSON interface (loading, explanations, syntax errors with their
  position, warnings, limits).
* `nl`: the natural language explanations (Figure 4 (c), hidden
  predicates, ¬_c a, atoms with several clauses, the `none` alternative,
  fallbacks and wrong annotations).
* `selection`: nonground negative literals, floundering and the depth limit.
* `paper`: the probabilities and choice expressions of Examples 3.1, 3.6,
  3.16 and 3.17, the labels of Figure 3, expl_P(Q), equation (c2) of
  Section 4, the labels q(C_a) of the AND-trees in Section 4 (including
  ¬_c a), and the order of the explanations.
* `simp`: (S1), (S2) and ω_γ(C) = ⟦C⟧ (Lemmas 3.9 and 3.10) on 600 random
  choice expressions (with and without `merge`). Each expression is
  evaluated in every world.
* `worlds`: SLPDNF against the enumeration of all the possible worlds, for
  the examples and for 100 random acyclic programs (with and without
  `merge`). For each query, the test checks P(Q) and Theorem 3.18 world by
  world. Moreover, the labels and the alternatives of the natural language
  explanations are checked to preserve the choice expression of each proof,
  and the labels shown in the AND-trees and the sentences (before omitting
  any item) to be true exactly in the worlds of the proof (this is checked
  world by world, if there are at most 2000), for the examples and for 40
  random programs.

The tests with more random programs of Section 5 of the paper (1000 programs
for the comparison with the possible worlds, and 200 for the explanations)
are run with

```
$ swipl tests/random_tests.pl          # or: swipl tests/random_tests.pl N M
```

It takes about 15 minutes. In all these tests, only the queries with at most
20000 worlds (considering only the ground clauses that are relevant for the
query) are checked.

### Limitations

* The program should be sound (e.g., stratified) and SLPDNF-trees must be
  finite. A negative loop (an atom that depends negatively on itself) is
  reported as an error. Derivations longer than `max_depth` are cut (see
  "Incomplete computations" above).
* The heads of each ground clause should be pairwise different, as in the
  paper: otherwise, the probabilities are correct, but the explanations do not
  say which of the alternatives with the same head is selected. E.g.,
  `p(X):0.2 ; p(Y):0.3 :- edge(X,Y).` with `edge(a,a).` gives two proofs of
  `p(a)` with the same text.
* γ, `expl` and the probability computation are exponential in the worst
  case. They are fine for small examples.
* `brute.pl` only works for function-free programs with a small number of
  relevant ground clauses.

## Web interface (`web/`)

A single web page to load a program and see the explanations of a query in
natural language, as AND-trees, or as choice expressions. It is a thin layer on
top of the Prolog implementation: the page runs SWI-Prolog in the browser
(WebAssembly), loads the same files of `src/`, and calls the predicates of
`src/api.pl` (`api_load/2` and `api_explain/2`), which return JSON.

Nothing is computed on the server: programs and queries never leave the
browser. The server only serves static files.

| File | Contents |
|------|----------|
| `web/index.html`, `web/style.css` | The page. |
| `web/app.js` | Starts the Prolog engine, loads `src/*.pl`, and displays the results of the API. |
| `web/swipl/` | SWI-Prolog compiled to WebAssembly (`swipl-web.js`, `.wasm`, `.data`), from the npm package `swipl-wasm` 8.3.1 (SWI-Prolog 10.1.21), BSD-2 license (`LICENSE-swipl-wasm.txt`). |

The Prolog files are fetched from `../src/` (see `SRC_DIR` and `MODULES` in
`app.js`), and the examples from `../examples/` (see `EXAMPLES_DIR` and
`EXAMPLES`).

### Running it locally

The page must be served over HTTP (browsers do not allow WebAssembly and
`fetch` from `file://` URLs). From the root of the repository:

```
$ python3 -m http.server 8000
```

and open <http://localhost:8000/web/>. Changes in `src/*.pl` are picked up when
the page is reloaded.

### Deploying it

Copy the folders `web/`, `src/` and `examples/` side by side to the web server,
e.g.:

```
public_html/xplp/web/
public_html/xplp/src/
public_html/xplp/examples/
```

The page is then at `https://<server>/xplp/web/`. To use another layout, change
`SRC_DIR` and `EXAMPLES_DIR` in `app.js`. Only `api.pl`, `lpad.pl`, `choice.pl`,
`nlg.pl` and `slpdnf.pl` are needed from `src/`.

The server should send `.wasm` files with the MIME type `application/wasm`
(most servers already do; with Apache, add `AddType application/wasm .wasm`).

### Limits

Each request is limited to 10^8 inferences and derivations to 10000 steps
(`api_inference_limit/1` in `api.pl` and `max_depth` in `slpdnf.pl`); at most
100 explanations are shown. Computations run in the main thread of the
browser, so the page does not respond while a query is being explained.

### Updating the Prolog engine

```
$ npm install swipl-wasm@<version>
$ cp node_modules/swipl-wasm/dist/swipl/swipl-web.{js,wasm,data} web/swipl/
```

After changing `web/app.js` or `web/style.css`, increase the number `?v=N` in
`web/index.html`, so that browsers do not use old cached copies.

## Lean 4 formalization (`lean4/`)

The formalization covers the results of Section 3.2 of the paper, as well as
Theorems 3.18 and 4.3, Corollary 4.4 and Proposition 4.7. Atomic choices
are abstracted as the elements of a finite type `AC`, with a function
`key : AC → Key` that gives the ground clause cθ of an atomic choice (cθ,i). A
composite choice is a `Finset AC`, and a world is a composite choice with exactly
one atomic choice for each key (`World`). Each file starts with a comment that
relates its definitions and theorems to the paper.

| Paper | File (`lean4/XPLP/`) | Main declarations |
|---|---|---|
| Duals (Definition 3.2), hitting sets (Definition 3.3) and duals(K) = mins(hits(K̄)) (Definition 3.4): both definitions of duals are equivalent | `ExplanationsDuals.lean` | `IsMinimalDual`, `IsInHits`, `IsInMins`, `IsInDuals2`, `duals_eq_duals2` |
| Product ⊗ of sets of composite choices | `ChoiceAlgebra.lean` | `otimes`, `otimes_comm`, `otimes_assoc`, `otimes_union_left`, `otimes_union_right` |
| Worlds of a set of composite choices, Lemma 3.9 | `ChoiceAlgebra.lean` | `worldsOf`, `worldsOf_empty`, `worldsOf_top`, `worldsOf_union`, `worldsOf_otimes`, `worldsOf_duals2`, `worldsOf_mins` |
| Choice expressions (Definition 3.7) and γ (Definition 3.8) | `ChoiceAlgebra.lean` | `ChoiceExpr`, `sem` |
| ⟦C⟧ and Lemma 3.10 | `ChoiceAlgebra.lean` | `exprWorlds`, `exprWorlds_bot`, `exprWorlds_top`, `exprWorlds_atom`, `exprWorlds_neg`, `exprWorlds_conj`, `exprWorlds_disj` |
| Equivalence ∼ and Proposition 3.11 (congruence, Boolean algebra) | `ChoiceAlgebra.lean` | `ExprEquiv`, `ExprEquiv.neg`, `ExprEquiv.conj`, `ExprEquiv.disj`, the laws `assoc_disj`, …, `compl_conj`, `ChoiceQuot`, `ChoiceQuot.instBooleanAlgebra` |
| Proposition 3.12 (double negation, De Morgan's laws) | `ChoiceAlgebra.lean` | `double_neg`, `demorgan_disj`, `demorgan_conj` |
| Specification of the simplification function (Definition 3.13) | `Simplification.lean` | `IsSimplifier` |
| Concrete simplification function (Definition 3.14) | `Simplification.lean` | `alts`, `nfConj`, `negTerm`, `nfNeg`, `red`, `nf`, `simplify` |
| Proposition 3.15 | `Simplification.lean` | `simplify_sound` (S1), `simplify_detects_bot` (S2), `simplify_isSimplifier` |
| Soundness and completeness of SLPDNF-resolution (Theorem 3.18), for ground programs with the leftmost selection rule and a supported model of each world | `Soundness.lean` | `GProg`, `clausesW`, `Holds`, `IsSupported`, `Eval`, `PreservesWorlds`, `eval_worlds` (the invariant), `slpdnf_sound_complete` |
| Relation with SLDNF-resolution in each world (remark after Theorem 3.18) | `Soundness.lean` | `Succ`, `FFail`, `slpdnf_sldnf`, `slpdnf_decided`, `FiniteSLDNF`, `slpdnf_finite_sldnf`, `succ_iff_holds` |
| Correctness of the transformation trp/trc (Theorem 4.3) | `Transformation.lean` | `Corr`, `trpProg`, `mem_model`, `trc`, `holds_trc`, `probExpr`, `probQuery`, `trc_correct` |
| Probability of a query (Corollary 4.4), for ground programs | `Transformation.lean` | `queryProb`, `prob_query` |
| Simplification of the labels of negative literals (Proposition 4.7), for ground programs | `Labels.lean` | `Deriv`, `deriv_worlds`, `LabelStep`, `labelStep_worlds`, `labels_worlds` |
| Not in the paper: soundness of rewriting with simplification and DNF rules, at any position and modulo AC | `ChoiceAlgebra.lean` | `simp_sound`, `dnf_sound` |

In `Simplification.lean`, a choice term is represented by the set of atomic choices
it allows (see the comment at the beginning of the file). This only changes the
syntax of the computed choice expressions, not the represented worlds.

### Building

The Lean development is a Lake project that depends on Mathlib. All versions are
pinned: `lean-toolchain` fixes Lean 4.28.0, and `lake-manifest.json` fixes the
exact commit of Mathlib and of each of its dependencies.

1. Install [elan](https://github.com/leanprover/elan), the Lean version manager. It
   installs the Lean version given in `lean-toolchain` automatically.
2. Download the prebuilt Mathlib and build the project:

```
cd lean4
lake exe cache get
lake build
```

`lake exe cache get` downloads the precompiled Mathlib files (several GB on disk,
in `lean4/.lake/`); without it, `lake build` compiles Mathlib from source, which
takes hours.

## License

MIT (see `LICENSE`). The files in `web/swipl/` (SWI-Prolog compiled to
WebAssembly) are distributed under the BSD-2 license (see
`web/swipl/LICENSE-swipl-wasm.txt`).
