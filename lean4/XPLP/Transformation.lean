import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import XPLP.Soundness

/-!
# Computing the probability of a derivation (Theorem 4.3)

The probability of a choice expression `C` (and, thus, of a successful
SLPDNF-derivation computing `C`, Definition 4.1) is the sum of the probabilities of
the worlds in `⟦C⟧`. Theorem 4.3 states that it is the probability of the query
`trc(C)` in the program `trp(P)` (Definition 4.2).

* `trp(P)` only contains probabilistic facts: one ground clause for each ground
  probabilistic clause of `P`, whose alternatives are the atoms `ch(c,θ,i)`. We
  represent its atomic choices by a type `AC'`, its ground clauses by a type `Key'`,
  and identify the atom `ch(c,θ,i)` with the atomic choice that selects it. The
  correspondence with the atomic choices and ground clauses of `P` (the bijection `φ`
  of the paper's proof) is given by `Corr`: a bijection `e : AC ≃ AC'` that maps the
  alternatives of each ground clause to the alternatives of the corresponding
  clause of `trp(P)`, and the probabilities `π'` of `trp(P)` satisfy
  `π' (e α) = π α`.
* `trpProg` is `trp(P)` as a ground program (`SLPDNF.GProg`), and the truth of an
  atom in a world of `trp(P)` is its success by SLDNF-resolution (`SLPDNF.Succ`);
  `mem_model` shows that the atoms true in a world are exactly its selected facts.
* `trc` maps choice expressions to queries (`Formula`), with the usual semantics
  (`holds`).
* Probabilities take values in any type with a commutative addition and a
  commutative multiplication (e.g., `ℝ`), and the probability of a world is the
  product of the probabilities of its atomic choices.

`trc_correct` is Theorem 4.3: `P_{trp(P)}(trc(C)) = ∑_{ω ∈ ⟦C⟧} P(ω)`, and
`prob_query` is Corollary 4.4. -/

open Finset Classical

namespace ChoiceAlgebra
namespace Transformation

open SLPDNF

variable {AC Key AC' Key' : Type*} [DecidableEq AC] [Fintype AC] [DecidableEq Key]
  [DecidableEq AC'] [Fintype AC'] [DecidableEq Key']

/-- Queries of `trp(P)`: `true`, `false`, atoms, negations, conjunctions and
disjunctions. -/
inductive Formula (Atom : Type*) where
  | tt : Formula Atom
  | ff : Formula Atom
  | atom : Atom → Formula Atom
  | neg : Formula Atom → Formula Atom
  | conj : Formula Atom → Formula Atom → Formula Atom
  | disj : Formula Atom → Formula Atom → Formula Atom

/-- `M ⊨ Q` for the set `M` of true atoms. -/
def holds {Atom : Type*} (M : Set Atom) : Formula Atom → Prop
  | .tt => True
  | .ff => False
  | .atom a => a ∈ M
  | .neg φ => ¬ holds M φ
  | .conj φ ψ => holds M φ ∧ holds M ψ
  | .disj φ ψ => holds M φ ∨ holds M ψ

/-- The correspondence between the atomic choices and ground clauses of `P` and those
of `trp(P)`: `e` maps the alternatives of each ground clause of `P` to the
alternatives of the corresponding clause of `trp(P)`. -/
structure Corr (key : AC → Key) (key' : AC' → Key') where
  e : AC ≃ AC'
  ek : Key ≃ Key'
  key_e : ∀ α, key' (e α) = ek (key α)

variable {key : AC → Key} {key' : AC' → Key'}

/-- The inverse correspondence. -/
def Corr.symm (cr : Corr key key') : Corr key' key where
  e := cr.e.symm
  ek := cr.ek.symm
  key_e α' := by
    have h := cr.key_e (cr.e.symm α')
    rw [Equiv.apply_symm_apply] at h
    rw [h, Equiv.symm_apply_apply]

/-- `trc(C)` (Definition 4.2). -/
def trc (cr : Corr key key') : ChoiceExpr AC → Formula AC'
  | .top => .tt
  | .bot => .ff
  | .atom α => .atom (cr.e α)
  | .neg c => .neg (trc cr c)
  | .conj c₁ c₂ => .conj (trc cr c₁) (trc cr c₂)
  | .disj c₁ c₂ => .disj (trc cr c₁) (trc cr c₂)

/-- `trp(P)` (Definition 4.2): a probabilistic fact for each atom `ch(c,θ,i)`, which we
identify with its atomic choice; there are no normal clauses. -/
noncomputable def trpProg : GProg AC' AC' Key' where
  normal := []
  head := some
  body := fun _ => []
  alts := Finset.univ.toList
  mem_alts α := Finset.mem_toList.2 (Finset.mem_univ α)

/-- The atoms that are true (succeed by SLDNF-resolution) in a world of `trp(P)`. -/
def model (w : World key') : Set AC' :=
  {a | Succ key' (trpProg : GProg AC' AC' Key') w [.pos a]}

omit [DecidableEq Key'] in
/-- The atoms true in a world of `trp(P)` are exactly its selected facts. -/
theorem mem_model (w : World key') (a : AC') : a ∈ model w ↔ a ∈ w.1 := by
  constructor
  · intro h
    change Succ key' (trpProg : GProg AC' AC' Key') w [.pos a] at h
    cases h with
    | pos hb _ =>
      rcases (mem_clausesW key' _ w a _).1 hb with ⟨cl, hcl, _⟩ | ⟨α, hα, hh, _⟩
      · simp [trpProg] at hcl
      · simp only [trpProg, Option.some.injEq] at hh
        exact hh ▸ hα
  · intro h
    change Succ key' (trpProg : GProg AC' AC' Key') w [.pos a]
    have hb : ([] : List (Lit AC')) ∈ clausesW key' (trpProg : GProg AC' AC' Key') w a :=
      (mem_clausesW key' _ w a _).2 (Or.inr ⟨a, h, rfl, rfl⟩)
    exact Succ.pos (Q := []) hb Succ.nil

/-- The world of `trp(P)` that corresponds to a world of `P`. -/
def mapW (cr : Corr key key') (w : World key) : World key' :=
  ⟨w.1.map cr.e.toEmbedding, by
    obtain ⟨hcons, hcov⟩ := w.2
    refine ⟨?_, ?_⟩
    · intro a₁ h₁ a₂ h₂ hk
      rw [Finset.mem_map_equiv] at h₁ h₂
      have hk' : cr.ek (key (cr.e.symm a₁)) = cr.ek (key (cr.e.symm a₂)) := by
        rw [← cr.key_e, ← cr.key_e, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        exact hk
      have := hcons _ h₁ _ h₂ (cr.ek.injective hk')
      simpa using congrArg cr.e this
    · intro k'
      obtain ⟨a, ha, hka⟩ := hcov (cr.ek.symm k')
      refine ⟨cr.e a, Finset.mem_map_of_mem _ ha, ?_⟩
      rw [cr.key_e, hka, Equiv.apply_symm_apply]⟩

omit [DecidableEq AC] [Fintype AC] [DecidableEq Key] [DecidableEq AC'] [Fintype AC']
  [DecidableEq Key'] in
theorem mapW_symm (cr : Corr key key') (w : World key) :
    mapW cr.symm (mapW cr w) = w := by
  apply Subtype.ext
  ext a
  simp [mapW, Corr.symm, Finset.mem_map_equiv]

omit [DecidableEq AC] [Fintype AC] [DecidableEq Key] [DecidableEq AC'] [Fintype AC']
  [DecidableEq Key'] in
theorem mapW_symm' (cr : Corr key key') (w : World key') :
    mapW cr (mapW cr.symm w) = w := by
  apply Subtype.ext
  ext a
  simp [mapW, Corr.symm, Finset.mem_map_equiv]

omit [DecidableEq Key'] in
/-- `ω' ⊨ trc(C)` iff `ω ∈ ⟦C⟧`, where `ω'` is the world of `trp(P)` that corresponds
to `ω` (structural induction on `C`, as in the paper's proof). -/
theorem holds_trc (cr : Corr key key') (w : World key) (c : ChoiceExpr AC) :
    holds (model (mapW cr w)) (trc cr c) ↔ w ∈ exprWorlds key c := by
  induction c with
  | bot => simp [holds, trc]
  | top => simp [holds, trc]
  | atom α =>
    simp only [holds, trc, mem_model, mapW, Finset.mem_map_equiv, Equiv.symm_apply_apply,
      exprWorlds_atom, Set.mem_setOf_eq]
  | neg c ih => simp [holds, trc, ih]
  | conj c₁ c₂ ih₁ ih₂ => simp [holds, trc, ih₁, ih₂]
  | disj c₁ c₂ ih₁ ih₂ => simp [holds, trc, ih₁, ih₂]

variable {R : Type*} [AddCommMonoid R] [CommMonoid R]

/-- The probability of a world: the product of the probabilities of its atomic
choices. -/
def worldProb (π : AC → R) (w : World key) : R :=
  ∏ α ∈ w.1, π α

/-- The probability of a choice expression (Definition 4.1 for the choice expression
computed by a successful derivation): `∑_{ω ∈ ⟦C⟧} P(ω)`. -/
noncomputable def probExpr (key : AC → Key) (π : AC → R) (c : ChoiceExpr AC) : R :=
  ∑ w ∈ Finset.univ.filter (fun w : World key => w ∈ exprWorlds key c), worldProb π w

/-- The probability of a query in `trp(P)`: the sum of the probabilities of the worlds
of `trp(P)` where it is true. -/
noncomputable def probQuery (key' : AC' → Key') (π' : AC' → R) (q : Formula AC') : R :=
  ∑ w ∈ Finset.univ.filter (fun w : World key' => holds (model w) q), worldProb π' w

omit [DecidableEq AC] [Fintype AC] [DecidableEq Key] [DecidableEq AC'] [Fintype AC']
  [DecidableEq Key'] [AddCommMonoid R] in
theorem worldProb_mapW (cr : Corr key key') {π : AC → R} {π' : AC' → R}
    (hπ : ∀ α, π' (cr.e α) = π α) (w : World key) :
    worldProb π' (mapW cr w) = worldProb π w := by
  simp only [worldProb, mapW, Finset.prod_map, Equiv.coe_toEmbedding, hπ]

omit [DecidableEq Key'] in
/-- **Theorem 4.3**: `P_{trp(P)}(trc(C)) = ∑_{ω ∈ ⟦C⟧} P(ω)`. -/
theorem trc_correct (cr : Corr key key') {π : AC → R} {π' : AC' → R}
    (hπ : ∀ α, π' (cr.e α) = π α) (c : ChoiceExpr AC) :
    probQuery key' π' (trc cr c) = probExpr key π c := by
  symm
  unfold probExpr probQuery
  refine Finset.sum_nbij' (mapW cr) (mapW cr.symm) ?_ ?_ ?_ ?_ ?_
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    exact (holds_trc cr w c).2 hw
  · intro w' hw'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw' ⊢
    rw [← holds_trc cr, mapW_symm']
    exact hw'
  · intro w _
    exact mapW_symm cr w
  · intro w' _
    exact mapW_symm' cr w'
  · intro w _
    exact (worldProb_mapW cr hπ w).symm

/-! ### The probability of a query (Corollary 4.4) -/

section Query

variable {Atom AC Key AC' Key' : Type*}
variable [DecidableEq Atom]
variable [DecidableEq AC] [Fintype AC] [DecidableEq Key] [DecidableEq AC'] [Fintype AC']
variable {key : AC → Key} {key' : AC' → Key'}
variable {R : Type*} [AddCommMonoid R] [CommMonoid R]

open scoped Classical in
/-- The probability of a query `Q` in a program `P`: the sum of the probabilities of the
worlds `w` where `Q` is true, i.e., where it is true in the model `M w` of `w`. -/
noncomputable def queryProb (key : AC → Key) (M : World key → Set Atom) (π : AC → R)
    (Q : List (Lit Atom)) : R :=
  ∑ w ∈ Finset.univ.filter (fun w : World key => Holds (M w) Q), worldProb π w

/-- **Corollary 4.4**: if the SLPDNF-tree for `Q` is finite and computes the choice
expressions `E = [C₁, …, Cₙ]` in its successful leaves, then
`P(Q) = ∑_{ω ∈ ⟦C₁ ∨ … ∨ Cₙ⟧} P(ω) = P_{trp(P)}(trc(C₁ ∨ … ∨ Cₙ))`. -/
theorem prob_query {P : GProg Atom AC Key} {simp : ChoiceExpr AC → ChoiceExpr AC}
    (hs : PreservesWorlds key simp) {M : World key → Set Atom}
    (hM : ∀ w, IsSupported key P w (M w)) {Q : List (Lit Atom)} {E : List (ChoiceExpr AC)}
    (h : Eval key P simp Q .top E) (cr : Corr key key') {π : AC → R} {π' : AC' → R}
    (hπ : ∀ α, π' (cr.e α) = π α) :
    queryProb key M π Q = probExpr key π (orList E) ∧
      queryProb key M π Q = probQuery key' π' (trc cr (orList E)) := by
  have h1 : queryProb key M π Q = probExpr key π (orList E) := by
    have h0 : Finset.univ.filter (fun w : World key => Holds (M w) Q) =
        Finset.univ.filter (fun w : World key => w ∈ exprWorlds key (orList E)) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [mem_exprWorlds_orList, eval_worlds hs (hM w) h]
      simp
    unfold queryProb probExpr
    rw [h0]
  exact ⟨h1, h1.trans (trc_correct cr hπ (orList E)).symm⟩

end Query

end Transformation
end ChoiceAlgebra
