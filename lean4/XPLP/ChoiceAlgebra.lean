import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Powerset
import Mathlib.Logic.Relation
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.BooleanAlgebra.Set
import Mathlib.Tactic.Cases
import XPLP.ExplanationsDuals

/-!
# An Algebra of Choice Expressions — world semantics

Formalization of Section 3.2 ("An Algebra of Choice Expressions") of
G. Vidal, *Explaining Explanations in Probabilistic Logic Programming*,
following the structure of the journal version.

Instead of proving each Boolean-algebra law separately on sets of composite
choices, everything is reduced to the **set of worlds** that a set of
composite choices covers, `worldsOf key K` (the paper's `ω_K`):

* (H1) `worldsOf_union`  : `ω_{K₁ ∪ K₂} = ω_{K₁} ∪ ω_{K₂}`   (Lemma 3.9 (2))
* (H2) `worldsOf_otimes` : `ω_{K₁ ⊗ K₂} = ω_{K₁} ∩ ω_{K₂}`   (Lemma 3.9 (3))
* (H3) `worldsOf_duals2` : `ω_{duals(K)} = (ω_K)ᶜ`   (Lemma 3.9 (4); Poole's Lemma 4.8, proved here)

together with `ω_∅ = ∅` and `ω_{{∅}} = all worlds` (Lemma 3.9 (1)). Hence the map
`C ↦ ω_{γ(C)}` (`exprWorlds`) sends `∨, ∧, ¬, ⊥, ⊤` to `∪, ∩, ᶜ, ∅, univ`.
Consequences:

* every law of Propositions 3.11 and 3.12 is a propositional tautology
  (`choice_tauto`);
* `∼` is a congruence, and the quotient `ChoiceQuot key` *is* a Boolean algebra
  (a Mathlib `BooleanAlgebra` instance), obtained by pulling back the Boolean
  algebra of sets of worlds along an injective map;
* `mins` never changes the represented worlds (`worldsOf_mins`, Lemma 3.9 (5)), so it is a
  representation optimization only;
* the simplification and DNF rules preserve the semantics when applied
  anywhere inside an expression and modulo associativity/commutativity.

The product `⊗` is the plain pairwise union (no `mins`), as in the paper.
-/

open Finset Classical ExplanationsDuals

noncomputable section

variable {AC Key : Type*} [DecidableEq AC] [Fintype AC] [DecidableEq Key]

namespace ChoiceAlgebra

/-! ## Products of sets of composite choices -/

/-- `K₁ ⊗ K₂ = {κ₁ ∪ κ₂ | κ₁ ∈ K₁, κ₂ ∈ K₂}` (no `mins`). -/
def otimes (K₁ K₂ : Finset (Finset AC)) : Finset (Finset AC) :=
  (K₁ ×ˢ K₂).image (fun p => p.1 ∪ p.2)

omit [Fintype AC] in
lemma mem_otimes_iff {K₁ K₂ : Finset (Finset AC)} {κ : Finset AC} :
    κ ∈ otimes K₁ K₂ ↔ ∃ κ₁ ∈ K₁, ∃ κ₂ ∈ K₂, κ = κ₁ ∪ κ₂ := by
  unfold otimes; aesop

/-! Exact algebraic identities of `⊗` and `∪` (no equivalence needed). -/

omit [Fintype AC] in
theorem otimes_comm (K₁ K₂ : Finset (Finset AC)) : otimes K₁ K₂ = otimes K₂ K₁ := by
  unfold otimes
  simp +decide [Finset.ext_iff, Finset.mem_image, Finset.mem_product]
  grind

omit [Fintype AC] in
theorem otimes_assoc (K₁ K₂ K₃ : Finset (Finset AC)) :
    otimes (otimes K₁ K₂) K₃ = otimes K₁ (otimes K₂ K₃) := by
  ext κ
  unfold otimes; simp +decide [Finset.mem_image, Finset.mem_product]
  grind

omit [Fintype AC] in
@[simp] theorem otimes_empty_left (K : Finset (Finset AC)) : otimes ∅ K = ∅ := by
  simp [otimes]

omit [Fintype AC] in
@[simp] theorem otimes_empty_right (K : Finset (Finset AC)) : otimes K ∅ = ∅ := by
  simp [otimes]

omit [Fintype AC] in
theorem otimes_singleton_empty_right (K : Finset (Finset AC)) : otimes K {∅} = K := by
  ext; simp [otimes]

omit [Fintype AC] in
theorem otimes_singleton_empty_left (K : Finset (Finset AC)) : otimes {∅} K = K := by
  ext; simp [otimes]

omit [Fintype AC] in
theorem otimes_union_right (K₁ K₂ K₃ : Finset (Finset AC)) :
    otimes K₁ (K₂ ∪ K₃) = otimes K₁ K₂ ∪ otimes K₁ K₃ := by
  simp +decide only [otimes, product_union, image_union]

omit [Fintype AC] in
theorem otimes_union_left (K₁ K₂ K₃ : Finset (Finset AC)) :
    otimes (K₁ ∪ K₂) K₃ = otimes K₁ K₃ ∪ otimes K₂ K₃ := by
  unfold otimes
  rw [← Finset.image_union, Finset.union_product]

/-! ## `duals` and `mins` as functions -/

/-- `duals(K) = mins(hits(K̄))`, computed as a `Finset` by filtering. -/
def computeDuals2 (key : AC → Key) (K : Finset (Finset AC)) : Finset (Finset AC) :=
  (Finset.univ : Finset (Finset AC)).filter (fun κ' => IsInDuals2 key κ' K)

lemma mem_computeDuals2_iff {key : AC → Key} {K : Finset (Finset AC)} {κ' : Finset AC} :
    κ' ∈ computeDuals2 key K ↔ IsInDuals2 key κ' K := by
  exact Finset.mem_filter.trans ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

/-- `mins(K)`: the consistent elements of `K` that have no proper subset in `K`. -/
def mins (key : AC → Key) (K : Finset (Finset AC)) : Finset (Finset AC) :=
  K.filter (fun κ => Consistent key κ ∧ ∀ κ' ∈ K, ¬ κ' ⊂ κ)

/-! ## Worlds and the worlds covered by a set of composite choices -/

/-- A **world** is a consistent composite choice with an atomic choice for every key. -/
def IsWorld (key : AC → Key) (ω : Finset AC) : Prop :=
  Consistent key ω ∧ ∀ k : Key, ∃ a ∈ ω, key a = k

/-- The type of worlds (the paper's `𝒲_𝒫`). -/
abbrev World (key : AC → Key) := {ω : Finset AC // IsWorld key ω}

/-- `ω_K`: the worlds that extend some composite choice of `K`. -/
def worldsOf (key : AC → Key) (K : Finset (Finset AC)) : Set (World key) :=
  {ω | ∃ κ ∈ K, κ ⊆ ω.1}

omit [DecidableEq AC] [Fintype AC] [DecidableEq Key] in
@[simp] lemma mem_worldsOf {key : AC → Key} {K : Finset (Finset AC)} {ω : World key} :
    ω ∈ worldsOf key K ↔ ∃ κ ∈ K, κ ⊆ ω.1 := Iff.rfl

/-- Two sets of composite choices are equivalent if they cover the same worlds. -/
def WorldSemEquiv (key : AC → Key) (K₁ K₂ : Finset (Finset AC)) : Prop :=
  worldsOf key K₁ = worldsOf key K₂

/-! ### (H1) and (H2): union and product -/

omit [Fintype AC] [DecidableEq Key] in
/-- **(H1)** `ω_{K₁ ∪ K₂} = ω_{K₁} ∪ ω_{K₂}`. -/
theorem worldsOf_union (key : AC → Key) (K₁ K₂ : Finset (Finset AC)) :
    worldsOf key (K₁ ∪ K₂) = worldsOf key K₁ ∪ worldsOf key K₂ := by
  ext ω
  simp only [mem_worldsOf, Set.mem_union, Finset.mem_union]
  constructor
  · rintro ⟨κ, hκ | hκ, hs⟩
    · exact Or.inl ⟨κ, hκ, hs⟩
    · exact Or.inr ⟨κ, hκ, hs⟩
  · rintro (⟨κ, hκ, hs⟩ | ⟨κ, hκ, hs⟩)
    · exact ⟨κ, Or.inl hκ, hs⟩
    · exact ⟨κ, Or.inr hκ, hs⟩

omit [Fintype AC] [DecidableEq Key] in
/-- **(H2)** `ω_{K₁ ⊗ K₂} = ω_{K₁} ∩ ω_{K₂}`. (No consistency argument is needed:
`κ₁ ∪ κ₂ ⊆ ω` iff `κ₁ ⊆ ω` and `κ₂ ⊆ ω`.) -/
theorem worldsOf_otimes (key : AC → Key) (K₁ K₂ : Finset (Finset AC)) :
    worldsOf key (otimes K₁ K₂) = worldsOf key K₁ ∩ worldsOf key K₂ := by
  ext ω
  simp only [mem_worldsOf, Set.mem_inter_iff]
  constructor
  · rintro ⟨κ, hκ, hs⟩
    obtain ⟨κ₁, h₁, κ₂, h₂, rfl⟩ := mem_otimes_iff.mp hκ
    exact ⟨⟨κ₁, h₁, Finset.Subset.trans Finset.subset_union_left hs⟩,
      ⟨κ₂, h₂, Finset.Subset.trans Finset.subset_union_right hs⟩⟩
  · rintro ⟨⟨κ₁, h₁, s₁⟩, ⟨κ₂, h₂, s₂⟩⟩
    exact ⟨κ₁ ∪ κ₂, mem_otimes_iff.mpr ⟨κ₁, h₁, κ₂, h₂, rfl⟩, Finset.union_subset s₁ s₂⟩

omit [DecidableEq AC] [Fintype AC] [DecidableEq Key] in
@[simp] theorem worldsOf_empty (key : AC → Key) :
    worldsOf key (∅ : Finset (Finset AC)) = ∅ := by
  ext ω; simp

omit [DecidableEq AC] [Fintype AC] [DecidableEq Key] in
@[simp] theorem worldsOf_top (key : AC → Key) :
    worldsOf key ({∅} : Finset (Finset AC)) = Set.univ := by
  ext ω; simp

/-! ### (H3): duals are complements (Lemma 3.9 (4); Poole's Lemma 4.8) -/

/-- **(H3)** `ω_{duals(K)} = (ω_K)ᶜ`: a world is covered by `duals(K)` iff it is not
covered by `K`. This is Lemma 4.8 of Poole (2000), proved from scratch. -/
theorem worldsOf_duals2 (key : AC → Key) (K : Finset (Finset AC)) :
    worldsOf key (computeDuals2 key K) = (worldsOf key K)ᶜ := by
  ext ω
  simp only [mem_worldsOf, Set.mem_compl_iff]
  constructor
  · -- a dual conflicts with every element of `K`, and worlds are consistent
    rintro ⟨d, hd, hdω⟩ ⟨κ, hκ, hκω⟩
    have hdual : IsDual key d K := isInHits_isDual key (mem_computeDuals2_iff.mp hd).1
    obtain ⟨α, hα, β, hβ, hkey, hne⟩ := hdual κ hκ
    exact hne (ω.2.1 α (hκω hα) β (hdω hβ) hkey)
  · intro hnot
    -- a world not covered by `K` is itself a dual of `K` ...
    have hdual : IsDual key ω.1 K := by
      intro κ hκ
      by_contra hcon
      push_neg at hcon
      apply hnot
      refine ⟨κ, hκ, fun α hα => ?_⟩
      obtain ⟨β, hβ, hkβ⟩ := ω.2.2 (key α)
      rw [hcon α hα β hβ hkβ.symm]
      exact hβ
    -- ... so it contains a hitting set of `K̄`, hence a ⊂-minimal one, which is consistent
    obtain ⟨H, hHω, hH⟩ := isDual_contains_hitting key hdual
    have hwf : WellFounded (fun H'' H' : Finset AC => H'' ⊂ H') := wellFounded_lt
    obtain ⟨H', ⟨hH'H, hH'⟩, hmin⟩ :=
      hwf.has_min {H'' : Finset AC | H'' ⊆ H ∧ IsInHits (kCompl key K) H''}
        ⟨H, Finset.Subset.refl _, hH⟩
    refine ⟨H', mem_computeDuals2_iff.mpr
      ⟨hH', consistent_subset key ω.2.1 (hH'H.trans hHω), ?_⟩, hH'H.trans hHω⟩
    intro κ' hκ' hhit
    exact hmin κ' ⟨hκ'.subset.trans hH'H, hhit⟩ hκ'

/-- Consequence of (H3): `duals` respects the equivalence (needed for the quotient). -/
theorem worldsOf_duals2_congr (key : AC → Key) {K K' : Finset (Finset AC)}
    (h : WorldSemEquiv key K K') :
    WorldSemEquiv key (computeDuals2 key K) (computeDuals2 key K') := by
  unfold WorldSemEquiv at *
  rw [worldsOf_duals2, worldsOf_duals2, h]

/-! ### `mins` does not change the represented worlds -/

omit [DecidableEq Key] in
theorem worldsOf_mins (key : AC → Key) (K : Finset (Finset AC)) :
    worldsOf key (mins key K) = worldsOf key K := by
  ext ω
  simp only [mem_worldsOf]
  constructor
  · rintro ⟨κ, hκ, hs⟩
    exact ⟨κ, (Finset.mem_filter.mp hκ).1, hs⟩
  · rintro ⟨κ, hκ, hs⟩
    have hwf : WellFounded (fun A B : Finset AC => A ⊂ B) := wellFounded_lt
    obtain ⟨κ₀, ⟨hκ₀K, hκ₀κ⟩, hmin⟩ :=
      hwf.has_min {κ'' : Finset AC | κ'' ∈ K ∧ κ'' ⊆ κ} ⟨κ, hκ, Finset.Subset.refl _⟩
    refine ⟨κ₀, Finset.mem_filter.mpr ⟨hκ₀K, consistent_subset key ω.2.1 (hκ₀κ.trans hs),
      fun κ' hκ' hlt => hmin κ' ⟨hκ', hlt.subset.trans hκ₀κ⟩ hlt⟩, hκ₀κ.trans hs⟩

/-! ### Every set of worlds is represented by some set of composite choices -/

omit [DecidableEq AC] [Fintype AC] [DecidableEq Key] in
lemma world_eq_of_subset {key : AC → Key} {ω ω' : World key} (h : ω'.1 ⊆ ω.1) : ω' = ω := by
  apply Subtype.ext
  apply Finset.Subset.antisymm h
  intro a ha
  obtain ⟨b, hb, hkb⟩ := ω'.2.2 (key a)
  have hba : b = a := ω.2.1 b (h hb) a ha hkb
  exact hba ▸ hb

omit [DecidableEq Key] in
theorem worldsOf_surjective (key : AC → Key) :
    Function.Surjective (worldsOf (AC := AC) key) := by
  intro S
  refine ⟨(Finset.univ.filter (fun ω : World key => ω ∈ S)).image Subtype.val, ?_⟩
  ext ω
  simp only [mem_worldsOf, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨κ, ⟨ω', hω'S, rfl⟩, hsub⟩
    exact (world_eq_of_subset hsub) ▸ hω'S
  · intro hω
    exact ⟨ω.1, ⟨ω, hω, rfl⟩, Finset.Subset.refl _⟩

/-! ### The laws at the level of sets of composite choices (one-liners) -/

theorem complement_or_top (key : AC → Key) (K : Finset (Finset AC)) :
    WorldSemEquiv key (K ∪ computeDuals2 key K) {∅} := by
  simp [WorldSemEquiv, worldsOf_union, worldsOf_duals2]

theorem complement_and_bot (key : AC → Key) (K : Finset (Finset AC)) :
    WorldSemEquiv key (otimes K (computeDuals2 key K)) ∅ := by
  simp [WorldSemEquiv, worldsOf_otimes, worldsOf_duals2]

theorem double_negation (key : AC → Key) (K : Finset (Finset AC)) :
    WorldSemEquiv key (computeDuals2 key (computeDuals2 key K)) K := by
  simp [WorldSemEquiv, worldsOf_duals2]

theorem demorgan_or (key : AC → Key) (K₁ K₂ : Finset (Finset AC)) :
    WorldSemEquiv key (computeDuals2 key (K₁ ∪ K₂))
      (otimes (computeDuals2 key K₁) (computeDuals2 key K₂)) := by
  simp [WorldSemEquiv, worldsOf_union, worldsOf_otimes, worldsOf_duals2, Set.compl_union]

theorem demorgan_and (key : AC → Key) (K₁ K₂ : Finset (Finset AC)) :
    WorldSemEquiv key (computeDuals2 key (otimes K₁ K₂))
      (computeDuals2 key K₁ ∪ computeDuals2 key K₂) := by
  simp [WorldSemEquiv, worldsOf_union, worldsOf_otimes, worldsOf_duals2, Set.compl_inter]

/-! ## Choice expressions -/

/-- Choice expressions (Definition 3.7). -/
inductive ChoiceExpr (AC : Type*) where
  | bot : ChoiceExpr AC
  | top : ChoiceExpr AC
  | atom : AC → ChoiceExpr AC
  | neg : ChoiceExpr AC → ChoiceExpr AC
  | conj : ChoiceExpr AC → ChoiceExpr AC → ChoiceExpr AC
  | disj : ChoiceExpr AC → ChoiceExpr AC → ChoiceExpr AC
  deriving DecidableEq, Inhabited

/-- `γ(C)`: the set of composite choices denoted by a choice expression (Definition 3.8). -/
def sem (key : AC → Key) : ChoiceExpr AC → Finset (Finset AC)
  | .bot => ∅
  | .top => {∅}
  | .atom a => {{a}}
  | .neg c => computeDuals2 key (sem key c)
  | .conj c₁ c₂ => otimes (sem key c₁) (sem key c₂)
  | .disj c₁ c₂ => sem key c₁ ∪ sem key c₂

theorem sem_neg (key : AC → Key) (c : ChoiceExpr AC) :
    sem key (.neg c) = computeDuals2 key (sem key c) := rfl

/-- `ω_{γ(C)}` (`⟦C⟧` in the paper): the worlds denoted by a choice expression.
The equations `exprWorlds_bot`, …, `exprWorlds_disj` below are Lemma 3.10. -/
def exprWorlds (key : AC → Key) (c : ChoiceExpr AC) : Set (World key) :=
  worldsOf key (sem key c)

section Homomorphism
variable (key : AC → Key)

@[simp] theorem exprWorlds_bot : exprWorlds key (ChoiceExpr.bot : ChoiceExpr AC) = ∅ := by
  simp [exprWorlds, sem]

@[simp] theorem exprWorlds_top : exprWorlds key (ChoiceExpr.top : ChoiceExpr AC) = Set.univ := by
  simp [exprWorlds, sem]

@[simp] theorem exprWorlds_atom (a : AC) :
    exprWorlds key (ChoiceExpr.atom a) = {ω | a ∈ ω.1} := by
  ext ω; simp [exprWorlds, sem]

@[simp] theorem exprWorlds_neg (c : ChoiceExpr AC) :
    exprWorlds key (ChoiceExpr.neg c) = (exprWorlds key c)ᶜ := by
  simp only [exprWorlds, sem]; exact worldsOf_duals2 key _

@[simp] theorem exprWorlds_conj (c₁ c₂ : ChoiceExpr AC) :
    exprWorlds key (ChoiceExpr.conj c₁ c₂) = exprWorlds key c₁ ∩ exprWorlds key c₂ := by
  simp only [exprWorlds, sem]; exact worldsOf_otimes key _ _

@[simp] theorem exprWorlds_disj (c₁ c₂ : ChoiceExpr AC) :
    exprWorlds key (ChoiceExpr.disj c₁ c₂) = exprWorlds key c₁ ∪ exprWorlds key c₂ := by
  simp only [exprWorlds, sem]; exact worldsOf_union key _ _

end Homomorphism

/-! ## The equivalence `∼` on choice expressions -/

/-- `C₁ ∼ C₂` iff `ω_{γ(C₁)} = ω_{γ(C₂)}`. -/
def ExprEquiv (key : AC → Key) (c₁ c₂ : ChoiceExpr AC) : Prop :=
  exprWorlds key c₁ = exprWorlds key c₂

namespace ExprEquiv
variable {key : AC → Key}

theorem refl (c : ChoiceExpr AC) : ExprEquiv key c c := rfl
theorem symm {c₁ c₂ : ChoiceExpr AC} (h : ExprEquiv key c₁ c₂) : ExprEquiv key c₂ c₁ :=
  Eq.symm h
theorem trans {c₁ c₂ c₃ : ChoiceExpr AC} (h₁ : ExprEquiv key c₁ c₂) (h₂ : ExprEquiv key c₂ c₃) :
    ExprEquiv key c₁ c₃ := Eq.trans h₁ h₂

/-! `∼` is a congruence. -/
theorem neg {c c' : ChoiceExpr AC} (h : ExprEquiv key c c') :
    ExprEquiv key (.neg c) (.neg c') := by
  unfold ExprEquiv at *; simp [h]
theorem conj {c₁ c₁' c₂ c₂' : ChoiceExpr AC} (h₁ : ExprEquiv key c₁ c₁')
    (h₂ : ExprEquiv key c₂ c₂') : ExprEquiv key (.conj c₁ c₂) (.conj c₁' c₂') := by
  unfold ExprEquiv at *; simp [h₁, h₂]
theorem disj {c₁ c₁' c₂ c₂' : ChoiceExpr AC} (h₁ : ExprEquiv key c₁ c₁')
    (h₂ : ExprEquiv key c₂ c₂') : ExprEquiv key (.disj c₁ c₂) (.disj c₁' c₂') := by
  unfold ExprEquiv at *; simp [h₁, h₂]

end ExprEquiv

/-- Reduce an equivalence of choice expressions to a propositional tautology. -/
macro "choice_tauto" : tactic =>
  `(tactic| (unfold ChoiceAlgebra.ExprEquiv; ext ω;
             simp only [ChoiceAlgebra.exprWorlds_disj, ChoiceAlgebra.exprWorlds_conj,
               ChoiceAlgebra.exprWorlds_neg, ChoiceAlgebra.exprWorlds_top,
               ChoiceAlgebra.exprWorlds_bot, Set.mem_union, Set.mem_inter_iff,
               Set.mem_compl_iff, Set.mem_univ, Set.mem_empty_iff_false];
             tauto))

/-! ## Propositions 3.11 and 3.12: the laws -/

section Laws
variable (key : AC → Key) (c c₁ c₂ c₃ : ChoiceExpr AC)

theorem assoc_disj : ExprEquiv key (.disj c₁ (.disj c₂ c₃)) (.disj (.disj c₁ c₂) c₃) := by
  choice_tauto
theorem assoc_conj : ExprEquiv key (.conj c₁ (.conj c₂ c₃)) (.conj (.conj c₁ c₂) c₃) := by
  choice_tauto
theorem comm_disj : ExprEquiv key (.disj c₁ c₂) (.disj c₂ c₁) := by choice_tauto
theorem comm_conj : ExprEquiv key (.conj c₁ c₂) (.conj c₂ c₁) := by choice_tauto
theorem absorb_disj : ExprEquiv key (.disj c₁ (.conj c₁ c₂)) c₁ := by choice_tauto
theorem absorb_conj : ExprEquiv key (.conj c₁ (.disj c₁ c₂)) c₁ := by choice_tauto
theorem ident_disj : ExprEquiv key (.disj c .bot) c := by choice_tauto
theorem ident_conj : ExprEquiv key (.conj c .top) c := by choice_tauto
theorem distrib_disj :
    ExprEquiv key (.disj c₁ (.conj c₂ c₃)) (.conj (.disj c₁ c₂) (.disj c₁ c₃)) := by
  choice_tauto
theorem distrib_conj :
    ExprEquiv key (.conj c₁ (.disj c₂ c₃)) (.disj (.conj c₁ c₂) (.conj c₁ c₃)) := by
  choice_tauto
theorem compl_disj : ExprEquiv key (.disj c (.neg c)) .top := by choice_tauto
theorem compl_conj : ExprEquiv key (.conj c (.neg c)) .bot := by choice_tauto
theorem double_neg : ExprEquiv key (.neg (.neg c)) c := by choice_tauto
theorem demorgan_disj : ExprEquiv key (.neg (.disj c₁ c₂)) (.conj (.neg c₁) (.neg c₂)) := by
  choice_tauto
theorem demorgan_conj : ExprEquiv key (.neg (.conj c₁ c₂)) (.disj (.neg c₁) (.neg c₂)) := by
  choice_tauto

end Laws

/-! ## The quotient is a Boolean algebra -/

/-- The setoid induced by `∼`. -/
def exprSetoid (key : AC → Key) : Setoid (ChoiceExpr AC) where
  r := ExprEquiv key
  iseqv := ⟨ExprEquiv.refl, ExprEquiv.symm, ExprEquiv.trans⟩

/-- `C̃`: choice expressions modulo `∼`. -/
abbrev ChoiceQuot (key : AC → Key) := Quotient (exprSetoid (AC := AC) key)

namespace ChoiceQuot
variable (key : AC → Key)

/-- The class of a choice expression. -/
def mk (c : ChoiceExpr AC) : ChoiceQuot key := Quotient.mk (exprSetoid key) c

/-- The worlds of a class (well defined since `∼` is the kernel of `exprWorlds`). -/
def toWorlds : ChoiceQuot key → Set (World key) :=
  Quotient.lift (s := exprSetoid key) (exprWorlds key) (fun _ _ h => h)

theorem toWorlds_mk (c : ChoiceExpr AC) : toWorlds key (mk key c) = exprWorlds key c := rfl

theorem toWorlds_injective : Function.Injective (toWorlds key) := by
  intro x y h
  induction x using Quotient.inductionOn
  induction y using Quotient.inductionOn
  exact Quotient.sound h

instance : Max (ChoiceQuot key) :=
  ⟨Quotient.map₂ (sa := exprSetoid key) (sb := exprSetoid key) (sc := exprSetoid key)
    ChoiceExpr.disj (fun _ _ h₁ _ _ h₂ => ExprEquiv.disj h₁ h₂)⟩
instance : Min (ChoiceQuot key) :=
  ⟨Quotient.map₂ (sa := exprSetoid key) (sb := exprSetoid key) (sc := exprSetoid key)
    ChoiceExpr.conj (fun _ _ h₁ _ _ h₂ => ExprEquiv.conj h₁ h₂)⟩
instance : Compl (ChoiceQuot key) :=
  ⟨Quotient.map (sa := exprSetoid key) (sb := exprSetoid key)
    ChoiceExpr.neg (fun _ _ h => ExprEquiv.neg h)⟩
instance : Top (ChoiceQuot key) := ⟨mk key .top⟩
instance : Bot (ChoiceQuot key) := ⟨mk key .bot⟩
instance : LE (ChoiceQuot key) := ⟨fun x y => toWorlds key x ≤ toWorlds key y⟩
instance : LT (ChoiceQuot key) := ⟨fun x y => toWorlds key x < toWorlds key y⟩
instance : SDiff (ChoiceQuot key) := ⟨fun x y => x ⊓ yᶜ⟩
instance : HImp (ChoiceQuot key) := ⟨fun x y => xᶜ ⊔ y⟩

/-! The operations on classes are those of choice expressions. -/
theorem mk_disj (c₁ c₂ : ChoiceExpr AC) : mk key (.disj c₁ c₂) = mk key c₁ ⊔ mk key c₂ := rfl
theorem mk_conj (c₁ c₂ : ChoiceExpr AC) : mk key (.conj c₁ c₂) = mk key c₁ ⊓ mk key c₂ := rfl
theorem mk_neg (c : ChoiceExpr AC) : mk key (.neg c) = (mk key c)ᶜ := rfl
theorem mk_top : mk key (ChoiceExpr.top : ChoiceExpr AC) = ⊤ := rfl
theorem mk_bot : mk key (ChoiceExpr.bot : ChoiceExpr AC) = ⊥ := rfl

theorem toWorlds_sup (x y : ChoiceQuot key) :
    toWorlds key (x ⊔ y) = toWorlds key x ⊔ toWorlds key y := by
  induction x using Quotient.inductionOn
  induction y using Quotient.inductionOn
  exact exprWorlds_disj key _ _

theorem toWorlds_inf (x y : ChoiceQuot key) :
    toWorlds key (x ⊓ y) = toWorlds key x ⊓ toWorlds key y := by
  induction x using Quotient.inductionOn
  induction y using Quotient.inductionOn
  exact exprWorlds_conj key _ _

theorem toWorlds_compl (x : ChoiceQuot key) : toWorlds key xᶜ = (toWorlds key x)ᶜ := by
  induction x using Quotient.inductionOn
  exact exprWorlds_neg key _

theorem toWorlds_top : toWorlds key (⊤ : ChoiceQuot key) = ⊤ := exprWorlds_top key
theorem toWorlds_bot : toWorlds key (⊥ : ChoiceQuot key) = ⊥ := exprWorlds_bot key

theorem toWorlds_sdiff (x y : ChoiceQuot key) :
    toWorlds key (x \ y) = toWorlds key x \ toWorlds key y := by
  change toWorlds key (x ⊓ yᶜ) = _
  rw [toWorlds_inf, toWorlds_compl]
  exact (Set.diff_eq _ _).symm

theorem toWorlds_himp (x y : ChoiceQuot key) :
    toWorlds key (x ⇨ y) = toWorlds key x ⇨ toWorlds key y := by
  change toWorlds key (xᶜ ⊔ y) = _
  rw [toWorlds_sup, toWorlds_compl, himp_eq, sup_comm]

/-- **Proposition 3.11**: `⟨C̃, ∧, ∨, ¬, ⊤, ⊥⟩` is a Boolean algebra. -/
instance instBooleanAlgebra : BooleanAlgebra (ChoiceQuot key) :=
  Function.Injective.booleanAlgebra (toWorlds key) (toWorlds_injective key) Iff.rfl Iff.rfl
    (toWorlds_sup key) (toWorlds_inf key) (toWorlds_top key) (toWorlds_bot key)
    (toWorlds_compl key) (toWorlds_sdiff key) (toWorlds_himp key)

end ChoiceQuot

/-! ## Rewriting: simplification and DNF rules -/

/-- One-step simplification (root position). -/
inductive SimpStep (key : AC → Key) : ChoiceExpr AC → ChoiceExpr AC → Prop where
  /-- `α₁ ∧ α₂ → ⊥` if `α₁ ∈ ᾱ₂` -/
  | confl_atoms {a₁ a₂ : AC} (hkey : key a₁ = key a₂) (hne : a₁ ≠ a₂) :
      SimpStep key (.conj (.atom a₁) (.atom a₂)) .bot
  /-- `α₁ ∧ ¬α₂ → α₁` if `α₁ ∈ ᾱ₂` -/
  | atom_neg_atom {a₁ a₂ : AC} (hkey : key a₁ = key a₂) (hne : a₁ ≠ a₂) :
      SimpStep key (.conj (.atom a₁) (.neg (.atom a₂))) (.atom a₁)
  | conj_neg (c : ChoiceExpr AC) : SimpStep key (.conj c (.neg c)) .bot
  | disj_neg (c : ChoiceExpr AC) : SimpStep key (.disj c (.neg c)) .top
  | conj_top (c : ChoiceExpr AC) : SimpStep key (.conj c .top) c
  | conj_bot (c : ChoiceExpr AC) : SimpStep key (.conj c .bot) .bot
  | disj_top (c : ChoiceExpr AC) : SimpStep key (.disj c .top) .top
  | disj_bot (c : ChoiceExpr AC) : SimpStep key (.disj c .bot) c
  | conj_idem (c : ChoiceExpr AC) : SimpStep key (.conj c c) c
  | absorb_or (c₁ c₂ : ChoiceExpr AC) : SimpStep key (.disj c₁ (.conj c₁ c₂)) c₁
  | absorb_and (c₁ c₂ : ChoiceExpr AC) : SimpStep key (.conj c₁ (.disj c₁ c₂)) c₁

/-- One-step DNF transformation (root position). -/
inductive DNFStep : ChoiceExpr AC → ChoiceExpr AC → Prop where
  | double_neg (c : ChoiceExpr AC) : DNFStep (.neg (.neg c)) c
  | demorgan_or (c₁ c₂ : ChoiceExpr AC) : DNFStep (.neg (.disj c₁ c₂)) (.conj (.neg c₁) (.neg c₂))
  | distrib_left (c₁ c₂ c₃ : ChoiceExpr AC) :
      DNFStep (.conj c₁ (.disj c₂ c₃)) (.disj (.conj c₁ c₂) (.conj c₁ c₃))
  | demorgan_and (c₁ c₂ : ChoiceExpr AC) : DNFStep (.neg (.conj c₁ c₂)) (.disj (.neg c₁) (.neg c₂))
  | distrib_right (c₁ c₂ c₃ : ChoiceExpr AC) :
      DNFStep (.conj (.disj c₁ c₂) c₃) (.disj (.conj c₁ c₃) (.conj c₂ c₃))

/-- Associativity and commutativity steps (rewriting "modulo AC"). -/
inductive ACStep : ChoiceExpr AC → ChoiceExpr AC → Prop where
  | conj_comm (c₁ c₂ : ChoiceExpr AC) : ACStep (.conj c₁ c₂) (.conj c₂ c₁)
  | disj_comm (c₁ c₂ : ChoiceExpr AC) : ACStep (.disj c₁ c₂) (.disj c₂ c₁)
  | conj_assoc (c₁ c₂ c₃ : ChoiceExpr AC) : ACStep (.conj (.conj c₁ c₂) c₃) (.conj c₁ (.conj c₂ c₃))
  | conj_assoc' (c₁ c₂ c₃ : ChoiceExpr AC) : ACStep (.conj c₁ (.conj c₂ c₃)) (.conj (.conj c₁ c₂) c₃)
  | disj_assoc (c₁ c₂ c₃ : ChoiceExpr AC) : ACStep (.disj (.disj c₁ c₂) c₃) (.disj c₁ (.disj c₂ c₃))
  | disj_assoc' (c₁ c₂ c₃ : ChoiceExpr AC) : ACStep (.disj c₁ (.disj c₂ c₃)) (.disj (.disj c₁ c₂) c₃)

/-- Closure of a relation under contexts: rewriting at any position. -/
inductive InCtx (R : ChoiceExpr AC → ChoiceExpr AC → Prop) :
    ChoiceExpr AC → ChoiceExpr AC → Prop where
  | root {c d : ChoiceExpr AC} : R c d → InCtx R c d
  | neg {c d : ChoiceExpr AC} : InCtx R c d → InCtx R (.neg c) (.neg d)
  | conjL {c d : ChoiceExpr AC} (e : ChoiceExpr AC) : InCtx R c d → InCtx R (.conj c e) (.conj d e)
  | conjR {c d : ChoiceExpr AC} (e : ChoiceExpr AC) : InCtx R c d → InCtx R (.conj e c) (.conj e d)
  | disjL {c d : ChoiceExpr AC} (e : ChoiceExpr AC) : InCtx R c d → InCtx R (.disj c e) (.disj d e)
  | disjR {c d : ChoiceExpr AC} (e : ChoiceExpr AC) : InCtx R c d → InCtx R (.disj e c) (.disj e d)

section Rewriting
variable {key : AC → Key}

theorem simpStep_sound {c d : ChoiceExpr AC} (h : SimpStep key c d) : ExprEquiv key c d := by
  cases h with
  | @confl_atoms a₁ a₂ hkey hne =>
      unfold ExprEquiv; ext ω
      simp only [exprWorlds_conj, exprWorlds_atom, exprWorlds_bot, Set.mem_inter_iff,
        Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro h₁ h₂
      exact hne (ω.2.1 _ h₁ _ h₂ hkey)
  | @atom_neg_atom a₁ a₂ hkey hne =>
      unfold ExprEquiv; ext ω
      simp only [exprWorlds_conj, exprWorlds_atom, exprWorlds_neg, Set.mem_inter_iff,
        Set.mem_setOf_eq, Set.mem_compl_iff, and_iff_left_iff_imp]
      intro h₁ h₂
      exact hne (ω.2.1 _ h₁ _ h₂ hkey)
  | conj_neg c => exact compl_conj key c
  | disj_neg c => exact compl_disj key c
  | conj_top c => exact ident_conj key _
  | conj_bot c => choice_tauto
  | disj_top c => choice_tauto
  | disj_bot c => exact ident_disj key _
  | conj_idem c => choice_tauto
  | absorb_or c₁ c₂ => exact absorb_disj key _ _
  | absorb_and c₁ c₂ => exact absorb_conj key _ _

theorem dnfStep_sound {c d : ChoiceExpr AC} (h : DNFStep c d) : ExprEquiv key c d := by
  cases h <;> choice_tauto

theorem acStep_sound {c d : ChoiceExpr AC} (h : ACStep c d) : ExprEquiv key c d := by
  cases h <;> choice_tauto

/-- If every root step of `R` preserves `∼`, so does rewriting at any position. -/
theorem inCtx_sound {R : ChoiceExpr AC → ChoiceExpr AC → Prop}
    (hR : ∀ {c d}, R c d → ExprEquiv key c d) {c d : ChoiceExpr AC} (h : InCtx R c d) :
    ExprEquiv key c d := by
  induction h with
  | root h => exact hR h
  | neg _ ih => exact ih.neg
  | conjL e _ ih => exact ih.conj (ExprEquiv.refl e)
  | conjR e _ ih => exact (ExprEquiv.refl e).conj ih
  | disjL e _ ih => exact ih.disj (ExprEquiv.refl e)
  | disjR e _ ih => exact (ExprEquiv.refl e).disj ih

/-- ... and so does any number of such steps. -/
theorem rewrite_sound {R : ChoiceExpr AC → ChoiceExpr AC → Prop}
    (hR : ∀ {c d}, R c d → ExprEquiv key c d) {c d : ChoiceExpr AC}
    (h : Relation.ReflTransGen (InCtx R) c d) : ExprEquiv key c d := by
  induction h with
  | refl => exact ExprEquiv.refl _
  | tail _ hstep ih => exact ih.trans (inCtx_sound hR hstep)

/-- Simplification, at any position and modulo AC, preserves the semantics. -/
theorem simp_sound {c d : ChoiceExpr AC}
    (h : Relation.ReflTransGen (InCtx (fun c d => SimpStep key c d ∨ ACStep c d)) c d) :
    ExprEquiv key c d :=
  rewrite_sound (fun h' => h'.elim simpStep_sound acStep_sound) h

/-- The DNF transformation, at any position and modulo AC, preserves the semantics. -/
theorem dnf_sound {c d : ChoiceExpr AC}
    (h : Relation.ReflTransGen (InCtx (fun c d => DNFStep c d ∨ ACStep c d)) c d) :
    ExprEquiv key c d :=
  rewrite_sound (fun h' => h'.elim dnfStep_sound acStep_sound) h

end Rewriting

end ChoiceAlgebra
