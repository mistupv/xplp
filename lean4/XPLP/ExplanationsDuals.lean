--import Mathlib
import Mathlib.Data.Finset.Union
import Mathlib.Data.Set.Finite.Basic

/-!
# Explaining Explanations in Probabilistic Logic Programming

Formalization of the main definitions and theorem from the paper by Germán Vidal,
showing that two definitions of "duals" for composite choices are equivalent:
`duals(K) = duals2(K)`. In the journal version, `duals(K)` (the set of minimal duals
of `K`) is Definition 3.2, and `duals2(K) = mins(hits(Kᶜ))` is Definition 3.4, with
hitting sets as in Definition 3.3.

## Setup

We abstract the structure of atomic choices: `AC` is a finite type of atomic choices,
and `key : AC → Key` extracts the "identity" part (corresponding to the `(l, σ)` pair
in the paper). Two atomic choices **conflict** if they share the same key but are
different elements (corresponding to having the same `(l, σ)` but different index `i`).

A **composite choice** is a `Finset AC`, and a **set of composite choices** is a
`Finset (Finset AC)`.
-/

open Finset Classical

noncomputable section

variable {AC Key : Type*} [DecidableEq AC] [Fintype AC] [DecidableEq Key]

namespace ExplanationsDuals

/-! ### Section 1 – Atomic Choices, Composite Choices -/

/-- A composite choice is **consistent** if no two distinct elements share the same key.

(Paper: "*consistent(κ)* if `(l,σ,i) ∈ κ` and `(l,σ,j) ∈ κ` implies `i = j`".) -/
def Consistent (key : AC → Key) (κ : Finset AC) : Prop :=
  ∀ a₁ ∈ κ, ∀ a₂ ∈ κ, key a₁ = key a₂ → a₁ = a₂

--Function key takes an atomic choice (l,σ,i) but ignores the
--structure. The only thing that matters is that each atomic choice
--is uniquely identified by a "key" (l,σ) and that when the
--keys of two atomic choices are the same, the must be identical
--(i.e., the third component, the index, must be the same)


omit [DecidableEq AC] [DecidableEq Key] in
/-- **Lemma (finiteness)**: given a clause label `l`, the set of possible atomic choices
of the form `(l, σ, i)` is finite.

In our abstract formulation this is immediate from the `[Fintype AC]` assumption;
the set of all atomic choices is `Finset.univ : Finset AC`. -/
theorem atomicChoices_finite : (↑(Finset.univ : Finset AC) : Set AC).Finite :=
  Finset.finite_toSet _

--the above theorem basically states that the set of atomic choices is always
--finite, which is true since we declared it as a Finset (sort of list), thus
--the need for coertion (the up arrow). The prove is immediate using a lemma
--from Mathlib that says exactly that: a Finset converted to a Set always
--gives rise to a finite set

/-! ### Complements -/

/-- The complement of an atomic choice `α`: all choices sharing `α`'s key but distinct
from `α`.

(Paper: "`αᶜ = {(l,σ,j) | j ∈ ℕ(l) ∧ i ≠ j}`" for `α = (l,σ,i)`.) -/
def atomCompl (key : AC → Key) (α : AC) : Finset AC :=
  univ.filter (fun β => key β = key α ∧ β ≠ α)
  --univ returns all the elements of AC (the domain of atomic choices),
  --and filter keeps those that satisfy the following boolean function
  --(like Haskell's filter over lists).

/-- The complement of a composite choice `κ`: union of complements of its elements.

(Paper: "`κᶜ = α₁ᶜ ∪ ⋯ ∪ αₙᶜ`".) -/
def ccCompl (key : AC → Key) (κ : Finset AC) : Finset AC :=
  κ.biUnion (atomCompl key)
  --biUnion (bounded indexed union) hace el equivalente a map + concat en Haskell
  --podrías escribir Finset.biUnion k (atomCompl key) que hace primero el
  --map (atomCompl key) k, y luego hace el concat de la lista de listas,
  --pero con k.biUnion nos ahorramos indicarle el tipo...

/-- `Kᶜ`: the family of complements, one for each composite choice in `K`.

(Paper: "`Kᶜ = {κ₁ᶜ, …, κₙᶜ}`".) -/
def kCompl (key : AC → Key) (K : Finset (Finset AC)) : Finset (Finset AC) :=
  K.image (ccCompl key)
  --image is basically Haskell's map; as before, we could write something
  --like Finset.image k (ccCompl key) pero lo de arriba es más compacto

/-! ### Duals – Original Definition -/

/-- `κ'` is a **dual** of `K` if for every `κ ∈ K`, there exist conflicting atomic
choices `α ∈ κ` and `β ∈ κ'` (same key, different element).

(Paper: "for all `κ ∈ K` there exists `(l,σ,i) ∈ κ` and `(l,σ,j) ∈ κ'` such that
`i ≠ j`".) -/
def IsDual (key : AC → Key) (κ' : Finset AC) (K : Finset (Finset AC)) : Prop :=
  ∀ κ ∈ K, ∃ α ∈ κ, ∃ β ∈ κ', key α = key β ∧ α ≠ β

/-- `κ'` is a **minimal dual** of `K`: consistent, dual, and no proper consistent
subset is also a dual.

(Paper: "duals(K) = the set of minimal duals of K".) -/
def IsMinimalDual (key : AC → Key) (κ' : Finset AC) (K : Finset (Finset AC)) : Prop :=
  Consistent key κ' ∧ IsDual key κ' K ∧
    ∀ κ'' : Finset AC, κ'' ⊂ κ' → ¬(Consistent key κ'' ∧ IsDual key κ'' K)

--IsMinimalDual computes a minimal dual for K, but not the set of all
--minimal duals... is this ok? Let's keep reading...

/-! ### Hitting Sets -/

/-- `H` is a **hitting set** of `S`: formed by picking one element from each set in `S`.
Uses a choice function on the subtype `{A // A ∈ S}` to avoid requiring `AC` to be
nonempty.

--notation {A // A ∈ S} basically represents "The type of all sets A, such that A
--is strictly a member of the collection S"

(Paper: "`hits(S) = {{a₁,…,aₙ} | a₁ ∈ A₁, …, aₙ ∈ Aₙ}`".) -/
def IsInHits (S : Finset (Finset AC)) (H : Finset AC) : Prop :=
  ∃ f : {A // A ∈ S} → AC, (∀ x, f x ∈ x.val) ∧ H = S.attach.image f
  --first thing, here it is considered that S is a set of composite choices;
  --besides that, some considerations: function "f : {A // A ∈ S} → AC" is
  --used to get one element from each set; this is guaranteed with
  --"(∀ x, f x ∈ x.val)", which can be read as "the item the function picked
  --must mathematically belong to the set it picked it from"; finally,
  --"H = S.attach.image f" is basically a "map f S", where attach is
  --needed for type conversion...

/-! ### mins and duals2 -/

/-- **mins**: keep elements of a collection that are consistent and have no proper subset
in the collection.

(Paper: "`mins(K) = {κ ∈ K | consistent(κ) ∧ κ' ⊄ κ for all κ' ∈ K}`".) -/
def IsInMins (key : AC → Key) (coll : Finset AC → Prop) (κ : Finset AC) : Prop :=
  coll κ ∧ Consistent key κ ∧ ∀ κ' : Finset AC, κ' ⊂ κ → ¬coll κ'
  --Note that this is a boolean property rather than a function
  --computing the set of mins

/-- **duals2(K)** `= mins(hits(Kᶜ))`.

(Paper: "`duals2(K) = mins(hits(Kᶜ))`".) -/
def IsInDuals2 (key : AC → Key) (κ' : Finset AC) (K : Finset (Finset AC)) : Prop :=
  IsInMins key (IsInHits (kCompl key K)) κ'
  --similarly to the previous case, duals2 is not a funcion that returns
  --the computed set of duals but a boolean function that checks if a
  --composite choice is a dual

/-! ### Helper Lemmas -/

omit [DecidableEq AC] [Fintype AC] [DecidableEq Key] in
/-- Consistency is preserved under taking subsets. -/
--lemma consistent_subset (key : AC → Key) {κ κ' : Finset AC}
--    (hcons : Consistent key κ') (hsub : κ ⊆ κ') : Consistent key κ :=
--  fun _ h₁ _ h₂ hk => hcons _ (hsub h₁) _ (hsub h₂) hk

--The version below (provided by Gemini) is equivalent but clearer:

lemma consistent_subset (key : AC → Key) {κ κ' : Finset AC}
    (hcons : Consistent key κ') (hsub : κ ⊆ κ') : Consistent key κ := by
  -- Unpack the goal into our local assumptions
  intro a₁ h₁ a₂ h₂ hk
  -- Apply the consistency rule of the larger set
  apply hcons
  -- The apply tactic splits our goal into three sub-goals:
  · exact hsub h₁ -- Prove a₁ ∈ κ' using the subset rule
  · exact hsub h₂ -- Prove a₂ ∈ κ' using the subset rule
  · exact hk      -- Prove their keys match (we already assumed this)

/-
Characterization of membership in `ccCompl`.
-/
lemma mem_ccCompl_iff (key : AC → Key) {β : AC} {κ : Finset AC} :
    β ∈ ccCompl key κ ↔ ∃ α ∈ κ, key β = key α ∧ β ≠ α := by
  simp +decide [ ccCompl, atomCompl ]
  --this result proves that an atomic choice β belongs to the complement
  --of an composite choice κ iff there exists an atomic choice α ∈ κ
  --such that they have the same key (l,σ) but a different index

/-
`IsDual` is equivalent to `κ'` intersecting every set in `kCompl`.
-/
lemma isDual_iff_inter (key : AC → Key) (κ' : Finset AC) (K : Finset (Finset AC)) :
    IsDual key κ' K ↔ ∀ S ∈ kCompl key K, (S ∩ κ').Nonempty := by
  constructor <;> intro h;
  · intro S hS
    obtain ⟨κ, hκK, rfl⟩ : ∃ κ ∈ K, S = ccCompl key κ := by
      unfold kCompl at hS; aesop;
    obtain ⟨ α, hα, β, hβ, hkey, hne ⟩ := h κ hκK;
    exact ⟨ β, Finset.mem_inter.mpr ⟨ mem_ccCompl_iff _ |>.2 ⟨ α, hα, hkey.symm, hne.symm ⟩, hβ ⟩ ⟩;
  · intro κ hκ;
    specialize h ( ccCompl key κ ) ( Finset.mem_image.mpr ⟨ κ, hκ, rfl ⟩ );
    grind +suggestions
    --This result proves that k' is a dual of K iff k' ∩ k ≠ ∅
    --for all k in Kᶜ. Interesting!

/-
Every hitting set of `Kᶜ` is a dual of `K`.
-/
lemma isInHits_isDual (key : AC → Key) {H : Finset AC} {K : Finset (Finset AC)}
    (h : IsInHits (kCompl key K) H) : IsDual key H K := by
  convert isDual_iff_inter key H K |>.2 _;
  obtain ⟨ f, hf1, hf2 ⟩ := h;
  intro S hS; use f ⟨ S, hS ⟩ ; aesop;
  --This result proves that every hitting set of Kᶜ is a dual of K,
  --not necessarily minimal (?)

/-
Every dual of `K` contains a hitting set of `Kᶜ` as a subset.
-/
lemma isDual_contains_hitting (key : AC → Key) {κ' : Finset AC} {K : Finset (Finset AC)}
    (hdual : IsDual key κ' K) : ∃ H, H ⊆ κ' ∧ IsInHits (kCompl key K) H := by
  -- By definition of `IsInHits`, we need to find a function `f : {A // A ∈ kCompl key K} → AC` such that `∀ x, f x ∈ x.val` and `κ' = (kCompl key K).attach.image f`.
  obtain ⟨f, hf⟩ : ∃ f : {A // A ∈ kCompl key K} → AC, (∀ x, f x ∈ x.val ∩ κ') := by
    have h_inter : ∀ x : {A // A ∈ kCompl key K}, ∃ y ∈ x.val ∩ κ', True := by
      simp +zetaDelta at *;
      exact fun S hS => by rcases isDual_iff_inter key κ' K |>.1 hdual S hS with ⟨ y, hy ⟩ ; exact ⟨ y, by aesop ⟩ ;
    exact ⟨ fun x => Classical.choose ( h_inter x ), fun x => Classical.choose_spec ( h_inter x ) |>.1 ⟩;
  exact ⟨ _, Finset.image_subset_iff.mpr fun x hx => Finset.mem_of_mem_inter_right ( hf x ), f, fun x => Finset.mem_of_mem_inter_left ( hf x ), rfl ⟩
  --This result states that every (not necessarily minimal) dual of K contains
  --a hitting set of Kᶜ as a subset


/-! ### Main Theorem -/

/-
**Main Theorem**: `duals(K) = duals2(K)`.

The original definition of minimal duals coincides with the operational
definition via hitting sets and minimization.

*Proof sketch*: The key observations are:
1. Consistency is downward-closed (subsets of consistent sets are consistent).
2. `IsDual key κ' K` holds iff `κ'` intersects every `κᶜ` in `Kᶜ`, which is equivalent
   to `κ'` containing some hitting set of `Kᶜ` (by `isDual_contains_hitting` and
   `isInHits_isDual`).
3. Therefore a minimal consistent dual must itself be a hitting set (if it properly
   contained a hitting set, that hitting set would be a smaller consistent dual).
4. And a consistent hitting set minimal in `hits(Kᶜ)` is a minimal consistent dual
   (any smaller consistent dual would contain a smaller hitting set).
-/
theorem duals_eq_duals2 (key : AC → Key) (κ' : Finset AC) (K : Finset (Finset AC)) :
    IsMinimalDual key κ' K ↔ IsInDuals2 key κ' K := by
  constructor <;> intro h;
  · obtain ⟨h_consistent, h_dual, h_min⟩ := h;
    obtain ⟨H, hH_sub, hH_hit⟩ : ∃ H, H ⊆ κ' ∧ IsInHits (kCompl key K) H := isDual_contains_hitting key h_dual;
    have hH_eq : H = κ' := by
      exact Classical.not_not.1 fun h => h_min H ( lt_of_le_of_ne hH_sub h ) ⟨ consistent_subset key h_consistent hH_sub, isInHits_isDual key hH_hit ⟩;
    exact ⟨ hH_eq ▸ hH_hit, h_consistent, fun κ'' hκ'' hκ''_hit => h_min κ'' hκ'' ⟨ consistent_subset key h_consistent hκ''.subset, isInHits_isDual key hκ''_hit ⟩ ⟩;
  · obtain ⟨ hκ', hcons, hmin ⟩ := h;
    refine' ⟨ hcons, _, _ ⟩;
    · grind +suggestions;
    · intro κ'' hκ'' h;
      obtain ⟨ H, hH₁, hH₂ ⟩ := isDual_contains_hitting key h.2;
      exact hmin H ( Finset.ssubset_of_subset_of_ssubset hH₁ hκ'' ) hH₂

end ExplanationsDuals
