import XPLP.ChoiceAlgebra

/-!
# Simplification of choice expressions

SLPDNF-resolution simplifies the choice expressions it builds for two reasons:
(1) to detect as soon as possible that a choice expression represents no world, so
that the corresponding branch can be pruned, and (2) to keep choice expressions as
simple as possible, since they are used to produce explanations.

The correctness of SLPDNF-resolution only depends on two properties of the
simplification function `f` (`IsSimplifier`, Definition 3.13):

* (S1) `f c ∼ c` (it preserves the represented worlds), and
* (S2) if `c` represents no world, then `f c = ⊥` (inconsistency is detected).

We then give a concrete simplification function, `simplify` (Definition 3.14), and
prove that it satisfies (S1) and (S2) (Proposition 3.15, `simplify_isSimplifier`).
It works on *choice DNFs*: finite sets of *choice terms*, read as disjunctions. A
choice term is represented by the set of atomic choices it *allows*: a world
satisfies the choice term `t` iff all its atomic choices belong to `t`. In the
paper, a choice term is presented as a conjunction of choice literals
`S ⊆ alts(cθ)` (one per ground clause `cθ`); the set of allowed atomic choices is
the union of these `S`, plus all the alternatives of the ground clauses that do
not occur in the choice term.
With this representation,

* the conjunction of two choice terms is their intersection,
* a choice term is unsatisfiable iff it allows no alternative for some ground clause, and
* a choice term `t'` is subsumed by a choice term `t` (every world of `t'` is a world of `t`)
  if `t' ⊆ t`, so `red` keeps the maximal satisfiable terms (the dual of `mins`).
-/

open Finset Classical ExplanationsDuals

noncomputable section

namespace ChoiceAlgebra

variable {AC Key : Type*} [DecidableEq AC] [Fintype AC] [DecidableEq Key]

/-! ## The specification -/

/-- `f` is a **simplification function**: it preserves the worlds of every choice
expression (S1) and returns `⊥` for the choice expressions with no world (S2). -/
structure IsSimplifier (key : AC → Key) (f : ChoiceExpr AC → ChoiceExpr AC) : Prop where
  sound : ∀ c, ExprEquiv key (f c) c
  detects_bot : ∀ c, exprWorlds key c = ∅ → f c = .bot

/-- For a simplification function, `f c = ⊥` iff `c` represents no world. The
direction `→` only needs (S1): pruning a branch is always safe. -/
theorem IsSimplifier.eq_bot_iff {key : AC → Key} {f : ChoiceExpr AC → ChoiceExpr AC}
    (hf : IsSimplifier key f) (c : ChoiceExpr AC) :
    f c = .bot ↔ exprWorlds key c = ∅ := by
  constructor
  · intro h
    have hs := hf.sound c
    unfold ExprEquiv at hs
    rw [← hs, h, exprWorlds_bot]
  · exact hf.detects_bot c

/-! ## Normal forms -/

/-- The alternatives of the ground clause identified by `k`. -/
def alts (key : AC → Key) (k : Key) : Finset AC := univ.filter (fun a => key a = k)

omit [DecidableEq AC] in
lemma mem_alts {key : AC → Key} {k : Key} {a : AC} :
    a ∈ alts key k ↔ key a = k := by
  simp [alts]

/-- The worlds of a normal form (a set of terms read as a disjunction). -/
def nfWorlds (key : AC → Key) (T : Finset (Finset AC)) : Set (World key) :=
  {ω | ∃ t ∈ T, ω.1 ⊆ t}

omit [DecidableEq AC] [Fintype AC] [DecidableEq Key] in
@[simp] lemma mem_nfWorlds {key : AC → Key} {T : Finset (Finset AC)} {ω : World key} :
    ω ∈ nfWorlds key T ↔ ∃ t ∈ T, ω.1 ⊆ t := Iff.rfl

/-- Conjunction of normal forms. -/
def nfConj (T₁ T₂ : Finset (Finset AC)) : Finset (Finset AC) :=
  (T₁ ×ˢ T₂).image (fun p => p.1 ∩ p.2)

/-- Negation of a term `t`: for each atomic choice `a` not allowed by `t`, the term
that only allows, for the ground clause of `a`, the alternatives not allowed by `t`. -/
def negTerm (key : AC → Key) (t : Finset AC) : Finset (Finset AC) :=
  (univ.filter (fun a => a ∉ t)).image (fun a => univ \ (alts key (key a) ∩ t))

/-- Negation of a normal form: the conjunction of the negations of its terms. -/
def nfNeg (key : AC → Key) (T : Finset (Finset AC)) : Finset (Finset AC) :=
  T.toList.foldr (fun t acc => nfConj (negTerm key t) acc) {univ}

/-- A term is satisfiable if it allows some alternative of every ground clause. -/
def Sat (key : AC → Key) (t : Finset AC) : Prop := ∀ k : Key, ∃ a ∈ t, key a = k

/-- `red(T)`: removes the unsatisfiable terms and the terms subsumed by (i.e.,
strictly included in) another satisfiable term. -/
def red (key : AC → Key) (T : Finset (Finset AC)) : Finset (Finset AC) :=
  (T.filter (Sat key)).filter (fun t => ∀ t' ∈ T.filter (Sat key), ¬ t ⊂ t')

/-- Translation of a choice expression into a (reduced) normal form. -/
def nf (key : AC → Key) : ChoiceExpr AC → Finset (Finset AC)
  | .bot => ∅
  | .top => {univ}
  | .atom a => {univ \ atomCompl key a}
  | .neg c => red key (nfNeg key (nf key c))
  | .conj c₁ c₂ => red key (nfConj (nf key c₁) (nf key c₂))
  | .disj c₁ c₂ => red key (nf key c₁ ∪ nf key c₂)

/-- A term as a choice expression: the conjunction of `¬a` for every atomic choice
`a` not allowed by the term. -/
def termExpr (t : Finset AC) : ChoiceExpr AC :=
  ((univ \ t).toList).foldr (fun a e => ChoiceExpr.conj (ChoiceExpr.neg (ChoiceExpr.atom a)) e)
    (ChoiceExpr.top : ChoiceExpr AC)

/-- A normal form as a choice expression: the disjunction of its terms. -/
def nfExpr (T : Finset (Finset AC)) : ChoiceExpr AC :=
  T.toList.foldr (fun t e => ChoiceExpr.disj (termExpr t) e) (ChoiceExpr.bot : ChoiceExpr AC)

/-- The **simplification function**. -/
def simplify (key : AC → Key) (c : ChoiceExpr AC) : ChoiceExpr AC :=
  nfExpr (red key (nf key c))

/-! ## Correctness: (S1) -/

section Sound
variable (key : AC → Key)

omit [Fintype AC] [DecidableEq Key] in
theorem nfWorlds_union (T₁ T₂ : Finset (Finset AC)) :
    nfWorlds key (T₁ ∪ T₂) = nfWorlds key T₁ ∪ nfWorlds key T₂ := by
  ext ω
  simp only [mem_nfWorlds, Set.mem_union, Finset.mem_union]
  constructor
  · rintro ⟨t, ht | ht, hs⟩
    · exact Or.inl ⟨t, ht, hs⟩
    · exact Or.inr ⟨t, ht, hs⟩
  · rintro (⟨t, ht, hs⟩ | ⟨t, ht, hs⟩)
    · exact ⟨t, Or.inl ht, hs⟩
    · exact ⟨t, Or.inr ht, hs⟩

omit [Fintype AC] [DecidableEq Key] in
theorem nfWorlds_conj (T₁ T₂ : Finset (Finset AC)) :
    nfWorlds key (nfConj T₁ T₂) = nfWorlds key T₁ ∩ nfWorlds key T₂ := by
  ext ω
  simp only [mem_nfWorlds, Set.mem_inter_iff, nfConj, Finset.mem_image, Finset.mem_product]
  constructor
  · rintro ⟨t, ⟨⟨t₁, t₂⟩, ⟨h₁, h₂⟩, rfl⟩, hs⟩
    exact ⟨⟨t₁, h₁, (Finset.subset_inter_iff.mp hs).1⟩, ⟨t₂, h₂, (Finset.subset_inter_iff.mp hs).2⟩⟩
  · rintro ⟨⟨t₁, h₁, s₁⟩, ⟨t₂, h₂, s₂⟩⟩
    exact ⟨t₁ ∩ t₂, ⟨⟨t₁, t₂⟩, ⟨h₁, h₂⟩, rfl⟩, Finset.subset_inter s₁ s₂⟩

/-- A world satisfies the negation of a term iff it does not satisfy the term. -/
theorem covers_negTerm (t : Finset AC) (ω : World key) :
    (∃ t' ∈ negTerm key t, ω.1 ⊆ t') ↔ ¬ ω.1 ⊆ t := by
  constructor
  · rintro ⟨t', ht', hsub⟩ hωt
    simp only [negTerm, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at ht'
    obtain ⟨a, _, rfl⟩ := ht'
    obtain ⟨b, hb, hkb⟩ := ω.2.2 (key a)
    have hb' := hsub hb
    rw [Finset.mem_sdiff] at hb'
    exact hb'.2 (Finset.mem_inter.mpr ⟨mem_alts.mpr hkb, hωt hb⟩)
  · intro hnot
    obtain ⟨a, haω, hat⟩ := Finset.not_subset.mp hnot
    refine ⟨univ \ (alts key (key a) ∩ t), ?_, ?_⟩
    · simp only [negTerm, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨a, hat, rfl⟩
    · intro b hb
      rw [Finset.mem_sdiff]
      refine ⟨Finset.mem_univ _, fun hbt => ?_⟩
      rw [Finset.mem_inter, mem_alts] at hbt
      have hba : b = a := ω.2.1 b hb a haω hbt.1
      exact hat (hba ▸ hbt.2)

theorem nfWorlds_foldr_neg (L : List (Finset AC)) :
    nfWorlds key (L.foldr (fun t acc => nfConj (negTerm key t) acc) {univ}) =
      {ω | ∀ t ∈ L, ¬ ω.1 ⊆ t} := by
  induction L with
  | nil => ext ω; simp
  | cons t L ih =>
      rw [List.foldr_cons, nfWorlds_conj, ih]
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_setOf_eq, List.mem_cons, forall_eq_or_imp]
      rw [← covers_negTerm key t ω]
      rfl

theorem nfWorlds_neg (T : Finset (Finset AC)) :
    nfWorlds key (nfNeg key T) = (nfWorlds key T)ᶜ := by
  unfold nfNeg
  rw [nfWorlds_foldr_neg]
  ext ω
  simp [Finset.mem_toList]

omit [DecidableEq Key] in
/-- `red` does not change the represented worlds. -/
theorem nfWorlds_red (T : Finset (Finset AC)) : nfWorlds key (red key T) = nfWorlds key T := by
  ext ω
  simp only [mem_nfWorlds]
  constructor
  · rintro ⟨t, ht, hs⟩
    exact ⟨t, (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1, hs⟩
  · rintro ⟨t, ht, hs⟩
    have hsat : Sat key t := fun k => by
      obtain ⟨a, ha, hka⟩ := ω.2.2 k
      exact ⟨a, hs ha, hka⟩
    have hwf : WellFounded (fun A B : Finset AC => B ⊂ A) := wellFounded_gt
    obtain ⟨t₀, ⟨ht₀T, ht₀sat, htt₀⟩, hmax⟩ :=
      hwf.has_min {t' : Finset AC | t' ∈ T ∧ Sat key t' ∧ t ⊆ t'}
        ⟨t, ht, hsat, Finset.Subset.refl _⟩
    refine ⟨t₀, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨ht₀T, ht₀sat⟩, ?_⟩,
      hs.trans htt₀⟩
    intro t' ht' hlt
    exact hmax t' ⟨(Finset.mem_filter.mp ht').1, (Finset.mem_filter.mp ht').2,
      htt₀.trans hlt.subset⟩ hlt

theorem nf_correct (c : ChoiceExpr AC) : nfWorlds key (nf key c) = exprWorlds key c := by
  induction c with
  | bot => ext ω; simp [nf]
  | top => ext ω; simp [nf]
  | atom a =>
      ext ω
      simp only [nf, mem_nfWorlds, Finset.mem_singleton, exists_eq_left, exprWorlds_atom,
        Set.mem_setOf_eq]
      constructor
      · intro hs
        obtain ⟨b, hb, hkb⟩ := ω.2.2 (key a)
        by_contra hna
        have hne : b ≠ a := fun h => hna (h ▸ hb)
        have := hs hb
        simp [atomCompl, hkb, hne] at this
      · intro ha b hb
        simp only [atomCompl, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, true_and,
          not_and, not_not]
        intro hk
        exact ω.2.1 b hb a ha hk
  | neg c ih => rw [nf, nfWorlds_red, nfWorlds_neg, ih, exprWorlds_neg]
  | conj c₁ c₂ ih₁ ih₂ => rw [nf, nfWorlds_red, nfWorlds_conj, ih₁, ih₂, exprWorlds_conj]
  | disj c₁ c₂ ih₁ ih₂ => rw [nf, nfWorlds_red, nfWorlds_union, ih₁, ih₂, exprWorlds_disj]

theorem exprWorlds_foldr_termExpr (L : List AC) :
    exprWorlds key (L.foldr (fun a e => ChoiceExpr.conj (ChoiceExpr.neg (ChoiceExpr.atom a)) e)
      (ChoiceExpr.top : ChoiceExpr AC)) = {ω | ∀ a ∈ L, a ∉ ω.1} := by
  induction L with
  | nil => ext ω; simp
  | cons a L ih =>
      rw [List.foldr_cons, exprWorlds_conj, exprWorlds_neg, exprWorlds_atom, ih]
      ext ω
      simp [List.mem_cons, forall_eq_or_imp]

theorem exprWorlds_termExpr (t : Finset AC) :
    exprWorlds key (termExpr t) = {ω | ω.1 ⊆ t} := by
  unfold termExpr
  rw [exprWorlds_foldr_termExpr]
  ext ω
  simp only [Set.mem_setOf_eq, Finset.mem_toList, Finset.mem_sdiff, Finset.mem_univ, true_and]
  constructor
  · intro h a ha
    by_contra hat
    exact h a hat ha
  · intro h a hat ha
    exact hat (h ha)

theorem exprWorlds_nfExpr (T : Finset (Finset AC)) :
    exprWorlds key (nfExpr T) = nfWorlds key T := by
  unfold nfExpr
  have : ∀ L : List (Finset AC), exprWorlds key (L.foldr
      (fun t e => ChoiceExpr.disj (termExpr t) e) (ChoiceExpr.bot : ChoiceExpr AC)) =
      {ω | ∃ t ∈ L, ω.1 ⊆ t} := by
    intro L
    induction L with
    | nil => ext ω; simp
    | cons t L ih =>
        rw [List.foldr_cons, exprWorlds_disj, exprWorlds_termExpr, ih]
        ext ω
        simp [List.mem_cons]
  rw [this]
  ext ω
  simp [Finset.mem_toList]

/-- **(S1)**: `simplify` preserves the represented worlds. -/
theorem simplify_sound (c : ChoiceExpr AC) : ExprEquiv key (simplify key c) c := by
  unfold ExprEquiv simplify
  rw [exprWorlds_nfExpr, nfWorlds_red, nf_correct]

end Sound

/-! ## Correctness: (S2) -/

section Complete
variable (key : AC → Key) [Fintype Key]

omit [Fintype AC] [DecidableEq Key] in
/-- Every satisfiable term is satisfied by some world. -/
theorem exists_world_of_sat {t : Finset AC} (h : Sat key t) : ∃ ω : World key, ω.1 ⊆ t := by
  choose f hf using h
  refine ⟨⟨univ.image f, ?_, ?_⟩, ?_⟩
  · intro a₁ h₁ a₂ h₂ hk
    obtain ⟨k₁, -, rfl⟩ := Finset.mem_image.mp h₁
    obtain ⟨k₂, -, rfl⟩ := Finset.mem_image.mp h₂
    rw [(hf k₁).2, (hf k₂).2] at hk
    rw [hk]
  · intro k
    exact ⟨f k, Finset.mem_image_of_mem f (Finset.mem_univ k), (hf k).2⟩
  · intro a ha
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp ha
    exact (hf k).1

omit [DecidableEq Key] in
/-- After `red`, a normal form is empty iff it represents no world. -/
theorem red_eq_empty_iff (T : Finset (Finset AC)) :
    red key T = ∅ ↔ nfWorlds key T = ∅ := by
  constructor
  · intro h
    rw [← nfWorlds_red, h]
    ext ω; simp
  · intro h
    rw [Finset.eq_empty_iff_forall_notMem]
    intro t ht
    have hsat : Sat key t := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).2
    obtain ⟨ω, hω⟩ := exists_world_of_sat key hsat
    have : ω ∈ nfWorlds key (red key T) := ⟨t, ht, hω⟩
    rw [nfWorlds_red, h] at this
    exact this

omit [Fintype Key] in
theorem nfExpr_eq_bot_iff (T : Finset (Finset AC)) : nfExpr T = .bot ↔ T = ∅ := by
  unfold nfExpr
  rw [← Finset.toList_eq_nil]
  cases T.toList with
  | nil => simp
  | cons t L => simp

/-- **(S2)**: `simplify` returns `⊥` for every choice expression with no world. -/
theorem simplify_detects_bot (c : ChoiceExpr AC) (h : exprWorlds key c = ∅) :
    simplify key c = .bot := by
  unfold simplify
  rw [nfExpr_eq_bot_iff, red_eq_empty_iff, nf_correct]
  exact h

/-- `simplify` is a simplification function. -/
theorem simplify_isSimplifier : IsSimplifier key (simplify key) :=
  ⟨simplify_sound key, simplify_detects_bot key⟩

end Complete

end ChoiceAlgebra
