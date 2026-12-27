import XPLP.Soundness

/-!
# Simplifying the labels of negative literals (Proposition 4.7)

The choice expression of a successful SLPDNF-derivation is equivalent to the
conjunction of the atomic choices of its positive steps and the labels
`C_a = simp (¬(C₁ ∨ … ∨ Cₙ))` of its negative literals (`deriv_worlds`, where `Deriv` is a
single SLPDNF-derivation, as opposed to `Eval`, which represents a complete tree).

In Section 4 of the paper, these labels are replaced by simpler ones before showing the
proof to the user. A label is a disjunction of terms, and it is simplified relative to its
context `ctx`: the conjunction of the atomic choices of the positive steps and the
(current) labels of the other negative literals. We consider the three steps of Section 4
(`LabelStep`), where `L` is the label to be simplified and the list of disjuncts
initially contains the terms of `L`:

* `replace`: a disjunct `t` is replaced by some `r` that implies `L` in the context, if
  the worlds of `t` are still represented. E.g., `r` is obtained by removing some choice
  literals of `t`, or by reading a choice literal `(c,θ,i)` as "`hᵢθ` is true", i.e., as
  the choice expression of the proofs of `hᵢθ`;
* `remove`: a disjunct `t` is removed if its worlds are represented by the other ones (in
  particular, if it is inconsistent with the context);
* `split`: a disjunct `t` is replaced by `t ∧ S₁`, …, `t ∧ Sₖ`, where every world belongs
  to some `Sᵢ` (e.g., case analysis on the alternatives of a ground clause, or on whether
  its body is true).

`labels_worlds` proves that the worlds represented by the choice expression of the
derivation do not change if its labels are simplified one after the other (Proposition 4.7).
-/

namespace ChoiceAlgebra
namespace SLPDNF

variable {Atom AC Key : Type*} [DecidableEq Atom] [DecidableEq AC] [Fintype AC] [DecidableEq Key]
variable {key : AC → Key} {P : GProg Atom AC Key} {simp : ChoiceExpr AC → ChoiceExpr AC}

/-- `C₁ ∧ … ∧ Cₙ` (`⊤` if `n = 0`). -/
def andList : List (ChoiceExpr AC) → ChoiceExpr AC
  | [] => .top
  | C :: Cs => .conj C (andList Cs)

omit [DecidableEq Atom] in
theorem mem_exprWorlds_andList (Cs : List (ChoiceExpr AC)) (w : World key) :
    w ∈ exprWorlds key (andList Cs) ↔ ∀ C ∈ Cs, w ∈ exprWorlds key C := by
  induction Cs with
  | nil => simp [andList]
  | cons C Cs ih => simp [andList, ih]

/-! ## Derivations -/

/-- `Deriv key P simp Q C Ds C'`: there is a successful SLPDNF-derivation from the node
`⟨Q, C⟩` that computes the choice expression `C'`, where `Ds` contains the atomic choices of
its positive steps and the labels of its negative literals. -/
inductive Deriv (key : AC → Key) (P : GProg Atom AC Key)
    (simp : ChoiceExpr AC → ChoiceExpr AC) :
    List (Lit Atom) → ChoiceExpr AC → List (ChoiceExpr AC) → ChoiceExpr AC → Prop
  | nil (C : ChoiceExpr AC) : Deriv key P simp [] C [] C
  | derived {a : Atom} {b Q : List (Lit Atom)} {C C' : ChoiceExpr AC}
      {Ds : List (ChoiceExpr AC)} :
      (a, b) ∈ P.normal → Deriv key P simp (b ++ Q) C Ds C' →
      Deriv key P simp (.pos a :: Q) C Ds C'
  | prob {a : Atom} {α : AC} {Q : List (Lit Atom)} {C C' : ChoiceExpr AC}
      {Ds : List (ChoiceExpr AC)} :
      P.head α = some a → simp (.conj C (.atom α)) ≠ .bot →
      Deriv key P simp (P.body (key α) ++ Q) (simp (.conj C (.atom α))) Ds C' →
      Deriv key P simp (.pos a :: Q) C (.atom α :: Ds) C'
  | neg {a : Atom} {Q : List (Lit Atom)} {C C' : ChoiceExpr AC}
      {Ea Ds : List (ChoiceExpr AC)} :
      Eval key P simp [.pos a] .top Ea →
      simp (.conj C (simp (.neg (orList Ea)))) ≠ .bot →
      Deriv key P simp Q (simp (.conj C (simp (.neg (orList Ea))))) Ds C' →
      Deriv key P simp (.neg a :: Q) C (simp (.neg (orList Ea)) :: Ds) C'

omit [Fintype AC] [DecidableEq Key] in
/-- Every successful leaf of a finite SLPDNF-tree is computed by some derivation. -/
theorem deriv_of_eval {Q : List (Lit Atom)} {C : ChoiceExpr AC} {E : List (ChoiceExpr AC)}
    (h : Eval key P simp Q C E) : ∀ C' ∈ E, ∃ Ds, Deriv key P simp Q C Ds C' := by
  refine Eval.rec
    (motive_1 := fun Q C E _ => ∀ C' ∈ E, ∃ Ds, Deriv key P simp Q C Ds C')
    (motive_2 := fun rs E _ => ∀ C' ∈ E, ∃ r ∈ rs, ∃ Ds, Deriv key P simp r.1 r.2 Ds C')
    ?_ ?_ ?_ ?_ ?_ ?_ h
  · intro C C' hC'
    rw [List.mem_singleton] at hC'
    subst hC'
    exact ⟨[], Deriv.nil _⟩
  · intro a Q C E _ ih C' hC'
    obtain ⟨r, hr, Ds, hD⟩ := ih C' hC'
    simp only [resolvents, List.mem_append, List.mem_map, List.mem_filter,
      decide_eq_true_eq] at hr
    rcases hr with ⟨cl, ⟨hcl, h1⟩, rfl⟩ | ⟨α, ⟨_, h1, h2⟩, rfl⟩
    · exact ⟨Ds, Deriv.derived (b := cl.2) (h1 ▸ hcl) hD⟩
    · exact ⟨_, Deriv.prob h1 h2 hD⟩
  · intro a Q C Ea E hEa hne _ _ ih C' hC'
    obtain ⟨Ds, hD⟩ := ih C' hC'
    exact ⟨_, Deriv.neg hEa hne hD⟩
  · intro a Q C Ea _ _ _ C' hC'
    cases hC'
  · intro C' hC'
    cases hC'
  · intro Q C rs E Es _ _ ih1 ih2 C' hC'
    rcases List.mem_append.1 hC' with hC' | hC'
    · obtain ⟨Ds, hD⟩ := ih1 C' hC'
      exact ⟨(Q, C), List.mem_cons_self, Ds, hD⟩
    · obtain ⟨r, hr, hD⟩ := ih2 C' hC'
      exact ⟨r, List.mem_cons_of_mem _ hr, hD⟩

/-- The choice expression computed by a derivation is equivalent to the conjunction of
the initial one, the atomic choices of its positive steps and the labels of its negative
literals. -/
theorem deriv_worlds (hs : PreservesWorlds key simp) {Q : List (Lit Atom)}
    {C C' : ChoiceExpr AC} {Ds : List (ChoiceExpr AC)} (h : Deriv key P simp Q C Ds C') :
    exprWorlds key C' = exprWorlds key (.conj C (andList Ds)) := by
  induction h with
  | nil C => simp [andList]
  | derived _ _ ih => exact ih
  | prob _ _ _ ih =>
    rw [ih]
    ext w
    simp only [exprWorlds_conj, Set.mem_inter_iff, mem_simp hs, andList, and_assoc]
  | neg _ _ _ ih =>
    rw [ih]
    ext w
    simp only [exprWorlds_conj, Set.mem_inter_iff, mem_simp hs, andList, and_assoc]

/-! ## Simplifying a label in its context -/

/-- A step of the simplification of a label `L` in the context `ctx`. Labels are given as
lists of terms (read as disjunctions). -/
inductive LabelStep (key : AC → Key) (ctx L : ChoiceExpr AC) :
    List (ChoiceExpr AC) → List (ChoiceExpr AC) → Prop
  | replace {T₁ T₂ : List (ChoiceExpr AC)} {t r : ChoiceExpr AC} :
      exprWorlds key (.conj ctx r) ⊆ exprWorlds key L →
      exprWorlds key (.conj ctx t) ⊆ exprWorlds key (orList (T₁ ++ r :: T₂)) →
      LabelStep key ctx L (T₁ ++ t :: T₂) (T₁ ++ r :: T₂)
  | remove {T₁ T₂ : List (ChoiceExpr AC)} {t : ChoiceExpr AC} :
      exprWorlds key (.conj ctx t) ⊆ exprWorlds key (orList (T₁ ++ T₂)) →
      LabelStep key ctx L (T₁ ++ t :: T₂) (T₁ ++ T₂)
  | split {T₁ T₂ S : List (ChoiceExpr AC)} {t : ChoiceExpr AC} :
      (∀ w : World key, ∃ s ∈ S, w ∈ exprWorlds key s) →
      LabelStep key ctx L (T₁ ++ t :: T₂) (T₁ ++ S.map (.conj t) ++ T₂)

/-- Each step preserves the worlds of the label in the context. -/
theorem labelStep_worlds {ctx L : ChoiceExpr AC} {T T' : List (ChoiceExpr AC)}
    (h : LabelStep key ctx L T T')
    (hT : exprWorlds key (.conj ctx (orList T)) = exprWorlds key (.conj ctx L)) :
    exprWorlds key (.conj ctx (orList T')) = exprWorlds key (.conj ctx L) := by
  have hT' : ∀ w : World key, w ∈ exprWorlds key ctx →
      ((∃ t ∈ T, w ∈ exprWorlds key t) ↔ w ∈ exprWorlds key L) := by
    intro w hw
    have := Set.ext_iff.1 hT w
    simpa [exprWorlds_conj, hw, mem_exprWorlds_orList] using this
  ext w
  simp only [exprWorlds_conj, Set.mem_inter_iff, mem_exprWorlds_orList]
  refine and_congr_right fun hw => ?_
  rw [← hT' w hw]
  cases h with
  | @replace T₁ T₂ t r h1 h2 =>
    constructor
    · rintro ⟨s, hs, hws⟩
      rcases List.mem_append.1 hs with hs | hs
      · exact ⟨s, List.mem_append_left _ hs, hws⟩
      · rcases List.mem_cons.1 hs with rfl | hs
        · exact (hT' w hw).2 (h1 (by rw [exprWorlds_conj]; exact ⟨hw, hws⟩))
        · exact ⟨s, List.mem_append_right _ (List.mem_cons_of_mem _ hs), hws⟩
    · rintro ⟨s, hs, hws⟩
      rcases List.mem_append.1 hs with hs | hs
      · exact ⟨s, List.mem_append_left _ hs, hws⟩
      · rcases List.mem_cons.1 hs with rfl | hs
        · exact (mem_exprWorlds_orList key _ w).1 (h2 (by rw [exprWorlds_conj]; exact ⟨hw, hws⟩))
        · exact ⟨s, List.mem_append_right _ (List.mem_cons_of_mem _ hs), hws⟩
  | @remove T₁ T₂ t h1 =>
    constructor
    · rintro ⟨s, hs, hws⟩
      rcases List.mem_append.1 hs with hs | hs
      · exact ⟨s, List.mem_append_left _ hs, hws⟩
      · exact ⟨s, List.mem_append_right _ (List.mem_cons_of_mem _ hs), hws⟩
    · rintro ⟨s, hs, hws⟩
      rcases List.mem_append.1 hs with hs | hs
      · exact ⟨s, List.mem_append_left _ hs, hws⟩
      · rcases List.mem_cons.1 hs with rfl | hs
        · exact (mem_exprWorlds_orList key _ w).1 (h1 (by rw [exprWorlds_conj]; exact ⟨hw, hws⟩))
        · exact ⟨s, List.mem_append_right _ hs, hws⟩
  | @split T₁ T₂ S t h1 =>
    simp only [List.mem_append, List.mem_cons, List.mem_map]
    constructor
    · rintro ⟨s, (hs | ⟨u, _, rfl⟩) | hs, hws⟩
      · exact ⟨s, Or.inl hs, hws⟩
      · rw [exprWorlds_conj] at hws
        exact ⟨t, Or.inr (Or.inl rfl), hws.1⟩
      · exact ⟨s, Or.inr (Or.inr hs), hws⟩
    · rintro ⟨s, hs | rfl | hs, hws⟩
      · exact ⟨s, Or.inl (Or.inl hs), hws⟩
      · obtain ⟨u, hu, hwu⟩ := h1 w
        exact ⟨.conj s u, Or.inl (Or.inr ⟨u, hu, rfl⟩), by rw [exprWorlds_conj]; exact ⟨hws, hwu⟩⟩
      · exact ⟨s, Or.inr hs, hws⟩

/-- `Simplified key ctx L L'`: `L'` is obtained from the label `L` (written as a disjunction
of terms) by a sequence of steps in the context `ctx`. -/
def Simplified (key : AC → Key) (ctx L L' : ChoiceExpr AC) : Prop :=
  ∃ T T', ExprEquiv key (orList T) L ∧ Relation.ReflTransGen (LabelStep key ctx L) T T' ∧
    L' = orList T'

theorem simplified_worlds {ctx L L' : ChoiceExpr AC} (h : Simplified key ctx L L') :
    exprWorlds key (.conj ctx L') = exprWorlds key (.conj ctx L) := by
  obtain ⟨T, T', h0, hsteps, rfl⟩ := h
  induction hsteps with
  | refl =>
    have h1 : exprWorlds key (orList T) = exprWorlds key L := h0
    rw [exprWorlds_conj, exprWorlds_conj, h1]
  | tail _ hstep ih => exact labelStep_worlds hstep ih

/-! ## Simplifying the labels of a derivation -/

/-- One element of `Ds` is simplified in the context of the other ones. -/
inductive Relabel (key : AC → Key) : List (ChoiceExpr AC) → List (ChoiceExpr AC) → Prop
  | step {D₁ D₂ : List (ChoiceExpr AC)} {L L' : ChoiceExpr AC} :
      Simplified key (andList (D₁ ++ D₂)) L L' → Relabel key (D₁ ++ L :: D₂) (D₁ ++ L' :: D₂)

theorem relabel_worlds {Ds Ds' : List (ChoiceExpr AC)} (h : Relabel key Ds Ds') :
    exprWorlds key (andList Ds') = exprWorlds key (andList Ds) := by
  cases h with
  | @step D₁ D₂ L L' h =>
    have hs := simplified_worlds h
    have aux : ∀ X : ChoiceExpr AC, exprWorlds key (andList (D₁ ++ X :: D₂)) =
        exprWorlds key (.conj (andList (D₁ ++ D₂)) X) := by
      intro X
      ext w
      simp only [exprWorlds_conj, Set.mem_inter_iff, mem_exprWorlds_andList, List.mem_append,
        List.mem_cons]
      constructor
      · intro h
        exact ⟨fun C hC => h C (hC.imp id Or.inr), h X (Or.inr (Or.inl rfl))⟩
      · rintro ⟨h1, h2⟩ C (hC | rfl | hC)
        · exact h1 C (Or.inl hC)
        · exact h2
        · exact h1 C (Or.inr hC)
    rw [aux, aux, hs]

/-- **Proposition 4.7.** Let `C` be the choice expression computed by a successful
SLPDNF-derivation, and let `Ds` contain the atomic choices of its positive steps and the
labels of its negative literals. If `Ds'` is obtained by simplifying the labels, one after the
other, each one in the context of the current ones, then the conjunction of `Ds'` represents
the same worlds as `C`. -/
theorem labels_worlds (hs : PreservesWorlds key simp) {Q : List (Lit Atom)}
    {C : ChoiceExpr AC} {Ds Ds' : List (ChoiceExpr AC)} (h : Deriv key P simp Q .top Ds C)
    (hr : Relation.ReflTransGen (Relabel key) Ds Ds') :
    exprWorlds key (andList Ds') = exprWorlds key C := by
  have h0 : exprWorlds key (andList Ds) = exprWorlds key C := by
    rw [deriv_worlds hs h, exprWorlds_conj, exprWorlds_top, Set.univ_inter]
  induction hr with
  | refl => exact h0
  | tail _ hstep ih => rw [relabel_worlds hstep, ih]

end SLPDNF
end ChoiceAlgebra
