import XPLP.ChoiceAlgebra
import XPLP.Simplification

/-!
# Soundness and completeness of SLPDNF-resolution (Theorem 3.18)

We formalize SLPDNF-resolution for **ground** LPADs and prove that a world belongs to
the worlds of the computed explanations iff the query is true in the model of that
world. We also prove that this is the case iff the query succeeds, in that world, by
SLDNF-resolution. The function `simp` is only required to preserve the represented
worlds, i.e., property (S1) of Definition 3.13 (`PreservesWorlds`):

* Atomic choices `AC` and ground clauses `Key` are as in `ChoiceAlgebra` (`key α` is
  the ground clause of the atomic choice `α`). A ground program (`GProg`) consists
  of normal clauses and of ground probabilistic clauses, given by the head of each
  alternative (`head α`, `none` for the null alternative) and the body of each
  ground clause (`body k`).
* The normal program of a world `w` contains the normal clauses and, for each
  atomic choice `α ∈ w` whose head is `some h`, the clause `h ← body (key α)`
  (`clausesW`). `Succ w Q` and `FFail w Q` define, inductively, when the query `Q`
  succeeds or finitely fails in this program by (leftmost) SLDNF-resolution.
* `Eval simp Q C E` is the big-step version of the SLPDNF-tree for the query `Q`
  with choice expression `C` (leftmost selection rule): `E` is the list of the
  choice expressions of its successful leaves. Positive literals are resolved with
  the normal clauses and with the alternatives of the probabilistic clauses (a
  child `simp (C ∧ α)` is only added if it is not `⊥`); a negative literal `¬a`
  builds the subsidiary tree for `a` (with `⊤`) and continues with
  `simp (C ∧ simp (¬(C₁ ∨ … ∨ Cₙ)))` if it is not `⊥`. Since `Eval` is an inductive
  predicate, a derivation of `Eval simp Q ⊤ E` is a *finite* SLPDNF-tree.

* A model of the normal program of a world is given by the set `M` of its true atoms
  (all the other ones are false). We only require that `M` is a *supported* model
  (`IsSupported`): an atom is true iff the body of some of its clauses is true. In
  particular, this is the case of a two-valued well-founded model.

`eval_worlds` is the invariant proved by induction on SLPDNF-trees: the successful
leaves below a node `⟨Q, C⟩` represent the worlds of `C` where `Q` is true.
`slpdnf_sound_complete` is Theorem 3.18. `slpdnf_sldnf`, `slpdnf_decided` and
`slpdnf_finite_sldnf` relate SLPDNF-resolution with SLDNF-resolution: if the SLPDNF-tree
of a query is finite, then, in every world, the query either succeeds (iff the world is
represented by some successful leaf) or finitely fails by SLDNF-resolution and, moreover,
its (completely extended) SLDNF-tree is finite (`FiniteSLDNF`), including the subsidiary
trees. Hence, SLDNF-resolution is sound and complete for this query (`succ_iff_holds`).
-/

namespace ChoiceAlgebra
namespace SLPDNF

variable {Atom AC Key : Type*} [DecidableEq Atom] [DecidableEq AC] [Fintype AC] [DecidableEq Key]

/-- Literals. -/
inductive Lit (Atom : Type*) where
  | pos : Atom → Lit Atom
  | neg : Atom → Lit Atom

/-- A ground LPAD: normal clauses `(head, body)`, and ground probabilistic clauses,
given by the head of each alternative (`none` for the null alternative) and the body
of each ground clause. `alts` lists all the atomic choices. -/
structure GProg (Atom AC Key : Type*) where
  normal : List (Atom × List (Lit Atom))
  head : AC → Option Atom
  body : Key → List (Lit Atom)
  alts : List AC
  mem_alts : ∀ α, α ∈ alts

/-- The bodies of the clauses for `a` in the normal program of world `w`. -/
def clausesW (key : AC → Key) (P : GProg Atom AC Key) (w : World key) (a : Atom) :
    List (List (Lit Atom)) :=
  (P.normal.filter (fun cl => decide (cl.1 = a))).map Prod.snd ++
  (P.alts.filter (fun α => decide (α ∈ w.1 ∧ P.head α = some a))).map (fun α => P.body (key α))

omit [Fintype AC] [DecidableEq Key] in
theorem mem_clausesW (key : AC → Key) (P : GProg Atom AC Key) (w : World key) (a : Atom)
    (b : List (Lit Atom)) :
    b ∈ clausesW key P w a ↔
      (∃ cl ∈ P.normal, cl.1 = a ∧ cl.2 = b) ∨
      (∃ α, α ∈ w.1 ∧ P.head α = some a ∧ P.body (key α) = b) := by
  simp only [clausesW, List.mem_append, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro (⟨cl, ⟨hcl, h1⟩, h2⟩ | ⟨α, ⟨_, h1, h2⟩, h3⟩)
    · exact Or.inl ⟨cl, hcl, h1, h2⟩
    · exact Or.inr ⟨α, h1, h2, h3⟩
  · rintro (⟨cl, hcl, h1, h2⟩ | ⟨α, h1, h2, h3⟩)
    · exact Or.inl ⟨cl, ⟨hcl, h1⟩, h2⟩
    · exact Or.inr ⟨α, ⟨P.mem_alts α, h1, h2⟩, h3⟩

/-! ## Truth in the model of a world -/

/-- Truth of a (ground) query in the two-valued interpretation whose true atoms are `M`. -/
def Holds (M : Set Atom) : List (Lit Atom) → Prop
  | [] => True
  | .pos a :: Q => a ∈ M ∧ Holds M Q
  | .neg a :: Q => a ∉ M ∧ Holds M Q

omit [DecidableEq Atom] in
theorem holds_append {M : Set Atom} {B Q : List (Lit Atom)} :
    Holds M (B ++ Q) ↔ Holds M B ∧ Holds M Q := by
  induction B with
  | nil => simp [Holds]
  | cons l _ ih => cases l <;> simp only [List.cons_append, Holds, ih, and_assoc]

/-- `M` is a supported model of the normal program of world `w`: an atom is true iff the
body of some of its clauses is true. The two-valued well-founded model of a program (its
unique stable model) is a supported model. -/
def IsSupported (key : AC → Key) (P : GProg Atom AC Key) (w : World key) (M : Set Atom) :
    Prop :=
  ∀ a, a ∈ M ↔ ∃ b ∈ clausesW key P w a, Holds M b

/-! ## SLDNF-resolution in the normal program of a world -/

mutual
/-- `Succ key P w Q`: the query `Q` succeeds by (leftmost) SLDNF-resolution in the
normal program of world `w`. -/
inductive Succ (key : AC → Key) (P : GProg Atom AC Key) (w : World key) :
    List (Lit Atom) → Prop
  | nil : Succ key P w []
  | pos {a : Atom} {Q b : List (Lit Atom)} :
      b ∈ clausesW key P w a → Succ key P w (b ++ Q) → Succ key P w (.pos a :: Q)
  | neg {a : Atom} {Q : List (Lit Atom)} :
      FFail key P w [.pos a] → Succ key P w Q → Succ key P w (.neg a :: Q)

/-- `FFail key P w Q`: the query `Q` finitely fails by (leftmost) SLDNF-resolution in
the normal program of world `w`. -/
inductive FFail (key : AC → Key) (P : GProg Atom AC Key) (w : World key) :
    List (Lit Atom) → Prop
  | pos {a : Atom} {Q : List (Lit Atom)} :
      (∀ b ∈ clausesW key P w a, FFail key P w (b ++ Q)) → FFail key P w (.pos a :: Q)
  | negS {a : Atom} {Q : List (Lit Atom)} :
      Succ key P w [.pos a] → FFail key P w (.neg a :: Q)
  | negF {a : Atom} {Q : List (Lit Atom)} :
      FFail key P w [.pos a] → FFail key P w Q → FFail key P w (.neg a :: Q)
end

omit [Fintype AC] [DecidableEq Key] in
/-- A query cannot both succeed and finitely fail. -/
theorem succ_ffail_exclusive (key : AC → Key) (P : GProg Atom AC Key) (w : World key) :
    (∀ {Q : List (Lit Atom)}, Succ key P w Q → ¬ FFail key P w Q) ∧
    (∀ {Q : List (Lit Atom)}, FFail key P w Q → ¬ Succ key P w Q) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · exact Succ.rec (motive_1 := fun Q _ => ¬ FFail key P w Q)
      (motive_2 := fun Q _ => ¬ Succ key P w Q)
      (fun hf => by cases hf)
      (fun hb _ ih hf => by
        cases hf with
        | pos hall => exact ih (hall _ hb))
      (fun _ _ ihf ihs hf => by
        cases hf with
        | negS hs' => exact ihf hs'
        | negF _ hf' => exact ihs hf')
      (fun _ ih hs => by
        cases hs with
        | pos hb hs' => exact ih _ hb hs')
      (fun _ ih hs => by
        cases hs with
        | neg hf _ => exact ih hf)
      (fun _ _ _ ihq hs => by
        cases hs with
        | neg _ hs' => exact ihq hs')
      h
  · exact FFail.rec (motive_1 := fun Q _ => ¬ FFail key P w Q)
      (motive_2 := fun Q _ => ¬ Succ key P w Q)
      (fun hf => by cases hf)
      (fun hb _ ih hf => by
        cases hf with
        | pos hall => exact ih (hall _ hb))
      (fun _ _ ihf ihs hf => by
        cases hf with
        | negS hs' => exact ihf hs'
        | negF _ hf' => exact ihs hf')
      (fun _ ih hs => by
        cases hs with
        | pos hb hs' => exact ih _ hb hs')
      (fun _ ih hs => by
        cases hs with
        | neg hf _ => exact ih hf)
      (fun _ _ _ ihq hs => by
        cases hs with
        | neg _ hs' => exact ihq hs')
      h

/-! ## SLPDNF-trees -/

/-- `C₁ ∨ … ∨ Cₙ` (`⊥` if `n = 0`). -/
def orList : List (ChoiceExpr AC) → ChoiceExpr AC
  | [] => .bot
  | C :: Cs => .disj C (orList Cs)

theorem mem_exprWorlds_orList (key : AC → Key) (Cs : List (ChoiceExpr AC)) (w : World key) :
    w ∈ exprWorlds key (orList Cs) ↔ ∃ C ∈ Cs, w ∈ exprWorlds key C := by
  induction Cs with
  | nil => simp [orList]
  | cons C Cs ih => simp [orList, ih]

/-- The children of a node `⟨a, Q; C⟩` (with `a` selected): one for each normal clause
for `a`, and one for each alternative `α` with head `a` such that `simp (C ∧ α) ≠ ⊥`. -/
def resolvents (key : AC → Key) (P : GProg Atom AC Key) (simp : ChoiceExpr AC → ChoiceExpr AC)
    (a : Atom) (Q : List (Lit Atom)) (C : ChoiceExpr AC) :
    List (List (Lit Atom) × ChoiceExpr AC) :=
  (P.normal.filter (fun cl => decide (cl.1 = a))).map (fun cl => (cl.2 ++ Q, C)) ++
  (P.alts.filter (fun α => decide (P.head α = some a ∧ simp (.conj C (.atom α)) ≠ .bot))).map
    (fun α => (P.body (key α) ++ Q, simp (.conj C (.atom α))))

mutual
/-- `Eval key P simp Q C E`: the (finite) SLPDNF-tree for `Q` with choice expression `C`
has successful leaves with choice expressions `E`. -/
inductive Eval (key : AC → Key) (P : GProg Atom AC Key) (simp : ChoiceExpr AC → ChoiceExpr AC) :
    List (Lit Atom) → ChoiceExpr AC → List (ChoiceExpr AC) → Prop
  | nil (C : ChoiceExpr AC) : Eval key P simp [] C [C]
  | pos {a : Atom} {Q : List (Lit Atom)} {C : ChoiceExpr AC} {E : List (ChoiceExpr AC)} :
      EvalRes key P simp (resolvents key P simp a Q C) E → Eval key P simp (.pos a :: Q) C E
  | negP {a : Atom} {Q : List (Lit Atom)} {C : ChoiceExpr AC} {Ea E : List (ChoiceExpr AC)} :
      Eval key P simp [.pos a] .top Ea →
      simp (.conj C (simp (.neg (orList Ea)))) ≠ .bot →
      Eval key P simp Q (simp (.conj C (simp (.neg (orList Ea))))) E →
      Eval key P simp (.neg a :: Q) C E
  | negF {a : Atom} {Q : List (Lit Atom)} {C : ChoiceExpr AC} {Ea : List (ChoiceExpr AC)} :
      Eval key P simp [.pos a] .top Ea →
      simp (.conj C (simp (.neg (orList Ea)))) = .bot →
      Eval key P simp (.neg a :: Q) C []

/-- The successful leaves of a list of sibling subtrees. -/
inductive EvalRes (key : AC → Key) (P : GProg Atom AC Key) (simp : ChoiceExpr AC → ChoiceExpr AC) :
    List (List (Lit Atom) × ChoiceExpr AC) → List (ChoiceExpr AC) → Prop
  | nil : EvalRes key P simp [] []
  | cons {Q : List (Lit Atom)} {C : ChoiceExpr AC} {rs : List (List (Lit Atom) × ChoiceExpr AC)}
      {E Es : List (ChoiceExpr AC)} :
      Eval key P simp Q C E → EvalRes key P simp rs Es → EvalRes key P simp ((Q, C) :: rs) (E ++ Es)
end

/-! ## Correctness -/

section Correctness

variable {key : AC → Key} {P : GProg Atom AC Key} {simp : ChoiceExpr AC → ChoiceExpr AC}

/-- Property (S1) of a simplification function: it preserves the represented worlds.
(S2) is not needed for the correctness of a finite SLPDNF-tree; it guarantees that every
branch that represents no world is pruned, which may be necessary to get a finite tree. -/
def PreservesWorlds (key : AC → Key) (simp : ChoiceExpr AC → ChoiceExpr AC) : Prop :=
  ∀ c, ExprEquiv key (simp c) c

theorem _root_.ChoiceAlgebra.IsSimplifier.preservesWorlds (hs : IsSimplifier key simp) :
    PreservesWorlds key simp := hs.sound

theorem mem_simp (hs : PreservesWorlds key simp) (c : ChoiceExpr AC) (w : World key) :
    w ∈ exprWorlds key (simp c) ↔ w ∈ exprWorlds key c := by
  have h := hs c
  unfold ExprEquiv at h
  rw [h]

/-- A branch is only pruned if its choice expression represents no world. -/
theorem worlds_of_simp_eq_bot (hs : PreservesWorlds key simp) {c : ChoiceExpr AC}
    (h : simp c = .bot) : exprWorlds key c = ∅ := by
  ext w
  rw [← mem_simp hs, h, exprWorlds_bot]

/-- A child of a node whose choice expression contains `w` corresponds to a clause of
the normal program of `w`. -/
theorem clause_of_resolvent (hs : PreservesWorlds key simp) {a : Atom} {Q : List (Lit Atom)}
    {C : ChoiceExpr AC} {r : List (Lit Atom) × ChoiceExpr AC}
    (hr : r ∈ resolvents key P simp a Q C) {w : World key} (hw : w ∈ exprWorlds key r.2) :
    w ∈ exprWorlds key C ∧ ∃ b ∈ clausesW key P w a, r.1 = b ++ Q := by
  simp only [resolvents, List.mem_append, List.mem_map, List.mem_filter, decide_eq_true_eq] at hr
  rcases hr with ⟨cl, ⟨hcl, h1⟩, rfl⟩ | ⟨α, ⟨_, h1, _⟩, rfl⟩
  · exact ⟨hw, cl.2, (mem_clausesW key P w a _).2 (Or.inl ⟨cl, hcl, h1, rfl⟩), rfl⟩
  · have hw' := (mem_simp hs _ w).1 hw
    simp only [exprWorlds_conj, exprWorlds_atom, Set.mem_inter_iff, Set.mem_setOf_eq] at hw'
    exact ⟨hw'.1, P.body (key α),
      (mem_clausesW key P w a _).2 (Or.inr ⟨α, hw'.2, h1, rfl⟩), rfl⟩

/-- Conversely, each clause of the normal program of `w` for `a` gives a child of a node
whose choice expression contains `w`, and the child also contains `w`. -/
theorem resolvent_of_clause (hs : PreservesWorlds key simp) {a : Atom} {Q : List (Lit Atom)}
    {C : ChoiceExpr AC} {w : World key} (hw : w ∈ exprWorlds key C)
    {b : List (Lit Atom)} (hb : b ∈ clausesW key P w a) :
    ∃ r ∈ resolvents key P simp a Q C, r.1 = b ++ Q ∧ w ∈ exprWorlds key r.2 := by
  rcases (mem_clausesW key P w a b).1 hb with ⟨cl, hcl, h1, rfl⟩ | ⟨α, hα, h1, rfl⟩
  · refine ⟨(cl.2 ++ Q, C), ?_, rfl, hw⟩
    simp only [resolvents, List.mem_append, List.mem_map, List.mem_filter, decide_eq_true_eq]
    exact Or.inl ⟨cl, ⟨hcl, h1⟩, rfl⟩
  · have hwc : w ∈ exprWorlds key (.conj C (.atom α)) := by
      simp only [exprWorlds_conj, exprWorlds_atom, Set.mem_inter_iff, Set.mem_setOf_eq]
      exact ⟨hw, hα⟩
    have hne : simp (.conj C (.atom α)) ≠ .bot := by
      intro h
      have := worlds_of_simp_eq_bot hs h
      rw [this] at hwc
      exact hwc
    refine ⟨(P.body (key α) ++ Q, simp (.conj C (.atom α))), ?_, rfl, (mem_simp hs _ w).2 hwc⟩
    simp only [resolvents, List.mem_append, List.mem_map, List.mem_filter, decide_eq_true_eq]
    exact Or.inr ⟨α, ⟨P.mem_alts α, h1, hne⟩, rfl⟩

/-- The statement proved by induction on (finite) SLPDNF-trees: the successful leaves
of the tree for `Q` with choice expression `C` represent exactly the worlds of `C`
where `Q` succeeds; moreover, in every world of `C`, `Q` either succeeds or
finitely fails. -/
def EvalOK (key : AC → Key) (P : GProg Atom AC Key) (Q : List (Lit Atom)) (C : ChoiceExpr AC)
    (E : List (ChoiceExpr AC)) : Prop :=
  ∀ w : World key,
    ((∃ C' ∈ E, w ∈ exprWorlds key C') ↔ (w ∈ exprWorlds key C ∧ Succ key P w Q)) ∧
    (w ∈ exprWorlds key C → Succ key P w Q ∨ FFail key P w Q)

def EvalResOK (key : AC → Key) (P : GProg Atom AC Key)
    (rs : List (List (Lit Atom) × ChoiceExpr AC)) (E : List (ChoiceExpr AC)) : Prop :=
  ∀ w : World key,
    ((∃ C' ∈ E, w ∈ exprWorlds key C') ↔
      (∃ r ∈ rs, w ∈ exprWorlds key r.2 ∧ Succ key P w r.1)) ∧
    (∀ r ∈ rs, w ∈ exprWorlds key r.2 → Succ key P w r.1 ∨ FFail key P w r.1)

omit [Fintype AC] [DecidableEq Key] in
theorem not_succ_iff_ffail {w : World key} {Q : List (Lit Atom)}
    (hd : Succ key P w Q ∨ FFail key P w Q) : ¬ Succ key P w Q ↔ FFail key P w Q :=
  ⟨fun h => hd.resolve_left h, fun h => (succ_ffail_exclusive key P w).2 h⟩

theorem eval_ok_nil (C : ChoiceExpr AC) : EvalOK key P [] C [C] := by
  intro w
  refine ⟨?_, fun _ => Or.inl Succ.nil⟩
  simp only [List.mem_singleton, exists_eq_left]
  exact ⟨fun h => ⟨h, Succ.nil⟩, fun h => h.1⟩

theorem eval_ok_pos (hs : PreservesWorlds key simp) {a : Atom} {Q : List (Lit Atom)}
    {C : ChoiceExpr AC} {E : List (ChoiceExpr AC)}
    (ih : EvalResOK key P (resolvents key P simp a Q C) E) :
    EvalOK key P (.pos a :: Q) C E := by
  intro w
  obtain ⟨ih1, ih2⟩ := ih w
  refine ⟨?_, fun hw => ?_⟩
  · rw [ih1]
    constructor
    · rintro ⟨r, hr, hw, hsr⟩
      obtain ⟨hwC, b, hb, hrb⟩ := clause_of_resolvent hs hr hw
      exact ⟨hwC, Succ.pos hb (hrb ▸ hsr)⟩
    · rintro ⟨hwC, hsucc⟩
      cases hsucc with
      | pos hb hs' =>
        obtain ⟨r, hr, hrb, hwr⟩ := resolvent_of_clause (Q := Q) hs hwC hb
        exact ⟨r, hr, hwr, hrb ▸ hs'⟩
  · by_cases hex : ∃ b ∈ clausesW key P w a, Succ key P w (b ++ Q)
    · obtain ⟨b, hb, hsb⟩ := hex
      exact Or.inl (Succ.pos hb hsb)
    · refine Or.inr (FFail.pos fun b hb => ?_)
      obtain ⟨r, hr, hrb, hwr⟩ := resolvent_of_clause (Q := Q) hs hw hb
      rcases ih2 r hr hwr with hsr | hfr
      · exact absurd ⟨b, hb, hrb ▸ hsr⟩ hex
      · exact hrb ▸ hfr

theorem eval_ok_neg (hs : PreservesWorlds key simp) {a : Atom} {Q : List (Lit Atom)}
    {C : ChoiceExpr AC} {Ea E : List (ChoiceExpr AC)}
    (ihsub : EvalOK key P [.pos a] .top Ea)
    (_hne : simp (.conj C (simp (.neg (orList Ea)))) ≠ .bot)
    (ihq : EvalOK key P Q (simp (.conj C (simp (.neg (orList Ea))))) E) :
    EvalOK key P (.neg a :: Q) C E := by
  intro w
  obtain ⟨hsub1, hsub2⟩ := ihsub w
  have hdec := hsub2 (by simp)
  -- the worlds of the new choice expression
  have hmem : w ∈ exprWorlds key (simp (.conj C (simp (.neg (orList Ea))))) ↔
      w ∈ exprWorlds key C ∧ FFail key P w [.pos a] := by
    rw [mem_simp hs, exprWorlds_conj, Set.mem_inter_iff, mem_simp hs, exprWorlds_neg,
      Set.mem_compl_iff, mem_exprWorlds_orList, hsub1, ← not_succ_iff_ffail hdec]
    simp
  obtain ⟨hq1, hq2⟩ := ihq w
  refine ⟨?_, fun hw => ?_⟩
  · rw [hq1, hmem]
    constructor
    · rintro ⟨⟨hwC, hf⟩, hsq⟩
      exact ⟨hwC, Succ.neg hf hsq⟩
    · rintro ⟨hwC, hsucc⟩
      cases hsucc with
      | neg hf hsq => exact ⟨⟨hwC, hf⟩, hsq⟩
  · rcases hdec with hsa | hfa
    · exact Or.inr (FFail.negS hsa)
    · rcases hq2 (hmem.2 ⟨hw, hfa⟩) with hsq | hfq
      · exact Or.inl (Succ.neg hfa hsq)
      · exact Or.inr (FFail.negF hfa hfq)

theorem eval_ok_negF (hs : PreservesWorlds key simp) {a : Atom} {Q : List (Lit Atom)}
    {C : ChoiceExpr AC} {Ea : List (ChoiceExpr AC)}
    (ihsub : EvalOK key P [.pos a] .top Ea)
    (heq : simp (.conj C (simp (.neg (orList Ea)))) = .bot) :
    EvalOK key P (.neg a :: Q) C [] := by
  intro w
  obtain ⟨hsub1, hsub2⟩ := ihsub w
  have hdec := hsub2 (by simp)
  have hempty := worlds_of_simp_eq_bot hs heq
  -- no world of `C` finitely fails for `a`
  have hno : w ∈ exprWorlds key C → ¬ FFail key P w [.pos a] := by
    intro hwC hfa
    have : w ∈ exprWorlds key (.conj C (simp (.neg (orList Ea)))) := by
      rw [exprWorlds_conj, Set.mem_inter_iff, mem_simp hs, exprWorlds_neg, Set.mem_compl_iff,
        mem_exprWorlds_orList, hsub1]
      exact ⟨hwC, fun h => (not_succ_iff_ffail hdec).2 hfa h.2⟩
    rw [hempty] at this
    exact this
  refine ⟨?_, fun hw => ?_⟩
  · simp only [List.not_mem_nil, false_and, exists_false, false_iff, not_and]
    intro hwC hsucc
    cases hsucc with
    | neg hf _ => exact hno hwC hf
  · rcases hdec with hsa | hfa
    · exact Or.inr (FFail.negS hsa)
    · exact absurd hfa (hno hw)

theorem evalRes_ok_nil : EvalResOK key P [] [] := by
  intro w
  simp

theorem evalRes_ok_cons {Q : List (Lit Atom)} {C : ChoiceExpr AC}
    {rs : List (List (Lit Atom) × ChoiceExpr AC)} {E Es : List (ChoiceExpr AC)}
    (ih1 : EvalOK key P Q C E) (ih2 : EvalResOK key P rs Es) :
    EvalResOK key P ((Q, C) :: rs) (E ++ Es) := by
  intro w
  obtain ⟨h1, h1d⟩ := ih1 w
  obtain ⟨h2, h2d⟩ := ih2 w
  refine ⟨?_, ?_⟩
  · simp only [List.mem_append, List.mem_cons]
    constructor
    · rintro ⟨C', hC' | hC', hw⟩
      · exact ⟨(Q, C), Or.inl rfl, h1.1 ⟨C', hC', hw⟩⟩
      · obtain ⟨r, hr, hr'⟩ := h2.1 ⟨C', hC', hw⟩
        exact ⟨r, Or.inr hr, hr'⟩
    · rintro ⟨r, rfl | hr, hr'⟩
      · obtain ⟨C', hC', hw⟩ := h1.2 hr'
        exact ⟨C', Or.inl hC', hw⟩
      · obtain ⟨C', hC', hw⟩ := h2.2 ⟨r, hr, hr'⟩
        exact ⟨C', Or.inr hC', hw⟩
  · intro r hr hw
    rcases List.mem_cons.1 hr with rfl | hr
    · exact h1d hw
    · exact h2d r hr hw

/-- Correctness of every (finite) SLPDNF-tree, by mutual induction. -/
theorem eval_ok (hs : PreservesWorlds key simp) {Q : List (Lit Atom)} {C : ChoiceExpr AC}
    {E : List (ChoiceExpr AC)} (h : Eval key P simp Q C E) : EvalOK key P Q C E :=
  Eval.rec (motive_1 := fun Q C E _ => EvalOK key P Q C E)
    (motive_2 := fun rs E _ => EvalResOK key P rs E)
    (fun C => eval_ok_nil C)
    (fun _ ih => eval_ok_pos hs ih)
    (fun _ hne _ ihsub ihq => eval_ok_neg hs ihsub hne ihq)
    (fun _ heq ihsub => eval_ok_negF hs ihsub heq)
    evalRes_ok_nil
    (fun _ _ ih1 ih2 => evalRes_ok_cons ih1 ih2)
    h

/-! ### Correctness with respect to the model of each world -/

omit [Fintype AC] [DecidableEq Key] in
/-- Resolving a true atom with the clauses of world `w`, in a supported model. -/
theorem holds_pos_iff {w : World key} {M : Set Atom} (hM : IsSupported key P w M) {a : Atom}
    {Q : List (Lit Atom)} :
    Holds M (.pos a :: Q) ↔ ∃ b ∈ clausesW key P w a, Holds M (b ++ Q) := by
  simp only [Holds, holds_append]
  rw [hM a]
  constructor
  · rintro ⟨⟨b, hb, hB⟩, hQ⟩
    exact ⟨b, hb, hB, hQ⟩
  · rintro ⟨b, hb, hB, hQ⟩
    exact ⟨⟨b, hb, hB⟩, hQ⟩

/-- **The invariant of SLPDNF-trees.** Let `E` be the choice expressions of the successful
leaves below a node `⟨Q, C⟩` of a finite SLPDNF-tree. Then, they represent exactly the
worlds of `C` in whose model `Q` is true: `⋃_{D ∈ E} ⟦D⟧ = ⟦C⟧ ∩ {ω | ω ⊨ Q}`. -/
theorem eval_worlds (hs : PreservesWorlds key simp) {w : World key} {M : Set Atom}
    (hM : IsSupported key P w M) {Q : List (Lit Atom)} {C : ChoiceExpr AC}
    {E : List (ChoiceExpr AC)} (h : Eval key P simp Q C E) :
    (∃ D ∈ E, w ∈ exprWorlds key D) ↔ (w ∈ exprWorlds key C ∧ Holds M Q) := by
  refine Eval.rec
    (motive_1 := fun Q C E _ =>
      (∃ D ∈ E, w ∈ exprWorlds key D) ↔ (w ∈ exprWorlds key C ∧ Holds M Q))
    (motive_2 := fun rs E _ =>
      (∃ D ∈ E, w ∈ exprWorlds key D) ↔ (∃ r ∈ rs, w ∈ exprWorlds key r.2 ∧ Holds M r.1))
    ?_ ?_ ?_ ?_ ?_ ?_ h
  · -- the empty query
    intro C
    simp [Holds]
  · -- a positive literal
    intro a Q C E _ ih
    rw [ih, holds_pos_iff hM]
    constructor
    · rintro ⟨r, hr, hw, hr'⟩
      obtain ⟨hwC, b, hb, hrb⟩ := clause_of_resolvent hs hr hw
      exact ⟨hwC, b, hb, hrb ▸ hr'⟩
    · rintro ⟨hwC, b, hb, hbQ⟩
      obtain ⟨r, hr, hrb, hwr⟩ := resolvent_of_clause (Q := Q) hs hwC hb
      exact ⟨r, hr, hwr, hrb ▸ hbQ⟩
  · -- a negative literal
    intro a Q C Ea E _ _ _ ihsub ihQ
    rw [ihQ, mem_simp hs, exprWorlds_conj, Set.mem_inter_iff, mem_simp hs, exprWorlds_neg,
      Set.mem_compl_iff, mem_exprWorlds_orList, ihsub]
    simp [Holds, and_assoc]
  · -- a negative literal, when the node is failed
    intro a Q C Ea _ heq ihsub
    have hempty := worlds_of_simp_eq_bot hs heq
    have hno : w ∉ exprWorlds key (.conj C (simp (.neg (orList Ea)))) := by
      rw [hempty]; exact fun h => h
    rw [exprWorlds_conj, Set.mem_inter_iff, mem_simp hs, exprWorlds_neg, Set.mem_compl_iff,
      mem_exprWorlds_orList, ihsub] at hno
    simp only [List.not_mem_nil, false_and, exists_false, false_iff, Holds]
    rintro ⟨hwC, ha, _⟩
    exact hno ⟨hwC, fun h => ha h.2.1⟩
  · -- no children
    simp
  · -- several children
    intro Q C rs E Es _ _ ih1 ih2
    simp only [List.mem_append, List.mem_cons, or_and_right, exists_or, exists_eq_left, ih1, ih2]

/-- **Theorem 3.18.** Let `M` be the (two-valued, supported) model of the normal program of
world `w`. If the SLPDNF-tree for `Q` is finite and computes the choice expressions `E` in
its successful leaves, then `Q` is true in `M` iff the selection of `w` contains some
composite choice of `expl(Q) = mins(⋃_{C ∈ E} γ(C))`. -/
theorem slpdnf_sound_complete (hs : PreservesWorlds key simp) {w : World key} {M : Set Atom}
    (hM : IsSupported key P w M) {Q : List (Lit Atom)} {E : List (ChoiceExpr AC)}
    (h : Eval key P simp Q .top E) :
    Holds M Q ↔ ∃ κ ∈ mins key (sem key (orList E)), κ ⊆ w.1 := by
  rw [← mem_worldsOf, worldsOf_mins]
  change Holds M Q ↔ w ∈ exprWorlds key (orList E)
  rw [mem_exprWorlds_orList, eval_worlds hs hM h]
  simp

/-! ### Relation with SLDNF-resolution in each world -/

/-- If the SLPDNF-tree for `Q` is finite and computes the choice expressions `E` in its
successful leaves, then a world belongs to the worlds of some of them iff `Q` succeeds by
SLDNF-resolution in the normal program of this world. -/
theorem slpdnf_sldnf (hs : PreservesWorlds key simp) {Q : List (Lit Atom)}
    {E : List (ChoiceExpr AC)} (h : Eval key P simp Q .top E) (w : World key) :
    (∃ C ∈ E, w ∈ exprWorlds key C) ↔ Succ key P w Q := by
  rw [(eval_ok hs h w).1]
  simp

/-- If the SLPDNF-tree for `Q` is finite, then, in every world, `Q` either succeeds or
finitely fails. -/
theorem slpdnf_decided (hs : PreservesWorlds key simp) {Q : List (Lit Atom)}
    {E : List (ChoiceExpr AC)} (h : Eval key P simp Q .top E) (w : World key) :
    Succ key P w Q ∨ FFail key P w Q :=
  (eval_ok hs h w).2 (by simp)

/-- `FiniteSLDNF key P w Q`: the completely extended (leftmost) SLDNF-tree for `Q` in the
normal program of world `w` is finite. A positive literal has a child for each clause, and
all of them must have finite trees. A negative literal requires a finite subsidiary tree
in both cases; the tree continues only if this subsidiary tree finitely fails. This is
stronger than `Succ ∨ FFail`, since a query may succeed even if its tree has infinite
branches (e.g., `p` in the program `p. p ← p.`). -/
inductive FiniteSLDNF (key : AC → Key) (P : GProg Atom AC Key) (w : World key) :
    List (Lit Atom) → Prop
  | nil : FiniteSLDNF key P w []
  | pos {a : Atom} {Q : List (Lit Atom)} :
      (∀ b ∈ clausesW key P w a, FiniteSLDNF key P w (b ++ Q)) →
      FiniteSLDNF key P w (.pos a :: Q)
  | negS {a : Atom} {Q : List (Lit Atom)} :
      FiniteSLDNF key P w [.pos a] → Succ key P w [.pos a] →
      FiniteSLDNF key P w (.neg a :: Q)
  | negF {a : Atom} {Q : List (Lit Atom)} :
      FiniteSLDNF key P w [.pos a] → FFail key P w [.pos a] → FiniteSLDNF key P w Q →
      FiniteSLDNF key P w (.neg a :: Q)

/-- If `a` finitely fails in a world of `C`, this world is kept by the step that resolves
`¬a`, so the step cannot be pruned. -/
theorem mem_negative_step (hs : PreservesWorlds key simp)
    {w : World key} {a : Atom} {C : ChoiceExpr AC} {Ea : List (ChoiceExpr AC)}
    (ha : Eval key P simp [.pos a] .top Ea) (hw : w ∈ exprWorlds key C)
    (hf : FFail key P w [.pos a]) :
    w ∈ exprWorlds key (simp (.conj C (simp (.neg (orList Ea))))) := by
  rw [mem_simp hs, exprWorlds_conj, Set.mem_inter_iff, mem_simp hs, exprWorlds_neg,
    Set.mem_compl_iff, mem_exprWorlds_orList, slpdnf_sldnf hs ha w]
  exact ⟨hw, (succ_ffail_exclusive key P w).2 hf⟩

/-- In every world of `C`, the SLDNF-tree below a node `⟨Q, C⟩` is finite. -/
theorem eval_finite_sldnf (hs : PreservesWorlds key simp) {Q : List (Lit Atom)}
    {C : ChoiceExpr AC} {E : List (ChoiceExpr AC)} (h : Eval key P simp Q C E)
    (w : World key) : w ∈ exprWorlds key C → FiniteSLDNF key P w Q := by
  refine Eval.rec
    (motive_1 := fun Q C _ _ => w ∈ exprWorlds key C → FiniteSLDNF key P w Q)
    (motive_2 := fun rs _ _ => ∀ r ∈ rs, w ∈ exprWorlds key r.2 → FiniteSLDNF key P w r.1)
    ?_ ?_ ?_ ?_ ?_ ?_ h
  · intro _ _; exact .nil
  · intro a Q C E _ ih hw
    refine .pos fun b hb => ?_
    obtain ⟨r, hr, hrb, hwr⟩ := resolvent_of_clause (Q := Q) hs hw hb
    exact hrb ▸ ih r hr hwr
  · intro a Q C Ea E ha _ _ ihSub ihQ hw
    have hfin := ihSub (by simp)
    rcases slpdnf_decided hs ha w with hsa | hfa
    · exact .negS hfin hsa
    · exact .negF hfin hfa (ihQ (mem_negative_step hs ha hw hfa))
  · intro a Q C Ea ha heq ihSub hw
    rcases slpdnf_decided hs ha w with hsa | hfa
    · exact .negS (ihSub (by simp)) hsa
    · have hmem := mem_negative_step hs ha hw hfa
      rw [heq, exprWorlds_bot] at hmem
      exact False.elim hmem
  · intro r hr; cases hr
  · intro Q C rs E Es _ _ ih1 ih2 r hr hw
    rcases List.mem_cons.1 hr with rfl | hr
    · exact ih1 hw
    · exact ih2 r hr hw

/-- If the SLPDNF-tree for `Q` is finite, then the (completely extended) SLDNF-tree for `Q`
is finite in every world. -/
theorem slpdnf_finite_sldnf (hs : PreservesWorlds key simp) {Q : List (Lit Atom)}
    {E : List (ChoiceExpr AC)} (h : Eval key P simp Q .top E) (w : World key) :
    FiniteSLDNF key P w Q :=
  eval_finite_sldnf hs h w (by simp)

/-- Hence, if the SLPDNF-tree for `Q` is finite, SLDNF-resolution is sound and complete
for `Q` in every world. -/
theorem succ_iff_holds (hs : PreservesWorlds key simp) {w : World key} {M : Set Atom}
    (hM : IsSupported key P w M) {Q : List (Lit Atom)} {E : List (ChoiceExpr AC)}
    (h : Eval key P simp Q .top E) : Succ key P w Q ↔ Holds M Q := by
  rw [← slpdnf_sldnf hs h w, eval_worlds hs hM h]
  simp

end Correctness

end SLPDNF
end ChoiceAlgebra
