import CritFPTAS.ContactAsmDefsNodes

/-!
# CONTACT-ASM node CA-K `kAggQ_eq`

Frozen statement: `ContactAsmNodes.lean:38` (`P_kAggQ_eq`, `ContactAsmDefsNodes.lean`). Design log
`formalization/reports/CONTACTASM-design.md` §4.

May assume CA-B1 `ballL_sub`, CA-B2 `ballL_complete` (verbatim, as explicit hypotheses: this file
imports only `ContactAsmDefsNodes`, which does not carry the already-proved node files, so the two
facts are taken as hypotheses rather than imported).

* `decodeR_congr_of_mem_iff`: `DirectedProblem.decodeR` reads its report only through list
  membership (`mem_delSet`, `List.mem_map`; PublicTableBall.lean:547).
* `decKeyQ_eq`: the computable ball list `ballL` decodes the same local key as the official ball
  read, at a live dart, from CA-B1/CA-B2 (membership agreement) through `decKeyQ_eq` and the root's
  `I4.decKey_eq` (IntegT4KFac.lean:292).
* `kStepQ_lt`, `kStepQ_eq`, `kStepQ_gt`: the three cases of one table step of the known schedule
  with `ballReadQ`, each copying the proof shape of the root's `I4.kStep_lt` / `I4.kStep_eq`
  (IntegT4KFac.lean:363, :385) — which are generic in the appended second table except at the
  special layer, where `kStepQ_eq` uses `decKeyQ_eq` in place of `I4.decKey_eq` — and matching, in
  each case, the root's lemma applied to `PublicTable.ballRead`, so both sides of `kAggQ_eq` reduce
  to the same table step at every layer.
* `kAggQ_eq_proof`: induction on `j`, peeling one `tableAgg` layer (`PublicTable.lean:158`) at a
  time via `kStepQ_lt/eq/gt` and the matching root lemma.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS.ContactAsm.N

open Finset
open CritFPTAS.I4 CritFPTAS.KEnum
open scoped RealInnerProductSpace

variable {d : ℕ}

/-! ## Decoding the local key from `ballL` -/

section Decode

variable {V : Type} [Fintype V] [DecidableEq V]

/-- `DirectedProblem.decodeR` reads its report only through list membership: its filter checks
`(z, none) ∈ o` and its `delSet` term is a `biUnion` over `o.toFinset`, so two reports with the
same members decode to the same residual set. -/
theorem decodeR_congr_of_mem_iff (P : DirectedProblem V d) {l₁ l₂ : List V}
    {f : V → V × Option (MoveType V d)} (h : ∀ a, a ∈ l₁ ↔ a ∈ l₂) :
    P.decodeR (l₁.map f) = P.decodeR (l₂.map f) := by
  have hmem : ∀ e : V × Option (MoveType V d), e ∈ l₁.map f ↔ e ∈ l₂.map f := by
    intro e
    simp only [List.mem_map]
    exact exists_congr fun a => and_congr (h a) Iff.rfl
  have htf : (l₁.map f).toFinset = (l₂.map f).toFinset := by
    ext e; simpa using hmem e
  unfold DirectedProblem.decodeR DirectedProblem.delSet
  rw [htf]
  congr 1
  ext z
  simp only [Finset.mem_filter]
  exact and_congr_right fun _ => hmem (z, none)

/-- **The computable ball list `ballL` decodes the same local key as the official ball read**, at
a live dart and *at every radius `Rb`* (no relation to `rt` is needed: both reports list the same
`G[S]`-ball of radius `Rb` by CA-B1/CA-B2, and `decKey` reads a report only through `decodeR`,
hence only through membership). -/
theorem decKeyQ_eq (hB1 : P_ballL_sub (d := d)) (hB2 : P_ballL_complete (d := d))
    (P : DirectedProblem V d) {rt Rb t : ℕ} (w : Word d t) {st : WalkState V}
    (hst : P.run w = some st) :
    decKey P rt st.pred st.cur
        ((ballL P Rb st.pred st.cur).map fun a => (a, P.pastType w a)) =
      decKey P rt st.pred st.cur
        ((P.gsBall Rb st.cur).toList.map fun a => (a, P.pastType w a)) := by
  have hmem : ∀ z, z ∈ ballL P Rb st.pred st.cur ↔ z ∈ (P.gsBall Rb st.cur).toList := by
    intro z
    rw [Finset.mem_toList]
    exact ⟨fun h => hB1 P Rb st.pred st.cur z h, fun h => hB2 P w st hst Rb z h⟩
  unfold decKey
  rw [decodeR_congr_of_mem_iff P hmem]

end Decode

/-! ## One table step of the known schedule with `ballReadQ` -/

section Step

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **Below the special layer**, the step with `ballReadQ` appended is the known product alone
(copy of the root's `I4.kStep_lt`, IntegT4KFac.lean:363, generic in the appended table: the proof
uses only `tableStep_liftLeft`/`tableStep_substTab_ne`, which hold for any public table). -/
theorem kStepQ_lt (P : DirectedProblem V d) (rt Rb : ℕ) (𝔗K : PublicTable V d) (c : CPRepT V d)
    (s₀ : ℕ) (ℓs : Letter d) (useStep : Bool)
    (spec : BallView d rt × (Letter d → Bool) → Letter d → ℚ) {j : ℕ} (hj : j < s₀)
    (w : Word d j) (ℓ : Letter d) :
    tableStep P ((substTab 𝔗K s₀ ℓs).append (ballReadQ P Rb))
        (kMatsE (sched P rt (substTab 𝔗K s₀ ℓs).k c s₀ ℓs useStep spec)) w ℓ =
      tableStep P 𝔗K (toTM c.ops 𝔗K.k) w ℓ := by
  have h1 := tableStep_congr_time P ((substTab 𝔗K s₀ ℓs).append (ballReadQ P Rb))
    (N := kMatsE (sched P rt (substTab 𝔗K s₀ ℓs).k c s₀ ℓs useStep spec))
    (N' := TableMats.liftLeft (substTab 𝔗K s₀ ℓs) (ballReadQ P Rb)
      (toTM c.ops (substTab 𝔗K s₀ ℓs).k))
    (fun p cur ℓ' o => ?_) w ℓ
  · exact h1.trans ((tableStep_liftLeft P _ _ _ w ℓ).trans
      (tableStep_substTab_ne P 𝔗K _ w ℓ (by omega)))
  · show ratOp (sched P rt (substTab 𝔗K s₀ ℓs).k c s₀ ℓs useStep spec j p cur ℓ' (List.ofFn o)) =
      ratOp (c.mat (j, p, cur, ℓ', List.ofFn (fun i => o (Fin.castAdd (ballReadQ P Rb).k i))))
    simp only [sched, hj, if_true]
    exact congrArg (fun L => ratOp (c.mat (j, p, cur, ℓ', L)))
      (ofFn_take_castAdd (m := (substTab 𝔗K s₀ ℓs).k) (n := (ballReadQ P Rb).k) o)

/-- **The special layer with `ballReadQ`**: the step reduces to the decoded coefficient at the
raw `decKey` of the `ballL` report (no appeal to `locKey`, hence no radius hypothesis), times the
known step at `ℓs` (or the identity) — same shape as the root's `I4.kStep_eq`
(IntegT4KFac.lean:385), stopping one rewrite short of it (before `I4.decKey_eq`). -/
theorem kStepQ_eq (P : DirectedProblem V d) (rt Rb : ℕ) (𝔗K : PublicTable V d)
    (c : CPRepT V d) (s₀ : ℕ) (ℓs : Letter d) (useStep : Bool)
    (spec : BallView d rt × (Letter d → Bool) → Letter d → ℚ) (w : Word d s₀)
    {st : WalkState V} (hst : P.run w = some st) (ℓ : Letter d) :
    tableStep P ((substTab 𝔗K s₀ ℓs).append (ballReadQ P Rb))
        (kMatsE (sched P rt (substTab 𝔗K s₀ ℓs).k c s₀ ℓs useStep spec)) w ℓ =
      ((spec (decKey P rt st.pred st.cur
          ((ballL P Rb st.pred st.cur).map fun a => (a, P.pastType w a))) ℓ : ℚ) : ℝ) •
        (bif useStep then tableStep P 𝔗K (toTM c.ops 𝔗K.k) w ℓs
          else ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin c.r))) := by
  set key : BallView d rt × (Letter d → Bool) :=
    decKey P rt st.pred st.cur ((ballL P Rb st.pred st.cur).map fun a => (a, P.pastType w a))
    with hkeydef
  have hkey0 : ∀ A : Fin (substTab 𝔗K s₀ ℓs).k → List V,
      sched P rt (substTab 𝔗K s₀ ℓs).k c s₀ ℓs useStep spec s₀ st.pred st.cur ℓ
        (List.ofFn (P.report w (Fin.append A
          (fun _ : Fin (ballReadQ P Rb).k => ballL P Rb st.pred st.cur)) :
          Fin ((substTab 𝔗K s₀ ℓs).append (ballReadQ P Rb)).k → TrialReport V d)) =
      spec key ℓ •
        (bif useStep then c.mat (s₀, st.pred, st.cur, ℓs, List.ofFn (P.report w A)) else 1) := by
    intro A
    have hb : (List.ofFn (P.report w
        (fun _ : Fin (ballReadQ P Rb).k => ballL P Rb st.pred st.cur))).headD [] =
        (ballL P Rb st.pred st.cur).map fun a => (a, P.pastType w a) := by
      show (List.ofFn (P.report (k := 1) w (fun _ => ballL P Rb st.pred st.cur))).headD [] = _
      simp [List.ofFn_succ, DirectedProblem.report]
    simp only [sched, lt_irrefl, if_false, if_true]
    rw [take_report_append, drop_report_append, hb, hkeydef]
  have hkey : ∀ A : Fin (substTab 𝔗K s₀ ℓs).k → List V,
      sched P rt (substTab 𝔗K s₀ ℓs).k c s₀ ℓs useStep spec s₀ st.pred st.cur ℓ
        (List.ofFn (P.report w (Fin.append A
          (fun _ : Fin (ballReadQ P Rb).k => ballL P Rb st.pred st.cur)) :
          Fin ((substTab 𝔗K s₀ ℓs).k + (ballReadQ P Rb).k) → TrialReport V d)) =
      spec key ℓ •
        (bif useStep then c.mat (s₀, st.pred, st.cur, ℓs, List.ofFn (P.report w A)) else 1) :=
    hkey0
  unfold tableStep
  rw [hst]
  simp only []
  rw [PublicTable.append_supp_eval]
  refine (sum_piFinset_append (m := (substTab 𝔗K s₀ ℓs).k) (n := (ballReadQ P Rb).k)
    _ _ (fun T =>
      (∏ i : Fin ((substTab 𝔗K s₀ ℓs).append (ballReadQ P Rb)).k,
        (((substTab 𝔗K s₀ ℓs).append (ballReadQ P Rb)).law i s₀ st.pred st.cur ℓ
          (T i) : ℝ)) •
        kMatsE (sched P rt (substTab 𝔗K s₀ ℓs).k c s₀ ℓs useStep spec) s₀ st.pred st.cur ℓ
          (P.report w T))).trans ?_
  have hball : (fun j => (ballReadQ P Rb).supp j s₀ st.pred st.cur ℓ) =
      fun _ => ({ballL P Rb st.pred st.cur} : Finset (List V)) := rfl
  rw [hball, Fintype.piFinset_singleton]
  simp only [Finset.sum_singleton, PublicTable.prod_law_append]
  have hlaw2 : ∏ j : Fin (ballReadQ P Rb).k,
      (((ballReadQ P Rb).law j s₀ st.pred st.cur ℓ (ballL P Rb st.pred st.cur) : ℚ) : ℝ) = 1 := by
    refine Finset.prod_eq_one fun j _ => ?_
    simp [ballReadQ]
  have hlaw1 : ∀ A : Fin (substTab 𝔗K s₀ ℓs).k → List V,
      ∏ i : Fin (substTab 𝔗K s₀ ℓs).k,
          (((substTab 𝔗K s₀ ℓs).law i s₀ st.pred st.cur ℓ (A i) : ℚ) : ℝ) =
        ∏ i : Fin 𝔗K.k, ((𝔗K.law i s₀ st.pred st.cur ℓs (A i) : ℚ) : ℝ) := by
    intro A; simp only [substTab, if_true]; rfl
  have hsupp1 : (fun i => (substTab 𝔗K s₀ ℓs).supp i s₀ st.pred st.cur ℓ) =
      fun i : Fin 𝔗K.k => 𝔗K.supp i s₀ st.pred st.cur ℓs := by
    funext i; simp [substTab]
  simp only [hlaw2, mul_one]
  simp only [kMatsE]
  rw [hsupp1]
  simp only [hkey, hlaw1, ratOp_smul]
  cases useStep
  · simp only [cond_false, ratOp_one, smul_smul]
    rw [← Finset.sum_smul, ← Finset.sum_mul]
    congr 1
    convert one_mul ((spec key ℓ : ℚ) : ℝ) using 2
    exact 𝔗K.sum_prod_law s₀ st.pred st.cur ℓs
  · simp only [cond_true, smul_smul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [mul_comm]
    rfl

/-- **The special layer with `PublicTable.ballRead`**: the same reduction, for the official ball
read, stopping at the raw `decKey` of its report (one rewrite short of the root's `I4.kStep_eq`,
before `I4.decKey_eq`; same tactic script with `ballReadQ`/`ballL` replaced by
`PublicTable.ballRead`/`(P.gsBall Rb st.cur).toList`). -/
theorem kStepOfficial_eq (P : DirectedProblem V d) (rt Rb : ℕ) (𝔗K : PublicTable V d)
    (c : CPRepT V d) (s₀ : ℕ) (ℓs : Letter d) (useStep : Bool)
    (spec : BallView d rt × (Letter d → Bool) → Letter d → ℚ) (w : Word d s₀)
    {st : WalkState V} (hst : P.run w = some st) (ℓ : Letter d) :
    tableStep P ((substTab 𝔗K s₀ ℓs).append (PublicTable.ballRead P Rb))
        (kMatsE (sched P rt (substTab 𝔗K s₀ ℓs).k c s₀ ℓs useStep spec)) w ℓ =
      ((spec (decKey P rt st.pred st.cur
          ((P.gsBall Rb st.cur).toList.map fun a => (a, P.pastType w a))) ℓ : ℚ) : ℝ) •
        (bif useStep then tableStep P 𝔗K (toTM c.ops 𝔗K.k) w ℓs
          else ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin c.r))) := by
  set key : BallView d rt × (Letter d → Bool) :=
    decKey P rt st.pred st.cur ((P.gsBall Rb st.cur).toList.map fun a => (a, P.pastType w a))
    with hkeydef
  have hkey0 : ∀ A : Fin (substTab 𝔗K s₀ ℓs).k → List V,
      sched P rt (substTab 𝔗K s₀ ℓs).k c s₀ ℓs useStep spec s₀ st.pred st.cur ℓ
        (List.ofFn (P.report w (Fin.append A
          (fun _ : Fin (PublicTable.ballRead P Rb).k => (P.gsBall Rb st.cur).toList)) :
          Fin ((substTab 𝔗K s₀ ℓs).append (PublicTable.ballRead P Rb)).k → TrialReport V d)) =
      spec key ℓ •
        (bif useStep then c.mat (s₀, st.pred, st.cur, ℓs, List.ofFn (P.report w A)) else 1) := by
    intro A
    have hb : (List.ofFn (P.report w
        (fun _ : Fin (PublicTable.ballRead P Rb).k => (P.gsBall Rb st.cur).toList))).headD [] =
        (P.gsBall Rb st.cur).toList.map fun a => (a, P.pastType w a) := by
      show (List.ofFn (P.report (k := 1) w
        (fun _ => (P.gsBall Rb st.cur).toList))).headD [] = _
      simp [List.ofFn_succ, DirectedProblem.report]
    simp only [sched, lt_irrefl, if_false, if_true]
    rw [take_report_append, drop_report_append, hb, hkeydef]
  have hkey : ∀ A : Fin (substTab 𝔗K s₀ ℓs).k → List V,
      sched P rt (substTab 𝔗K s₀ ℓs).k c s₀ ℓs useStep spec s₀ st.pred st.cur ℓ
        (List.ofFn (P.report w (Fin.append A
          (fun _ : Fin (PublicTable.ballRead P Rb).k => (P.gsBall Rb st.cur).toList)) :
          Fin ((substTab 𝔗K s₀ ℓs).k + (PublicTable.ballRead P Rb).k) → TrialReport V d)) =
      spec key ℓ •
        (bif useStep then c.mat (s₀, st.pred, st.cur, ℓs, List.ofFn (P.report w A)) else 1) :=
    hkey0
  unfold tableStep
  rw [hst]
  simp only []
  rw [PublicTable.append_supp_eval]
  refine (sum_piFinset_append (m := (substTab 𝔗K s₀ ℓs).k) (n := (PublicTable.ballRead P Rb).k)
    _ _ (fun T =>
      (∏ i : Fin ((substTab 𝔗K s₀ ℓs).append (PublicTable.ballRead P Rb)).k,
        (((substTab 𝔗K s₀ ℓs).append (PublicTable.ballRead P Rb)).law i s₀ st.pred st.cur ℓ
          (T i) : ℝ)) •
        kMatsE (sched P rt (substTab 𝔗K s₀ ℓs).k c s₀ ℓs useStep spec) s₀ st.pred st.cur ℓ
          (P.report w T))).trans ?_
  have hball : (fun j => (PublicTable.ballRead P Rb).supp j s₀ st.pred st.cur ℓ) =
      fun _ => ({(P.gsBall Rb st.cur).toList} : Finset (List V)) := rfl
  rw [hball, Fintype.piFinset_singleton]
  simp only [Finset.sum_singleton, PublicTable.prod_law_append]
  have hlaw2 : ∏ j : Fin (PublicTable.ballRead P Rb).k,
      (((PublicTable.ballRead P Rb).law j s₀ st.pred st.cur ℓ
        (P.gsBall Rb st.cur).toList : ℚ) : ℝ) = 1 := by
    refine Finset.prod_eq_one fun j _ => ?_
    simp [PublicTable.ballRead]
  have hlaw1 : ∀ A : Fin (substTab 𝔗K s₀ ℓs).k → List V,
      ∏ i : Fin (substTab 𝔗K s₀ ℓs).k,
          (((substTab 𝔗K s₀ ℓs).law i s₀ st.pred st.cur ℓ (A i) : ℚ) : ℝ) =
        ∏ i : Fin 𝔗K.k, ((𝔗K.law i s₀ st.pred st.cur ℓs (A i) : ℚ) : ℝ) := by
    intro A; simp only [substTab, if_true]; rfl
  have hsupp1 : (fun i => (substTab 𝔗K s₀ ℓs).supp i s₀ st.pred st.cur ℓ) =
      fun i : Fin 𝔗K.k => 𝔗K.supp i s₀ st.pred st.cur ℓs := by
    funext i; simp [substTab]
  simp only [hlaw2, mul_one]
  simp only [kMatsE]
  rw [hsupp1]
  simp only [hkey, hlaw1, ratOp_smul]
  cases useStep
  · simp only [cond_false, ratOp_one, smul_smul]
    rw [← Finset.sum_smul, ← Finset.sum_mul]
    congr 1
    convert one_mul ((spec key ℓ : ℚ) : ℝ) using 2
    exact 𝔗K.sum_prod_law s₀ st.pred st.cur ℓs
  · simp only [cond_true, smul_smul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [mul_comm]
    rfl

/-- **The two special-layer steps agree**: combine `kStepQ_eq`, `kStepOfficial_eq` and
`decKeyQ_eq` (CA-B1/CA-B2 give the same decoded key for `ballL` and the official ball, at any
radius). -/
theorem kStepBoth_eq (hB1 : P_ballL_sub (d := d)) (hB2 : P_ballL_complete (d := d))
    (P : DirectedProblem V d) (rt Rb : ℕ) (𝔗K : PublicTable V d) (c : CPRepT V d) (s₀ : ℕ)
    (ℓs : Letter d) (useStep : Bool) (spec : BallView d rt × (Letter d → Bool) → Letter d → ℚ)
    (w : Word d s₀) {st : WalkState V} (hst : P.run w = some st) (ℓ : Letter d) :
    tableStep P ((substTab 𝔗K s₀ ℓs).append (ballReadQ P Rb))
        (kMatsE (sched P rt (substTab 𝔗K s₀ ℓs).k c s₀ ℓs useStep spec)) w ℓ =
      tableStep P ((substTab 𝔗K s₀ ℓs).append (PublicTable.ballRead P Rb))
        (kMatsE (sched P rt (substTab 𝔗K s₀ ℓs).k c s₀ ℓs useStep spec)) w ℓ := by
  rw [kStepQ_eq P rt Rb 𝔗K c s₀ ℓs useStep spec w hst ℓ,
    kStepOfficial_eq P rt Rb 𝔗K c s₀ ℓs useStep spec w hst ℓ, decKeyQ_eq hB1 hB2 P w hst]

/-- **Above the special layer**, the step is the identity, for either appended table (`sched`
returns the constant matrix `1`). -/
theorem kStepQ_gt (P : DirectedProblem V d) (rt : ℕ) (𝔗K : PublicTable V d) (c : CPRepT V d)
    (s₀ : ℕ) (ℓs : Letter d) (useStep : Bool)
    (spec : BallView d rt × (Letter d → Bool) → Letter d → ℚ) (𝔗₂ : PublicTable V d) {j : ℕ}
    (hj : s₀ < j) (w : Word d j) (ℓ : Letter d) :
    tableStep P ((substTab 𝔗K s₀ ℓs).append 𝔗₂)
        (kMatsE (sched P rt (substTab 𝔗K s₀ ℓs).k c s₀ ℓs useStep spec)) w ℓ =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin c.r)) := by
  rw [tableStep_congr_time P ((substTab 𝔗K s₀ ℓs).append 𝔗₂)
    (N' := fun (_ : ℕ) (_ : Option V) (_ : V) (_ : Letter d)
      (_ : Fin ((substTab 𝔗K s₀ ℓs).append 𝔗₂).k → TrialReport V d) =>
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin c.r)))
    (fun p c' ℓ' o => by
      simp only [kMatsE, sched, if_neg (show ¬ j < s₀ by omega),
        if_neg (show j ≠ s₀ by omega), ratOp_one]) w ℓ]
  exact tableStep_const_id P _ w ℓ

end Step

/-! ## Assembling the aggregate -/

section Agg

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **CA-K** (`kAggQ_eq`): induction on `j`, peeling one `tableAgg` layer at a time via
`kStepQ_lt/eq/gt` matched against the root's `I4.kStep_lt`/`I4.kStep_eq`/`tableStep_const_id`
applied to `PublicTable.ballRead`. -/
theorem kAggQ_eq_proof (hB1 : P_ballL_sub (d := d)) (hB2 : P_ballL_complete (d := d))
    (P : DirectedProblem V d) (rt Rb : ℕ) (𝔗K : PublicTable V d) (c : CPRepT V d) (s₀ : ℕ)
    (ℓs : Letter d) (useStep : Bool)
    (spec : BallView d rt × (Letter d → Bool) → Letter d → ℚ) :
    ∀ (j : ℕ) (w : Word d j), P.live w →
      tableAgg P ((substTab 𝔗K s₀ ℓs).append (ballReadQ P Rb)) (ratVec c.u)
          (kMatsE (sched P rt (substTab 𝔗K s₀ ℓs).k c s₀ ℓs useStep spec)) j w =
        tableAgg P ((substTab 𝔗K s₀ ℓs).append (PublicTable.ballRead P Rb)) (ratVec c.u)
          (kMatsE (sched P rt (substTab 𝔗K s₀ ℓs).k c s₀ ℓs useStep spec)) j w
  | 0, _, _ => rfl
  | m + 1, w, hw => by
    have hw' : (P.run w).isSome = true := hw
    obtain ⟨st, hst⟩ := Option.isSome_iff_exists.1 hw'
    have hbind : (P.run (Fin.tail w)).bind (fun st' => P.step st' (w 0)) = some st := by
      rw [← hst]; rfl
    obtain ⟨st', hst', -⟩ := Option.bind_eq_some_iff.1 hbind
    have hliveTail : P.live (Fin.tail w) := by
      show (P.run (Fin.tail w)).isSome = true
      rw [hst']
      rfl
    have ih := kAggQ_eq_proof hB1 hB2 P rt Rb 𝔗K c s₀ ℓs useStep spec m (Fin.tail w) hliveTail
    rcases Nat.lt_trichotomy m s₀ with hlt | heq | hgt
    · show tableStep P _ (kMatsE _) (Fin.tail w) (w 0)
          (tableAgg P _ (ratVec c.u) (kMatsE _) m (Fin.tail w)) =
        tableStep P _ (kMatsE _) (Fin.tail w) (w 0)
          (tableAgg P _ (ratVec c.u) (kMatsE _) m (Fin.tail w))
      rw [ih]
      congr 1
      rw [kStepQ_lt P rt Rb 𝔗K c s₀ ℓs useStep spec hlt (Fin.tail w) (w 0),
        I4.kStep_lt P rt Rb 𝔗K c s₀ ℓs useStep spec hlt (Fin.tail w) (w 0)]
    · subst heq
      show tableStep P _ (kMatsE _) (Fin.tail w) (w 0)
          (tableAgg P _ (ratVec c.u) (kMatsE _) m (Fin.tail w)) =
        tableStep P _ (kMatsE _) (Fin.tail w) (w 0)
          (tableAgg P _ (ratVec c.u) (kMatsE _) m (Fin.tail w))
      rw [ih]
      congr 1
      exact kStepBoth_eq hB1 hB2 P rt Rb 𝔗K c m ℓs useStep spec (Fin.tail w) hst' (w 0)
    · show tableStep P _ (kMatsE _) (Fin.tail w) (w 0)
          (tableAgg P _ (ratVec c.u) (kMatsE _) m (Fin.tail w)) =
        tableStep P _ (kMatsE _) (Fin.tail w) (w 0)
          (tableAgg P _ (ratVec c.u) (kMatsE _) m (Fin.tail w))
      rw [ih]
      congr 1
      rw [kStepQ_gt P rt 𝔗K c s₀ ℓs useStep spec (ballReadQ P Rb) hgt (Fin.tail w) (w 0),
        kStepQ_gt P rt 𝔗K c s₀ ℓs useStep spec (PublicTable.ballRead P Rb) hgt (Fin.tail w) (w 0)]

end Agg

/-- Node **CA-K**, verbatim (the implication from CA-B1/CA-B2). -/
theorem kAggQ_eq (hB1 : P_ballL_sub (d := d)) (hB2 : P_ballL_complete (d := d)) :
    P_kAggQ_eq (d := d) := by
  intro V _ _ P rt Rb 𝔗K c s₀ ℓs useStep spec j w hw
  exact kAggQ_eq_proof hB1 hB2 P rt Rb 𝔗K c s₀ ℓs useStep spec j w hw

end CritFPTAS.ContactAsm.N
