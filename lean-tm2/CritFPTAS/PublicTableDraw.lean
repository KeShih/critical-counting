import CritFPTAS.PublicTableLemmas

/-!
# Public tables: the draw-average semantics (algorithm.md §2)

Source: `proof/algorithm.md` §2:

> One matrix at each departure reads all trials jointly, also seeing the current raw data. Trials
> at different departures are conditionally independent given the raw path. … Average the scalar
> product over the draws for each raw path.

`PublicTable.lean` defines the value of a table reading at a history `w` as
`⟪v, tableAgg P 𝔗 u M t w⟫`, where `tableAgg` multiplies the **per-step** draw averages
`tableStep` ("by conditional independence of trials at different departures the draw average of
the product is the product of the per-step averages").  This file proves that claim from the
literal reading of the source.

* `stepHist t w j` is the history before the `j`-th most recent departure of `w` (so the departure
  `j` has raw letter `w j`); `stepHist_fst` / `stepHist_snd` identify it with the suffix
  `(w (j+1), …, w (t-1))` of length `t - (j+1)`.
* At the departure after a history `h` with letter `ℓ` the trials draw a joint tuple
  `T ∈ stepSupp h ℓ` (the product of the trial supports at the context `(|h|, pred, cur, ℓ)`) with
  weight `stepWeight h ℓ T = ∏_i law_i(T_i)` and the matrix `stepMat M h ℓ T = M(…, report_h(T))`.
  A dead history has no departure: one dummy draw of weight `1` and the identity matrix ("`1` on
  dead moves").
* A **draw sequence** `D : Fin t → Fin k → List V` chooses a joint tuple at every departure; the
  joint law is the product law `jointWeight w D = ∏_j stepWeight(D j)` on
  `jointSupp w = ∏_j stepSupp_j` (independence across departures, `sum_jointWeight`), and the
  pathwise product is `jointProd M w D = M(o_{t-1}) ⋯ M(o_0)` with `o_j` the report at departure
  `j` (most recent leftmost).
* `drawAvg u v M t w = ∑_D jointWeight w D · ⟪v, jointProd M w D u⟫` is the average of the scalar
  product over the draws, and `drawAvg_eq` proves it equals `⟪v, tableAgg P 𝔗 u M t w⟫` for every
  history (live or dead).
-/

namespace CritFPTAS

open Finset
open scoped RealInnerProductSpace

/-- A sum over `∏_{j < t+1} s j` splits into the first coordinate and the rest (`Fin.cons`). -/
theorem sum_piFinset_succ {β X : Type*} [AddCommMonoid X] {t : ℕ} (s : Fin (t + 1) → Finset β)
    (F : (Fin (t + 1) → β) → X) :
    ∑ D ∈ Fintype.piFinset s, F D =
      ∑ a ∈ s 0, ∑ D' ∈ Fintype.piFinset (fun j => s j.succ), F (Fin.cons a D') := by
  rw [← Finset.sum_product' (f := fun a D' => F (Fin.cons a D'))]
  refine Finset.sum_nbij' (fun D => (D 0, Fin.tail D)) (fun p => Fin.cons p.1 p.2) ?_ ?_ ?_ ?_ ?_
  · intro D hD
    simp only [Fintype.mem_piFinset] at hD
    simp only [Finset.mem_product, Fintype.mem_piFinset]
    exact ⟨hD 0, fun j => hD j.succ⟩
  · rintro ⟨a, D'⟩ h
    simp only [Finset.mem_product, Fintype.mem_piFinset] at h
    simp only [Fintype.mem_piFinset]
    intro j
    refine Fin.cases ?_ (fun j => ?_) j
    · simpa using h.1
    · simpa using h.2 j
  · intro D _
    exact Fin.cons_self_tail D
  · rintro ⟨a, D'⟩ _
    simp
  · intro D _
    simp only [Fin.cons_self_tail]

section Draw

variable {V : Type*} [DecidableEq V] {d : ℕ} (P : DirectedProblem V d) (𝔗 : PublicTable V d)

/-! ## One departure -/

/-- The joint draws at the departure after the history `h` with raw letter `ℓ`: the product of
the trial supports at the context `(|h|, pred, cur, ℓ)` of the state of `h`; on a dead history
(no departure) a single dummy draw. -/
def stepSupp {t : ℕ} (h : Word d t) (ℓ : Letter d) : Finset (Fin 𝔗.k → List V) :=
  match P.run h with
  | some st => Fintype.piFinset fun i => 𝔗.supp i t st.pred st.cur ℓ
  | none => {fun _ => []}

/-- The probability of the joint draw `T` at the departure after `h` with letter `ℓ`: the product
`∏_i law_i(T_i)` of the independent trial laws (`1` for the dummy draw of a dead history). -/
noncomputable def stepWeight {t : ℕ} (h : Word d t) (ℓ : Letter d) (T : Fin 𝔗.k → List V) : ℝ :=
  match P.run h with
  | some st => ∏ i, (𝔗.law i t st.pred st.cur ℓ (T i) : ℝ)
  | none => 1

/-- The matrix read at the departure after `h` with letter `ℓ` and joint draw `T`: the reading
matrix at the time, incoming dart, raw letter and joint report of `T` (the identity on a dead
history). -/
noncomputable def stepMat {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (M : TableMats V d 𝔗.k E) {t : ℕ} (h : Word d t) (ℓ : Letter d) (T : Fin 𝔗.k → List V) :
    E →L[ℝ] E :=
  match P.run h with
  | some st => M t st.pred st.cur ℓ (P.report h T)
  | none => ContinuousLinearMap.id ℝ E

/-- The step weights form a probability law on the step support. -/
theorem sum_stepWeight {t : ℕ} (h : Word d t) (ℓ : Letter d) :
    ∑ T ∈ stepSupp P 𝔗 h ℓ, stepWeight P 𝔗 h ℓ T = 1 := by
  rcases hr : P.run h with _ | st
  · simp [stepSupp, stepWeight, hr]
  · simp only [stepSupp, stepWeight, hr]
    exact 𝔗.sum_prod_law _ _ _ _

/-- The step weights are nonnegative. -/
theorem stepWeight_nonneg {t : ℕ} (h : Word d t) (ℓ : Letter d) (T : Fin 𝔗.k → List V) :
    0 ≤ stepWeight P 𝔗 h ℓ T := by
  rcases hr : P.run h with _ | st
  · simp [stepWeight, hr]
  · simp only [stepWeight, hr]
    exact 𝔗.prod_law_nonneg _ _ _ _ T

/-- **The table step is the draw average at one departure**:
`tableStep h ℓ = ∑_T stepWeight(T) • stepMat(T)`. -/
theorem tableStep_eq_sum {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (M : TableMats V d 𝔗.k E) {t : ℕ} (h : Word d t) (ℓ : Letter d) :
    tableStep P 𝔗 M h ℓ =
      ∑ T ∈ stepSupp P 𝔗 h ℓ, stepWeight P 𝔗 h ℓ T • stepMat P 𝔗 M h ℓ T := by
  rcases hr : P.run h with _ | st
  · simp [tableStep, stepSupp, stepWeight, stepMat, hr]
  · simp only [tableStep, stepSupp, stepWeight, stepMat, hr]

/-! ## The histories before the departures of a history -/

/-- `stepHist t w j`: the history before the `j`-th most recent departure of `w` (whose raw letter
is `w j`), as a pair (length, word).  See `stepHist_fst`, `stepHist_snd`. -/
def stepHist : (t : ℕ) → Word d t → Fin t → Σ t' : ℕ, Word d t'
  | 0, _, j => j.elim0
  | t + 1, w, j => Fin.cases ⟨t, Fin.tail w⟩ (fun j' => stepHist t (Fin.tail w) j') j

@[simp] theorem stepHist_zero {t : ℕ} (w : Word d (t + 1)) :
    stepHist (t + 1) w 0 = ⟨t, Fin.tail w⟩ := rfl

@[simp] theorem stepHist_succ {t : ℕ} (w : Word d (t + 1)) (j : Fin t) :
    stepHist (t + 1) w j.succ = stepHist t (Fin.tail w) j := rfl

/-- The history before departure `j` has length `t - (j+1)`. -/
theorem stepHist_fst : ∀ (t : ℕ) (w : Word d t) (j : Fin t), (stepHist t w j).1 = t - (j + 1)
  | 0, _, j => j.elim0
  | t + 1, w, j => by
    refine Fin.cases ?_ (fun j' => ?_) j
    · simp
    · rw [stepHist_succ, stepHist_fst t (Fin.tail w) j', Fin.val_succ]
      omega

/-- The history before departure `j` is the suffix `(w (j+1), …, w (t-1))` of `w`. -/
theorem stepHist_snd : ∀ (t : ℕ) (w : Word d t) (j : Fin t) (i : ℕ)
    (hi : i < (stepHist t w j).1),
    (stepHist t w j).2 ⟨i, hi⟩ =
      w ⟨i + j + 1, by have := stepHist_fst t w j; omega⟩
  | 0, _, j, _, _ => j.elim0
  | t + 1, w, j, i, hi => by
    revert hi
    refine Fin.cases ?_ (fun j' => ?_) j
    · intro hi
      simp only [stepHist_zero]
      rfl
    · intro hi
      simp only [stepHist_succ] at hi ⊢
      rw [stepHist_snd t (Fin.tail w) j' i hi]
      simp only [Fin.tail, Fin.val_succ]
      congr 1

/-! ## Draw sequences along a history -/

/-- The joint support of draw sequences along `w`: a joint draw at every departure. -/
def jointSupp (t : ℕ) (w : Word d t) : Finset (Fin t → Fin 𝔗.k → List V) :=
  Fintype.piFinset fun j => stepSupp P 𝔗 (stepHist t w j).2 (w j)

/-- The probability of a draw sequence: the product of the step laws (trials at different
departures are independent given the raw path). -/
noncomputable def jointWeight (t : ℕ) (w : Word d t) (D : Fin t → Fin 𝔗.k → List V) : ℝ :=
  ∏ j, stepWeight P 𝔗 (stepHist t w j).2 (w j) (D j)

/-- The pathwise product `M(o_0) M(o_1) ⋯ M(o_{t-1})` of a draw sequence, where `o_j` is the joint
report at departure `j` (`j = 0` the most recent, so it acts last). -/
noncomputable def jointProd {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (M : TableMats V d 𝔗.k E) (t : ℕ) (w : Word d t) (D : Fin t → Fin 𝔗.k → List V) :
    E →L[ℝ] E :=
  (List.ofFn fun j => stepMat P 𝔗 M (stepHist t w j).2 (w j) (D j)).prod

/-- **The draw average of the scalar product** at the raw path `w` (algorithm.md §2, "average the
scalar product over the draws for each raw path"). -/
noncomputable def drawAvg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (u v : E)
    (M : TableMats V d 𝔗.k E) (t : ℕ) (w : Word d t) : ℝ :=
  ∑ D ∈ jointSupp P 𝔗 t w, jointWeight P 𝔗 t w D * ⟪v, jointProd P 𝔗 M t w D u⟫

/-- The joint law of draw sequences is a probability law. -/
theorem sum_jointWeight (t : ℕ) (w : Word d t) :
    ∑ D ∈ jointSupp P 𝔗 t w, jointWeight P 𝔗 t w D = 1 := by
  unfold jointSupp jointWeight
  rw [← Finset.prod_univ_sum (fun j => stepSupp P 𝔗 (stepHist t w j).2 (w j))
    (fun j T => stepWeight P 𝔗 (stepHist t w j).2 (w j) T)]
  exact Finset.prod_eq_one fun j _ => sum_stepWeight P 𝔗 _ _

/-- The joint weights are nonnegative. -/
theorem jointWeight_nonneg (t : ℕ) (w : Word d t) (D : Fin t → Fin 𝔗.k → List V) :
    0 ≤ jointWeight P 𝔗 t w D :=
  Finset.prod_nonneg fun _ _ => stepWeight_nonneg P 𝔗 _ _ _

/-- Vector form of the draw average: the average of the pathwise products applied to `u` is the
aggregate `tableAgg`. -/
theorem sum_jointProd_eq_tableAgg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u : E) (M : TableMats V d 𝔗.k E) :
    ∀ (t : ℕ) (w : Word d t),
      ∑ D ∈ jointSupp P 𝔗 t w, jointWeight P 𝔗 t w D • jointProd P 𝔗 M t w D u =
        tableAgg P 𝔗 u M t w
  | 0, w => by
    simp [jointSupp, jointWeight, jointProd, tableAgg, Fintype.piFinset_of_isEmpty]
  | t + 1, w => by
    rw [tableAgg, ← sum_jointProd_eq_tableAgg u M t (Fin.tail w), tableStep_eq_sum,
      _root_.sum_apply]
    unfold jointSupp
    rw [sum_piFinset_succ]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [_root_.smul_apply, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun D' _ => ?_
    have hW : jointWeight P 𝔗 (t + 1) w (Fin.cons a D') =
        stepWeight P 𝔗 (Fin.tail w) (w 0) a * jointWeight P 𝔗 t (Fin.tail w) D' := by
      simp only [jointWeight, Fin.prod_univ_succ, stepHist_zero, stepHist_succ, Fin.cons_zero,
        Fin.cons_succ]
      rfl
    have hP : jointProd P 𝔗 M (t + 1) w (Fin.cons a D') =
        stepMat P 𝔗 M (Fin.tail w) (w 0) a * jointProd P 𝔗 M t (Fin.tail w) D' := by
      simp only [jointProd, List.ofFn_succ, List.prod_cons, stepHist_zero, stepHist_succ,
        Fin.cons_zero, Fin.cons_succ]
      rfl
    rw [hW, hP, mul_apply_eq_comp, map_smul, smul_smul]

/-- **Draw-average semantics** (algorithm.md §2): for every raw path `w` (live or dead), the average
over all draw sequences — independent across departures, each step with the product law of its
trials — of the scalar product `⟪v, M(o_0) ⋯ M(o_{t-1}) u⟫` equals the value
`⟪v, tableAgg P 𝔗 u M t w⟫` used by `IsTableReading`. -/
theorem drawAvg_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (u v : E)
    (M : TableMats V d 𝔗.k E) (t : ℕ) (w : Word d t) :
    drawAvg P 𝔗 u v M t w = ⟪v, tableAgg P 𝔗 u M t w⟫ := by
  rw [← sum_jointProd_eq_tableAgg P 𝔗 u M t w, inner_sum]
  refine Finset.sum_congr rfl fun D _ => ?_
  rw [real_inner_smul_right]

/-- **Table readings are draw averages**: `g` is a reading of `𝔗` iff it is the draw average of a
contraction product with unit endpoints (a restatement of `IsTableReading` through `drawAvg_eq`).
-/
theorem isTableReading_iff_drawAvg (g : Fn d) :
    IsTableReading P 𝔗 g ↔
      ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E) (u v : E)
        (M : TableMats V d 𝔗.k E),
        ‖u‖ ≤ 1 ∧ ‖v‖ ≤ 1 ∧ (∀ t p c ℓ o, ‖M t p c ℓ o‖ ≤ 1) ∧
        ∀ t (w : Word d t), g t w = drawAvg P 𝔗 u v M t w := by
  constructor
  · rintro ⟨E, i1, i2, u, v, M, hu, hv, hM, hg⟩
    exact ⟨E, i1, i2, u, v, M, hu, hv, hM, fun t w => by rw [hg, drawAvg_eq]⟩
  · rintro ⟨E, i1, i2, u, v, M, hu, hv, hM, hg⟩
    exact ⟨E, i1, i2, u, v, M, hu, hv, hM, fun t w => by rw [hg, drawAvg_eq]⟩

/-- On a live history every departure is live, so no dummy draw occurs: the step support at
departure `j` is the product of the trial supports at the actual run state. -/
theorem stepSupp_of_run {t : ℕ} (h : Word d t) (ℓ : Letter d) {st : WalkState V}
    (hst : P.run h = some st) :
    stepSupp P 𝔗 h ℓ = Fintype.piFinset fun i => 𝔗.supp i t st.pred st.cur ℓ := by
  simp [stepSupp, hst]

end Draw

end CritFPTAS
