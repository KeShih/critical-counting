import CritFPTAS.AHProduct

/-!
# APPROXHYP FT-6 (node R6): partial-injective counters driven by the trial outcomes

Design: `formalization/reports/APPROXHYP-design.md` §1.4 F5, §1.5, §2.3 R6, §3 FT-6.

Sources (verbatim):

* `proof/pivots.md:115` (the mask `M_T`): "It can be represented at polynomial gauge by a counter
  with states from zero to `⌊(n+1)T⌋`, translating by the rounded vertex cost in mesh units and
  dropping states when the threshold is exceeded. The translations have norm one, and the terminal
  sum costs at most the square root of the number of states."
* `proof/packets.md:29` (the hit counter): "keep a counter of hits up to `M = ⌈C₃ L⌉`, annihilating
  on overflow, and divide the entire transition by two on each hit. Restore `2^N` at the end by the
  counter. A hit depends only on the public letter, answers and fixed hidden data, hence increments
  the counter on every branch, and this operation is contractive."
* `proof/packets.md:62` (registers): "each descriptor has a private register initially and finally
  empty. The default freeze is a permutation exchanging open and frozen … Each creation requires the
  empty state. All other default multipliers are diagonal contractions. … There is no cost for the
  dimension of the tensor product of these registers."

## What is new here, and what is reused

UADAT already proves the **ball-local translation** counter: `DirectedProblem.counter_monoGauge`
(`UADATCounter.lean`) — increments and scalars that are functions of a deterministic ball read,
translations killed above `K`, terminal weights `φ`, monomial gauge `‖φ‖₂` — and its product with an
arbitrary reading on an **independent appended** table (`InGaugeT.mul_mono`, `UADATTensor.lean`).
That already covers the mask counter `M_T` of `pivots.md:115` (design node T5): the rounded vertex
cost at a departure is a function of the current vertex, so `counter_monoGauge` on `ballRead` and
`mul_mono` on `𝔗.append (ballRead P 1)` give it (record only; no statement here).

New here:
1. counters whose transitions read the **joint trial report of the same table** as the main reading
   (the hit counter: hits are decided by the trial outcomes, and the counter must see the same draws
   as the transitions it restores), so no independent appended copy can be used;
2. general **partial-injective** transitions with scalar multipliers of modulus `≤ 1`, over `ℝ` or
   `ℂ` (registers: creation, the open/frozen permutation, consumption, diagonal multipliers);
3. the product with an arbitrary path function on the same trials (via `AHProduct`, R1).

* `Counter`, `Counter.run` (state and accumulated multiplier along a draw sequence; unchanged at
  dead departures, like `stepMatK = id`; `none` once killed), `Counter.val` (value with terminal
  weights `ϖ`).
* Frozen: `Counter.inPathGauge_val` (path gauge `‖ϖ‖₂`), `InPathGauge.mul_counter` (gauge
  `N · ‖ϖ‖₂`), `inGaugeT_counter` (the FT-6 draft form: gauge `√K · max|ϖ|` after the draw
  average).  **All three proved** (proof round 1, 2026-12-23; design §6.5.2).
* Proved helpers: `sqrt_sum_norm_sq_le`; `Counter.tgt`, `Counter.mat` (`e_s ↦ coef(s) e_{step s}`),
  `Counter.vec`, `mat_apply`, `mat_single`, `norm_tgt_le`, `inner_tgt` (partial injectivity gives
  orthogonal columns), `norm_sq_sum_of_orthogonal`, `norm_mat_le` (contraction),
  `jointProdK_mat` (the run is the contraction product applied to `e_init`).
-/

namespace CritFPTAS.AH

open Finset
open scoped InnerProductSpace RealInnerProductSpace

/-- A **partial-injective finite-state counter** on a table with `k` trials, driven by the enlarged
letter (time, incoming dart, raw letter and the joint trial report): states `Fin K`, an initial
state, a partial transition `step` that is injective where defined (`none` = killed), and a scalar
multiplier `coef` of modulus at most one on each defined transition. -/
structure Counter (V : Type*) (d k : ℕ) (𝕜 : Type) [RCLike 𝕜] where
  K : ℕ
  init : Fin K
  step : ℕ → Option V → V → Letter d → (Fin k → TrialReport V d) → Fin K → Option (Fin K)
  step_inj : ∀ t p c ℓ o (s s' r : Fin K),
    step t p c ℓ o s = some r → step t p c ℓ o s' = some r → s = s'
  coef : ℕ → Option V → V → Letter d → (Fin k → TrialReport V d) → Fin K → 𝕜
  coef_le : ∀ t p c ℓ o s, ‖coef t p c ℓ o s‖ ≤ 1

namespace Counter

variable {V : Type*} [DecidableEq V] {d k : ℕ} {𝕜 : Type} [RCLike 𝕜]

/-- The counter's state and accumulated multiplier after the draw sequence `D` along `w`
(departures from the oldest to the most recent, as in `jointProdK`); a dead departure leaves it
unchanged; `none` once the counter is killed. -/
noncomputable def run (C : Counter V d k 𝕜) (P : DirectedProblem V d) :
    (t : ℕ) → Word d t → (Fin t → Fin k → List V) → Option (Fin C.K × 𝕜)
  | 0, _, _ => some (C.init, 1)
  | t + 1, w, D =>
    match C.run P t (Fin.tail w) (Fin.tail D), P.run (Fin.tail w) with
    | none, _ => none
    | some sa, none => some sa
    | some sa, some st =>
      (C.step t st.pred st.cur (w 0) (P.report (Fin.tail w) (D 0)) sa.1).map fun r =>
        (r, C.coef t st.pred st.cur (w 0) (P.report (Fin.tail w) (D 0)) sa.1 * sa.2)

/-- The counter's value with terminal weights `ϖ`: `(∏ multipliers) · ϖ(final state)`, and `0` if
the counter was killed. -/
noncomputable def val (C : Counter V d k 𝕜) (P : DirectedProblem V d) (ϖ : Fin C.K → 𝕜) :
    PathFn V d k 𝕜 :=
  fun t w D =>
    match C.run P t w D with
    | some sa => sa.2 * ϖ sa.1
    | none => 0

/-! ### The counter as a contraction product on `𝕜^K` (proved helpers) -/

/-- The image of the basis vector `e_s` under the transition at an enlarged letter:
`coef(s) e_{step s}`, or `0` if the counter is killed. -/
noncomputable def tgt (C : Counter V d k 𝕜) (t : ℕ) (p : Option V) (c : V) (ℓ : Letter d)
    (o : Fin k → TrialReport V d) (s : Fin C.K) : EuclideanSpace 𝕜 (Fin C.K) :=
  match C.step t p c ℓ o s with
  | some r => C.coef t p c ℓ o s • EuclideanSpace.single r 1
  | none => 0

/-- The transition matrix `e_s ↦ coef(s) e_{step s}` at an enlarged letter. -/
noncomputable def mat (C : Counter V d k 𝕜) (t : ℕ) (p : Option V) (c : V) (ℓ : Letter d)
    (o : Fin k → TrialReport V d) : EuclideanSpace 𝕜 (Fin C.K) →L[𝕜] EuclideanSpace 𝕜 (Fin C.K) :=
  ∑ s, (EuclideanSpace.proj s).smulRight (C.tgt t p c ℓ o s)

/-- The state vector of a run: `a • e_s` for the state `(s, a)`, and `0` once killed. -/
noncomputable def vec (C : Counter V d k 𝕜) : Option (Fin C.K × 𝕜) → EuclideanSpace 𝕜 (Fin C.K)
  | some sa => sa.2 • EuclideanSpace.single sa.1 1
  | none => 0

omit [DecidableEq V] in
theorem mat_apply (C : Counter V d k 𝕜) (t : ℕ) (p : Option V) (c : V) (ℓ : Letter d)
    (o : Fin k → TrialReport V d) (x : EuclideanSpace 𝕜 (Fin C.K)) :
    C.mat t p c ℓ o x = ∑ s, x s • C.tgt t p c ℓ o s := by
  simp only [mat, _root_.sum_apply, ContinuousLinearMap.smulRight_apply]
  rfl

omit [DecidableEq V] in
theorem mat_single (C : Counter V d k 𝕜) (t : ℕ) (p : Option V) (c : V) (ℓ : Letter d)
    (o : Fin k → TrialReport V d) (s : Fin C.K) :
    C.mat t p c ℓ o (EuclideanSpace.single s 1) = C.tgt t p c ℓ o s := by
  rw [mat_apply, Finset.sum_eq_single s]
  · simp
  · intro b _ hb
    simp [hb]
  · simp

omit [DecidableEq V] in
theorem norm_tgt_le (C : Counter V d k 𝕜) (t : ℕ) (p : Option V) (c : V) (ℓ : Letter d)
    (o : Fin k → TrialReport V d) (s : Fin C.K) : ‖C.tgt t p c ℓ o s‖ ≤ 1 := by
  unfold tgt
  split
  · rw [norm_smul]
    simpa using C.coef_le t p c ℓ o s
  · simp

omit [DecidableEq V] in
/-- **Partial injectivity gives orthogonal columns.** -/
theorem inner_tgt (C : Counter V d k 𝕜) (t : ℕ) (p : Option V) (c : V) (ℓ : Letter d)
    (o : Fin k → TrialReport V d) {s s' : Fin C.K} (hss : s ≠ s') :
    ⟪C.tgt t p c ℓ o s, C.tgt t p c ℓ o s'⟫_𝕜 = 0 := by
  unfold tgt
  rcases h1 : C.step t p c ℓ o s with _ | r
  · simp
  rcases h2 : C.step t p c ℓ o s' with _ | r'
  · simp
  have hrr : r ≠ r' := by
    rintro rfl
    exact hss (C.step_inj t p c ℓ o s s' r h1 h2)
  simp only [inner_smul_left, inner_smul_right, EuclideanSpace.inner_single_right]
  simp [Ne.symm hrr]

end Counter

/-- Pythagoras for a finite family of pairwise orthogonal vectors. -/
theorem norm_sq_sum_of_orthogonal {𝕜 : Type} [RCLike 𝕜] {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] (y : ι → E)
    (h : ∀ i j, i ≠ j → ⟪y i, y j⟫_𝕜 = 0) : ‖∑ i, y i‖ ^ 2 = ∑ i, ‖y i‖ ^ 2 := by
  have hsum : ⟪∑ i, y i, ∑ j, y j⟫_𝕜 = ∑ i, ⟪y i, y i⟫_𝕜 := by
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum, Finset.sum_eq_single i (fun j _ hj => h i j (Ne.symm hj)) (by simp)]
  rw [← @inner_self_eq_norm_sq 𝕜, hsum, map_sum]
  simp only [inner_self_eq_norm_sq]

namespace Counter

variable {V : Type*} [DecidableEq V] {d k : ℕ} {𝕜 : Type} [RCLike 𝕜]

omit [DecidableEq V] in
/-- **The transition matrices are contractions** (orthogonal columns of norm `≤ 1`). -/
theorem norm_mat_le (C : Counter V d k 𝕜) (t : ℕ) (p : Option V) (c : V) (ℓ : Letter d)
    (o : Fin k → TrialReport V d) : ‖C.mat t p c ℓ o‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul]
  have hsq : ‖C.mat t p c ℓ o x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [mat_apply, norm_sq_sum_of_orthogonal (𝕜 := 𝕜), EuclideanSpace.norm_sq_eq]
    · refine Finset.sum_le_sum fun s _ => ?_
      rw [norm_smul, mul_pow]
      have h1 := C.norm_tgt_le t p c ℓ o s
      have h2 : ‖C.tgt t p c ℓ o s‖ ^ 2 ≤ 1 := by
        nlinarith [norm_nonneg (C.tgt t p c ℓ o s)]
      nlinarith [sq_nonneg ‖x s‖]
    · intro i j hij
      rw [inner_smul_left, inner_smul_right, C.inner_tgt t p c ℓ o hij]
      simp
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 hsq

/-- **The run is the contraction product applied to `e_init`.** -/
theorem jointProdK_mat (P : DirectedProblem V d) (𝔗 : PublicTable V d) (C : Counter V d 𝔗.k 𝕜) :
    ∀ (t : ℕ) (w : Word d t) (D : Fin t → Fin 𝔗.k → List V),
      jointProdK P 𝔗 (fun t p c ℓ o => C.mat t p c ℓ o) t w D (EuclideanSpace.single C.init 1) =
        C.vec (C.run P t w D)
  | 0, w, D => by simp [vec, Counter.run]
  | t + 1, w, D => by
    rw [jointProdK_succ, mul_apply_eq_comp, jointProdK_mat P 𝔗 C t]
    simp only [Counter.run]
    rcases h1 : C.run P t (Fin.tail w) (Fin.tail D) with _ | ⟨s, a⟩
    · simp [vec]
    · rcases h2 : P.run (Fin.tail w) with _ | st
      · simp [vec, stepMatK, h2]
      · simp only [stepMatK, h2, vec]
        rw [map_smul, mat_single]
        unfold tgt
        rcases h3 : C.step t st.pred st.cur (w 0) (P.report (Fin.tail w) (D 0)) s with _ | r
        · simp
        · simp [smul_smul, mul_comm]

end Counter

section Counter

variable {V : Type*} [DecidableEq V] {d : ℕ} {𝕜 : Type} [RCLike 𝕜]

/-- **R6 (COUNTER)** (`pivots.md:115`, `packets.md:29`, `packets.md:62`): a partial-injective
counter on the trial reports of `𝔗` with terminal weights `ϖ` is a path function of path gauge
`‖ϖ‖₂` (space `𝕜^K`, initial vector `e_init`, matrices
`e_s ↦ coef(s) e_{step s}` — partial-injective, hence of norm `≤ 1` — terminal vector
`conj ϖ / ‖ϖ‖₂`). -/
theorem Counter.inPathGauge_val (P : DirectedProblem V d) {𝔗 : PublicTable V d}
    (C : Counter V d 𝔗.k 𝕜) (ϖ : Fin C.K → 𝕜) :
    InPathGauge 𝕜 P 𝔗 (Real.sqrt (∑ s, ‖ϖ s‖ ^ 2)) (C.val P ϖ) := by
  set R := Real.sqrt (∑ s, ‖ϖ s‖ ^ 2) with hR
  let w₀ : EuclideanSpace 𝕜 (Fin C.K) := WithLp.toLp 2 (fun s => (starRingEnd 𝕜) (ϖ s))
  have hw₀ : ‖w₀‖ = R := by
    rw [EuclideanSpace.norm_eq]
    simp [w₀, hR]
  have hval : ∀ t (w : Word d t) (D : Fin t → Fin 𝔗.k → List V),
      C.val P ϖ t w D = ⟪w₀, C.vec (C.run P t w D)⟫_𝕜 := by
    intro t w D
    unfold Counter.val
    rcases C.run P t w D with _ | ⟨s, a⟩
    · simp [Counter.vec]
    · simp [Counter.vec, inner_smul_right, EuclideanSpace.inner_single_right, w₀]
  by_cases hR0 : R = 0
  · have hw0 : w₀ = 0 := norm_eq_zero.1 (hw₀.trans hR0)
    refine ((inPathGauge_zero P 𝔗).congr fun t w D => ?_).mono (le_of_eq hR0.symm)
    rw [hval, hw0, inner_zero_left]
  · have hRpos : 0 < R := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hR0)
    let v : EuclideanSpace 𝕜 (Fin C.K) := ((R : 𝕜))⁻¹ • w₀
    have hv : ‖v‖ ≤ 1 := by
      simp only [v, norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hRpos, hw₀]
      rw [inv_mul_cancel₀ hR0]
    have hX : IsPathReading 𝕜 P 𝔗 (fun t w D => ⟪v, jointProdK P 𝔗
        (fun t p c ℓ o => C.mat t p c ℓ o) t w D (EuclideanSpace.single C.init 1)⟫_𝕜) :=
      ⟨EuclideanSpace 𝕜 (Fin C.K), inferInstance, inferInstance, EuclideanSpace.single C.init 1, v,
        fun t p c ℓ o => C.mat t p c ℓ o, by simp, hv, fun t p c ℓ o => C.norm_mat_le t p c ℓ o,
        fun t w D => rfl⟩
    refine ((hX.inPathGauge_one.smul (R : 𝕜)).mono ?_).congr fun t w D => ?_
    · simp [abs_of_pos hRpos]
    · rw [hval, C.jointProdK_mat P 𝔗, inner_smul_left, RCLike.conj_inv, RCLike.conj_ofReal,
        ← mul_assoc, mul_inv_cancel₀ (RCLike.ofReal_ne_zero.2 hR0), one_mul]

/-- **R6, product form** (`packets.md:29`, "increments the counter on every branch"): a path
function of gauge `N` times a counter on the **same** trials has path gauge `N · ‖ϖ‖₂`. -/
theorem InPathGauge.mul_counter {P : DirectedProblem V d} {𝔗 : PublicTable V d} {N : ℝ}
    {X : PathFn V d 𝔗.k 𝕜} (hX : InPathGauge 𝕜 P 𝔗 N X) (C : Counter V d 𝔗.k 𝕜)
    (ϖ : Fin C.K → 𝕜) :
    InPathGauge 𝕜 P 𝔗 (N * Real.sqrt (∑ s, ‖ϖ s‖ ^ 2))
      (fun t w D => X t w D * C.val P ϖ t w D) :=
  hX.mul (C.inPathGauge_val P ϖ)

/-- `‖ϖ‖₂ ≤ √K · B` when every weight has modulus at most `B` (proved helper). -/
theorem sqrt_sum_norm_sq_le {K : ℕ} (ϖ : Fin K → 𝕜) {B : ℝ} (hϖ : ∀ s, ‖ϖ s‖ ≤ B) :
    Real.sqrt (∑ s, ‖ϖ s‖ ^ 2) ≤ Real.sqrt K * B := by
  rcases Nat.eq_zero_or_pos K with hK | hK
  · subst hK
    simp
  · have hB : 0 ≤ B := (norm_nonneg _).trans (hϖ ⟨0, hK⟩)
    have hsum : ∑ s, ‖ϖ s‖ ^ 2 ≤ (K : ℝ) * B ^ 2 := by
      calc ∑ s, ‖ϖ s‖ ^ 2 ≤ ∑ _s : Fin K, B ^ 2 :=
            Finset.sum_le_sum fun s _ => pow_le_pow_left₀ (norm_nonneg _) (hϖ s) 2
        _ = (K : ℝ) * B ^ 2 := by simp
    calc Real.sqrt (∑ s, ‖ϖ s‖ ^ 2) ≤ Real.sqrt ((K : ℝ) * B ^ 2) := Real.sqrt_le_sqrt hsum
      _ = Real.sqrt K * B := by
        rw [Real.sqrt_mul (Nat.cast_nonneg K), Real.sqrt_sq hB]

/-- **R6, FT-6 draft form**: the draw average of a contraction product with unit endpoints times a
real partial-injective counter on the same trials, with terminal weights `|ϖ| ≤ B`, has table gauge
`√K · B` (`√(number of states) · max |weight|`; e.g. `B = 2^M`, `K = M + 1` for the hit counter
with restoration `2^N`). -/
theorem inGaugeT_counter (P : DirectedProblem V d) (𝔗 : PublicTable V d) {E : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (u v : E) (M : TableMats V d 𝔗.k E)
    (hM : ‖u‖ ≤ 1 ∧ ‖v‖ ≤ 1 ∧ ∀ t p c ℓ o, ‖M t p c ℓ o‖ ≤ 1) (C : Counter V d 𝔗.k ℝ)
    (ϖ : Fin C.K → ℝ) {B : ℝ} (hϖ : ∀ s, |ϖ s| ≤ B) :
    InGaugeT P 𝔗 (Real.sqrt C.K * B) (fun t w => ∑ D ∈ jointSupp P 𝔗 t w,
      jointWeight P 𝔗 t w D * (⟪v, jointProd P 𝔗 M t w D u⟫_ℝ * C.val P ϖ t w D)) := by
  have hX : IsPathReading ℝ P 𝔗 (fun t w D => ⟪v, jointProd P 𝔗 M t w D u⟫_ℝ) :=
    ⟨E, inferInstance, inferInstance, u, v, M, hM.1, hM.2.1, hM.2.2, fun t w D => rfl⟩
  have h := (hX.inPathGauge_one.mul_counter C ϖ).inGaugeT_pathAvg
  have hle : 1 * Real.sqrt (∑ s, ‖ϖ s‖ ^ 2) ≤ Real.sqrt C.K * B := by
    rw [one_mul]
    exact sqrt_sum_norm_sq_le ϖ (fun s => by simpa using hϖ s)
  refine (h.mono hle).congr fun t w => ?_
  unfold pathAvg
  simp only [smul_eq_mul]

end Counter

end CritFPTAS.AH
