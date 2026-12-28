import CritFPTAS.LearnerAlg
import CritFPTAS.UADA
import CritFPTAS.FWConverge

/-!
# Learner correctness: the concrete Frank–Wolfe learner is a near-minimizer (node ALG-LEARNER)

Source: `proof/algorithm.md` §§3–5, especially §4.2.  Definitions in `CritFPTAS.LearnerAlg`.

This closes the gap recorded in `CritFPTAS.HypFit` ("The learner obligation (orchestrator audit,
2026-12-22)"): `hyp_fit` only asserts that *some* predictions fit; here the **concrete** iterate
`learnerIter`/`learnerOut`, computed from given oracle *functions* `lin` and `comp`, is proved to be a
near-minimizer of the loss over `K_R`, and the algorithm's estimate `algZhat` — the root value `v(∅)`
of that output — satisfies the fitting hypothesis of `conditional_counting_loss`.

* `learner_near_minimizer` — for any oracle functions meeting `LinSpec`/`CompSpec` and any bounds
  `K` (operator norm of `𝓡`), `B` (diameter of `K_R` and `‖𝓡‖` on `K_R`), the `k`-th iterate from
  `x₀ = 0`, for `k ≥ γ⁻¹ log(8B²/(5δ))`, lies in `K_R` and has `fitLoss ≤ fitLoss(z) + δ` for every
  `z ∈ K_R` (`fitLoss x = loss (pinRoot x) = ‖𝓡(x)‖²`, the loss with `a(∅) = 1` imposed).
  Proved from `fw_gap_bound` (with `L = resCLM`, `c = 𝓡(δ_∅,0)`, `x_j ↦ embed (freeLin x_j)`) and
  `fw_iterations`, through the Euclidean model of `LearnerAlg`.
* `learnerOut_near_minimizer` — the same for the learner's output, with the §4.2 bounds discharged:
  `B = fwBound n R K = 3(n+1)RK` (diameter and `‖𝓡‖` on `K_R` from `InGauge.abs_le`).
* `algorithm_fitting_of_uada` / `algorithm_fitting` — the algorithm's estimate
  `algZhat … T u = (learnerOut …).2 0 ∅` satisfies the fitting hypothesis of
  `conditional_counting_loss` with `ρ² = 2 C_f n s² + δ`, the witnesses being the pinned predictions
  `(pinRoot out).1`, `out.2` of the learner's output `out`, for **every** oracle family meeting the
  specs (the first takes the UA-DA conclusion as a hypothesis and is sorry-free; the second invokes
  the stated node `ua_to_da` under `HYPM` and `ApproxHyp`).
* `algorithm_accuracy` — `|zEst/Z − 1| ≤ ε` for the algorithm's own estimate, with explicit
  `s = algS`, `δ = algDelta` and `k = fwSteps`.
* `exists_linSpec`, `compSpec_id` — the oracle specifications are satisfiable (non-vacuity).

Named hypotheses (nothing else is assumed): `HYPM`, `ApproxHyp` (consumed only through `ua_to_da`),
and the oracle specifications `LinSpec`, `CompSpec`.  The §4.2 bounds `K` and `B` are **proved**
(`exists_opBound` from `loss_le_dist`; `fwBound` from the gauge).
-/

namespace CritFPTAS

open Finset
open scoped RealInnerProductSpace

section Learner

variable {V : Type*} [DecidableEq V] {d : ℕ}

/-- **Learner correctness** (algorithm.md §4.2).  Let `K ≥ 1` bound the linear part of `𝓡`
(`loss ≤ K² · liveNormSq`), `B ≥ 1` bound the diameter of `K_R` and `‖𝓡‖` on `K_R` (in the live
second norm; `fitLoss ≤ B²`), and `0 < δ ≤ 1`.  For oracle functions `lin`, `comp` meeting `LinSpec`
(within `δ/8` in (A5)) and `CompSpec` (within `ξ = γδ/(16BK)`), the `k`-th iterate of
`x_{j+1} = comp((1-γ)x_j + γ lin x_j)`, `x₀ = 0`, `γ = δ/(8K²B²)`, for every
`k ≥ γ⁻¹ log(8B²/(5δ))`, lies in `K_R` and has fitting loss within `δ` of every feasible point. -/
theorem learner_near_minimizer (hd : 2 ≤ d) (P : DirectedProblem V d) (b : Factor d)
    {R K B δ : ℝ} (hR : 0 ≤ R) (hK : 1 ≤ K) (hB : 1 ≤ B) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hop : ∀ x : LState d, (P.toTree hd).loss b x.1 x.2 ≤ K ^ 2 * (P.toTree hd).liveNormSq x)
    (hdiam : ∀ x ∈ feasK P R, ∀ y ∈ feasK P R, (P.toTree hd).liveNormSq (y - x) ≤ B ^ 2)
    (hbd : ∀ x ∈ feasK P R, (P.toTree hd).fitLoss b x ≤ B ^ 2)
    {lin comp : LState d → LState d}
    (hlin : LinSpec P hd b R δ lin) (hcomp : CompSpec P hd R (fwXi δ K B) comp)
    (k : ℕ) (hk : Real.log (8 * B ^ 2 / (5 * δ)) / fwGamma δ K B ≤ k) :
    learnerIter (fwGamma δ K B) lin comp 0 k ∈ feasK P R ∧
      ∀ z ∈ feasK P R,
        (P.toTree hd).fitLoss b (learnerIter (fwGamma δ K B) lin comp 0 k) ≤
          (P.toTree hd).fitLoss b z + δ := by
  have hd0 : 0 < d := by omega
  have hK0 : 0 < K := by linarith
  have hB0 : 0 < B := by linarith
  have hγeq : fwGamma δ K B = δ / (8 * K ^ 2 * B ^ 2) := rfl
  have hγ0 : 0 < fwGamma δ K B := by rw [hγeq]; positivity
  have hγ1 : fwGamma δ K B ≤ 1 := by
    rw [hγeq, div_le_one (by positivity)]
    have h1 : 1 ≤ K ^ 2 := one_le_pow₀ hK
    have h2 : 1 ≤ B ^ 2 := one_le_pow₀ hB
    nlinarith
  have hξ0 : 0 ≤ fwXi δ K B := by unfold fwXi; positivity
  -- the iterates and their feasibility
  set γ := fwGamma δ K B with hγ
  set xs : ℕ → LState d := learnerIter γ lin comp 0 with hxs
  have hstep : ∀ j, xs (j + 1) = comp ((1 - γ) • xs j + γ • lin (xs j)) := fun j =>
    learnerIter_succ γ lin comp 0 j
  have hmixfeas : ∀ j, xs j ∈ feasK P R → (1 - γ) • xs j + γ • lin (xs j) ∈ feasK P R :=
    fun j hj => feasK_mix hj (hlin _ hj).1 hγ0.le hγ1
  have hfeas : ∀ j, xs j ∈ feasK P R := by
    intro j
    induction j with
    | zero => exact zero_mem_feasK P hR
    | succ j ih => rw [hstep]; exact (hcomp _ (hmixfeas j ih)).1
  refine ⟨hfeas k, fun z hz => ?_⟩
  -- the Euclidean model of §4.2: `X = embed ∘ freeLin`, `L = resCLM`, `c = 𝓡(δ_∅, 0)`
  set T := P.toTree hd with hT
  set c := T.resLin b (rootPair d) with hc
  have hLe : ∀ x, T.resCLM b (T.embed x) = T.resLin b x := T.resCLM_embed b hop hd0
  have hLn : ‖T.resCLM b‖ ≤ K := T.norm_resCLM_le b hop hK0.le
  have hpin : ∀ x, T.resCLM b (T.embed (freeLin x)) + c = T.resLin b (pinRoot x) := by
    intro x
    rw [hLe, hc, ← map_add, ← pinRoot_eq]
  have hsq : ∀ x, sqLoss (T.resCLM b) c (T.embed (freeLin x)) = T.fitLoss b x := by
    intro x
    rw [sqLoss, hpin, T.norm_resLin_sq]
    rfl
  have hmix : ∀ j, (1 - γ) • T.embed (freeLin (xs j)) + γ • T.embed (freeLin (lin (xs j))) =
      T.embed (freeLin ((1 - γ) • xs j + γ • lin (xs j))) := by
    intro j
    rw [map_add, map_smul, map_smul, map_add, map_smul, map_smul]
  have hfree : ∀ {u : LState d} {M : ℝ}, T.liveNormSq u ≤ M ^ 2 →
      T.liveNormSq (freeLin u) ≤ M ^ 2 := fun h => (T.liveNormSq_freeLin_le _).trans h
  have hgap := fw_gap_bound (T.resCLM b) c (fun j => T.embed (freeLin (xs j)))
    (fun j => T.embed (freeLin (lin (xs j)))) (T.embed (freeLin z)) hδ hK0 hB0 hLn hγ1
    ?horacle ?hdiam ?hcomp ?hbd
  case horacle =>
    intro j
    simp only [hpin]
    simp only [hLe, T.inner_resLin]
    exact (hlin (xs j) (hfeas j)).2 z hz
  case hdiam =>
    intro j
    rw [← map_sub, ← map_sub, hLe]
    exact T.norm_resLin_le b hop hK0.le hB0.le
      (hfree (hdiam _ (hfeas j) _ (hlin _ (hfeas j)).1))
  case hcomp =>
    intro j
    rw [← hγeq, hmix j, hstep j, ← map_sub, ← map_sub]
    exact T.norm_embed_le hξ0 (hfree (hcomp _ (hmixfeas j (hfeas j))).2)
  case hbd =>
    intro j
    rw [← hγeq, hmix j, hpin, hpin]
    exact ⟨T.norm_resLin_le_of_loss b hB0.le (hbd _ (hfeas (j + 1))),
      T.norm_resLin_le_of_loss b hB0.le (hbd _ (hmixfeas j (hfeas j)))⟩
  -- the gap recursion in terms of the fitting loss
  have hgap' : ∀ j, T.fitLoss b (xs j) - T.fitLoss b z ≤
      (1 - γ) ^ j * (T.fitLoss b (xs 0) - T.fitLoss b z) + 3 * δ / 8 := by
    intro j
    have h := hgap j
    rw [← hγeq] at h
    simpa only [hsq] using h
  have h0 : T.fitLoss b (xs 0) - T.fitLoss b z ≤ B ^ 2 := by
    have h1 := hbd _ (hfeas 0)
    have h2 := T.fitLoss_nonneg b z
    linarith
  have hbound : ∀ j, T.fitLoss b (xs j) - T.fitLoss b z ≤ (1 - γ) ^ j * B ^ 2 + 3 * δ / 8 := by
    intro j
    have hp : 0 ≤ (1 - γ) ^ j := pow_nonneg (by linarith) j
    linarith [hgap' j, mul_le_mul_of_nonneg_left h0 hp]
  have hfin := fw_iterations (fun j => T.fitLoss b (xs j) - T.fitLoss b z) hγ0 hγ1 hδ
    (sq_nonneg B) hbound k hk
  linarith

/-- The §4.2 bound `B = 3(n+1)RK` (polynomial in `n` and the gauge radius). -/
noncomputable def fwBound (n : ℕ) (R K : ℝ) : ℝ := 3 * ((n : ℝ) + 1) * R * K

/-- Feasible states have live norm `≤ 2 N R²`. -/
theorem feasK_liveNormSq_le (hd : 2 ≤ d) (P : DirectedProblem V d) {R : ℝ} {x : LState d}
    (hx : x ∈ feasK P R) : (P.toTree hd).liveNormSq x ≤ 2 * P.S.card * R ^ 2 :=
  (P.toTree hd).liveNormSq_le_of_abs_le (by omega) fun t w => feasK_abs_le hx t w

/-- The diameter of `K_R` in the live norm is `≤ √(2N) · 2R`. -/
theorem feasK_diam_le (hd : 2 ≤ d) (P : DirectedProblem V d) {R : ℝ} {x y : LState d}
    (hx : x ∈ feasK P R) (hy : y ∈ feasK P R) :
    (P.toTree hd).liveNormSq (y - x) ≤ 2 * P.S.card * (2 * R) ^ 2 := by
  refine (P.toTree hd).liveNormSq_le_of_abs_le (by omega) fun t w => ⟨?_, ?_⟩
  · simp only [Prod.fst_sub, Pi.sub_apply]
    calc |y.1 t w - x.1 t w| ≤ |y.1 t w| + |x.1 t w| := abs_sub _ _
      _ ≤ R + R := add_le_add (feasK_abs_le hy t w).1 (feasK_abs_le hx t w).1
      _ = 2 * R := by ring
  · simp only [Prod.snd_sub, Pi.sub_apply]
    calc |y.2 t w - x.2 t w| ≤ |y.2 t w| + |x.2 t w| := abs_sub _ _
      _ ≤ R + R := add_le_add (feasK_abs_le hy t w).2 (feasK_abs_le hx t w).2
      _ = 2 * R := by ring

theorem one_le_fwBound {n : ℕ} {R K : ℝ} (hR : 1 ≤ R) (hK : 1 ≤ K) : 1 ≤ fwBound n R K := by
  unfold fwBound
  have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by have := (Nat.cast_nonneg n : (0 : ℝ) ≤ n); linarith
  have h1 : 1 ≤ 3 * ((n : ℝ) + 1) := by linarith
  have h2 : 1 ≤ 3 * ((n : ℝ) + 1) * R := one_le_mul_of_one_le_of_one_le h1 hR
  exact one_le_mul_of_one_le_of_one_le h2 hK

/-- **The §4.2 bounds are satisfied by `B = fwBound n R K`** (for `n ≥ |S|`): the diameter of
`K_R` and `‖𝓡‖` on `K_R` are at most `B`. -/
theorem fwBound_bounds (hd : 2 ≤ d) (P : DirectedProblem V d) (b : Factor d) {n : ℕ} {R K : ℝ}
    (hR : 1 ≤ R) (hK : 1 ≤ K) (hn : P.S.card ≤ n)
    (hop : ∀ x : LState d, (P.toTree hd).loss b x.1 x.2 ≤ K ^ 2 * (P.toTree hd).liveNormSq x) :
    (∀ x ∈ feasK P R, ∀ y ∈ feasK P R, (P.toTree hd).liveNormSq (y - x) ≤ fwBound n R K ^ 2) ∧
      ∀ x ∈ feasK P R, (P.toTree hd).fitLoss b x ≤ fwBound n R K ^ 2 := by
  have hN : (P.S.card : ℝ) ≤ n := by exact_mod_cast hn
  have hN0 : (0 : ℝ) ≤ P.S.card := Nat.cast_nonneg _
  have hn1 : (P.S.card : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  have hK2 : 1 ≤ K ^ 2 := one_le_pow₀ hK
  have hR2 : 0 ≤ R ^ 2 := sq_nonneg R
  have hB2 : fwBound n R K ^ 2 = 9 * ((n : ℝ) + 1) ^ 2 * R ^ 2 * K ^ 2 := by
    unfold fwBound; ring
  refine ⟨fun x hx y hy => ?_, fun x hx => ?_⟩
  · refine (feasK_diam_le hd P hx hy).trans ?_
    rw [hB2]
    have h1 : (P.S.card : ℝ) * R ^ 2 ≤ ((n : ℝ) + 1) ^ 2 * R ^ 2 :=
      mul_le_mul_of_nonneg_right hn1 hR2
    have h2 : ((n : ℝ) + 1) ^ 2 * R ^ 2 ≤ ((n : ℝ) + 1) ^ 2 * R ^ 2 * K ^ 2 :=
      le_mul_of_one_le_right (by positivity) hK2
    nlinarith
  · calc (P.toTree hd).fitLoss b x ≤ K ^ 2 * (P.toTree hd).liveNormSq (pinRoot x) := hop _
      _ ≤ K ^ 2 * (2 * P.S.card * R ^ 2) :=
          mul_le_mul_of_nonneg_left ((P.toTree hd).liveNormSq_le_of_abs_le (by omega)
            fun t w => feasK_pinRoot_abs_le hR hx t w) (by positivity)
      _ ≤ fwBound n R K ^ 2 := by
          rw [hB2]
          have h1 : (P.S.card : ℝ) * R ^ 2 * K ^ 2 ≤ ((n : ℝ) + 1) ^ 2 * R ^ 2 * K ^ 2 := by
            gcongr
          nlinarith

/-- **The learner's output is a near-minimizer over `K_R`** (algorithm.md §4.2), with the §4.2
bounds discharged (`B = fwBound n R K`) and the iteration count `fwSteps`. -/
theorem learnerOut_near_minimizer (hd : 2 ≤ d) (P : DirectedProblem V d) (b : Factor d)
    {n : ℕ} {R K δ : ℝ} (hR : 1 ≤ R) (hK : 1 ≤ K) (hn : P.S.card ≤ n) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hop : ∀ x : LState d, (P.toTree hd).loss b x.1 x.2 ≤ K ^ 2 * (P.toTree hd).liveNormSq x)
    {lin comp : LState d → LState d} (hlin : LinSpec P hd b R δ lin)
    (hcomp : CompSpec P hd R (fwXi δ K (fwBound n R K)) comp) :
    learnerOut δ K (fwBound n R K) lin comp ∈ feasK P R ∧
      ∀ z ∈ feasK P R,
        (P.toTree hd).fitLoss b (learnerOut δ K (fwBound n R K) lin comp) ≤
          (P.toTree hd).fitLoss b z + δ := by
  obtain ⟨hdiam, hbd⟩ := fwBound_bounds hd P b hR hK hn hop
  exact learner_near_minimizer hd P b (by linarith) hK (one_le_fwBound hR hK) hδ hδ1 hop hdiam hbd
    hlin hcomp _ (Nat.le_ceil _)

/-- The same, against the infimum: `fitLoss(output) ≤ inf_{K_R} fitLoss + δ`. -/
theorem learnerOut_le_sInf (hd : 2 ≤ d) (P : DirectedProblem V d) (b : Factor d)
    {n : ℕ} {R K δ : ℝ} (hR : 1 ≤ R) (hK : 1 ≤ K) (hn : P.S.card ≤ n) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hop : ∀ x : LState d, (P.toTree hd).loss b x.1 x.2 ≤ K ^ 2 * (P.toTree hd).liveNormSq x)
    {lin comp : LState d → LState d} (hlin : LinSpec P hd b R δ lin)
    (hcomp : CompSpec P hd R (fwXi δ K (fwBound n R K)) comp) :
    (P.toTree hd).fitLoss b (learnerOut δ K (fwBound n R K) lin comp) ≤
      sInf ((P.toTree hd).fitLoss b '' feasK P R) + δ := by
  have h := (learnerOut_near_minimizer hd P b hR hK hn hδ hδ1 hop hlin hcomp).2
  have hne : ((P.toTree hd).fitLoss b '' feasK P R).Nonempty :=
    ⟨_, Set.mem_image_of_mem _ (zero_mem_feasK P (by linarith))⟩
  have : (P.toTree hd).fitLoss b (learnerOut δ K (fwBound n R K) lin comp) - δ ≤
      sInf ((P.toTree hd).fitLoss b '' feasK P R) := by
    refine le_csInf hne ?_
    rintro _ ⟨z, hz, rfl⟩
    have := h z hz
    linarith
  linarith

/-! ## The oracle specifications are satisfiable (non-vacuity) -/

/-- Compression by the identity meets `CompSpec` (distance `0`). -/
theorem compSpec_id (hd : 2 ≤ d) (P : DirectedProblem V d) (R : ℝ) {ξ : ℝ} :
    CompSpec P hd R ξ id := by
  intro x hx
  refine ⟨hx, ?_⟩
  have : (P.toTree hd).liveNormSq (x - id x) = 0 := by
    simp only [id, sub_self]
    unfold DeletionTree.liveNormSq DeletionTree.levelNormSq
    simp
  rw [this]
  exact sq_nonneg ξ

/-- A linear oracle meeting `LinSpec` exists (classically): the objective is bounded below on the
nonempty set `K_R`, so a `δ/8`-near minimizer exists.  This shows `learner_near_minimizer` is not
vacuous; it is **not** used to define the learner, whose oracles are arbitrary given functions. -/
theorem exists_linSpec (hd : 2 ≤ d) (P : DirectedProblem V d) (b : Factor d) {R K δ : ℝ}
    (hR : 0 ≤ R) (hK : 0 ≤ K) (hδ : 0 < δ)
    (hop : ∀ x : LState d, (P.toTree hd).loss b x.1 x.2 ≤ K ^ 2 * (P.toTree hd).liveNormSq x) :
    ∃ lin : LState d → LState d, LinSpec P hd b R δ lin := by
  classical
  set T := P.toTree hd
  set M := Real.sqrt (2 * P.S.card * R ^ 2)
  have hM0 : 0 ≤ M := Real.sqrt_nonneg _
  have hzM : ∀ z ∈ feasK P R, ‖T.resLin b (freeLin z)‖ ≤ K * M := by
    intro z hz
    have h := (T.liveNormSq_freeLin_le z).trans (feasK_liveNormSq_le hd P hz)
    rw [← Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * P.S.card * R ^ 2)] at h
    exact T.norm_resLin_le b hop hK hM0 h
  have key : ∀ x : LState d, ∃ y ∈ feasK P R, ∀ z ∈ feasK P R,
      2 * T.lossInner b (pinRoot x) (freeLin y) ≤ 2 * T.lossInner b (pinRoot x) (freeLin z) + δ / 8 := by
    intro x
    set S := (fun z : LState d => 2 * T.lossInner b (pinRoot x) (freeLin z)) '' feasK P R
    have hne : S.Nonempty := ⟨_, Set.mem_image_of_mem _ (zero_mem_feasK P hR)⟩
    have hbdd : BddBelow S := by
      refine ⟨-(2 * (‖T.resLin b (pinRoot x)‖ * (K * M))), ?_⟩
      rintro _ ⟨z, hz, rfl⟩
      simp only
      rw [← T.inner_resLin]
      have h2 := neg_le_of_abs_le
        (abs_real_inner_le_norm (T.resLin b (pinRoot x)) (T.resLin b (freeLin z)))
      have h3 : ‖T.resLin b (pinRoot x)‖ * ‖T.resLin b (freeLin z)‖ ≤
          ‖T.resLin b (pinRoot x)‖ * (K * M) :=
        mul_le_mul_of_nonneg_left (hzM z hz) (norm_nonneg _)
      linarith
    obtain ⟨_, ⟨y, hy, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hne
      (show sInf S < sInf S + δ / 8 by linarith)
    refine ⟨y, hy, fun z hz => ?_⟩
    have := csInf_le hbdd
      (Set.mem_image_of_mem (fun z : LState d => 2 * T.lossInner b (pinRoot x) (freeLin z)) hz)
    simp only at hlt this
    linarith
  choose f hf using key
  exact ⟨f, fun x _ => ⟨(hf x).1, (hf x).2⟩⟩

end Learner

/-! ## The algorithm's estimate and the fitting hypothesis -/

section Algorithm

variable {d : ℕ}

/-- **The algorithm's directed-vacancy estimate** (algorithm.md §§4–5): on the directed problem
`(T, u)`, the root value `v(∅)` of the learner's output, run with the oracle procedures
`lin T u`, `comp T u`, gauge radius `R = gaugeExp Cg n s`, operator bound `Kop`,
`B = fwBound n R Kop`, target gap `δ`.  A specific function of the learner run. -/
noncomputable def algZhat {V : Type*} (d n : ℕ) (Kop Cg s δ : ℝ)
    (lin comp : Finset V → V → LState d → LState d) (T : Finset V) (u : V) : ℝ :=
  (learnerOut δ Kop (fwBound n (gaugeExp Cg n s) Kop) (lin T u) (comp T u)).2 0 (hroot d)

/-- `algZhat` unfolds to the root value of the `fwSteps`-th Frank–Wolfe iterate (by definition). -/
theorem algZhat_eq {V : Type*} (n : ℕ) (Kop Cg s δ : ℝ)
    (lin comp : Finset V → V → LState d → LState d) (T : Finset V) (u : V) :
    algZhat d n Kop Cg s δ lin comp T u =
      (learnerIter (fwGamma δ Kop (fwBound n (gaugeExp Cg n s) Kop)) (lin T u) (comp T u)
        0 (fwSteps δ Kop (fwBound n (gaugeExp Cg n s) Kop))).2 0 (hroot d) := rfl

/-- The oracle specifications on every directed problem of a graph. -/
def GraphOracleSpecs {V : Type*} [Fintype V] [DecidableEq V] (hd : 2 ≤ d) {r : ℕ}
    (tab : LocalTable d r) (G : SimpleGraph V) [DecidableRel G.Adj] (nbl : V → List V)
    (hnbl : ∀ v u, u ∈ nbl v ↔ G.Adj v u) (hnodup : ∀ v, (nbl v).Nodup)
    (hdeg : ∀ v, (nbl v).length ≤ d + 1) (R δ ξ : ℝ)
    (lin comp : Finset V → V → LState d → LState d) : Prop :=
  ∀ (T : Finset V) (u : V) (hu : u ∈ T) (hdir : (T.filter (G.Adj u)).card ≤ d),
    LinSpec (DirectedProblem.ofLists G nbl hnbl hnodup hdeg T u hu hdir) hd
        ((DirectedProblem.ofLists G nbl hnbl hnodup hdeg T u hu hdir).tableFactor tab) R δ
        (lin T u) ∧
      CompSpec (DirectedProblem.ofLists G nbl hnbl hnodup hdeg T u hu hdir) hd R ξ (comp T u)

/-- **The fitting hypothesis of `conditional_counting_loss` for the algorithm's estimate**: for every
graph, `s ∈ (0, 1/2)`, `δ ∈ (0, 1]` and every oracle family meeting the specs (gauge radius
`R = gaugeExp Cg n s`, compression accuracy `ξ = fwXi δ Kop (fwBound n R Kop)`, `n = |V|`), each
directed problem has step factors with `MomentBound`, and predictions `(a, v)`, `a(∅) = 1`,
`loss ≤ 2 Cf n s² + δ`, with `v(∅) = algZhat … T u`. -/
def AlgorithmFits (hd : 2 ≤ d) {r : ℕ} (tab : LocalTable d r) (Kb Kop Cf Cg : ℝ) : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (nbl : V → List V) (hnbl : ∀ v u, u ∈ nbl v ↔ G.Adj v u) (hnodup : ∀ v, (nbl v).Nodup)
    (hdeg : ∀ v, (nbl v).length ≤ d + 1) (s δ : ℝ), 0 < s → s < 1 / 2 → 0 < δ → δ ≤ 1 →
    ∀ lin comp : Finset V → V → LState d → LState d,
      GraphOracleSpecs hd tab G nbl hnbl hnodup hdeg (gaugeExp Cg (Fintype.card V) s) δ
        (fwXi δ Kop (fwBound (Fintype.card V) (gaugeExp Cg (Fintype.card V) s) Kop)) lin comp →
      ∀ (T : Finset V) (u : V) (hu : u ∈ T) (hdir : (T.filter (G.Adj u)).card ≤ d),
        ∃ (b : Factor d) (a v : Fn d),
          MomentBound ((DirectedProblem.ofLists G nbl hnbl hnodup hdeg T u hu hdir).toTree hd)
            Kb b ∧
          a 0 (hroot d) = 1 ∧
          ((DirectedProblem.ofLists G nbl hnbl hnodup hdeg T u hu hdir).toTree hd).loss b a v ≤
            2 * Cf * Fintype.card V * s ^ 2 + δ ∧
          v 0 (hroot d) = algZhat d (Fintype.card V) Kop Cg s δ lin comp T u

/-- The gauge radius `e^{Cg·L}` is at least one. -/
theorem one_le_gaugeExp {C : ℝ} (hC : 0 ≤ C) {n : ℕ} {s : ℝ} (hs : 0 < s) (hs2 : s < 1 / 2) :
    1 ≤ gaugeExp C n s := by
  unfold gaugeExp scaleL
  refine Real.one_le_exp (mul_nonneg hC (Real.log_nonneg ?_))
  rw [le_div_iff₀ hs]
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

/-- **ALG-FIT, sorry-free core.**  Given the UA-DA conclusion (a table `tab`, `MomentBound` with
constant `Kb`, and level-`s` reference predictions in the gauge ball `e^{Cg·L}`), the algorithm's own
estimate `algZhat` satisfies the fitting hypothesis (`AlgorithmFits`), with constants `Kop`
(operator bound of `𝓡`, from `loss_le_dist`) and `Cf` (from `hypfit_of_near_minimizer`). -/
theorem algorithm_fitting_of_uada (hd : 2 ≤ d) {r : ℕ} (tab : LocalTable d r) {Kb Cg : ℝ}
    (hKb : 1 ≤ Kb) (hCg : 0 ≤ Cg)
    (hMB : ∀ (V : Type) [DecidableEq V] (P : DirectedProblem V d),
      MomentBound (P.toTree hd) Kb (P.tableFactor tab))
    (hUADA : ∀ (V : Type) [DecidableEq V] (P : DirectedProblem V d) (n : ℕ) (s : ℝ),
      0 < s → s < 1 / 2 → P.S.card ≤ n →
      ∃ a v : Fn d, a 0 (hroot d) = 1 ∧
        InGauge P (gaugeExp Cg n s) a ∧ InGauge P (gaugeExp Cg n s) v ∧
        LevelApprox (P.toTree hd) (P.tableFactor tab) a v s) :
    ∃ Kop Cf : ℝ, 1 ≤ Kop ∧ 0 ≤ Cf ∧ AlgorithmFits hd tab Kb Kop Cf Cg := by
  obtain ⟨Cf, hCf, hfit⟩ := hypfit_of_near_minimizer hd hKb
  obtain ⟨Kop, hKop, hopAll⟩ := exists_opBound hd hKb
  refine ⟨Kop, Cf, hKop, hCf, ?_⟩
  intro V _ _ G _ nbl hnbl hnodup hdeg s δ hs hs2 hδ hδ1 lin comp hspec T u hu hdir
  set P := DirectedProblem.ofLists G nbl hnbl hnodup hdeg T u hu hdir with hP
  have hR : 1 ≤ gaugeExp Cg (Fintype.card V) s := one_le_gaugeExp hCg hs hs2
  have hPn : P.S.card ≤ Fintype.card V := Finset.card_le_univ _
  have hb : ∀ t w ℓ, Kb⁻¹ ≤ P.tableFactor tab t w ℓ := (hMB V P).1
  have hop := hopAll P.S.card (P.toTree hd) (P.tableFactor tab) hb
  obtain ⟨hmem, hnear⟩ := learnerOut_near_minimizer hd P (P.tableFactor tab) hR hKop hPn hδ hδ1
    hop (hspec T u hu hdir).1 (hspec T u hu hdir).2
  -- the UA→DA reference is feasible, and fits to `2 Cf N s²`
  obtain ⟨a₀, v₀, ha₀, hga, hgv, hLA⟩ := hUADA V P (Fintype.card V) s hs hs2 hPn
  have href := hfit P.S.card (P.toTree hd) (P.tableFactor tab) hb a₀ v₀ a₀ v₀ s 0 hs.le hLA
    (by simp)
  have hout := hnear (a₀, v₀) ⟨hga, hgv⟩
  -- the reference already satisfies `a(∅) = 1`, so its fitting loss is its loss
  have hrefl : (P.toTree hd).fitLoss (P.tableFactor tab) (a₀, v₀) =
      (P.toTree hd).loss (P.tableFactor tab) a₀ v₀ := by
    simp only [DeletionTree.fitLoss, pinRoot_of_root (x := (a₀, v₀)) ha₀]
  rw [hrefl] at hout
  -- the algorithm's predictions: `pinRoot` of the output (`a(∅) = 1`, `v` unchanged)
  refine ⟨P.tableFactor tab, (pinRoot (learnerOut δ Kop
      (fwBound (Fintype.card V) (gaugeExp Cg (Fintype.card V) s) Kop) (lin T u) (comp T u))).1,
    (learnerOut δ Kop (fwBound (Fintype.card V) (gaugeExp Cg (Fintype.card V) s) Kop)
      (lin T u) (comp T u)).2, hMB V P, pinRoot_root _, ?_, rfl⟩
  have hcard : (P.S.card : ℝ) ≤ Fintype.card V := by exact_mod_cast hPn
  have hmono : 2 * Cf * P.S.card * s ^ 2 ≤ 2 * Cf * Fintype.card V * s ^ 2 := by gcongr
  have hfl : (P.toTree hd).loss (P.tableFactor tab) (pinRoot (learnerOut δ Kop
      (fwBound (Fintype.card V) (gaugeExp Cg (Fintype.card V) s) Kop) (lin T u) (comp T u))).1
      (learnerOut δ Kop (fwBound (Fintype.card V) (gaugeExp Cg (Fintype.card V) s) Kop)
        (lin T u) (comp T u)).2 =
      (P.toTree hd).fitLoss (P.tableFactor tab) (learnerOut δ Kop
        (fwBound (Fintype.card V) (gaugeExp Cg (Fintype.card V) s) Kop) (lin T u) (comp T u)) :=
    rfl
  rw [hfl]
  linarith

-- `algorithm_fitting` (superseded legacy statement) was moved verbatim to `lean/LegacyStated.lean`
-- on 2026-12-23; it is outside the root import closure (see that file's header).

/-! ## Accuracy of the algorithm's own estimate (algorithm.md §5) -/

/-- The root-error budget `η = ε / (2 λ (d+1)(n+1) · q^{-d} √(d+1) Kb √(n+1))`. -/
noncomputable def algEta (d : ℕ) (Kb : ℝ) (n : ℕ) (ε : ℝ) : ℝ :=
  ε / (2 * (lamc d * (d + 1) * ((n : ℝ) + 1) *
    ((qd d)⁻¹ ^ d * Real.sqrt (d + 1) * Kb * Real.sqrt ((n : ℝ) + 1))))

/-- Target gap `δ = min 1 (η²/2)`. -/
noncomputable def algDelta (d : ℕ) (Kb : ℝ) (n : ℕ) (ε : ℝ) : ℝ :=
  min 1 (algEta d Kb n ε ^ 2 / 2)

/-- Level accuracy `s = min (1/4) (η / (2 (Cf (n+1) + 1)))`. -/
noncomputable def algS (d : ℕ) (Kb Cf : ℝ) (n : ℕ) (ε : ℝ) : ℝ :=
  min (1 / 4) (algEta d Kb n ε / (2 * (Cf * ((n : ℝ) + 1) + 1)))

-- `algorithm_accuracy` (superseded legacy statement) was moved verbatim to `lean/LegacyStated.lean`
-- on 2026-12-23; it is outside the root import closure (see that file's header).

end Algorithm

end CritFPTAS
