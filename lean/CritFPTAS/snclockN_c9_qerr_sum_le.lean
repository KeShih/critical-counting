import CritFPTAS.SCClockAPI

/-!
# snclock node `C9.c9_qerr_sum_le` (C9-REAL, review item 4)

Node file of the CLOCK-DISCRETE v1 parallel plan (`reports/SCCLOCK-design.md` §10). Proves the
frozen statement `CritFPTAS.SCClock.C9.c9_qerr_sum_le` (`SCClockNodes.lean` l. 364) outright
(`may_assume` empty; signature copied from `scratch/snclock/PlanSigs.lean`, section `C9S`).

Frozen statement (the summed `Q`-error of (C9), via QEXP and COUNT): with `R_r R_rᵀ = Λ⁻¹(C P⁺ C)Λ⁻¹`
at every record (`hRR`), activities `≥ a_min > 0` and a uniform bound `β` on the entries of the
propagators `L_r`:
`∑_{k<K} E|(L (Λ⁻¹QΛ⁻¹ − εRRᵀ) Lᵀ)(x,y)| ≤ 16|V|²β²|S||B∩S| ε / a_min²`, uniformly in `K`.

Source: `G1-clocks.md` §6 item 6, "Summed over `K = ⌈δ/ε⌉` steps, the remainders total `O_n(ε)`";
review item 4, "`c9_sum` never uses `hRR` … COUNT is never exercised".

Proof (template `qexp_sum_le`, `SCClockAPI`):
* entry bound `c9_qerr_sum_le_entry`: if `|L u v| ≤ β` and `|E u v| ≤ c` for all `u, v`, then
  `|(L E Lᵀ)(x,y)| ≤ |V|² β² c`, from `(L E Lᵀ)(x,y) = ∑_v ∑_u L(x,u) E(u,v) L(y,v)`
  (`Matrix.mul_apply`, `Matrix.transpose_apply`, `Finset.sum_mul`), two triangle inequalities
  (`Finset.abs_sum_le_sum_abs`) and `Finset.sum_const`, `Finset.card_univ`;
* per record `r ∈ recs k` with `P(r) ≠ 0`: `annSet r` is independent (`annSet_valid`), `r.length = k`
  (`length_of_mem_recs`) turns `hRR r` into the `hRR` argument of `C9.c9_err`, which gives
  `|E(u,v)| ≤ 16|S|Π_kε²/|a_u a_v| ≤ 16|S|Π_kε²/a_min²` (`Π_k ≥ 0` from `postMean_mem_Icc`);
* sum: `ε ∑_{k<K} E Π_k = E|A_K|` (`announce_count`) and `E|A_K| ≤ |B ∩ S|` (`expected_ann_le`).
`β ≥ 0` comes from `hL [] x x`.

Reused: `CritFPTAS.SCClock.C9.c9_err` (`SCClockAPI`), `ClockData.annSet_valid`,
`ClockData.length_of_mem_recs` (`SCClock`), `ClockData.recordProb_nonneg`,
`ClockData.postMean_mem_Icc`, `ClockData.announce_count`, `ClockData.expected_ann_le`
(`SCClockEst`); the proof skeleton of `ClockData.qexp_sum_le` (`SCClockAPI`); Mathlib
`Matrix.mul_apply`, `Matrix.transpose_apply`, `Finset.sum_mul`, `Finset.mul_sum`,
`Finset.abs_sum_le_sum_abs`, `Finset.sum_const`, `Finset.card_univ`, `div_le_div_of_nonneg_left`,
`mul_le_mul`.

Non-vacuity: `c9_qerr_sum_le_hRR_sat` shows that `hRR` is satisfiable for every valid `M`, by the
explicit factor `R_r(x,z) = 1_{z ∈ B} C_k(x,z)/(a_x √p_k(z))` (`postCov_symm`, `Real.mul_self_sqrt`,
`Finset.sum_ite_mem`, `ClockData.postLaw_nonneg`).

Hypotheses: only the frozen binders. The file has no unproved steps.

Names: `N.c9_qerr_sum_le` follows the plan convention (§10.2, used by the assembly §10.4);
`N.c9_qerr_sum_le_proof` is the same theorem under the name requested by the node task.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCClock.N

open Finset CritFPTAS.SCClock CritFPTAS.SCClock.ClockData

section C9S

open Matrix C9

/-- **Entry bound for `L E Lᵀ`.** If `|L u v| ≤ β` and `|E u v| ≤ c` for all `u, v` (and `β ≥ 0`),
then `|(L E Lᵀ)(x,y)| ≤ |ι|² β² c`. -/
theorem c9_qerr_sum_le_entry {ι : Type*} [Fintype ι] (L E : Matrix ι ι ℝ) {β c : ℝ}
    (hβ : 0 ≤ β) (hL : ∀ u v, |L u v| ≤ β) (hE : ∀ u v, |E u v| ≤ c) (x y : ι) :
    |(L * E * Lᵀ) x y| ≤ (Fintype.card ι : ℝ) ^ 2 * β ^ 2 * c := by
  have hexp : (L * E * Lᵀ) x y = ∑ v, ∑ u, L x u * E u v * L y v := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [hexp]
  calc |∑ v, ∑ u, L x u * E u v * L y v| ≤ ∑ v, ∑ u, |L x u * E u v * L y v| :=
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun v _ => abs_sum_le_sum_abs _ _)
    _ ≤ ∑ _v : ι, ∑ _u : ι, β * c * β := by
        refine sum_le_sum fun v _ => sum_le_sum fun u _ => ?_
        rw [abs_mul, abs_mul]
        have hc : 0 ≤ c := (abs_nonneg _).trans (hE u v)
        exact mul_le_mul (mul_le_mul (hL x u) (hE u v) (abs_nonneg _) hβ) (hL y v) (abs_nonneg _)
          (mul_nonneg hβ hc)
    _ = _ := by simp only [sum_const, card_univ, nsmul_eq_mul]; ring

variable {V : Type*} [Fintype V] [DecidableEq V] {M : ClockData V}

/-- **The summed `Q`-error of (C9), via QEXP and COUNT** (frozen statement
`CritFPTAS.SCClock.C9.c9_qerr_sum_le`, verbatim binders and conclusion). -/
theorem c9_qerr_sum_le (hM : M.Valid) (hεn : 2 * (M.S.card : ℝ) * M.ε ≤ 1)
    (Lf Rf : List (Finset V) → Matrix V V ℝ) {β amin : ℝ} (hamin : 0 < amin)
    (ha : ∀ v, amin ≤ M.a v) (hL : ∀ r u v, |Lf r u v| ≤ β)
    (hRR : ∀ r, Rf r * (Rf r)ᵀ = Pmat M (annSet r) r.length) (K : ℕ) (x y : V) :
    ∑ k ∈ range K, ∑ r ∈ M.recs k, M.recordProb r *
        |(Lf r * (Qmat M (annSet r) k - M.ε • (Rf r * (Rf r)ᵀ)) * (Lf r)ᵀ) x y| ≤
      16 * (Fintype.card V : ℝ) ^ 2 * β ^ 2 * (M.S.card : ℝ) * ((M.B ∩ M.S).card : ℝ) * M.ε /
        amin ^ 2 := by
  have hε0 := hM.eps_nonneg
  have hβ : 0 ≤ β := (abs_nonneg _).trans (hL [] x x)
  set C : ℝ := 16 * (Fintype.card V : ℝ) ^ 2 * β ^ 2 * (M.S.card : ℝ) * M.ε / amin ^ 2 with hC
  have hC0 : 0 ≤ C := by positivity
  have step : ∀ k ∈ range K, ∀ r ∈ M.recs k, M.recordProb r *
      |(Lf r * (Qmat M (annSet r) k - M.ε • (Rf r * (Rf r)ᵀ)) * (Lf r)ᵀ) x y| ≤
      C * (M.ε * (M.recordProb r * M.unannOcc (annSet r) k)) := by
    intro k _ r hr
    by_cases h0 : M.recordProb r = 0
    · simp [h0]
    · have hA := (annSet_valid hM h0).1
      have hlen : r.length = k := length_of_mem_recs hr
      have hRR' : Rf r * (Rf r)ᵀ = Pmat M (annSet r) k := by rw [← hlen]; exact hRR r
      have hP := recordProb_nonneg hM r
      have hPi : 0 ≤ M.unannOcc (annSet r) k :=
        sum_nonneg fun z _ => (postMean_mem_Icc hM hA k z).1
      have hE : ∀ u v, |(Qmat M (annSet r) k - M.ε • (Rf r * (Rf r)ᵀ)) u v| ≤
          16 * (M.S.card : ℝ) * M.unannOcc (annSet r) k * M.ε ^ 2 / amin ^ 2 := by
        intro u v
        refine (c9_err hM hA hεn k (Rf r) hRR' u v).trans ?_
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        rw [abs_mul, abs_of_nonneg (hamin.le.trans (ha u)), abs_of_nonneg (hamin.le.trans (ha v)),
          sq]
        exact mul_le_mul (ha u) (ha v) hamin.le (hamin.le.trans (ha u))
      have hent := c9_qerr_sum_le_entry (Lf r) _ hβ (hL r) hE x y
      calc M.recordProb r *
            |(Lf r * (Qmat M (annSet r) k - M.ε • (Rf r * (Rf r)ᵀ)) * (Lf r)ᵀ) x y|
          ≤ M.recordProb r * ((Fintype.card V : ℝ) ^ 2 * β ^ 2 *
            (16 * (M.S.card : ℝ) * M.unannOcc (annSet r) k * M.ε ^ 2 / amin ^ 2)) :=
            mul_le_mul_of_nonneg_left hent hP
        _ = C * (M.ε * (M.recordProb r * M.unannOcc (annSet r) k)) := by rw [hC]; ring
  calc _ ≤ ∑ k ∈ range K, ∑ r ∈ M.recs k,
        C * (M.ε * (M.recordProb r * M.unannOcc (annSet r) k)) :=
        sum_le_sum fun k hk => sum_le_sum fun r hr => step k hk r hr
    _ = C * (M.ε * ∑ k ∈ range K, ∑ r ∈ M.recs k, M.recordProb r * M.unannOcc (annSet r) k) := by
        simp only [← mul_sum]
    _ = C * ∑ r ∈ M.recs K, M.recordProb r * ((annSet r).card : ℝ) := by
        rw [announce_count hM K]
    _ ≤ C * ((M.B ∩ M.S).card : ℝ) := mul_le_mul_of_nonneg_left (expected_ann_le hM K) hC0
    _ = _ := by rw [hC]; ring

/-- **Non-vacuity of `hRR`** (not part of the frozen statement): for every valid `M` the hypothesis
`hRR` of `c9_qerr_sum_le` is satisfied by the explicit factor
`R_r(x,z) = 1_{z ∈ B} C_k(x,z) / (a_x √p_k(z))` (`k = |r|`, `A = annSet r`), since
`Λ⁻¹(C P⁺ C)Λ⁻¹ = ∑_{z ∈ B} c_z c_zᵀ / p_k(z)` with `c_z = Λ⁻¹C_k(·,z)` and `p_k ≥ 0`. -/
theorem c9_qerr_sum_le_hRR_sat (hM : M.Valid) :
    ∃ Rf : List (Finset V) → Matrix V V ℝ,
      ∀ r, Rf r * (Rf r)ᵀ = Pmat M (annSet r) r.length := by
  refine ⟨fun r => Matrix.of fun x z => if z ∈ M.B then M.postCov (annSet r) r.length x z /
      (M.a x * Real.sqrt (M.postMean (annSet r) r.length z)) else 0, fun r => ?_⟩
  ext x y
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Pmat]
  set A := annSet r
  set k := r.length
  have hp : ∀ z, 0 ≤ M.postMean A k z := fun z =>
    sum_nonneg fun I _ => mul_nonneg (postLaw_nonneg hM A k I) (by unfold occ; split_ifs <;> norm_num)
  have hterm : ∀ z, (if z ∈ M.B then M.postCov A k x z /
        (M.a x * Real.sqrt (M.postMean A k z)) else 0) *
      (if z ∈ M.B then M.postCov A k y z / (M.a y * Real.sqrt (M.postMean A k z)) else 0) =
      if z ∈ M.B then M.postCov A k x z * M.postCov A k z y / M.postMean A k z / (M.a x * M.a y)
      else 0 := by
    intro z
    split_ifs with hz
    · rw [div_mul_div_comm, mul_mul_mul_comm, Real.mul_self_sqrt (hp z), postCov_symm A k y z,
        div_div, mul_comm (M.postMean A k z)]
    · simp
  rw [sum_congr rfl fun z _ => hterm z, sum_ite_mem, univ_inter, sum_div]

/-- The node theorem under the name requested by the node task (same statement as
`N.c9_qerr_sum_le`, which is the frozen `C9.c9_qerr_sum_le` verbatim). -/
theorem c9_qerr_sum_le_proof (hM : M.Valid) (hεn : 2 * (M.S.card : ℝ) * M.ε ≤ 1)
    (Lf Rf : List (Finset V) → Matrix V V ℝ) {β amin : ℝ} (hamin : 0 < amin)
    (ha : ∀ v, amin ≤ M.a v) (hL : ∀ r u v, |Lf r u v| ≤ β)
    (hRR : ∀ r, Rf r * (Rf r)ᵀ = Pmat M (annSet r) r.length) (K : ℕ) (x y : V) :
    ∑ k ∈ range K, ∑ r ∈ M.recs k, M.recordProb r *
        |(Lf r * (Qmat M (annSet r) k - M.ε • (Rf r * (Rf r)ᵀ)) * (Lf r)ᵀ) x y| ≤
      16 * (Fintype.card V : ℝ) ^ 2 * β ^ 2 * (M.S.card : ℝ) * ((M.B ∩ M.S).card : ℝ) * M.ε /
        amin ^ 2 :=
  c9_qerr_sum_le hM hεn Lf Rf hamin ha hL hRR K x y

end C9S

end CritFPTAS.SCClock.N
