import CritFPTAS.SCTiesDefs

/-!
# SC-TIES node proof: `unhitOrd_m3_bound` (`ties.md:52,58`)
-/

noncomputable section

namespace CritFPTAS.SCTies.N

open Finset
open CritFPTAS.SCGen
open CritFPTAS.Probe2A2

/-- Class-2 `HM3` unhit ordinary forecast norm bound from `(M3b)` (`ties.md:52,58`). -/
theorem unhitOrd_m3_bound_proof : HM3Stmt := by
  intro Name Row Word SetId Comp Shp P K _ _ _ _ _ _ _ _ _
    S shp fam spanK Wfam pos hinj act hact ε' CM3 E hCM3 hE hM3 henc
  classical
  have hCE : 0 ≤ CM3 * E := mul_nonneg hCM3 hE
  let f : Shp → P → ℝ := fun σ p => act σ * Wfam p (fam σ)
  let β : Shp → ℝ := fun σ => act σ * Real.exp (ε' * (spanK (fam σ) : ℝ) / 2) * Real.sqrt (CM3 * E)
  have hβ0 : ∀ σ, 0 ≤ β σ := fun σ =>
    mul_nonneg (mul_nonneg (hact σ) (Real.exp_pos _).le) (Real.sqrt_nonneg _)
  have hembed_mul : ∀ σ i, embed (pos σ) (f σ) i =
      act σ * embed (pos σ) (fun p => Wfam p (fam σ)) i := by
    intro σ i
    unfold embed
    cases pos σ i <;> simp [f]
  have hle : ∀ i : Name, S.gT .unhitOrd i ≤ ∑ σ : Shp, embed (pos σ) (f σ) i := by
    intro i
    unfold CompSys.gT
    rw [SCGeom.sum_filter_fiber _ shp]
    refine sum_le_sum fun σ _ => ?_
    rw [hembed_mul σ i]
    convert henc σ i using 2
  have h0 : ∀ i : Name, 0 ≤ S.gT .unhitOrd i := fun i =>
    sum_nonneg fun c _ => S.w_nonneg c
  have hf_sq : ∀ σ : Shp, ∑ p : P, f σ p ^ 2 ≤ β σ ^ 2 := by
    intro σ
    have hsingle : ∑ p : P, Real.exp (-(ε' * (spanK (fam σ) : ℝ))) * Wfam p (fam σ) ^ 2 ≤
        CM3 * E := by
      have hsum_le : ∑ p : P, Real.exp (-(ε' * (spanK (fam σ) : ℝ))) * Wfam p (fam σ) ^ 2 ≤
          ∑ p : P, ∑ k : K, Real.exp (-(ε' * (spanK k : ℝ))) * Wfam p k ^ 2 :=
        sum_le_sum fun p _ =>
          Finset.single_le_sum
            (f := fun k : K => Real.exp (-(ε' * (spanK k : ℝ))) * Wfam p k ^ 2)
            (fun k _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)) (mem_univ (fam σ))
      exact hsum_le.trans hM3
    have hWsq : ∑ p : P, Wfam p (fam σ) ^ 2 ≤ Real.exp (ε' * (spanK (fam σ) : ℝ)) * (CM3 * E) := by
      have hfac : ∑ p : P, Wfam p (fam σ) ^ 2 =
          Real.exp (ε' * (spanK (fam σ) : ℝ)) *
            ∑ p : P, Real.exp (-(ε' * (spanK (fam σ) : ℝ))) * Wfam p (fam σ) ^ 2 := by
        rw [mul_sum]
        refine sum_congr rfl fun p _ => ?_
        rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      rw [hfac]
      exact mul_le_mul_of_nonneg_left hsingle (Real.exp_pos _).le
    have hexp2 : Real.exp (ε' * (spanK (fam σ) : ℝ) / 2) ^ 2 =
        Real.exp (ε' * (spanK (fam σ) : ℝ)) := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    calc ∑ p : P, f σ p ^ 2
        = act σ ^ 2 * ∑ p : P, Wfam p (fam σ) ^ 2 := by
          rw [mul_sum]; refine sum_congr rfl fun p _ => ?_; dsimp only [f]; ring
      _ ≤ act σ ^ 2 * (Real.exp (ε' * (spanK (fam σ) : ℝ)) * (CM3 * E)) :=
          mul_le_mul_of_nonneg_left hWsq (sq_nonneg _)
      _ = β σ ^ 2 := by
          dsimp only [β]
          rw [mul_pow, mul_pow, hexp2, Real.sq_sqrt hCE]
          ring
  calc ∑ i : Name, S.gT .unhitOrd i ^ 2
      ≤ ∑ i : Name, (∑ σ : Shp, embed (pos σ) (f σ) i) ^ 2 :=
        sum_le_sum fun i _ => pow_le_pow_left₀ (h0 i) (hle i) 2
    _ ≤ (∑ σ : Shp, β σ) ^ 2 :=
        minkowski_sum univ (fun σ i => embed (pos σ) (f σ) i) β (fun σ _ => hβ0 σ)
          fun σ _ => (sum_sq_embed_le (pos σ) (hinj σ) (f σ)).trans (hf_sq σ)
    _ = (∑ σ : Shp, act σ * Real.exp (ε' * (spanK (fam σ) : ℝ) / 2)) ^ 2 * (CM3 * E) := by
        have hpull : ∑ σ : Shp, β σ =
            (∑ σ : Shp, act σ * Real.exp (ε' * (spanK (fam σ) : ℝ) / 2)) * Real.sqrt (CM3 * E) := by
          rw [sum_mul]
        rw [hpull, mul_pow, Real.sq_sqrt hCE]

end CritFPTAS.SCTies.N
