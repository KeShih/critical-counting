import CritFPTAS.RD13LDefs

/-!
# RD13 node proof: `n16_sq` (`levels.md:244, 251`)

Weighted Cauchy–Schwarz in `r`, the forward direction of `Probe3LEVELS.n17_row_cs` (same argument).
-/

noncomputable section

namespace CritFPTAS.RD13L.N

open Finset Real CritFPTAS.RD13L

/-- (N16) squared: `(B + Σ_{r<R}(A+E))² ≤ c16 κ′ · rowBr` when `|E| ≤ 1` (`levels.md:244, 251`). -/
theorem n16_sq_proof : N16SqStmt := by
  intro κ' hκ' Bv R A E hE
  unfold rowTel rowBr c16
  set q := Real.exp (-κ') with hq
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := by
    have : Real.exp (-κ') < Real.exp 0 := Real.exp_lt_exp.2 (by linarith)
    rwa [Real.exp_zero] at this
  set S := ∑ r ∈ range R, (A r + E r) with hS
  set T := ∑ r ∈ range R, Real.exp (κ' * r) * (A r ^ 2 + |E r|) with hT
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (range R) (fun r => Real.exp (-κ' * r / 2))
    (fun r => Real.exp (κ' * r / 2) * (A r + E r))
  have e1 : ∑ r ∈ range R, Real.exp (-κ' * r / 2) * (Real.exp (κ' * r / 2) * (A r + E r)) = S := by
    refine sum_congr rfl fun r _ => ?_
    rw [← mul_assoc, ← Real.exp_add]; ring_nf; simp
  have e2 : ∀ r : ℕ, Real.exp (-κ' * r / 2) ^ 2 = q ^ r := by
    intro r; rw [sq, ← Real.exp_add, hq, ← Real.exp_nat_mul]; ring_nf
  have e3 : ∀ r : ℕ, (Real.exp (κ' * r / 2) * (A r + E r)) ^ 2 =
      Real.exp (κ' * r) * (A r + E r) ^ 2 := by
    intro r; rw [mul_pow, sq (Real.exp _), ← Real.exp_add]; ring_nf
  simp only [e1, e2, e3] at hcs
  have hgeo := Probe3LEVELS.geom_partial_le hq0.le hq1 R
  have hAE : ∀ r ∈ range R, (A r + E r) ^ 2 ≤ 2 * (A r ^ 2 + |E r|) := by
    intro r hr
    have hEr := hE r (mem_range.1 hr)
    have h1 : E r ^ 2 ≤ |E r| := by
      rw [← sq_abs]; nlinarith [abs_nonneg (E r)]
    nlinarith [sq_nonneg (A r - E r)]
  have hsum : ∑ r ∈ range R, Real.exp (κ' * r) * (A r + E r) ^ 2 ≤ 2 * T := by
    rw [hT, mul_sum]
    exact sum_le_sum fun r hr => by nlinarith [hAE r hr, Real.exp_pos (κ' * r)]
  have hT0 : 0 ≤ T :=
    sum_nonneg fun r _ => mul_nonneg (Real.exp_pos _).le (add_nonneg (sq_nonneg _) (abs_nonneg _))
  have h1q : 0 < 1 - q := by linarith
  have hS2 : S ^ 2 ≤ 2 / (1 - q) * T := by
    have hP0 : 0 ≤ ∑ r ∈ range R, Real.exp (κ' * r) * (A r + E r) ^ 2 :=
      sum_nonneg fun r _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
    calc S ^ 2 ≤ (∑ r ∈ range R, q ^ r) * ∑ r ∈ range R, Real.exp (κ' * r) * (A r + E r) ^ 2 := hcs
      _ ≤ (1 / (1 - q)) * (2 * T) := mul_le_mul hgeo hsum hP0 (by positivity)
      _ = 2 / (1 - q) * T := by ring
  have h4 : 2 ≤ 4 / (1 - q) := by
    rw [le_div_iff₀ h1q]; linarith
  have hBv : 0 ≤ Bv ^ 2 := sq_nonneg _
  calc (Bv + S) ^ 2 ≤ 2 * Bv ^ 2 + 2 * S ^ 2 := by nlinarith [sq_nonneg (Bv - S)]
    _ ≤ 2 * Bv ^ 2 + 4 / (1 - q) * T := by
        have : 2 * (2 / (1 - q) * T) = 4 / (1 - q) * T := by ring
        nlinarith
    _ ≤ 4 / (1 - q) * (Bv ^ 2 + T) := by nlinarith

end CritFPTAS.RD13L.N
