import CritFPTAS.RD13LDefs

/-!
# RD13 node proof: `r19_dom` (`readout.md:48-50`), from `n16_sq` and `win_sum`
-/

noncomputable section

namespace CritFPTAS.RD13L.N

open Finset Real CritFPTAS.RD13L

/-- Pathwise (R19) domination by the (N17) score at `b₀/2` (`readout.md:48-50`). -/
theorem r19_dom_proof (d : ℕ) (hN : N16SqStmt) (hW : WinSumStmt) : R19DomStmt d := by
  intro κ' CW hκ' hCW V _ _ P t Sp St ι D Zw hN16 hWC b₀ hb₀ w hw σ τ
  show Probe2A5.winSum t b₀ (D.W w σ τ) ≤
    CW * cWin b₀ * c16 κ' * D.score κ' (b₀ / 2) w σ τ + 0 * Zw w
  have hsq : ∀ i ∈ D.rows w τ, D.fv w σ τ i ^ 2 ≤
      c16 κ' * rowBr κ' (D.Bv w σ τ i) (D.R w τ i) (D.A w σ τ i) (D.E w σ τ i) := by
    intro i hi
    obtain ⟨he, hE⟩ := hN16 w hw σ τ i hi
    rw [he]; exact hN κ' hκ' _ _ _ _ hE
  have hws := hW b₀ hb₀ t (D.rows w τ) (D.st w τ) (D.len w τ) (fun i => D.fv w σ τ i ^ 2)
    (fun i _ => sq_nonneg _)
  have h1 : Probe2A5.winSum t b₀ (D.W w σ τ) ≤ CW * ∑ s ∈ range (t + 1), ∑ m' ∈ Icc 1 (t + 1),
      Real.exp (-(b₀ * m')) * ∑ i ∈ (D.rows w τ).filter
        (fun i => s ≤ D.st w τ i ∧ D.st w τ i + D.len w τ i ≤ s + m'), D.fv w σ τ i ^ 2 := by
    unfold Probe2A5.winSum
    rw [mul_sum]; refine sum_le_sum fun s hs => ?_
    rw [mul_sum]; refine sum_le_sum fun m' hm' => ?_
    have h := hWC w hw σ τ s hs m' hm'
    have he : 0 ≤ Real.exp (-(b₀ * m')) := (Real.exp_pos _).le
    calc Real.exp (-(b₀ * m')) * D.W w σ τ s m' ^ 2
        ≤ Real.exp (-(b₀ * m')) * (CW * ∑ i ∈ (D.rows w τ).filter
            (fun i => s ≤ D.st w τ i ∧ D.st w τ i + D.len w τ i ≤ s + m'), D.fv w σ τ i ^ 2) :=
          mul_le_mul_of_nonneg_left h he
      _ = CW * (Real.exp (-(b₀ * m')) * ∑ i ∈ (D.rows w τ).filter
            (fun i => s ≤ D.st w τ i ∧ D.st w τ i + D.len w τ i ≤ s + m'), D.fv w σ τ i ^ 2) := by
          ring
  have hcw : 0 ≤ cWin b₀ := by unfold cWin; positivity
  calc Probe2A5.winSum t b₀ (D.W w σ τ)
      ≤ CW * (cWin b₀ * ∑ i ∈ D.rows w τ, Real.exp (-(b₀ / 2 * D.len w τ i)) * D.fv w σ τ i ^ 2) :=
        h1.trans (mul_le_mul_of_nonneg_left hws hCW)
    _ ≤ CW * (cWin b₀ * ∑ i ∈ D.rows w τ, Real.exp (-(b₀ / 2 * D.len w τ i)) *
          (c16 κ' * rowBr κ' (D.Bv w σ τ i) (D.R w τ i) (D.A w σ τ i) (D.E w σ τ i))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (sum_le_sum fun i hi => ?_) hcw)
          hCW
        exact mul_le_mul_of_nonneg_left (hsq i hi) (Real.exp_pos _).le
    _ = CW * cWin b₀ * c16 κ' * D.score κ' (b₀ / 2) w σ τ + 0 * Zw w := by
        simp only [FcData.score, zero_mul, add_zero, mul_sum]
        refine sum_congr rfl fun i _ => ?_
        ring

end CritFPTAS.RD13L.N
