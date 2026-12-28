import CritFPTAS.SCStopsLib

/-!
# scstops node `m3_weight` (proved)

Frozen statement: `SCStopsNodes.lean`, `CritFPTAS.SCStops.Sys.m3_weight`; proved here as
`CritFPTAS.SCStops.N.m3_weight` with the verbatim type. Source `ties.md:50`, `stops.md:87–91, 96`.
Proof: (N16) by the root `Probe3LEVELS.n16_telescope` (long rows; `J_i` itself on short rows), the
triangle inequality, `e^{δ_W r} ≥ 1`, `K_W ≥ 1`, and (Z10).
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS.SCStops.N

open Finset Real
open CritFPTAS.Probe3LEVELS (ind)

variable {Ω ι Λ Y Ex P K : Type} [Fintype Ω]

/-- (N16) on the carrier: `p − t_i(ρ_i) = B_i + J_i + Σ_{r<R_i}(A_i(r) + E_i(r))`. -/
theorem n16_sys (X : Sys Ω ι Λ Y Ex P K) (d : ℕ) (hℓ : X.EllROK) (i : ι) (σ : Ω) :
    pD d - X.tr i (X.rho i) σ = X.Bn d i σ + X.Jn d i σ +
      ∑ r ∈ range (X.R i), (X.An i r σ + X.En i r σ) := by
  unfold Sys.Bn Sys.Jn Sys.An Sys.En
  by_cases hs : X.short i = true
  · simp [hs]
  · have hs' : X.short i = false := by simpa using hs
    simp only [hs', Bool.false_eq_true, if_false, add_zero]
    have h := Probe3LEVELS.n16_telescope (fun r => X.tr i r σ) (pD d) (X.H i) (X.F i) (hℓ i σ)
    unfold Sys.rho Sys.dtr
    exact h

theorem m3_weight [Fintype ι] (X : Sys Ω ι Λ Y Ex P K) (d : ℕ) (Kw Cb δW : ℝ) (hKw : 1 ≤ Kw)
    (hδW : 0 ≤ δW) (hZ10 : X.Z10Scal d Cb) (hℓ : X.EllROK) :
    ∀ i σ, |X.scal i σ| ≤ X.Wpr d Kw Cb δW i σ := by
  intro i σ
  have hid := n16_sys X d hℓ i σ
  set S1 := ∑ r ∈ range (X.R i), (|X.An i r σ| + |X.En i r σ|) with hS1
  set S2 := ∑ r ∈ range (X.R i), Real.exp (δW * r) * (|X.An i r σ| + |X.En i r σ|) with hS2
  have hb : |pD d - X.tr i (X.rho i) σ| ≤ |X.Bn d i σ| + |X.Jn d i σ| + S1 := by
    rw [hid]
    calc |X.Bn d i σ + X.Jn d i σ + ∑ r ∈ range (X.R i), (X.An i r σ + X.En i r σ)|
        ≤ |X.Bn d i σ + X.Jn d i σ| + |∑ r ∈ range (X.R i), (X.An i r σ + X.En i r σ)| :=
          abs_add_le _ _
      _ ≤ (|X.Bn d i σ| + |X.Jn d i σ|) + ∑ r ∈ range (X.R i), |X.An i r σ + X.En i r σ| :=
          add_le_add (abs_add_le _ _) (abs_sum_le_sum_abs _ _)
      _ ≤ |X.Bn d i σ| + |X.Jn d i σ| + S1 :=
          add_le_add le_rfl (sum_le_sum fun r _ => abs_add_le _ _)
  have h12 : S1 ≤ S2 := sum_le_sum fun r _ => by
    have h1 : 1 ≤ Real.exp (δW * r) := Real.one_le_exp (mul_nonneg hδW (Nat.cast_nonneg r))
    have h0 : 0 ≤ |X.An i r σ| + |X.En i r σ| := add_nonneg (abs_nonneg _) (abs_nonneg _)
    nlinarith
  have hQ0 : 0 ≤ |X.Bn d i σ| + |X.Jn d i σ| + S2 :=
    add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))
      (sum_nonneg fun r _ => mul_nonneg (Real.exp_pos _).le
        (add_nonneg (abs_nonneg _) (abs_nonneg _)))
  have hz := hZ10 i σ
  have hsc : |X.scal i σ| ≤ |pD d - X.tr i (X.rho i) σ| + (Cb * |X.bstar i| + |X.extra i|) := by
    have := abs_sub_abs_le_abs_sub (X.scal i σ) (pD d - X.tr i (X.rho i) σ)
    linarith
  unfold Sys.Wpr
  rw [← hS2]
  nlinarith

end CritFPTAS.SCStops.N
