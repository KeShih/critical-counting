import CritFPTAS.CoefficientRules
import CritFPTAS.KID4Defs
import CritFPTAS.d6phi4Final

/-!
# Node proof `kid4_empty_path` (`KID4N_kid4_empty_path`)

Proves `KID4Nodes.kid4_empty_path` verbatim (`pivots.md:111`, `AHPivotData.lean:207`).  From D6 v4's
`phi4_t0_Z3` (`d6phi4Final`, sorry-free): under `Z3Gen`, `Z3Val` and `Π = {0}` the v4 placement sum at
`t = 0` is `1 + (c_*⁻¹ − 1) z` and `Φ v4(u,1,1) = ext · c_*⁻¹`; and `Cpoly` at `t = 0` is the constant
`c_*⁻¹` (as in the root `KIDN_kid_empty_path`).  The `z⁰` and `z¹` coefficients sum to `c_*⁻¹` once
`degZ ≥ 1`.
-/

noncomputable section

namespace CritFPTAS.SC.KID

open Finset MeasureTheory
open CritFPTAS.SC.Phi

private lemma expUZ_inj4 {α₁ α₂ : ℕ × ℕ × ℕ} {k₁ k₂ : ℕ}
    (h : PhiIn.expUZ α₁ k₁ = PhiIn.expUZ α₂ k₂) : α₁ = α₂ ∧ k₁ = k₂ := by
  have h0 := DFunLike.congr_fun h 0
  have h1 := DFunLike.congr_fun h 1
  have h2 := DFunLike.congr_fun h 2
  have h3 := DFunLike.congr_fun h 3
  simp [PhiIn.expUZ] at h0 h1 h2 h3
  rcases α₁ with ⟨a1, b1, c1⟩
  rcases α₂ with ⟨a2, b2, c2⟩
  simp only at h0 h1 h2
  exact ⟨by simp [h0, h1, h2], h3⟩

private lemma expUZ_zero_zero : PhiIn.expUZ (0, 0, 0) 0 = 0 := by
  simp [PhiIn.expUZ]

private lemma expUZ_zero_one : PhiIn.expUZ (0, 0, 0) 1 = Finsupp.single 3 1 := by
  simp [PhiIn.expUZ]

private lemma coeff_sentinel (c : ℂ) (α : ℕ × ℕ × ℕ) (k : ℕ) :
    AddMonoidAlgebra.coeff
        (1 + MvPolynomial.C c * MvPolynomial.X 3 : MvPolynomial (Fin 6) ℂ) (PhiIn.expUZ α k) =
      (if α = (0, 0, 0) ∧ k = 0 then 1 else 0) + (if α = (0, 0, 0) ∧ k = 1 then c else 0) := by
  rw [MvPolynomial.coeff_add, CritFPTAS.CoefficientRules.coeff_one, MvPolynomial.coeff_C_mul,
    CritFPTAS.CoefficientRules.coeff_X]
  congr 1
  · by_cases h : α = (0, 0, 0) ∧ k = 0
    · obtain ⟨rfl, rfl⟩ := h
      rw [if_pos expUZ_zero_zero.symm, if_pos ⟨rfl, rfl⟩]
    · rw [if_neg h, if_neg]
      intro h0
      rw [← expUZ_zero_zero] at h0
      obtain ⟨h1, h2⟩ := expUZ_inj4 h0
      exact h ⟨h1.symm, h2.symm⟩
  · by_cases h : α = (0, 0, 0) ∧ k = 1
    · obtain ⟨rfl, rfl⟩ := h
      rw [if_pos expUZ_zero_one.symm, if_pos ⟨rfl, rfl⟩, mul_one]
    · rw [if_neg h, if_neg, mul_zero]
      intro h0
      rw [← expUZ_zero_one] at h0
      obtain ⟨h1, h2⟩ := expUZ_inj4 h0
      exact h ⟨h1.symm, h2.symm⟩

/-- Empty path `t = 0` under FIX-4 (Z3) with the consumer's `ext = extFull`: `Φ v4 = M_T c_* U 𝒞` (`KIDNodes.lean:38`; `d6phi4Nodes.lean:193`; `pivots.md:111`). -/
theorem kid4_empty_path_proof {V : Type} [Fintype V] [DecidableEq V] {d m : ℕ} (hd : 2 ≤ d)
    (hd0 : 0 < d)
    (P : DirectedProblem V d) (Qd : AH.Quadrature d m) (R : ℕ) (Dp : V → ℝ)
    (rb bexp n : ℕ) (T : ℝ) (w : Word d 0) (ρ : Fin 0 → Fin m)
    {Tag : Type} [Fintype Tag] [DecidableEq Tag] (K : PhiConst2) (hK : K.Ok)
    (X : Hid3.HidIdx3 V d) (hℓ : ∀ a, 1 ≤ Hid2.ℓA X.toV2 a) (Gn : UnivGen d)
    (Vl : Vals3.Vals d m 0 (Hid2.Hid0 X.toV2) Tag V) (Pi : Word d 0 → Finset ℕ)
    (hZ : Z3Gen K Gn hd0) (hV : Z3Val (mkIn4Pi K P X Gn Vl Pi) hd0) (hPi : Pi w = {0}) :
    (∀ u : Fin 3 → ℂ,
      (mkIn4Pi K P X Gn Vl Pi).phi K 0 (extFull P Dp rb bexp n T 0 w) (w, ρ) u 1 1 =
        ((extFull P Dp rb bexp n T 0 w : ℝ) : ℂ) *
          AH.evalC3 (u 0) (u 1) (u 2) (AH.Cpoly P Qd R 0 w ρ)) ∧
    (∀ (degZ : ℕ), 1 ≤ degZ → ∀ (α : ℕ × ℕ × ℕ),
      ∑ k ∈ range (degZ + 1),
        (mkIn4Pi K P X Gn Vl Pi).phiCoef K 0 (extFull P Dp rb bexp n T 0 w) (w, ρ) α k 1 =
          ((extFull P Dp rb bexp n T 0 w : ℝ) : ℂ) *
            ((AddMonoidAlgebra.coeff (AH.Cpoly P Qd R 0 w ρ) (AH.monoIdx α) : ℝ) : ℂ)) := by
  have hprob : IsProbabilityMeasure (mkIn4Pi K P X Gn Vl Pi).toIn2.μH :=
    muPhi2_isProb K hK P hd X.toV2 hℓ
  obtain ⟨hpoly, hphi⟩ := phi4_t0_Z3 K hK hd0 (mkIn4Pi K P X Gn Vl Pi) Gn rfl hZ hV (w, ρ) hPi
  have hC0 : AH.Cpoly P Qd R 0 w ρ = MvPolynomial.C (AH.cstar d)⁻¹ := by
    unfold AH.Cpoly; simp
  have hsum : ∑ a : (mkIn4Pi K P X Gn Vl Pi).toIn2.A20H K,
      ((mkIn4Pi K P X Gn Vl Pi).toIn2.a20Law K a : ℂ) = 1 := by
    obtain ⟨-, h1⟩ := a20Law_prob K hK (mkIn4Pi K P X Gn Vl Pi).toIn2
    rw [← Complex.ofReal_sum, h1, Complex.ofReal_one]
  refine ⟨fun u => ?_, fun degZ hdz α => ?_⟩
  · rw [hphi hprob _ u, hC0]
    unfold AH.evalC3
    rw [MvPolynomial.aeval_C, Algebra.algebraMap_eq_smul_one, Complex.real_smul, mul_one]
  · have hset : PhiIn.setE1 (1 + MvPolynomial.C ((((AH.cstar d)⁻¹ - 1 : ℝ) : ℂ)) *
        MvPolynomial.X 3 : MvPolynomial (Fin 6) ℂ) =
        1 + MvPolynomial.C ((((AH.cstar d)⁻¹ - 1 : ℝ) : ℂ)) * MvPolynomial.X 3 := by
      simp [PhiIn.setE1]
    have hcoef : ∀ k : ℕ,
        (mkIn4Pi K P X Gn Vl Pi).phiCoef K 0 (extFull P Dp rb bexp n T 0 w) (w, ρ) α k 1 =
          ((extFull P Dp rb bexp n T 0 w : ℝ) : ℂ) *
            ((if α = (0, 0, 0) ∧ k = 0 then 1 else 0) +
              (if α = (0, 0, 0) ∧ k = 1 then ((((AH.cstar d)⁻¹ - 1 : ℝ) : ℂ)) else 0)) := by
      intro k
      unfold PhiIn4.phiCoef
      congr 1
      simp_rw [hpoly _ _ 1, hset, coeff_sentinel]
      rw [← Finset.sum_mul, hsum, one_mul, MeasureTheory.integral_const, probReal_univ, one_smul]
    simp_rw [hcoef]
    rw [← Finset.mul_sum, hC0, CritFPTAS.CoefficientRules.coeff_C]
    by_cases hα : α = (0, 0, 0)
    · subst hα
      have hm : (0 : Fin 3 →₀ ℕ) = AH.monoIdx (0, 0, 0) := by simp [AH.monoIdx]
      rw [if_pos hm]
      simp only [true_and]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq',
        if_pos (Finset.mem_range.mpr (by omega)), if_pos (Finset.mem_range.mpr (by omega))]
      push_cast
      ring
    · have hm : (0 : Fin 3 →₀ ℕ) ≠ AH.monoIdx α := by
        intro h
        apply hα
        have h0 := DFunLike.congr_fun h 0
        have h1 := DFunLike.congr_fun h 1
        have h2 := DFunLike.congr_fun h 2
        simp [AH.monoIdx] at h0 h1 h2
        rcases α with ⟨a, b, c⟩
        simp only at h0 h1 h2
        simp [← h0, ← h1, ← h2]
      rw [if_neg hm]
      simp [hα]

end CritFPTAS.SC.KID
