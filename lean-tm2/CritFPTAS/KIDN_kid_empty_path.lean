import CritFPTAS.CoefficientRules
import CritFPTAS.KIDDefs

/-!
# Node proof `kid_empty_path` (`KIDN_kid_empty_path`)

Proves `KIDNodes.kid_empty_path` verbatim (`AHPivotData.lean:207`, `pivots.md:28`).
-/

noncomputable section

namespace CritFPTAS.SC.KID

open Finset MeasureTheory
open CritFPTAS.SC.Phi

private lemma pieceSet_zero_empty {V : Type} [Fintype V] [DecidableEq V] {d m : ℕ}
    {Tag : Type} [Fintype Tag] [DecidableEq Tag]
    (K : PhiConst2) (hK : K.Ok) (P : DirectedProblem V d) (X : Hid3.HidIdx3 V d)
    (Gn : UnivGen d) (Vl : Vals3.Vals d m 0 (Hid2.Hid0 X.toV2) Tag V) (Pi : Word d 0 → Finset ℕ) :
    (mkIn3Pi K P X Gn Vl Pi).toIn2.pieceSet K 0 = ∅ := by
  classical
  ext I
  simp only [Finset.notMem_empty, iff_false]
  intro hI
  have hmem : I ∈ univ2 K Gn 0 := (Finset.mem_filter.mp hI).1
  have hwf : WF2 K 0 I := (mem_univ2 hmem).2
  have hfirst1 : 1 ≤ I.base.first := hwf.2.1
  have hfl : I.base.first ≤ I.base.last := hwf.2.2.1
  have hsupp : I.base.supp K.toV1 ⊆ range 1 := hwf.2.2.2.2.2.2.2.1
  have hg6 : 6 ≤ K.g := hK.1.1
  have hpad : I.base.first ∈ I.base.pad K.toV1 := by
    unfold IRec.pad padIv ell0
    dsimp only [PhiConst2.toV1]
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hsup : I.base.first ∈ I.base.supp K.toV1 :=
    Finset.mem_union_left _ (Finset.mem_union_left _ hpad)
  have hlt : I.base.first < 1 := Finset.mem_range.mp (hsupp hsup)
  omega

private lemma phiPoly_zero_eq_one {V : Type} [Fintype V] [DecidableEq V] {d m : ℕ}
    {Tag : Type} [Fintype Tag] [DecidableEq Tag]
    (K : PhiConst2) (hK : K.Ok) (P : DirectedProblem V d) (X : Hid3.HidIdx3 V d)
    (Gn : UnivGen d) (Vl : Vals3.Vals d m 0 (Hid2.Hid0 X.toV2) Tag V) (Pi : Word d 0 → Finset ℕ)
    (p : Word d 0 × (Fin 0 → Fin m)) (η : Hid2.Hid K X.toV2)
    (a : (mkIn3Pi K P X Gn Vl Pi).toIn2.A20H K) (v : ℂ) :
    (mkIn3Pi K P X Gn Vl Pi).phiPoly K 0 p η a v = 1 := by
  classical
  have hp0 := pieceSet_zero_empty K hK P X Gn Vl Pi
  have hn0 : (mkIn3Pi K P X Gn Vl Pi).toIn2.nameSet K 0 = ∅ := by
    unfold PhiIn2.nameSet; rw [hp0]; simp
  unfold PhiIn3.phiPoly
  rw [hp0, hn0]
  have hval : PValidR3 K id id ((mkIn3Pi K P X Gn Vl Pi).toIn2.filt p η) (Pi p.1)
      (∅ : Finset (IRec2 d)) (∅ : Finset (IRec2 d)) := by
    refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩ <;>
      try (intro i hi; simp at hi)
    · have hrows : rowsOf (id : IRec2 d → IRec2 d) (∅ : Finset (IRec2 d)) = [] := by
        unfold rowsOf; simp
      rw [hrows]
      exact convRows_of_noOut (by simp)
  simp only [Finset.powerset_empty, Finset.sum_singleton, Finset.prod_empty, mul_one]
  exact if_pos hval

/-- Empty-path case `t = 0` of `(B25)(i)` with the `extFac` convention (`AHPivotData.lean:207`, `pivots.md:28`). -/
theorem kid_empty_path_proof {V : Type} [Fintype V] [DecidableEq V] {d m : ℕ} (hd : 2 ≤ d)
    (P : DirectedProblem V d) (Qd : AH.Quadrature d m) (R : ℕ) (Dp : V → ℝ)
    (rb bexp n : ℕ) (T : ℝ) (w : Word d 0) (ρ : Fin 0 → Fin m)
    {Tag : Type} [Fintype Tag] [DecidableEq Tag] (K : PhiConst2) (hK : K.Ok)
    (X : Hid3.HidIdx3 V d) (hℓ : ∀ a, 1 ≤ Hid2.ℓA X.toV2 a) (Gn : UnivGen d)
    (Vl : Vals3.Vals d m 0 (Hid2.Hid0 X.toV2) Tag V) (Pi : Word d 0 → Finset ℕ) :
    (∀ u : Fin 3 → ℂ,
      (mkIn3Pi K P X Gn Vl Pi).phi K 0 (extFac P Dp rb bexp n T 0 w) (w, ρ) u 1 1 =
        ((extFull P Dp rb bexp n T 0 w : ℝ) : ℂ) *
          AH.evalC3 (u 0) (u 1) (u 2) (AH.Cpoly P Qd R 0 w ρ)) ∧
    (∀ (degZ : ℕ) (α : ℕ × ℕ × ℕ),
      ∑ k ∈ range (degZ + 1),
        (mkIn3Pi K P X Gn Vl Pi).phiCoef K 0 (extFac P Dp rb bexp n T 0 w) (w, ρ) α k 1 =
          ((extFull P Dp rb bexp n T 0 w : ℝ) : ℂ) *
            ((AddMonoidAlgebra.coeff (AH.Cpoly P Qd R 0 w ρ) (AH.monoIdx α) : ℝ) : ℂ)) := by
  have : IsProbabilityMeasure (Hid2.muPhi2 K P X.toV2) := muPhi2_isProb K hK P hd X.toV2 hℓ
  have ha20 : ∑ a : (mkIn3Pi K P X Gn Vl Pi).toIn2.A20H K,
      ((mkIn3Pi K P X Gn Vl Pi).toIn2.a20Law K a : ℂ) = 1 := by
    have h1 := (a20Law_prob K hK (mkIn3Pi K P X Gn Vl Pi).toIn2).2
    exact_mod_cast h1
  have hC0 : AH.Cpoly P Qd R 0 w ρ = MvPolynomial.C (AH.cstar d)⁻¹ := by
    unfold AH.Cpoly; simp
  have hext0 : (extFac P Dp rb bexp n T 0 w : ℂ) =
      ((extFull P Dp rb bexp n T 0 w : ℝ) : ℂ) * (((AH.cstar d)⁻¹ : ℝ) : ℂ) := by
    exact_mod_cast extFac_zero_eq hd P Dp rb bexp n T w
  have hint1 : (∫ _ : Hid2.Hid K X.toV2, (1 : ℂ) ∂(Hid2.muPhi2 K P X.toV2)) = 1 := by
    rw [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul]
  refine ⟨?_, ?_⟩
  · intro u
    unfold PhiIn3.phi
    have hpoly : ∀ η a,
        MvPolynomial.aeval (PhiIn.evalAt u 1 1)
          ((mkIn3Pi K P X Gn Vl Pi).phiPoly K 0 (w, ρ) η a 1) = 1 := by
      intro η a
      rw [phiPoly_zero_eq_one K hK P X Gn Vl Pi (w, ρ) η a 1, map_one]
    simp_rw [hpoly, mul_one, ha20]
    change ((extFac P Dp rb bexp n T 0 w : ℝ) : ℂ) *
        (∫ _ : Hid2.Hid K X.toV2, (1 : ℂ) ∂(Hid2.muPhi2 K P X.toV2)) = _
    rw [hint1, mul_one, hC0]
    unfold AH.evalC3
    rw [MvPolynomial.aeval_C, Algebra.algebraMap_eq_smul_one, Complex.real_smul, mul_one]
    exact hext0
  · intro degZ α
    have hcoef : ∀ k : ℕ,
        (mkIn3Pi K P X Gn Vl Pi).phiCoef K 0 (extFac P Dp rb bexp n T 0 w) (w, ρ) α k 1 =
          if α = (0, 0, 0) ∧ k = 0 then (extFac P Dp rb bexp n T 0 w : ℂ) else 0 := by
      intro k
      unfold PhiIn3.phiCoef
      have hp1 : ∀ η a,
          AddMonoidAlgebra.coeff
            (PhiIn.setE1 ((mkIn3Pi K P X Gn Vl Pi).phiPoly K 0 (w, ρ) η a 1)) (PhiIn.expUZ α k) =
            if PhiIn.expUZ α k = 0 then (1 : ℂ) else 0 := by
        intro η a
        rw [phiPoly_zero_eq_one K hK P X Gn Vl Pi (w, ρ) η a 1, map_one, CritFPTAS.CoefficientRules.coeff_one]
        by_cases h0 : (0 : Fin 6 →₀ ℕ) = PhiIn.expUZ α k
        · rw [if_pos h0, if_pos h0.symm]
        · rw [if_neg h0, if_neg (Ne.symm h0)]
      have hexp0 : PhiIn.expUZ α k = 0 ↔ α = (0, 0, 0) ∧ k = 0 := by
        constructor
        · intro h
          have h0 := DFunLike.congr_fun h 0
          have h1 := DFunLike.congr_fun h 1
          have h2 := DFunLike.congr_fun h 2
          have h3 := DFunLike.congr_fun h 3
          simp [PhiIn.expUZ] at h0 h1 h2 h3
          rcases α with ⟨a, b, c⟩
          simp only at h0 h1 h2
          exact ⟨by simp [h0, h1, h2], h3⟩
        · rintro ⟨rfl, rfl⟩
          simp [PhiIn.expUZ]
      simp_rw [hp1]
      by_cases h0 : PhiIn.expUZ α k = 0
      · rw [if_pos h0, if_pos (hexp0.mp h0)]
        simp_rw [mul_one, ha20]
        change ((extFac P Dp rb bexp n T 0 w : ℝ) : ℂ) *
            (∫ _ : Hid2.Hid K X.toV2, (1 : ℂ) ∂(Hid2.muPhi2 K P X.toV2)) = _
        rw [hint1, mul_one]
      · rw [if_neg h0, if_neg (fun hc => h0 (hexp0.mpr hc))]
        simp
    simp_rw [hcoef]
    have hmono0 : AH.monoIdx α = 0 ↔ α = (0, 0, 0) := by
      constructor
      · intro h
        have h0 := DFunLike.congr_fun h 0
        have h1 := DFunLike.congr_fun h 1
        have h2 := DFunLike.congr_fun h 2
        simp [AH.monoIdx] at h0 h1 h2
        rcases α with ⟨a, b, c⟩
        simp only at h0 h1 h2
        simp [h0, h1, h2]
      · rintro rfl; simp [AH.monoIdx]
    rw [hC0, CritFPTAS.CoefficientRules.coeff_C]
    by_cases hα : α = (0, 0, 0)
    · have hm0 : (0 : Fin 3 →₀ ℕ) = AH.monoIdx α := (hmono0.mpr hα).symm
      rw [if_pos hm0]
      have hite : ∀ k ∈ range (degZ + 1),
          (if α = (0, 0, 0) ∧ k = 0 then (extFac P Dp rb bexp n T 0 w : ℂ) else 0) =
            if k = 0 then (extFac P Dp rb bexp n T 0 w : ℂ) else 0 := by
        intro k _; simp [hα]
      rw [Finset.sum_congr rfl hite, Finset.sum_ite_eq']
      simp [hext0]
    · have hm0 : (0 : Fin 3 →₀ ℕ) ≠ AH.monoIdx α := fun h => hα (hmono0.mp h.symm)
      rw [if_neg hm0]
      simp [hα]

end CritFPTAS.SC.KID
