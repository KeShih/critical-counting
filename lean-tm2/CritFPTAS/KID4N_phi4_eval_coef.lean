import CritFPTAS.CoefficientRules
import CritFPTAS.KID4Defs

/-!
# Node proof `phi4_eval_coef` (`KID4N_phi4_eval_coef`)

Proves `KID4Nodes.phi4_eval_coef` verbatim (`SCPhi4Valid.lean:360–367`, `combination.md:3–9`).  Port of the
root `KIDN_phi3_eval_coef` with `PhiIn4` (`pieceSet4`, `nameSet4`, `PValidR4`, `Phi4DegBound`).
-/

noncomputable section

namespace CritFPTAS.SC.KID

open Finset MeasureTheory
open CritFPTAS.SC.Phi

private lemma setE1_monoU (δ : ℕ × ℕ × ℕ) :
    PhiIn.setE1 (PhiIn.monoU δ) = PhiIn.monoU δ := by
  unfold PhiIn.monoU PhiIn.setE1
  simp [MvPolynomial.aeval_X]

private lemma setE1_wFun {d : ℕ} {Pth : Type} (K : PhiConst2) (In : PhiIn2 d Pth)
    (p : Pth) (I : IRec2 d) (η : In.Hid) (a : In.A20H K) (v : ℂ) :
    PhiIn.setE1 (In.wFun K p I η a v) =
      MvPolynomial.monomial (PhiIn.expUZ I.base.udeg (I.base.cost K.toV1))
        (PhiIn.sgnC I.base.sgn * In.val p I η v * In.a20Fac K p I η a) := by
  unfold PhiIn2.wFun
  rw [map_mul, map_mul, map_mul, map_pow, map_pow, setE1_monoU]
  have hC : PhiIn.setE1 (MvPolynomial.C (PhiIn.sgnC I.base.sgn * In.val p I η v * In.a20Fac K p I η a)) =
      MvPolynomial.C (PhiIn.sgnC I.base.sgn * In.val p I η v * In.a20Fac K p I η a) := by
    simp [PhiIn.setE1]
  have hX3 : PhiIn.setE1 (MvPolynomial.X 3) = MvPolynomial.X 3 := by
    simp [PhiIn.setE1]
  have hX5 : PhiIn.setE1 (MvPolynomial.X 5) = 1 := by
    simp [PhiIn.setE1]
  rw [hC, hX3, hX5, one_pow, mul_one]
  unfold PhiIn.monoU PhiIn.expUZ
  simp only [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, MvPolynomial.C_apply]
  simp only [zero_add, mul_one]

private lemma aeval_setE1 (u : Fin 3 → ℂ) (z v : ℂ) (f : MvPolynomial (Fin 6) ℂ) :
    MvPolynomial.aeval (PhiIn.evalAt u z v) (PhiIn.setE1 f) =
      MvPolynomial.aeval (PhiIn.evalAt u z v) f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [PhiIn.setE1]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, hp]
    congr 1
    fin_cases i <;> simp [PhiIn.setE1, PhiIn.evalAt]

private lemma prod_monomial_expUZ {ι : Type*} (S : Finset ι) (u : ι → ℕ × ℕ × ℕ) (k : ι → ℕ)
    (c : ι → ℂ) :
    ∏ i ∈ S, MvPolynomial.monomial (PhiIn.expUZ (u i) (k i)) (c i) =
      MvPolynomial.monomial
        (PhiIn.expUZ (∑ i ∈ S, (u i).1, ∑ i ∈ S, (u i).2.1, ∑ i ∈ S, (u i).2.2) (∑ i ∈ S, k i))
        (∏ i ∈ S, c i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [PhiIn.expUZ]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, ih, MvPolynomial.monomial_mul, Finset.prod_insert hi]
    congr 1
    simp only [Finset.sum_insert hi, PhiIn.expUZ, Finsupp.single_add]
    abel

private lemma expUZ_inj {α₁ α₂ : ℕ × ℕ × ℕ} {k₁ k₂ : ℕ}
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

private lemma setE1_phiPoly4_support {d : ℕ} {Pth : Type} (K : PhiConst2) (In : PhiIn4 d Pth)
    (t degU degZ : ℕ) (p : Pth) (η : In.toIn2.Hid) (a : In.toIn2.A20H K) (v : ℂ)
    (hbd : ∀ R D, R ⊆ In.pieceSet4 K t → D ⊆ In.nameSet4 K t →
      PValidR4 K id id (In.toIn2.filt p η) (In.perm p) R D →
      (∑ I ∈ R, I.base.udeg.1) + (∑ J ∈ D, J.base.udeg.1) ≤ degU ∧
      (∑ I ∈ R, I.base.udeg.2.1) + (∑ J ∈ D, J.base.udeg.2.1) ≤ degU ∧
      (∑ I ∈ R, I.base.udeg.2.2) + (∑ J ∈ D, J.base.udeg.2.2) ≤ degU ∧
      (∑ I ∈ R, I.base.cost K.toV1) + (∑ J ∈ D, J.base.cost K.toV1) ≤ degZ) :
    ∀ μ ∈ (PhiIn.setE1 (In.phiPoly K t p η a v)).support,
      ∃ α ∈ AH.boxU degU, ∃ k ∈ range (degZ + 1), μ = PhiIn.expUZ α k := by
  classical
  intro μ hμ
  rw [MvPolynomial.mem_support_iff] at hμ
  unfold PhiIn4.phiPoly at hμ
  rw [map_sum, MvPolynomial.coeff_sum] at hμ
  obtain ⟨R, hR, hRne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hμ
  rw [map_sum, MvPolynomial.coeff_sum] at hRne
  obtain ⟨D, hD, hDne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hRne
  split_ifs at hDne with hv
  · rw [map_mul, map_prod, map_prod] at hDne
    simp_rw [setE1_wFun] at hDne
    rw [prod_monomial_expUZ, prod_monomial_expUZ, MvPolynomial.monomial_mul,
      CritFPTAS.CoefficientRules.coeff_monomial] at hDne
    split_ifs at hDne with hEq
    · obtain ⟨hu1, hu2, hu3, hkz⟩ := hbd R D (Finset.mem_powerset.mp hR) (Finset.mem_powerset.mp hD) hv
      set α : ℕ × ℕ × ℕ :=
        ((∑ I ∈ R, I.base.udeg.1) + ∑ J ∈ D, J.base.udeg.1,
         (∑ I ∈ R, I.base.udeg.2.1) + ∑ J ∈ D, J.base.udeg.2.1,
         (∑ I ∈ R, I.base.udeg.2.2) + ∑ J ∈ D, J.base.udeg.2.2)
      set k : ℕ := (∑ I ∈ R, I.base.cost K.toV1) + ∑ J ∈ D, J.base.cost K.toV1
      refine ⟨α, ?_, k, Finset.mem_range.mpr (by omega), ?_⟩
      · unfold AH.boxU
        simp only [Finset.mem_product, Finset.mem_range, α]
        exact ⟨by omega, by omega, by omega⟩
      · rw [← hEq]
        simp only [PhiIn.expUZ, α, k, Finsupp.single_add]
        abel
    · exact absurd rfl hDne
  · simp at hDne

private lemma eval_expUZ_prod (u : Fin 3 → ℂ) (z v : ℂ) (α : ℕ × ℕ × ℕ) (k : ℕ) :
    (∏ i : Fin 6, PhiIn.evalAt u z v i ^ (PhiIn.expUZ α k) i) =
      u 0 ^ α.1 * u 1 ^ α.2.1 * u 2 ^ α.2.2 * z ^ k := by
  rw [Fin.prod_univ_six]
  simp [PhiIn.expUZ, PhiIn.evalAt]

/-- `PhiIn4.phi` expands into its `boxU degU × range (degZ + 1)` sum of `PhiIn4.phiCoef` (`SCPhi3Valid.lean:356–365`, `combination.md:3–9`). -/
theorem phi4_eval_coef_proof {d : ℕ} {Pth : Type} (K : PhiConst2) (In : PhiIn4 d Pth)
    (t degU degZ : ℕ) (ext : ℝ) (p : Pth) (v : ℂ)
    (hdeg : Phi4DegBound K In t degU degZ p v) :
    (∀ u : Fin 3 → ℂ, ∀ z : ℂ,
      In.phi K t ext p u z v =
        ∑ α ∈ AH.boxU degU, ∑ k ∈ range (degZ + 1),
          u 0 ^ α.1 * u 1 ^ α.2.1 * u 2 ^ α.2.2 * z ^ k * In.phiCoef K t ext p α k v) ∧
    (∀ α : ℕ × ℕ × ℕ, α ∉ AH.boxU degU → ∀ k : ℕ, In.phiCoef K t ext p α k v = 0) := by
  obtain ⟨hbd, hint⟩ := hdeg
  have hpoly_eq : ∀ u z η a,
      MvPolynomial.aeval (PhiIn.evalAt u z v) (In.phiPoly K t p η a v) =
        ∑ α ∈ AH.boxU degU, ∑ k ∈ range (degZ + 1),
          u 0 ^ α.1 * u 1 ^ α.2.1 * u 2 ^ α.2.2 * z ^ k *
            AddMonoidAlgebra.coeff (PhiIn.setE1 (In.phiPoly K t p η a v)) (PhiIn.expUZ α k) := by
    intro u z η a
    set P := PhiIn.setE1 (In.phiPoly K t p η a v)
    rw [← aeval_setE1 u z v, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
    have hsub : P.support ⊆
        (AH.boxU degU ×ˢ range (degZ + 1)).image (fun q => PhiIn.expUZ q.1 q.2) := by
      intro μ hμ
      obtain ⟨α, hα, k, hk, rfl⟩ := setE1_phiPoly4_support K In t degU degZ p η a v (hbd η) μ hμ
      exact Finset.mem_image.mpr ⟨(α, k), Finset.mem_product.mpr ⟨hα, hk⟩, rfl⟩
    rw [Finset.sum_subset hsub (fun μ _ hμ => by
      simp only [mul_eq_zero, map_eq_zero]
      exact Or.inl (MvPolynomial.notMem_support_iff.mp hμ))]
    rw [Finset.sum_image (fun x _ y _ h => by
      obtain ⟨h1, h2⟩ := expUZ_inj h; exact Prod.ext h1 h2)]
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun k _ => ?_
    dsimp only
    rw [eval_expUZ_prod]
    show AddMonoidAlgebra.coeff P (PhiIn.expUZ α k) * (u 0 ^ α.1 * u 1 ^ α.2.1 * u 2 ^ α.2.2 * z ^ k) =
      u 0 ^ α.1 * u 1 ^ α.2.1 * u 2 ^ α.2.2 * z ^ k * AddMonoidAlgebra.coeff P (PhiIn.expUZ α k)
    ring
  refine ⟨?_, ?_⟩
  · intro u z
    unfold PhiIn4.phi PhiIn4.phiCoef
    have hinner : ∀ η,
        (∑ a : In.toIn2.A20H K, (In.toIn2.a20Law K a : ℂ) *
            MvPolynomial.aeval (PhiIn.evalAt u z v) (In.phiPoly K t p η a v)) =
          ∑ α ∈ AH.boxU degU, ∑ k ∈ range (degZ + 1),
            (u 0 ^ α.1 * u 1 ^ α.2.1 * u 2 ^ α.2.2 * z ^ k) *
              ∑ a : In.toIn2.A20H K, (In.toIn2.a20Law K a : ℂ) *
                AddMonoidAlgebra.coeff (PhiIn.setE1 (In.phiPoly K t p η a v)) (PhiIn.expUZ α k) := by
      intro η
      simp_rw [hpoly_eq u z η, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      refine Finset.sum_congr rfl fun a _ => by ring
    simp_rw [hinner]
    rw [integral_finsetSum _ fun α hα =>
      integrable_finsetSum _ fun k hk => (hint α hα k hk).const_mul _]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α hα => ?_
    rw [integral_finsetSum _ fun k hk => (hint α hα k hk).const_mul _, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [integral_const_mul]
    ring
  · intro α hα k
    unfold PhiIn4.phiCoef
    have h0 : ∀ η a,
        AddMonoidAlgebra.coeff (PhiIn.setE1 (In.phiPoly K t p η a v)) (PhiIn.expUZ α k) = 0 := by
      intro η a
      by_contra hne
      have hmem : PhiIn.expUZ α k ∈ (PhiIn.setE1 (In.phiPoly K t p η a v)).support :=
        MvPolynomial.mem_support_iff.mpr hne
      obtain ⟨β, hβ, k', -, heq⟩ := setE1_phiPoly4_support K In t degU degZ p η a v (hbd η) _ hmem
      obtain ⟨rfl, -⟩ := expUZ_inj heq
      exact hα hβ
    simp [h0]

end CritFPTAS.SC.KID
