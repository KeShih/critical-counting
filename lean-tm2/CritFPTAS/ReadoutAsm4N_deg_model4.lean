import CritFPTAS.CoefficientRules
import CritFPTAS.ReadoutAsm4Defs
import CritFPTAS.KID4N_phi4_eval_coef

/-!
# Proof of `deg_model4` (`ReadoutAsm4N_deg_model4`)

Reuses `SC.KID.phi4_eval_coef_proof`; the support calculation adapts `KID4N_phi4_eval_coef.lean:17–117` to the
cost-cutoff disjunct of `FieldDeg`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.ReadoutAsm4.N

open Finset MeasureTheory CritFPTAS.SC.Phi CritFPTAS.AH CritFPTAS.ReadoutAsm CritFPTAS.ReadoutAsm4

private lemma deg_setE1_monoU (δ : ℕ × ℕ × ℕ) :
    PhiIn.setE1 (PhiIn.monoU δ) = PhiIn.monoU δ := by
  unfold PhiIn.monoU PhiIn.setE1
  simp [MvPolynomial.aeval_X]

private lemma deg_setE1_wFun {d : ℕ} {Pth : Type} (K : PhiConst2) (In : PhiIn2 d Pth)
    (p : Pth) (I : IRec2 d) (η : In.Hid) (a : In.A20H K) (v : ℂ) :
    PhiIn.setE1 (In.wFun K p I η a v) =
      MvPolynomial.monomial (PhiIn.expUZ I.base.udeg (I.base.cost K.toV1))
        (PhiIn.sgnC I.base.sgn * In.val p I η v * In.a20Fac K p I η a) := by
  unfold PhiIn2.wFun
  rw [map_mul, map_mul, map_mul, map_pow, map_pow, deg_setE1_monoU]
  have hC : PhiIn.setE1 (MvPolynomial.C (PhiIn.sgnC I.base.sgn * In.val p I η v * In.a20Fac K p I η a)) =
      MvPolynomial.C (PhiIn.sgnC I.base.sgn * In.val p I η v * In.a20Fac K p I η a) := by
    simp [PhiIn.setE1]
  have hX3 : PhiIn.setE1 (MvPolynomial.X 3) = MvPolynomial.X 3 := by simp [PhiIn.setE1]
  have hX5 : PhiIn.setE1 (MvPolynomial.X 5) = 1 := by simp [PhiIn.setE1]
  rw [hC, hX3, hX5, one_pow, mul_one]
  unfold PhiIn.monoU PhiIn.expUZ
  simp only [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, MvPolynomial.C_apply,
    zero_add, mul_one]

private lemma deg_prod_monomial_expUZ {ι : Type*} (S : Finset ι) (u : ι → ℕ × ℕ × ℕ) (k : ι → ℕ)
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

private lemma deg_expUZ_inj {α₁ α₂ : ℕ × ℕ × ℕ} {k₁ k₂ : ℕ}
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

private lemma deg_setE1_phiPoly4_support {d : ℕ} {Pth : Type} (K : PhiConst2) (In : PhiIn4 d Pth)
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
    simp_rw [deg_setE1_wFun] at hDne
    rw [deg_prod_monomial_expUZ, deg_prod_monomial_expUZ, MvPolynomial.monomial_mul,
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

section Model

variable {V : Type} [Fintype V] [DecidableEq V] {d m : ℕ} (P : DirectedProblem V d)
  (Qd : Quadrature d m) (t H Qlen r₁ : ℕ) (κ c : ℚ) (B : ℕ) {Tag : Type} [Fintype Tag]
  [DecidableEq Tag] (K : PhiConst2) (X : Hid3.HidIdx3 V d) (Gn : UnivGen d)
  (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V) [IsProbabilityMeasure (RD4V4.muH4 K P X Gn Vl)]
  (certEv : Word d t × (Fin t → Fin m) → Hid2.Hid K X.toV2 → ℕ → ℕ → Prop)
  (Ci : RD4L.ImpCoef d m (Hid2.Hid0 X.toV2)) (cap : ℕ)
  (rq : Word d t → (Fin t → Fin m) → RD4L.HdT K X (Tag := Tag) →
    RD4L.ReqDatum (Finset (RD4V4.PcT K P X Gn Vl) × Finset (RD4V4.NmT K P X Gn Vl)) t Qlen d)
  (R7 : RD4L.D7Rest m P t H Qlen r₁ κ c B (Hid2.Hid0 X.toV2) (RD4L.HdT K X (Tag := Tag))
    (RD4V4.NmT K P X Gn Vl) (wK (RD4V4.N4 K P X Gn Vl)))

/-- The frozen `deg_model4` statement, using `KID4N_phi4_eval_coef.lean:79–117,126`. -/
theorem deg_model4_proof (ext : Word d t → ℝ)
    (hdeg : ∀ (q : Word d t × (Fin t → Fin m)),
      SC.KID.Phi4DegBound K (RD4V4.In4 K P X Gn Vl) t R7.degU R7.degZ q 1) :
    FieldDeg (RD4V4.model4 P Qd t H Qlen r₁ κ c B K X Gn Vl ext certEv Ci cap rq R7) := by
  classical
  intro w ρ α k hout
  funext v
  change (RD4V4.In4 K P X Gn Vl).phiCoef K t (ext w) (w, ρ) α k v = 0
  unfold PhiIn4.phiCoef
  have h0 : ∀ η a,
      AddMonoidAlgebra.coeff
        (PhiIn.setE1 ((RD4V4.In4 K P X Gn Vl).phiPoly K t (w, ρ) η a v)) (PhiIn.expUZ α k) = 0 := by
    intro η a
    by_contra hne
    have hmem : PhiIn.expUZ α k ∈
        (PhiIn.setE1 ((RD4V4.In4 K P X Gn Vl).phiPoly K t (w, ρ) η a v)).support :=
      MvPolynomial.mem_support_iff.mpr hne
    obtain ⟨β, hβ, k', hk', heq⟩ := deg_setE1_phiPoly4_support K (RD4V4.In4 K P X Gn Vl)
      t R7.degU R7.degZ (w, ρ) η a v ((hdeg (w, ρ)).1 η) _ hmem
    obtain ⟨rfl, rfl⟩ := deg_expUZ_inj heq
    rcases hout with hα | hk
    · exact hα hβ
    · have hk'0 : R7.degZ < k := hk
      have hk'' : k < R7.degZ + 1 := Finset.mem_range.mp hk'
      omega
  simp [h0]

end Model

end CritFPTAS.ReadoutAsm4.N
