import CritFPTAS.CoefficientRules
import CritFPTAS.RD4V4Lib
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Proof of node `taylor_poly`, v4 (`RD4V4N_taylor_poly`; port of the v3 proof `RD4LN_taylor_poly`, sorry-free)

Source: `packets.md:83`; `SCPhi4Valid.lean:352` (`phiPoly`); `RD4LDefs.lean:425` (`phiPolyT`);
`Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas` (`iteratedDeriv_fun_mul`, `iteratedDeriv_fun_add`).
-/

noncomputable section

namespace CritFPTAS.RD4V4

open CritFPTAS.RD4L (piC PiCountIface GraphBallCardIface toNKind ImpCoef foreFac z12Rec ReqDatum
  qbReq ReqDatumOK D7Rest HdT ValsBdd ValsMeas4 ReadCodeOK ImpAgree Ccode FieldRd4 FieldPhidef
  FieldNames FieldXsplit FieldReqexp FieldLocl45 NForeFacD NWithA20Int NTaylorInt NReqExpand NWLaw
  NReqWitness NReadCodeWitness P1v X1v)

open Finset MeasureTheory CritFPTAS.SC.Phi CritFPTAS.AH

private def taylorPoly (N : ℕ) (f : ℂ → ℂ) : Polynomial ℂ :=
  ∑ b ∈ range (N + 1), Polynomial.monomial b (taylorCoef b f)

private lemma taylorPoly_coeff {N b : ℕ} {f : ℂ → ℂ} (hb : b ≤ N) :
    (taylorPoly N f).coeff b = taylorCoef b f := by
  unfold taylorPoly
  rw [Polynomial.finsetSum_coeff]
  simp [Polynomial.coeff_monomial, Finsupp.single_apply, Nat.lt_succ_of_le hb]

private lemma taylorCoef_zero_fun (n : ℕ) : taylorCoef n (fun _ : ℂ => (0 : ℂ)) = 0 := by
  unfold taylorCoef
  rw [iteratedDeriv_const]
  simp

private lemma taylorCoef_one_fun (n : ℕ) :
    taylorCoef n (fun _ : ℂ => (1 : ℂ)) = (1 : Polynomial ℂ).coeff n := by
  unfold taylorCoef
  cases n with
  | zero => simp [iteratedDeriv_zero]
  | succ n => simp [iteratedDeriv_const, Polynomial.coeff_one]

private lemma taylorCoef_const_mul_const (n : ℕ) (c₁ c₂ : ℂ) (g : ℂ → ℂ) :
    taylorCoef n (fun v => c₁ * g v * c₂) = c₁ * PhiIn.tcoef n g * c₂ := by
  unfold taylorCoef PhiIn.tcoef
  rw [iteratedDeriv_mul_const_field, iteratedDeriv_const_mul_field]
  ring

private lemma taylorCoef_sum {ι : Type*} (s : Finset ι) (g : ι → ℂ → ℂ) (n : ℕ)
    (hg : ∀ i ∈ s, ContDiffAt ℂ (n : ℕ) (g i) 0) :
    taylorCoef n (fun v => ∑ i ∈ s, g i v) = ∑ i ∈ s, taylorCoef n (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [taylorCoef_zero_fun]
  | insert a s ha ih =>
    have hga : ContDiffAt ℂ (n : ℕ) (g a) 0 := hg a (mem_insert_self a s)
    have hgs : ContDiffAt ℂ (n : ℕ) (fun v => ∑ i ∈ s, g i v) 0 :=
      ContDiffAt.sum fun i hi => hg i (mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [← ih fun i hi => hg i (mem_insert_of_mem hi)]
    unfold taylorCoef
    rw [iteratedDeriv_fun_add hga hgs, mul_add]

private lemma taylorCoef_mul {f g : ℂ → ℂ} {n : ℕ} (hf : ContDiffAt ℂ (n : ℕ) f 0)
    (hg : ContDiffAt ℂ (n : ℕ) g 0) :
    taylorCoef n (fun v => f v * g v) =
      ∑ i ∈ range (n + 1), taylorCoef i f * taylorCoef (n - i) g := by
  unfold taylorCoef
  rw [iteratedDeriv_fun_mul hf hg, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hle : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hfac : ((n.choose i : ℂ) * (i.factorial : ℂ) * ((n - i).factorial : ℂ)) =
      (n.factorial : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hle
  have hn0 : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hi0 : (i.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  have hni0 : (((n - i).factorial : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - i))
  have hcoeff : ((n.factorial : ℂ))⁻¹ * (n.choose i : ℂ) =
      ((i.factorial : ℂ))⁻¹ * (((n - i).factorial : ℂ))⁻¹ := by
    field_simp [hn0, hi0, hni0]
    linear_combination hfac
  calc ((n.factorial : ℂ))⁻¹ *
        ((n.choose i : ℂ) * iteratedDeriv i f 0 * iteratedDeriv (n - i) g 0)
      = (((n.factorial : ℂ))⁻¹ * (n.choose i : ℂ)) *
          iteratedDeriv i f 0 * iteratedDeriv (n - i) g 0 := by ring
    _ = (((i.factorial : ℂ))⁻¹ * (((n - i).factorial : ℂ))⁻¹) *
          iteratedDeriv i f 0 * iteratedDeriv (n - i) g 0 := by rw [hcoeff]
    _ = ((i.factorial : ℂ))⁻¹ * iteratedDeriv i f 0 *
          ((((n - i).factorial : ℂ))⁻¹ * iteratedDeriv (n - i) g 0) := by ring

private lemma poly_mul_coeff_eq_taylorCoef {N : ℕ} {p q : Polynomial ℂ} {f g : ℂ → ℂ}
    (hf : ContDiffAt ℂ (N : ℕ) f 0) (hg : ContDiffAt ℂ (N : ℕ) g 0)
    (hp : ∀ b ≤ N, p.coeff b = taylorCoef b f) (hq : ∀ b ≤ N, q.coeff b = taylorCoef b g) :
    ∀ b ≤ N, (p * q).coeff b = taylorCoef b (fun v => f v * g v) := by
  intro b hb
  have hfb : ContDiffAt ℂ (b : ℕ) f 0 := hf.of_le (by exact_mod_cast hb)
  have hgb : ContDiffAt ℂ (b : ℕ) g 0 := hg.of_le (by exact_mod_cast hb)
  rw [Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => p.coeff i * q.coeff j),
    taylorCoef_mul hfb hgb]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hiN : i ≤ N := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans hb
  have hbiN : b - i ≤ N := (Nat.sub_le b i).trans hb
  rw [hp i hiN, hq (b - i) hbiN]

private lemma prod_taylorPoly_coeff {ι : Type*} (s : Finset ι) (N : ℕ) (f : ι → ℂ → ℂ)
    (hf : ∀ i ∈ s, ContDiffAt ℂ (N : ℕ) (f i) 0) :
    ContDiffAt ℂ (N : ℕ) (fun v => ∏ i ∈ s, f i v) 0 ∧
      ∀ b ≤ N, (∏ i ∈ s, taylorPoly N (f i)).coeff b = taylorCoef b (fun v => ∏ i ∈ s, f i v) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨contDiffAt_const, fun b _ => ?_⟩
    simp [taylorCoef_one_fun]
  | insert a s ha ih =>
    obtain ⟨hfs, hcs⟩ := ih fun i hi => hf i (mem_insert_of_mem hi)
    have hfa : ContDiffAt ℂ (N : ℕ) (f a) 0 := hf a (mem_insert_self a s)
    simp_rw [Finset.prod_insert ha]
    exact ⟨hfa.mul hfs,
      poly_mul_coeff_eq_taylorCoef hfa hfs (fun b hb => taylorPoly_coeff hb) hcs⟩

private def embed4 : Polynomial ℂ →ₐ[ℂ] RPol :=
  Polynomial.aeval (MvPolynomial.X (4 : Fin 6))

private lemma embed4_monomial (b : ℕ) (c : ℂ) :
    embed4 (Polynomial.monomial b c) = MvPolynomial.monomial (Finsupp.single 4 b) c := by
  unfold embed4
  rw [Polynomial.aeval_monomial]
  change MvPolynomial.C c * (MvPolynomial.X (4 : Fin 6) : RPol) ^ b = _
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_apply, MvPolynomial.monomial_mul, zero_add,
    mul_one]

private lemma prod_monomial {ι : Type*} (s : Finset ι) (e : ι → Fin 6 →₀ ℕ) (c : ι → ℂ) :
    ∏ i ∈ s, MvPolynomial.monomial (e i) (c i) =
      MvPolynomial.monomial (∑ i ∈ s, e i) (∏ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, ih, MvPolynomial.monomial_mul, Finset.sum_insert ha,
      Finset.prod_insert ha]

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
  have hC : PhiIn.setE1 (MvPolynomial.C
      (PhiIn.sgnC I.base.sgn * In.val p I η v * In.a20Fac K p I η a)) =
      MvPolynomial.C (PhiIn.sgnC I.base.sgn * In.val p I η v * In.a20Fac K p I η a) := by
    simp [PhiIn.setE1]
  have hX3 : PhiIn.setE1 (MvPolynomial.X 3) = MvPolynomial.X 3 := by simp [PhiIn.setE1]
  have hX5 : PhiIn.setE1 (MvPolynomial.X 5) = 1 := by simp [PhiIn.setE1]
  rw [hC, hX3, hX5, one_pow, mul_one]
  unfold PhiIn.monoU PhiIn.expUZ
  simp only [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, MvPolynomial.C_apply,
    zero_add, mul_one]

private lemma setE1_wRet {d : ℕ} {Pth : Type} (K : PhiConst2) (In : PhiIn2 d Pth)
    (p : Pth) (I : IRec2 d) (b : ℕ) (η : In.Hid) (a : In.A20H K) :
    AH.setE1 (In.wRet K p I b η a) =
      MvPolynomial.monomial (PhiIn.expUZ I.base.udeg (I.base.cost K.toV1)) 1 *
        embed4 (Polynomial.monomial b
          (taylorCoef b (fun v => PhiIn.sgnC I.base.sgn * In.val p I η v * In.a20Fac K p I η a))) := by
  unfold PhiIn2.wRet
  rw [map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow]
  have hmono : AH.setE1 (PhiIn.monoU I.base.udeg) = PhiIn.monoU I.base.udeg := setE1_monoU _
  have hC : AH.setE1 (MvPolynomial.C
      (PhiIn.sgnC I.base.sgn * PhiIn.tcoef b (In.val p I η) * In.a20Fac K p I η a)) =
      MvPolynomial.C
        (PhiIn.sgnC I.base.sgn * PhiIn.tcoef b (In.val p I η) * In.a20Fac K p I η a) := by
    simp [AH.setE1]
  have hX3 : AH.setE1 (MvPolynomial.X 3) = MvPolynomial.X 3 := by simp [AH.setE1]
  have hX4 : AH.setE1 (MvPolynomial.X 4) = MvPolynomial.X 4 := by simp [AH.setE1]
  have hX5 : AH.setE1 (MvPolynomial.X 5) = 1 := by simp [AH.setE1]
  rw [hC, hmono, hX3, hX4, hX5, one_pow, mul_one, ← taylorCoef_const_mul_const, embed4_monomial]
  unfold PhiIn.monoU PhiIn.expUZ
  simp only [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, MvPolynomial.C_apply,
    zero_add, mul_one, one_mul]

private lemma coeff_retExp_monomial_mul_embed4 (α : ℕ × ℕ × ℕ) (k β : ℕ) (E : Fin 6 →₀ ℕ)
    (hE4 : E 4 = 0) (q : Polynomial ℂ) :
    AddMonoidAlgebra.coeff (MvPolynomial.monomial E 1 * embed4 q) (retExp α k β) =
      if E = PhiIn.expUZ α k then q.coeff β else 0 := by
  conv_lhs => rw [q.as_sum_support]
  rw [map_sum, Finset.mul_sum, MvPolynomial.coeff_sum]
  have hexp : retExp α k β = PhiIn.expUZ α k + Finsupp.single 4 β := rfl
  simp_rw [embed4_monomial, MvPolynomial.monomial_mul, one_mul, CritFPTAS.CoefficientRules.coeff_monomial, hexp]
  have hiff : ∀ b : ℕ, E + Finsupp.single 4 b = PhiIn.expUZ α k + Finsupp.single 4 β ↔
      E = PhiIn.expUZ α k ∧ b = β := by
    intro b
    constructor
    · intro h
      have h4 := DFunLike.congr_fun h 4
      simp [hE4, PhiIn.expUZ] at h4
      subst h4
      exact ⟨add_right_cancel h, rfl⟩
    · rintro ⟨rfl, rfl⟩
      rfl
  simp_rw [hiff]
  split_ifs with hE
  · simp only [hE, true_and]
    rw [Finset.sum_ite_eq']
    split_ifs with hβ
    · rfl
    · exact (Polynomial.notMem_support_iff.mp hβ).symm
  · simp [hE]

open Classical in
private lemma taylor_poly_gen {d : ℕ} {Pth : Type} (K : PhiConst2) (In : PhiIn4 d Pth)
    (t : ℕ) (p : Pth) (η : In.toIn2.Hid) (a : In.toIn2.A20H K)
    (α : ℕ × ℕ × ℕ) (k β : ℕ) (hβ : β ≤ K.Hc)
    (hval : ∀ I ∈ In.pieceSet4 K t, ContDiffAt ℂ (K.Hc : ℕ) (In.toIn2.val p I η) 0) :
    taylorCoef β (fun v => AddMonoidAlgebra.coeff
        (PhiIn.setE1 (In.phiPoly K t p η a v)) (PhiIn.expUZ α k)) =
      coefRet α k β
        (∑ R ∈ (In.pieceSet4 K t).powerset,
          ∑ D ∈ (In.nameSet4 K t).powerset,
            if PValidR4 K id id (In.toIn2.filt p η) (In.perm p) R D then
              (∏ I ∈ R, ∑ b ∈ range (K.Hc + 1), In.toIn2.wRet K p I b η a) *
                ∏ J ∈ D, ∑ b ∈ range (K.Hc + 1), In.toIn2.wRet K p J b η a
            else 0) := by
  let f : IRec2 d → ℂ → ℂ := fun I v =>
    PhiIn.sgnC I.base.sgn * In.toIn2.val p I η v * In.toIn2.a20Fac K p I η a
  let expI : IRec2 d → Fin 6 →₀ ℕ := fun I => PhiIn.expUZ I.base.udeg (I.base.cost K.toV1)
  have hfSmooth : ∀ I ∈ In.pieceSet4 K t, ContDiffAt ℂ (K.Hc : ℕ) (f I) 0 := fun I hI =>
    (contDiffAt_const.mul (hval I hI)).mul contDiffAt_const
  have hLHS_pt : ∀ v, AddMonoidAlgebra.coeff (PhiIn.setE1 (In.phiPoly K t p η a v)) (PhiIn.expUZ α k) =
      ∑ R ∈ (In.pieceSet4 K t).powerset, ∑ D ∈ (In.nameSet4 K t).powerset,
        if PValidR4 K id id (In.toIn2.filt p η) (In.perm p) R D then
          if (∑ I ∈ R, expI I) + (∑ J ∈ D, expI J) = PhiIn.expUZ α k then
            (∏ I ∈ R, f I v) * (∏ J ∈ D, f J v)
          else 0
        else 0 := by
    intro v
    unfold PhiIn4.phiPoly
    rw [map_sum, MvPolynomial.coeff_sum]
    refine Finset.sum_congr rfl fun R _ => ?_
    rw [map_sum, MvPolynomial.coeff_sum]
    refine Finset.sum_congr rfl fun D _ => ?_
    by_cases hv : PValidR4 K id id (In.toIn2.filt p η) (In.perm p) R D
    · simp only [if_pos hv, map_mul, map_prod]
      simp_rw [setE1_wFun, prod_monomial, MvPolynomial.monomial_mul, CritFPTAS.CoefficientRules.coeff_monomial]
      rfl
    · simp only [if_neg hv, map_zero, CritFPTAS.CoefficientRules.coeff_zero]
  have hRHS : coefRet α k β
      (∑ R ∈ (In.pieceSet4 K t).powerset,
        ∑ D ∈ (In.nameSet4 K t).powerset,
          if PValidR4 K id id (In.toIn2.filt p η) (In.perm p) R D then
            (∏ I ∈ R, ∑ b ∈ range (K.Hc + 1), In.toIn2.wRet K p I b η a) *
              ∏ J ∈ D, ∑ b ∈ range (K.Hc + 1), In.toIn2.wRet K p J b η a
          else 0) =
      ∑ R ∈ (In.pieceSet4 K t).powerset, ∑ D ∈ (In.nameSet4 K t).powerset,
        if PValidR4 K id id (In.toIn2.filt p η) (In.perm p) R D then
          if (∑ I ∈ R, expI I) + (∑ J ∈ D, expI J) = PhiIn.expUZ α k then
            ((∏ I ∈ R, taylorPoly K.Hc (f I)) * (∏ J ∈ D, taylorPoly K.Hc (f J))).coeff β
          else 0
        else 0 := by
    unfold coefRet
    rw [map_sum, MvPolynomial.coeff_sum]
    refine Finset.sum_congr rfl fun R _ => ?_
    rw [map_sum, MvPolynomial.coeff_sum]
    refine Finset.sum_congr rfl fun D _ => ?_
    by_cases hv : PValidR4 K id id (In.toIn2.filt p η) (In.perm p) R D
    · simp only [if_pos hv, map_mul, map_prod]
      have hsum : ∀ I : IRec2 d,
          AH.setE1 (∑ b ∈ range (K.Hc + 1), In.toIn2.wRet K p I b η a) =
            MvPolynomial.monomial (expI I) 1 * embed4 (taylorPoly K.Hc (f I)) := by
        intro I
        rw [map_sum]
        simp_rw [setE1_wRet]
        rw [← Finset.mul_sum, ← map_sum]
        rfl
      simp_rw [hsum, Finset.prod_mul_distrib, prod_monomial, Finset.prod_const_one, ← map_prod]
      rw [mul_mul_mul_comm, MvPolynomial.monomial_mul, one_mul, ← map_mul]
      have hE4 : ((∑ I ∈ R, expI I) + ∑ J ∈ D, expI J) 4 = 0 := by
        simp [expI, PhiIn.expUZ]
      exact coeff_retExp_monomial_mul_embed4 α k β _ hE4 _
    · simp only [if_neg hv, map_zero, CritFPTAS.CoefficientRules.coeff_zero]
  have hterm : ∀ R ∈ (In.pieceSet4 K t).powerset, ∀ D ∈ (In.nameSet4 K t).powerset,
      ContDiffAt ℂ (β : ℕ) (fun v =>
        if PValidR4 K id id (In.toIn2.filt p η) (In.perm p) R D then
          if (∑ I ∈ R, expI I) + (∑ J ∈ D, expI J) = PhiIn.expUZ α k then
            (∏ I ∈ R, f I v) * (∏ J ∈ D, f J v)
          else 0
        else 0) 0 ∧
      taylorCoef β (fun v =>
        if PValidR4 K id id (In.toIn2.filt p η) (In.perm p) R D then
          if (∑ I ∈ R, expI I) + (∑ J ∈ D, expI J) = PhiIn.expUZ α k then
            (∏ I ∈ R, f I v) * (∏ J ∈ D, f J v)
          else 0
        else 0) =
        if PValidR4 K id id (In.toIn2.filt p η) (In.perm p) R D then
          if (∑ I ∈ R, expI I) + (∑ J ∈ D, expI J) = PhiIn.expUZ α k then
            ((∏ I ∈ R, taylorPoly K.Hc (f I)) * (∏ J ∈ D, taylorPoly K.Hc (f J))).coeff β
          else 0
        else 0 := by
    intro R hRmem D hDmem
    have hR : ∀ I ∈ R, ContDiffAt ℂ (K.Hc : ℕ) (f I) 0 :=
      fun I hI => hfSmooth I (Finset.mem_powerset.mp hRmem hI)
    have hD : ∀ J ∈ D, ContDiffAt ℂ (K.Hc : ℕ) (f J) 0 :=
      fun J hJ => hfSmooth J (Finset.mem_filter.mp (Finset.mem_powerset.mp hDmem hJ)).1
    obtain ⟨hcdR, hcoeffR⟩ := prod_taylorPoly_coeff R K.Hc f hR
    obtain ⟨hcdD, hcoeffD⟩ := prod_taylorPoly_coeff D K.Hc f hD
    split_ifs
    · exact ⟨(hcdR.mul hcdD).of_le (by exact_mod_cast hβ),
        (poly_mul_coeff_eq_taylorCoef hcdR hcdD hcoeffR hcoeffD β hβ).symm⟩
    · exact ⟨contDiffAt_const, taylorCoef_zero_fun β⟩
    · exact ⟨contDiffAt_const, taylorCoef_zero_fun β⟩
  have hfun : (fun v => AddMonoidAlgebra.coeff
      (PhiIn.setE1 (In.phiPoly K t p η a v)) (PhiIn.expUZ α k)) =
      fun v => ∑ R ∈ (In.pieceSet4 K t).powerset, ∑ D ∈ (In.nameSet4 K t).powerset,
        if PValidR4 K id id (In.toIn2.filt p η) (In.perm p) R D then
          if (∑ I ∈ R, expI I) + (∑ J ∈ D, expI J) = PhiIn.expUZ α k then
            (∏ I ∈ R, f I v) * (∏ J ∈ D, f J v)
          else 0
        else 0 := funext hLHS_pt
  rw [hfun, hRHS, taylorCoef_sum]
  · refine Finset.sum_congr rfl fun R hR => ?_
    rw [taylorCoef_sum]
    · exact Finset.sum_congr rfl fun D hD => (hterm R hR D hD).2
    · exact fun D hD => (hterm R hR D hD).1
  · exact fun R hR => ContDiffAt.sum fun D hD => (hterm R hR D hD).1

section Inst

variable {V : Type} [Fintype V] [DecidableEq V] {d m t : ℕ} {Tag : Type} [Fintype Tag]
  [DecidableEq Tag] (K : PhiConst2) (P : DirectedProblem V d) (X : Hid3.HidIdx3 V d)
  (Gn : UnivGen d) (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V)

/-- D3 (`packets.md:83`; Leibniz rule). -/
theorem taylor_poly_proof (r M : ℝ) (hV : ValsHol K P X Gn Vl r M) : NTaylorPoly K P X Gn Vl := by
  intro p η a α k β hβ
  have hval : ∀ I ∈ (In4 K P X Gn Vl).pieceSet4 K t,
      ContDiffAt ℂ (K.Hc : ℕ) ((In4 K P X Gn Vl).toIn2.val p I η) 0 := by
    intro I hI
    have hdiff : DifferentiableOn ℂ
        (Vals2.val0 X.toV2 (Vl.toVals2 P.G) p I (Hid2.drop K X.toV2 η)) (Metric.ball 0 r) :=
      (hV.2 p I hI (Hid2.drop K X.toV2 η)).1
    have h0 : (0 : ℂ) ∈ Metric.ball 0 r := Metric.mem_ball_self hV.1
    have hcd0 : ContDiffAt ℂ (K.Hc : ℕ)
        (Vals2.val0 X.toV2 (Vl.toVals2 P.G) p I (Hid2.drop K X.toV2 η)) 0 :=
      (hdiff.contDiffOn Metric.isOpen_ball).contDiffAt (Metric.isOpen_ball.mem_nhds h0)
    exact hcd0.mul contDiffAt_const
  exact taylor_poly_gen K (In4 K P X Gn Vl) t p η a α k β hβ hval

end Inst

end CritFPTAS.RD4V4
