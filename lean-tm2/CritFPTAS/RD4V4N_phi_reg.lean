import CritFPTAS.CoefficientRules
import CritFPTAS.RD4V4Lib

/-!
# Proof of node `phi_reg`, v4 (`RD4V4N_phi_reg`; port of the v3 proof `RD4LN_phi_reg`, sorry-free)

Source: `shortening.md:46`; `SCPhi2Vals.lean:338` (`ValsMeas`); `SCPhi4Valid.lean:352` (`phiPoly`).
-/

noncomputable section

namespace CritFPTAS.RD4V4

open CritFPTAS.RD4L (piC PiCountIface GraphBallCardIface toNKind ImpCoef foreFac z12Rec ReqDatum
  qbReq ReqDatumOK D7Rest HdT ValsBdd ValsMeas4 ReadCodeOK ImpAgree Ccode FieldRd4 FieldPhidef
  FieldNames FieldXsplit FieldReqexp FieldLocl45 NForeFacD NWithA20Int NTaylorInt NReqExpand NWLaw
  NReqWitness NReadCodeWitness P1v X1v)

open Finset MeasureTheory CritFPTAS.SC.Phi CritFPTAS.AH

section Helpers

private lemma setE1_wFun {d : ℕ} {Pth : Type} (K : PhiConst2) (In : PhiIn2 d Pth)
    (p : Pth) (I : IRec2 d) (η : In.Hid) (a : In.A20H K) (v : ℂ) :
    PhiIn.setE1 (In.wFun K p I η a v) =
      MvPolynomial.monomial (PhiIn.expUZ I.base.udeg (I.base.cost K.toV1))
        (PhiIn.sgnC I.base.sgn * In.val p I η v * In.a20Fac K p I η a) := by
  unfold PhiIn2.wFun PhiIn.monoU PhiIn.expUZ PhiIn.setE1
  simp only [map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
    MvPolynomial.algebraMap_eq]
  simp only [show (0 : Fin 6) ≠ 5 by decide, show (1 : Fin 6) ≠ 5 by decide,
    show (2 : Fin 6) ≠ 5 by decide, show (3 : Fin 6) ≠ 5 by decide, ite_false, ite_true,
    one_pow, mul_one]
  simp only [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, MvPolynomial.C_apply,
    zero_add, mul_one]

private lemma prod_monomial {ι : Type*} (S : Finset ι) (e : ι → (Fin 6 →₀ ℕ)) (c : ι → ℂ) :
    ∏ i ∈ S, MvPolynomial.monomial (e i) (c i) =
      MvPolynomial.monomial (∑ i ∈ S, e i) (∏ i ∈ S, c i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, ih, MvPolynomial.monomial_mul,
      Finset.sum_insert hi, Finset.prod_insert hi]

open Classical in
private lemma coeff_setE1_phiPoly {d : ℕ} {Pth : Type} (K : PhiConst2) (In : PhiIn4 d Pth)
    (t : ℕ) (p : Pth) (η : In.toIn2.Hid) (a : In.toIn2.A20H K) (α : ℕ × ℕ × ℕ) (k : ℕ)
    (v : ℂ) :
    AddMonoidAlgebra.coeff (PhiIn.setE1 (In.phiPoly K t p η a v)) (PhiIn.expUZ α k) =
      ∑ R ∈ (In.pieceSet4 K t).powerset, ∑ D ∈ (In.nameSet4 K t).powerset,
        if PValidR4 K id id (In.toIn2.filt p η) (In.perm p) R D then
          if (∑ I ∈ R, PhiIn.expUZ I.base.udeg (I.base.cost K.toV1)) +
              (∑ J ∈ D, PhiIn.expUZ J.base.udeg (J.base.cost K.toV1)) = PhiIn.expUZ α k then
            (∏ I ∈ R, PhiIn.sgnC I.base.sgn * In.toIn2.val p I η v *
                In.toIn2.a20Fac K p I η a) *
              (∏ J ∈ D, PhiIn.sgnC J.base.sgn * In.toIn2.val p J η v *
                In.toIn2.a20Fac K p J η a)
          else 0
        else 0 := by
  unfold PhiIn4.phiPoly
  rw [map_sum, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun R _ => ?_
  rw [map_sum, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun D _ => ?_
  by_cases hP : PValidR4 K id id (In.toIn2.filt p η) (In.perm p) R D
  · simp only [hP, if_true, map_mul, map_prod, setE1_wFun, prod_monomial,
      MvPolynomial.monomial_mul, CritFPTAS.CoefficientRules.coeff_monomial]
  · simp only [hP, if_false, map_zero, CritFPTAS.CoefficientRules.coeff_zero]

private lemma pvalidR4_iff_const_and_filt {d : ℕ} (K : PhiConst2)
    (filt : IRec2 d → IRec2 d → Prop) (Pi : Finset ℕ) (R D : Finset (IRec2 d)) :
    PValidR4 K id id filt Pi R D ↔
      PValidR4 K id id (fun _ _ => True) Pi R D ∧
        ∀ i ∈ R, ∀ j ∈ R, (i = j ∨ j.base.tmark ∈ i.base.tgts) → filt i j := by
  unfold PValidR4 ValidR4 ValidR2
  tauto

end Helpers

section Inst

variable {V : Type} [Fintype V] [DecidableEq V] {d m t : ℕ} {Tag : Type} [Fintype Tag]
  [DecidableEq Tag] (K : PhiConst2) (P : DirectedProblem V d) (X : Hid3.HidIdx3 V d)
  (Gn : UnivGen d) (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V)

omit [Fintype V] in
private lemma measurable_drop : Measurable (Hid2.drop K X.toV2) := by
  unfold Hid2.drop
  exact measurable_fst.prodMk
    ((measurable_fst.comp measurable_snd).prodMk
      ((measurable_fst.comp (measurable_snd.comp measurable_snd)).prodMk
        (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))))

omit [Fintype V] in
private lemma measurable_trials : Measurable (Hid2.trials K X.toV2) := by
  unfold Hid2.trials
  exact measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))

omit [Fintype V] [Fintype Tag] [DecidableEq Tag] in
private lemma measurable_z12Fac (hM : ValsMeas4 P X Vl)
    (p : Word d t × (Fin t → Fin m)) (I : IRec2 d) :
    Measurable fun η : Hid2.Hid K X.toV2 =>
      Vals2.z12Fac K X.toV2 ((Vl.toVals2 P.G).uZ p (Hid2.drop K X.toV2 η))
        ((Vl.toVals2 P.G).rdCode p I) ((Vl.toVals2 P.G).emCode p I)
        (Hid2.trials K X.toV2 η) := by
  unfold Vals2.z12Fac SC.Z12.phaseProd SC.Z12.emitProd
  refine Measurable.mul ?_ ?_
  · refine Finset.measurable_prod _ fun a _ => Finset.measurable_prod _ fun j _ => ?_
    unfold SC.Z12.z12Emit
    have htr : Measurable fun η : Hid2.Hid K X.toV2 => Hid2.trials K X.toV2 η a :=
      (measurable_pi_apply a).comp (measurable_trials K X)
    have hX : Measurable fun η : Hid2.Hid K X.toV2 => SC.Z12.z12X (Hid2.trials K X.toV2 η a) :=
      (measurable_of_finite (fun o : SC.Z12.Out
        (SC.Z12.Ka K.BZ12 (Hid2.JA X.toV2) (Hid2.ℓA X.toV2) a) => SC.Z12.z12X o)).comp htr
    have hcond : MeasurableSet {η : Hid2.Hid K X.toV2 | (Hid2.trials K X.toV2 η a).1 = true} :=
      (measurableSet_singleton true).preimage (measurable_fst.comp htr)
    have hite : Measurable fun η : Hid2.Hid K X.toV2 =>
        if (Hid2.trials K X.toV2 η a).1 = true then
          (Vl.toVals2 P.G).uZ p (Hid2.drop K X.toV2 η) a.1 j
        else 1 :=
      Measurable.ite hcond ((hM.1.2.1 p a.1 j).comp (measurable_drop K X)) measurable_const
    exact (hX.mul hite).div_const _
  · exact (measurable_of_finite (fun ω : Hid2.Z12Om K X.toV2 =>
      SC.Z12.readProd K.BZ12 (Hid2.JA X.toV2) (Hid2.ℓA X.toV2)
        (Vals2.readsA X.toV2 ((Vl.toVals2 P.G).rdCode p I)) ω)).comp (measurable_trials K X)

private lemma measurable_a20Fac (hM : ValsMeas4 P X Vl)
    (p : Word d t × (Fin t → Fin m)) (I : IRec2 d) (a : (In4 K P X Gn Vl).toIn2.A20H K) :
    Measurable fun η : Hid2.Hid K X.toV2 => (In4 K P X Gn Vl).toIn2.a20Fac K p I η a := by
  unfold PhiIn2.a20Fac
  refine Finset.measurable_prod _ fun τ _ => ?_
  have hdem : Measurable fun η : Hid2.Hid K X.toV2 =>
      (Vl.toVals2 P.G).dem p (Hid2.drop K X.toV2 η) I τ :=
    (hM.2.1 p I τ).1.comp (measurable_drop K X)
  have hoth : Measurable fun η : Hid2.Hid K X.toV2 =>
      (Vl.toVals2 P.G).oth p (Hid2.drop K X.toV2 η) I τ :=
    (hM.2.1 p I τ).2.comp (measurable_drop K X)
  exact ((measurable_of_countable _).comp hdem).mul ((measurable_of_countable _).comp hoth)

private lemma measurableSet_pvalid (hM : ValsMeas4 P X Vl)
    (p : Word d t × (Fin t → Fin m)) (R D : Finset (IRec2 d)) :
    MeasurableSet {η : Hid2.Hid K X.toV2 |
      PValidR4 K id id ((In4 K P X Gn Vl).toIn2.filt p η) ((In4 K P X Gn Vl).perm p) R D} := by
  have hset : {η : Hid2.Hid K X.toV2 |
        PValidR4 K id id ((In4 K P X Gn Vl).toIn2.filt p η) ((In4 K P X Gn Vl).perm p) R D} =
      {η : Hid2.Hid K X.toV2 |
        PValidR4 K id id (fun _ _ => True) ((In4 K P X Gn Vl).perm p) R D} ∩
      ⋂ i ∈ R, ⋂ j ∈ R, {η : Hid2.Hid K X.toV2 |
        (i = j ∨ j.base.tmark ∈ i.base.tgts) → (In4 K P X Gn Vl).toIn2.filt p η i j} := by
    ext η
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    exact pvalidR4_iff_const_and_filt K _ _ R D
  rw [hset]
  refine (MeasurableSet.const _).inter ?_
  refine Finset.measurableSet_biInter R fun i _ => Finset.measurableSet_biInter R fun j _ => ?_
  by_cases hij : i = j ∨ j.base.tmark ∈ i.base.tgts
  · simp only [hij, true_implies]
    exact (hM.2.2 p i j).preimage (measurable_drop K X)
  · simp [hij]

omit [Fintype V] [Fintype Tag] [DecidableEq Tag] in
private lemma norm_z12Fac_le (hB : ValsBdd P X Vl)
    (p : Word d t × (Fin t → Fin m)) (I : IRec2 d) (η : Hid2.Hid K X.toV2) :
    ‖Vals2.z12Fac K X.toV2 ((Vl.toVals2 P.G).uZ p (Hid2.drop K X.toV2 η))
        ((Vl.toVals2 P.G).rdCode p I) ((Vl.toVals2 P.G).emCode p I)
        (Hid2.trials K X.toV2 η)‖ ≤
      (∏ a : Hid2.ArdT X.toV2,
        ∏ _j ∈ (Vl.toVals2 P.G).emCode p I ∩ Hid2.JA X.toV2 a,
          (1 / ‖(SC.Z12.z12q K.BZ12 (Hid2.ℓA X.toV2 a) : ℂ)‖)) *
      ∑ ω : Hid2.Z12Om K X.toV2,
        ‖SC.Z12.readProd K.BZ12 (Hid2.JA X.toV2) (Hid2.ℓA X.toV2)
          (Vals2.readsA X.toV2 ((Vl.toVals2 P.G).rdCode p I)) ω‖ := by
  unfold Vals2.z12Fac SC.Z12.phaseProd
  rw [norm_mul]
  refine mul_le_mul ?_ ?_ (norm_nonneg _) ?_
  · unfold SC.Z12.emitProd
    rw [norm_prod]
    refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun a _ => ?_
    rw [norm_prod]
    refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => ?_
    unfold SC.Z12.z12Emit SC.Z12.z12X
    rw [norm_div, norm_mul, AH.norm_circPt, one_mul]
    have hu : ‖(if (Hid2.trials K X.toV2 η a).1 = true then
        (Vl.toVals2 P.G).uZ p (Hid2.drop K X.toV2 η) a.1 j else 1)‖ ≤ 1 := by
      split_ifs
      · exact hB.1 p (Hid2.drop K X.toV2 η) a.1 j
      · simp
    exact div_le_div_of_nonneg_right hu (norm_nonneg _)
  · exact Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ _)
  · exact Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by positivity

private lemma norm_a20Fac_le (hB : ValsBdd P X Vl)
    (p : Word d t × (Fin t → Fin m)) (I : IRec2 d) (a : (In4 K P X Gn Vl).toIn2.A20H K)
    (η : Hid2.Hid K X.toV2) :
    ‖(In4 K P X Gn Vl).toIn2.a20Fac K p I η a‖ ≤
      ∏ τ : Tag,
        (max ‖SCAn.A20.a20X (SCAn.A20.a20C K.ε0) K.M20 (a τ)‖ 1) ^
            Classical.choose (hB.2 p I τ) *
          (max ‖SCAn.A20.a20Y K.ε0 K.M20 (a τ)‖ 1) ^ Classical.choose (hB.2 p I τ) := by
  unfold PhiIn2.a20Fac
  rw [norm_prod]
  refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun τ _ => ?_
  have hD := Classical.choose_spec (hB.2 p I τ) (Hid2.drop K X.toV2 η)
  rw [norm_mul, norm_pow, norm_pow]
  refine mul_le_mul ?_ ?_ (pow_nonneg (norm_nonneg _) _) (pow_nonneg (by positivity) _)
  · calc ‖SCAn.A20.a20X (SCAn.A20.a20C K.ε0) K.M20 (a τ)‖ ^
            (Vl.toVals2 P.G).dem p (Hid2.drop K X.toV2 η) I τ
        ≤ (max ‖SCAn.A20.a20X (SCAn.A20.a20C K.ε0) K.M20 (a τ)‖ 1) ^
            (Vl.toVals2 P.G).dem p (Hid2.drop K X.toV2 η) I τ :=
          pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) _
      _ ≤ (max ‖SCAn.A20.a20X (SCAn.A20.a20C K.ε0) K.M20 (a τ)‖ 1) ^
            Classical.choose (hB.2 p I τ) :=
          pow_le_pow_right₀ (le_max_right _ _) hD.1
  · calc ‖SCAn.A20.a20Y K.ε0 K.M20 (a τ)‖ ^
            (Vl.toVals2 P.G).oth p (Hid2.drop K X.toV2 η) I τ
        ≤ (max ‖SCAn.A20.a20Y K.ε0 K.M20 (a τ)‖ 1) ^
            (Vl.toVals2 P.G).oth p (Hid2.drop K X.toV2 η) I τ :=
          pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) _
      _ ≤ (max ‖SCAn.A20.a20Y K.ε0 K.M20 (a τ)‖ 1) ^
            Classical.choose (hB.2 p I τ) :=
          pow_le_pow_right₀ (le_max_right _ _) hD.2

private lemma norm_sgnC (b : Bool) : ‖PhiIn.sgnC b‖ = 1 := by
  cases b <;> simp [PhiIn.sgnC]

/-- D6 (`shortening.md:46`; `SCPhi2Vals.lean:338`). -/
theorem phi_reg_proof (r M : ℝ) (hV : ValsHol K P X Gn Vl r M) (hB : ValsBdd P X Vl)
    (hM : ValsMeas4 P X Vl) : NPhiReg K P X Gn Vl r := by
  classical
  intro p a α k
  have hname_sub : (In4 K P X Gn Vl).nameSet4 K t ⊆ (In4 K P X Gn Vl).pieceSet4 K t :=
    Finset.filter_subset _ _
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: measurability in η
    intro v _
    have hmeas : Measurable fun η : Hid2.Hid K X.toV2 =>
        AddMonoidAlgebra.coeff
          (PhiIn.setE1 ((In4 K P X Gn Vl).phiPoly K t p η a v)) (PhiIn.expUZ α k) := by
      have hfun : (fun η : Hid2.Hid K X.toV2 =>
            AddMonoidAlgebra.coeff
              (PhiIn.setE1 ((In4 K P X Gn Vl).phiPoly K t p η a v)) (PhiIn.expUZ α k)) =
          fun η : Hid2.Hid K X.toV2 =>
            ∑ R ∈ ((In4 K P X Gn Vl).pieceSet4 K t).powerset,
              ∑ D ∈ ((In4 K P X Gn Vl).nameSet4 K t).powerset,
                if PValidR4 K id id ((In4 K P X Gn Vl).toIn2.filt p η)
                    ((In4 K P X Gn Vl).perm p) R D then
                  if (∑ I ∈ R, PhiIn.expUZ I.base.udeg (I.base.cost K.toV1)) +
                      (∑ J ∈ D, PhiIn.expUZ J.base.udeg (J.base.cost K.toV1)) =
                      PhiIn.expUZ α k then
                    (∏ I ∈ R, PhiIn.sgnC I.base.sgn * (In4 K P X Gn Vl).toIn2.val p I η v *
                        (In4 K P X Gn Vl).toIn2.a20Fac K p I η a) *
                      (∏ J ∈ D, PhiIn.sgnC J.base.sgn * (In4 K P X Gn Vl).toIn2.val p J η v *
                        (In4 K P X Gn Vl).toIn2.a20Fac K p J η a)
                  else 0
                else 0 :=
        funext fun η => coeff_setE1_phiPoly K (In4 K P X Gn Vl) t p η a α k v
      rw [hfun]
      refine Finset.measurable_sum _ fun R _ => Finset.measurable_sum _ fun D _ => ?_
      refine Measurable.ite (measurableSet_pvalid K P X Gn Vl hM p R D) ?_ measurable_const
      by_cases hexp :
          (∑ I ∈ R, PhiIn.expUZ I.base.udeg (I.base.cost K.toV1)) +
              (∑ J ∈ D, PhiIn.expUZ J.base.udeg (J.base.cost K.toV1)) = PhiIn.expUZ α k
      · simp only [hexp, if_true]
        have hrec : ∀ I : IRec2 d, Measurable fun η : Hid2.Hid K X.toV2 =>
            PhiIn.sgnC I.base.sgn * (In4 K P X Gn Vl).toIn2.val p I η v *
              (In4 K P X Gn Vl).toIn2.a20Fac K p I η a := by
          intro I
          have hval : Measurable fun η : Hid2.Hid K X.toV2 =>
              (In4 K P X Gn Vl).toIn2.val p I η v := by
            change Measurable fun η : Hid2.Hid K X.toV2 =>
              Vals2.val0 X.toV2 (Vl.toVals2 P.G) p I (Hid2.drop K X.toV2 η) v *
                Vals2.z12Fac K X.toV2 ((Vl.toVals2 P.G).uZ p (Hid2.drop K X.toV2 η))
                  ((Vl.toVals2 P.G).rdCode p I) ((Vl.toVals2 P.G).emCode p I)
                  (Hid2.trials K X.toV2 η)
            exact ((hM.1.1 p I v).comp (measurable_drop K X)).mul
              (measurable_z12Fac K P X Vl hM p I)
          exact (measurable_const.mul hval).mul (measurable_a20Fac K P X Gn Vl hM p I a)
        exact (Finset.measurable_prod _ fun I _ => hrec I).mul
          (Finset.measurable_prod _ fun J _ => hrec J)
      · simp only [hexp, if_false]
        exact measurable_const
    exact hmeas.aestronglyMeasurable
  · -- Part 2: uniform bound on the disc
    let Mz : IRec2 d → ℝ := fun I =>
      (∏ r' : Hid2.ArdT X.toV2,
        ∏ _j ∈ (Vl.toVals2 P.G).emCode p I ∩ Hid2.JA X.toV2 r',
          (1 / ‖(SC.Z12.z12q K.BZ12 (Hid2.ℓA X.toV2 r') : ℂ)‖)) *
      ∑ ω : Hid2.Z12Om K X.toV2,
        ‖SC.Z12.readProd K.BZ12 (Hid2.JA X.toV2) (Hid2.ℓA X.toV2)
          (Vals2.readsA X.toV2 ((Vl.toVals2 P.G).rdCode p I)) ω‖
    let Ma : IRec2 d → ℝ := fun I =>
      ∏ τ : Tag,
        (max ‖SCAn.A20.a20X (SCAn.A20.a20C K.ε0) K.M20 (a τ)‖ 1) ^
            Classical.choose (hB.2 p I τ) *
          (max ‖SCAn.A20.a20Y K.ε0 K.M20 (a τ)‖ 1) ^ Classical.choose (hB.2 p I τ)
    let C : IRec2 d → ℝ := fun I => max M 0 * Mz I * Ma I
    have hMz_nn : ∀ I, 0 ≤ Mz I := fun I =>
      mul_nonneg (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by positivity)
        (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    have hMa_nn : ∀ I, 0 ≤ Ma I := fun I =>
      Finset.prod_nonneg fun _ _ => mul_nonneg (pow_nonneg (by positivity) _)
        (pow_nonneg (by positivity) _)
    have hC_nn : ∀ I, 0 ≤ C I := fun I =>
      mul_nonneg (mul_nonneg (le_max_right M 0) (hMz_nn I)) (hMa_nn I)
    have hrec_bd : ∀ I ∈ (In4 K P X Gn Vl).pieceSet4 K t, ∀ η, ∀ v ∈ Metric.ball (0 : ℂ) r,
        ‖PhiIn.sgnC I.base.sgn * (In4 K P X Gn Vl).toIn2.val p I η v *
          (In4 K P X Gn Vl).toIn2.a20Fac K p I η a‖ ≤ C I := by
      intro I hI η v hv
      have hval0 : ‖Vals2.val0 X.toV2 (Vl.toVals2 P.G) p I (Hid2.drop K X.toV2 η) v‖ ≤ max M 0 :=
        ((hV.2 p I hI (Hid2.drop K X.toV2 η)).2 v hv).trans (le_max_left M 0)
      have hz := norm_z12Fac_le K P X Vl hB p I η
      have ha := norm_a20Fac_le K P X Gn Vl hB p I a η
      rw [norm_mul, norm_mul, norm_sgnC, one_mul]
      have hval : ‖(In4 K P X Gn Vl).toIn2.val p I η v‖ ≤ max M 0 * Mz I := by
        show ‖Vals2.val0 X.toV2 (Vl.toVals2 P.G) p I (Hid2.drop K X.toV2 η) v *
            Vals2.z12Fac K X.toV2 ((Vl.toVals2 P.G).uZ p (Hid2.drop K X.toV2 η))
              ((Vl.toVals2 P.G).rdCode p I) ((Vl.toVals2 P.G).emCode p I)
              (Hid2.trials K X.toV2 η)‖ ≤ max M 0 * Mz I
        rw [norm_mul]
        exact mul_le_mul hval0 hz (norm_nonneg _) (le_max_right M 0)
      exact mul_le_mul hval ha (norm_nonneg _) (mul_nonneg (le_max_right M 0) (hMz_nn I))
    refine ⟨∑ R ∈ ((In4 K P X Gn Vl).pieceSet4 K t).powerset,
        ∑ D ∈ ((In4 K P X Gn Vl).nameSet4 K t).powerset,
        (∏ I ∈ R, C I) * (∏ J ∈ D, C J), fun η v hv => ?_⟩
    rw [coeff_setE1_phiPoly]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun R hR => ?_)
    have hRsub : R ⊆ (In4 K P X Gn Vl).pieceSet4 K t := Finset.mem_powerset.mp hR
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun D hD => ?_)
    have hDsub : D ⊆ (In4 K P X Gn Vl).pieceSet4 K t :=
      (Finset.mem_powerset.mp hD).trans hname_sub
    have hprod_nn : 0 ≤ (∏ I ∈ R, C I) * (∏ J ∈ D, C J) :=
      mul_nonneg (Finset.prod_nonneg fun I _ => hC_nn I) (Finset.prod_nonneg fun J _ => hC_nn J)
    split_ifs
    · rw [norm_mul, norm_prod, norm_prod]
      exact mul_le_mul
        (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun I hI => hrec_bd I (hRsub hI) η v hv)
        (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun J hJ => hrec_bd J (hDsub hJ) η v hv)
        (Finset.prod_nonneg fun _ _ => norm_nonneg _)
        (Finset.prod_nonneg fun I _ => hC_nn I)
    · simpa using hprod_nn
    · simpa using hprod_nn
  · -- Part 3: holomorphy in v on Metric.ball 0 r
    intro η
    have hfun : (fun v => AddMonoidAlgebra.coeff
          (PhiIn.setE1 ((In4 K P X Gn Vl).phiPoly K t p η a v)) (PhiIn.expUZ α k)) =
        fun v => ∑ R ∈ ((In4 K P X Gn Vl).pieceSet4 K t).powerset,
          ∑ D ∈ ((In4 K P X Gn Vl).nameSet4 K t).powerset,
            if PValidR4 K id id ((In4 K P X Gn Vl).toIn2.filt p η)
                ((In4 K P X Gn Vl).perm p) R D then
              if (∑ I ∈ R, PhiIn.expUZ I.base.udeg (I.base.cost K.toV1)) +
                  (∑ J ∈ D, PhiIn.expUZ J.base.udeg (J.base.cost K.toV1)) = PhiIn.expUZ α k then
                (∏ I ∈ R, PhiIn.sgnC I.base.sgn * (In4 K P X Gn Vl).toIn2.val p I η v *
                    (In4 K P X Gn Vl).toIn2.a20Fac K p I η a) *
                  (∏ J ∈ D, PhiIn.sgnC J.base.sgn * (In4 K P X Gn Vl).toIn2.val p J η v *
                    (In4 K P X Gn Vl).toIn2.a20Fac K p J η a)
              else 0
            else 0 := funext fun v => coeff_setE1_phiPoly K (In4 K P X Gn Vl) t p η a α k v
    rw [hfun]
    have hrec_diff : ∀ I ∈ (In4 K P X Gn Vl).pieceSet4 K t,
        DifferentiableOn ℂ (fun v =>
          PhiIn.sgnC I.base.sgn * (In4 K P X Gn Vl).toIn2.val p I η v *
            (In4 K P X Gn Vl).toIn2.a20Fac K p I η a)
          (Metric.ball 0 r) := by
      intro I hI
      have hval0 : DifferentiableOn ℂ
          (Vals2.val0 X.toV2 (Vl.toVals2 P.G) p I (Hid2.drop K X.toV2 η)) (Metric.ball 0 r) :=
        (hV.2 p I hI (Hid2.drop K X.toV2 η)).1
      have hval : DifferentiableOn ℂ (fun v => (In4 K P X Gn Vl).toIn2.val p I η v)
          (Metric.ball 0 r) := by
        change DifferentiableOn ℂ (fun v =>
          Vals2.val0 X.toV2 (Vl.toVals2 P.G) p I (Hid2.drop K X.toV2 η) v *
            Vals2.z12Fac K X.toV2 ((Vl.toVals2 P.G).uZ p (Hid2.drop K X.toV2 η))
              ((Vl.toVals2 P.G).rdCode p I) ((Vl.toVals2 P.G).emCode p I)
              (Hid2.trials K X.toV2 η)) (Metric.ball 0 r)
        exact hval0.mul (differentiableOn_const _)
      exact ((differentiableOn_const _).mul hval).mul (differentiableOn_const _)
    refine DifferentiableOn.fun_sum fun R hR => DifferentiableOn.fun_sum fun D hD => ?_
    have hRsub : R ⊆ (In4 K P X Gn Vl).pieceSet4 K t := Finset.mem_powerset.mp hR
    have hDsub : D ⊆ (In4 K P X Gn Vl).pieceSet4 K t :=
      (Finset.mem_powerset.mp hD).trans hname_sub
    split_ifs
    · exact (DifferentiableOn.fun_finsetProd fun I hI => hrec_diff I (hRsub hI)).mul
        (DifferentiableOn.fun_finsetProd fun J hJ => hrec_diff J (hDsub hJ))
    · exact differentiableOn_const 0
    · exact differentiableOn_const 0

end Inst

end CritFPTAS.RD4V4
