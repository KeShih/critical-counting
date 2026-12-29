import CritFPTAS.ReadoutAsm4Defs
import CritFPTAS.RD4V4Lib

/-!
# Proof of `aux_model4` (`ReadoutAsm4N_aux_model4`)

Reuses `WF4`, the v4 name facts, and `MvPolynomial.support_monomial`; the monomial normalization follows
`RD4V4N_wt_aux.lean:24`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.ReadoutAsm4.N

open Finset MeasureTheory CritFPTAS.SC.Phi CritFPTAS.AH CritFPTAS.ReadoutAsm CritFPTAS.ReadoutAsm4

/-- A retained record weight is one monomial with the recorded cost and auxiliary exponents. -/
private lemma wRet_monomial {d : ℕ} {Pth : Type} (K : PhiConst2) (In : PhiIn2 d Pth)
    (p : Pth) (I : IRec2 d) (β : ℕ) (η : In.Hid) (a : In.A20H K) :
    ∃ e r, In.wRet K p I β η a = MvPolynomial.monomial e r ∧
      e 3 = I.base.cost K.toV1 ∧ e 5 = I.base.aux := by
  refine ⟨Finsupp.single 0 I.base.udeg.1 + Finsupp.single 1 I.base.udeg.2.1 +
      Finsupp.single 2 I.base.udeg.2.2 + Finsupp.single 3 (I.base.cost K.toV1) +
      Finsupp.single 4 β + Finsupp.single 5 I.base.aux,
    PhiIn.sgnC I.base.sgn * PhiIn.tcoef β (In.val p I η) * In.a20Fac K p I η a, ?_, by simp, by simp⟩
  simp only [PhiIn2.wRet, PhiIn.monoU, MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_apply,
    MvPolynomial.monomial_mul, zero_add, mul_one]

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

/-- The frozen `aux_model4` statement, using `WF4` and the implicit shape of names. -/
theorem aux_model4_proof (ext : Word d t → ℝ) :
    FieldAux (RD4V4.model4 P Qd t H Qlen r₁ κ c B K X Gn Vl ext certEv Ci cap rq R7) K.Caux := by
  classical
  intro w ρ η
  constructor
  · intro R μ hμ
    change Finset (RD4V4.PcT K P X Gn Vl) at R
    change μ ∈ (∏ x ∈ R, (RD4V4.In4 K P X Gn Vl).toIn2.wRet K (w, ρ) x.1.1 x.1.2 η.1 η.2).support at hμ
    have hwt : ∀ x : RD4V4.PcT K P X Gn Vl,
        ∃ e r, (RD4V4.In4 K P X Gn Vl).toIn2.wRet K (w, ρ) x.1.1 x.1.2 η.1 η.2 =
          MvPolynomial.monomial e r ∧ e 3 = x.1.1.base.cost K.toV1 ∧ e 5 = x.1.1.base.aux := by
      intro x
      exact wRet_monomial K (RD4V4.In4 K P X Gn Vl).toIn2 (w, ρ) x.1.1 x.1.2 η.1 η.2
    choose e r hmon h3 h5 using hwt
    rw [Finset.prod_congr rfl fun x _ => hmon x, ← MvPolynomial.monomial_sum_prod] at hμ
    have hμeq : μ = ∑ x ∈ R, e x := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hμ)
    subst μ
    simp only [Finsupp.finsetSum_apply]
    simp_rw [h3, h5]
    calc
      (∑ x ∈ R, x.1.1.base.aux) ≤ ∑ x ∈ R, K.Caux * x.1.1.base.cost K.toV1 :=
        Finset.sum_le_sum fun x _ => (RD4V4.piece_wf4 (K := K) (P := P) (X := X) (Gn := Gn) (Vl := Vl) x).1.2.2.2.2.1
      _ = K.Caux * ∑ x ∈ R, x.1.1.base.cost K.toV1 := by rw [Finset.mul_sum]
  · intro n μ hμ
    change RD4V4.NmT K P X Gn Vl at n
    change μ ∈ ((RD4V4.In4 K P X Gn Vl).xImpKey4 K t (w, ρ) η.1 η.2 n.1).support at hμ
    unfold PhiIn4.xImpKey4 at hμ
    obtain ⟨I, hI, hμI⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hμ)
    obtain ⟨e, r, hmon, h3, h5⟩ := wRet_monomial K (RD4V4.In4 K P X Gn Vl).toIn2
      (w, ρ) I 0 η.1 η.2
    rw [hmon] at hμI
    have hμeq : μ = e := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hμI)
    subst μ
    have hIrec : I ∈ (RD4V4.In4 K P X Gn Vl).nameRecR4 K t := (Finset.mem_filter.mp hI).1
    have hkey : I.key K = n.1 := (Finset.mem_filter.mp hI).2
    have hName : I ∈ (RD4V4.In4 K P X Gn Vl).nameSet4 K t :=
      RD4V4.nameSet4_of_nameRecR4 (K := K) (P := P) (X := X) (Gn := Gn) (Vl := Vl) hIrec
    have hshape : I.base.implicitShape = true := (Finset.mem_filter.mp hName).2
    have hnw : I.base.tkind ≠ OKind.wall := PhiIn4.nameSet4_not_wall K (RD4V4.In4 K P X Gn Vl) hName
    have hWF : WF4 K t I := RD4V4.wf4_of_pieceSet4 (K := K) (P := P) (X := X) (Gn := Gn) (Vl := Vl)
      (RD4V4.pieceSet4_of_nameSet4 (K := K) (P := P) (X := X) (Gn := Gn) (Vl := Vl) hName)
    have hfirst : 1 ≤ I.base.first := by
      rcases hWF.2.1 with h | h
      · simpa [ell0] using h
      · exact (hnw h).elim
    have haux : I.base.aux = 0 := by
      unfold IRec.implicitShape at hshape
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hshape
      exact hshape.2
    constructor
    · rw [h5, haux]
    · rw [h3]
      change (siteSet t n.1.padPos).card ≤ I.base.cost K.toV1
      rw [← hkey, ← IRec2.pad_eq_key K I hfirst]
      calc
        (siteSet t (I.base.pad K.toV1)).card ≤ (I.base.pad K.toV1).card := Finset.card_image_le
        _ ≤ I.base.cost K.toV1 := by
          unfold IRec.cost
          rw [if_neg hnw]
          omega

end Model

end CritFPTAS.ReadoutAsm4.N
