import CritFPTAS.ReadoutAsm4Defs

/-!
# Proof of `cert_model4` (`ReadoutAsm4N_cert_model4`)

The combinatorial argument adapts `d6phiDefs.lean:277–356` to `PhiIn4`, using only
`ValidR4.toV2`; certification then follows `d6phiFinal.lean:281–303`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.ReadoutAsm4.N

open Finset MeasureTheory CritFPTAS.SC.Phi CritFPTAS.AH CritFPTAS.ReadoutAsm CritFPTAS.ReadoutAsm4

private lemma cert_comb4 {d : ℕ} {Pth : Type} (K : PhiConst2) (In : PhiIn4 d Pth)
    (t : ℕ) (p : Pth) (η : In.toIn2.Hid) (a : In.toIn2.A20H K) :
    ∀ c ∈ (In.pdCore K t p η a).candidates, c.1 ≠ ∅ → (In.pdCore K t p η a).wrec c.1 ≠ 0 →
      ∃ x ∈ c.1, x.1.1.base.features ≠ [] ∧ ∃ v, In.toIn2.val p x.1.1 η v ≠ 0 := by
  intro c hc hne hw
  classical
  have hcand := (AH.PlacementData.mem_candidates (𝒟 := In.pdCore K t p η a)).mp hc
  obtain ⟨-, -, hvalid, -, -⟩ := hcand
  obtain ⟨-, -, hdem, -, himp, -⟩ := hvalid.toV2
  have hfac : ∀ x ∈ c.1, ∃ v, In.toIn2.val p x.1.1 η v ≠ 0 := by
    intro x hx
    have hx0 : In.toIn2.wRet K p x.1.1 x.1.2 η a ≠ 0 := by
      intro h0
      apply hw
      exact Finset.prod_eq_zero hx h0
    by_contra hall
    push Not at hall
    apply hx0
    have hz : In.toIn2.val p x.1.1 η = 0 := funext hall
    unfold PhiIn2.wRet PhiIn.tcoef
    rw [hz, iteratedDeriv_const_zero]
    simp
  obtain ⟨x, hx⟩ := Finset.nonempty_of_ne_empty hne
  by_cases hf : x.1.1.base.features = []
  · have hrows : ∀ r ∈ x.1.1.base.rows, r.features = [] := by
      intro r hr
      have h1 : x.1.1.base.rows.flatMap RowD.features = [] := by
        unfold IRec.features at hf
        simp only [List.append_eq_nil_iff] at hf
        exact hf.1.1
      rw [List.flatMap_eq_nil_iff] at h1
      exact h1 r hr
    have hshape : x.1.1.base.implicitShape = true := by
      unfold IRec.features at hf
      simp only [List.append_eq_nil_iff] at hf
      obtain ⟨⟨-, hw1⟩, ha1⟩ := hf
      have hnw : ¬ (x.1.1.base.tkind = OKind.wall ∨ 0 < x.1.1.base.dec) := by
        intro h
        rw [if_pos h] at hw1
        exact List.cons_ne_nil _ _ hw1
      have hna : ¬ 0 < x.1.1.base.aux := by
        intro h
        rw [if_pos h] at ha1
        exact List.cons_ne_nil _ _ ha1
      push Not at hnw hna
      unfold IRec.implicitShape
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
      refine ⟨⟨⟨hnw.1, fun r hr => ?_⟩, by omega⟩, by omega⟩
      have hrf := hrows r hr
      unfold RowD.features at hrf
      simp only [List.append_eq_nil_iff] at hrf
      obtain ⟨⟨htg, hterm⟩, halt⟩ := hrf
      have htn : r.tgt.isSome = false := by
        by_contra h
        simp only [Bool.not_eq_false] at h
        rw [if_pos h] at htg
        exact List.cons_ne_nil _ _ htg
      have han : r.alt.isSome = false := by
        by_contra h
        simp only [Bool.not_eq_false] at h
        rw [if_pos h] at halt
        exact List.cons_ne_nil _ _ halt
      have hst : r.term = CTerm.static := by
        cases htm : r.term <;> rw [htm] at hterm <;> simp at hterm ⊢
      have hch : r.ch = RowCh.fore ∨ r.ch = RowCh.stop := by
        have hd := hdem x hx r hr
        cases hc' : r.ch
        · exact Or.inl rfl
        · exact Or.inr rfl
        all_goals (rw [hc'] at hd; simp at hd; rw [hd] at htn; cases htn)
      unfold RowD.isStatic
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, Option.isNone_iff_eq_none]
      refine ⟨⟨⟨hst, ?_⟩, ?_⟩, hch⟩
      · cases h : r.alt <;> simp_all
      · cases h : r.tgt <;> simp_all
    obtain ⟨j, hj, hjt⟩ := himp x hx hshape
    refine ⟨j, hj, ?_, hfac j hj⟩
    unfold IRec.tgts at hjt
    rw [List.mem_toFinset, List.mem_filterMap] at hjt
    obtain ⟨r, hr, hrt⟩ := hjt
    unfold IRec.features
    intro hnil
    simp only [List.append_eq_nil_iff, List.flatMap_eq_nil_iff] at hnil
    have hrnil := hnil.1.1 r hr
    unfold RowD.features at hrnil
    simp [hrt] at hrnil
  · exact ⟨x, hx, hf, hfac x hx⟩

private lemma cert_issued4 {d : ℕ} {Pth : Type} (K : PhiConst2) (In : PhiIn4 d Pth)
    (t : ℕ) (certEv : Pth → In.toIn2.Hid → ℕ → ℕ → Prop)
    (hV : ∀ p I η, I ∈ In.pieceSet4 K t → I.base.features ≠ [] →
      (∃ v, In.toIn2.val p I η v ≠ 0) → I.base.Certified certEv p η)
    (p : Pth) (η : In.toIn2.Hid) (a : In.toIn2.A20H K) :
    ∀ c ∈ (In.pdCore K t p η a).candidates, (In.pdCore K t p η a).wrec c.1 ≠ 0 →
      c ∈ In.issued K certEv t p η a := by
  intro c hc hw
  unfold PhiIn4.issued
  simp only [Finset.mem_filter]
  refine ⟨hc, ?_⟩
  by_cases h1 : c.1 = ∅
  · right
    refine ⟨h1, fun n hn => ?_⟩
    have hcand := (AH.PlacementData.mem_candidates (𝒟 := In.pdCore K t p η a)).mp hc
    obtain ⟨-, -, -, -, hforb⟩ := hcand
    rcases hforb n hn with hp | ⟨r, hr, -⟩
    · exact hp
    · rw [h1] at hr
      exact absurd hr (Finset.notMem_empty r)
  · left
    obtain ⟨x, hx, hfeat, hv⟩ := cert_comb4 K In t p η a c hc h1 hw
    refine ⟨x, hx, hV p x.1.1 η ?_ hfeat hv⟩
    have hx1 := x.2
    unfold PhiIn4.pieceSetR4 at hx1
    rw [Finset.mem_product, Finset.mem_filter] at hx1
    exact hx1.1.1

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

/-- The frozen `cert_model4` statement, proved by `cert_comb4` and `cert_issued4`. -/
theorem cert_model4_proof (ext : Word d t → ℝ) (hV : CertVanishV4 K P X Gn Vl certEv) (ξ : ℝ) :
    FieldCert (RD4V4.model4 P Qd t H Qlen r₁ κ c B K X Gn Vl ext certEv Ci cap rq R7) ξ := by
  classical
  intro w ρ η cl hc hw
  change cl ∈ ((RD4V4.In4 K P X Gn Vl).pdCore K t (w, ρ) η.1 η.2).candidates at hc
  change PhiIn.setE1 (((RD4V4.In4 K P X Gn Vl).pdCore K t (w, ρ) η.1 η.2).wrec cl.1) ≠ 0 at hw
  change cl ∈ (RD4V4.In4 K P X Gn Vl).issued K certEv t (w, ρ) η.1 η.2
  apply cert_issued4 K (RD4V4.In4 K P X Gn Vl) t certEv hV (w, ρ) η.1 η.2 cl hc
  intro hzero
  apply hw
  rw [hzero]
  simp

end Model

end CritFPTAS.ReadoutAsm4.N
