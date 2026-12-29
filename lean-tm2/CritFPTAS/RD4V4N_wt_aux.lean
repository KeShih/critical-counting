import CritFPTAS.RD4V4Lib

/-!
# Proof of node `wt_aux`, v4 (`RD4V4N_wt_aux`; port of the v3 proof `RD4LN_wt_aux`, sorry-free)

Source: `packets.md:27, 110`; `AHRDModel.lean:394`; `RD4LDefs.lean:216, 224, 675`.
-/

namespace CritFPTAS.RD4V4

open CritFPTAS.RD4L (piC PiCountIface GraphBallCardIface toNKind ImpCoef foreFac z12Rec ReqDatum
  qbReq ReqDatumOK D7Rest HdT ValsBdd ValsMeas4 ReadCodeOK ImpAgree Ccode FieldRd4 FieldPhidef
  FieldNames FieldXsplit FieldReqexp FieldLocl45 NForeFacD NWithA20Int NTaylorInt NReqExpand NWLaw
  NReqWitness NReadCodeWitness P1v X1v)

open Finset CritFPTAS.SC.Phi CritFPTAS.AH

section Inst

variable {V : Type} [Fintype V] [DecidableEq V] {d m t : ℕ} {Tag : Type} [Fintype Tag]
  [DecidableEq Tag] (K : PhiConst2) (P : DirectedProblem V d) (X : Hid3.HidIdx3 V d)
  (Gn : UnivGen d) (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V)

/-- E2: every monomial in `∏ c ∈ S, wtCl … c` has `X 5`-degree `∑ c ∈ S, auxCl … c` (`packets.md:27, 110`). -/
theorem wt_aux_proof : NWtAux K P X Gn Vl := by
  intro w ρ η W ξ' S μ hμ
  have hwt : ∀ cl : Finset (PcT K P X Gn Vl) × Finset (NmT K P X Gn Vl),
      ∃ e r, wtCl P t K X Gn Vl w ρ η W ξ' cl = MvPolynomial.monomial e r ∧
        e 5 = auxCl P t K X Gn Vl cl := by
    intro cl
    have hneg : ∀ z : ℂ, -(MvPolynomial.C (σ := Fin 6) z) = MvPolynomial.C (-z) :=
      fun z => (map_neg (MvPolynomial.C (σ := Fin 6)) z).symm
    have hwrec : (pd4 P t K X Gn Vl w ρ η).wrec cl.1 =
        ∏ x ∈ cl.1, (In4 K P X Gn Vl).toIn2.wRet K (w, ρ) x.1.1 x.1.2 η.1 η.2 := rfl
    have hmk : ∀ (e : Fin 6 →₀ ℕ) (r : ℂ) (k : ℕ), e 5 = k →
        ∃ e' r', MvPolynomial.monomial e r = MvPolynomial.monomial e' r' ∧ e' 5 = k :=
      fun e r _ h => ⟨e, r, rfl, h⟩
    simp only [wtCl, hwrec, hneg]
    simp only [PhiIn2.wRet, PhiIn.monoU, MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_apply,
      MvPolynomial.monomial_mul, ← MvPolynomial.monomial_sum_prod, Finset.sum_const_zero,
      zero_add, add_zero]
    apply hmk
    simp [auxCl]
  choose e r hcl he5 using hwt
  rw [Finset.prod_congr rfl fun c _ => hcl c, ← MvPolynomial.monomial_sum_prod] at hμ
  have hμeq : μ = ∑ c ∈ S, e c := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hμ)
  rw [hμeq, Finsupp.finsetSum_apply]
  exact Finset.sum_congr rfl fun c _ => he5 c

end Inst

end CritFPTAS.RD4V4
