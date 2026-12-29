import CritFPTAS.RD12LN_l1_sum
import CritFPTAS.RD12LN_tv_sub
import CritFPTAS.RD12LN_budget
import CritFPTAS.RD12LN_c_nonneg
import CritFPTAS.RD12LN_w3_price
import CritFPTAS.RD12LN_w3_one
import CritFPTAS.RD12LN_link_bm
import CritFPTAS.RD12LN_z12_noread
import CritFPTAS.RD12LN_mono_l1
import CritFPTAS.RD12LN_hom_sum
import CritFPTAS.RD12LN_nonvac
import CritFPTAS.AHRDv2N_fold_hyps

/-!
# RD12 (R18): assembled frozen nodes and targets

Frozen statements: `RD12LNodes.lean` and `RD12L.lean`; design log `reports/RD12-design.md` §§2–4.
-/

namespace CritFPTAS.RD12L.N

/-- N-L1SUM (`readout.md:33`). -/
theorem l1_sum : L1SumStmt := l1_sum_proof

/-- N-TVSUB (`readout.md:39`; A6A4-VERDICT.md:241). -/
theorem tv_sub : SumLeTvStmt := tv_sub_proof

/-- N-BUDGET (`readout.md:39`; PARAMS-SC.md:215). -/
theorem budget : BudgetStmt := budget_proof

/-- N-CNONNEG (`readout.md:37`). -/
theorem c_nonneg : RD12CNonnegStmt := c_nonneg_proof

/-- N-W3 (`words.md:27–30`). -/
theorem w3_price : W3PriceStmt := w3_price_proof

/-- N-W3ONE (`words.md:27`). -/
theorem w3_one : W3CWGeOneStmt := w3_one_proof

/-- N-LINK (`stops.md:73`; `combination.md:46`). -/
theorem link_bm : LinkBmStmt := link_bm_proof

/-- N-Z12 (`shortening.md:145–157`). -/
theorem z12_noread : Z12NoReadStmt := z12_noread_proof

/-- N-MONO (`readout.md:7`). -/
theorem mono_l1 : L1D7MonoStmt := mono_l1_proof

/-- N-HOM (`readout.md:7, 33`). -/
theorem hom_sum : HomSumStmt := hom_sum_proof

/-- N-NONVAC (`readout.md:33`; LOCAL_WORKFLOW §2). -/
theorem nonvac : NonVacStmt := nonvac_proof

end CritFPTAS.RD12L.N

namespace CritFPTAS.RD12L

open Finset
open CritFPTAS.Probe2A6A4

variable {Name Side Desc RA L : Type}

/-- Per-name `ℓ¹` bound by the histories (`readout.md:33`; A6A4-VERDICT.md:415, triangle inequality on `u`-monomials). -/
theorem coef_l1_le (R : ImplRep Name Side Desc RA L) {names : Finset Name}
    {shape : Name → ℕ × ℕ × ℕ} {coef : Name → AH.RPol} (hR : R.Represents names shape coef)
    {n : Name} (hn : n ∈ names) :
    AH.l1Norm (coef n) ≤ ∑ h ∈ R.hist n, ‖R.mix h‖ := by
  obtain ⟨-, -, hc, hm, -, -⟩ := hR
  rw [hc n hn]
  refine (N.l1_sum (R.hist n) (fun h => MvPolynomial.C (R.mix h) * R.mono h)).trans
    (sum_le_sum fun h hh => ?_)
  refine (AH.N2.fold_l1Norm_C_mul_le _ _).trans ?_
  calc ‖R.mix h‖ * AH.l1Norm (R.mono h) ≤ ‖R.mix h‖ * 1 :=
        mul_le_mul_of_nonneg_left (hm n hn h hh) (norm_nonneg _)
    _ = ‖R.mix h‖ := mul_one _

/-- **The glue `r18_field_of_tvImpl`** (`readout.md:33, 39`; A6A4-VERDICT.md:413–415). -/
theorem r18_glue (R : ImplRep Name Side Desc RA L) (names : Finset Name)
    (shape : Name → ℕ × ℕ × ℕ) (coef : Name → AH.RPol) (hR : R.Represents names shape coef)
    (k l G : ℕ) (b : ℝ) (hb : ∀ β, tvImpl (R.M β) k l G ≤ b) :
    ∑ n ∈ names.filter (fun n => shape n = (k, l, G)), AH.l1Norm (coef n) ≤ b := by
  classical
  have hR' := hR
  obtain ⟨hπ0, hπ1, -, -, hsh, hdis⟩ := hR
  have h1 : ∑ n ∈ names.filter (fun n => shape n = (k, l, G)), AH.l1Norm (coef n) ≤
      ∑ n ∈ names.filter (fun n => shape n = (k, l, G)), ∑ h ∈ R.hist n, ‖R.mix h‖ :=
    sum_le_sum fun n hn => coef_l1_le R hR' (mem_filter.1 hn).1
  have hdisS : ((names.filter (fun n => shape n = (k, l, G)) : Finset Name) :
      Set Name).PairwiseDisjoint R.hist := by
    intro n hn n' hn' hne
    exact hdis n (mem_filter.1 hn).1 n' (mem_filter.1 hn').1 hne
  rw [← sum_biUnion hdisS] at h1
  refine h1.trans ?_
  unfold ImplRep.mix
  refine tv_mix_le univ ((names.filter (fun n => shape n = (k, l, G))).biUnion R.hist) R.π
    (fun β _ => hπ0 β) hπ1 (fun β h => termWt (R.M β) h.1 h.2) (fun β _ => ?_)
  refine (N.tv_sub (R.M β) k l G _ fun h hh => ?_).trans (hb β)
  obtain ⟨n, hn, hh⟩ := mem_biUnion.1 hh
  have hT := hsh n (mem_filter.1 hn).1 β h hh
  rw [(mem_filter.1 hn).2] at hT
  exact hT

/-- **(R18) from the local prices at the explicit budget** (`readout.md:33–39`; PARAMS-SC.md:215–216, 276). -/
theorem r18_budget {d : ℕ} (hd : 1 ≤ d) {θ CW ηW Cpr CU ε₁ εA Ctag εZ Cside ε : ℝ} {p m : ℕ}
    (hθ : 0 ≤ θ) (hCW : 1 ≤ CW) (hCpr : 1 ≤ Cpr) (hCU : 0 ≤ CU) (hεA : 0 ≤ εA) (hεZ : 0 ≤ εZ)
    (hCside : 0 ≤ Cside) (hε : 0 < ε) (hηW : ηW + ε / 4 ≤ ε) (hε₁ : ε₁ + ε / 4 ≤ ε)
    (hA : εA * Ctag ≤ ε / 2) (M : ImplModel Side Desc RA L)
    (hM : LocalPrices M d θ CW ηW Cpr CU ε₁ εA Ctag εZ 0 Cside p m)
    (hR : ∀ s ∈ M.sides, ∀ t, M.Rset s t = ∅) (k l G : ℕ) :
    tvImpl M k l G ≤ rd12C d CW Cpr CU εZ Cside p ε ^ k *
      Real.exp (ε * ((m : ℝ) + l + G)) * θ ^ l * ((d : ℝ) ^ G)⁻¹ := by
  obtain ⟨h1, h2, h3, htp, hδ⟩ := N.budget ηW ε₁ εA Ctag ε p hε hηW hε₁ hA
  exact r18_of_local M hd hθ hCW hCpr hCU hεA hεZ le_rfl hCside htp hδ h1 h2 h3 hM
    (readCharge_of_noRead M hR) k l G

/-- **Target: the field `RDHyps2.r18`** at `K.Cε := rd12C` (`readout.md:33–39`; `AHRDv2Model.lean:214`). -/
theorem rd12_r18 {d : ℕ} (hd : 2 ≤ d) {CW ηW Cpr CU ε₁ εA Ctag εZ Cside ε : ℝ} {p : ℕ}
    (hCW : 1 ≤ CW) (hCpr : 1 ≤ Cpr) (hCU : 0 ≤ CU) (hεA : 0 ≤ εA) (hεZ : 0 ≤ εZ)
    (hCside : 0 ≤ Cside) (hε : 0 < ε) (hηW : ηW + ε / 4 ≤ ε) (hε₁ : ε₁ + ε / 4 ≤ ε)
    (hA : εA * Ctag ≤ ε / 2)
    {V : Type} [Fintype V] [DecidableEq V] {m : ℕ} {P : DirectedProblem V d}
    {Qd : AH.Quadrature d m} {t H Qlen r₁ : ℕ} {κ c : ℚ} {B : ℕ}
    (𝓜 : AH.RDModel P Qd t H Qlen r₁ κ c B) (hRep : RepAll 𝓜 CW ηW Cpr CU ε₁ εA Ctag εZ Cside p) :
    R18Shape 𝓜 (rd12C d CW Cpr CU εZ Cside p ε) ε := by
  classical
  intro w ρ η a k l G kd
  obtain ⟨Side, Desc, RA, L, R, hRe, hPr⟩ := hRep w ρ η a kd k l G
  have hθ : 0 ≤ thetaW d := (thetaW_pos hd).le
  have key := r18_glue R _ 𝓜.nShape (𝓜.coef w ρ η) hRe k l G _
    (fun β => r18_budget (by omega) hθ hCW hCpr hCU hεA hεZ hCside hε hηW hε₁ hA (R.M β)
      (hPr β).1 (hPr β).2 k l G)
  refine (Finset.sum_congr ?_ (fun _ _ => rfl)).trans_le key
  ext n
  rcases kd with _ | x
  · simp only [namesK, mem_filter]
    tauto
  · simp only [namesK, mem_filter]
    tauto

/-- **Target: the field `RDHyps2.r18` on a v2 model** (`readout.md:33–39`; `AHRDv2Model.lean:214`). -/
theorem rd12_r18_v2 {d : ℕ} (hd : 2 ≤ d) {CW ηW Cpr CU ε₁ εA Ctag εZ Cside ε : ℝ} {p : ℕ}
    (hCW : 1 ≤ CW) (hCpr : 1 ≤ Cpr) (hCU : 0 ≤ CU) (hεA : 0 ≤ εA) (hεZ : 0 ≤ εZ)
    (hCside : 0 ≤ Cside) (hε : 0 < ε) (hηW : ηW + ε / 4 ≤ ε) (hε₁ : ε₁ + ε / 4 ≤ ε)
    (hA : εA * Ctag ≤ ε / 2)
    {V : Type} [Fintype V] [DecidableEq V] {m : ℕ} {P : DirectedProblem V d}
    {Qd : AH.Quadrature d m} {t H Qlen r₁ : ℕ} {κ c : ℚ} {B : ℕ}
    (𝓜 : AH.RDModel2 P Qd t H Qlen r₁ κ c B)
    (hRep : RepAll 𝓜.base CW ηW Cpr CU ε₁ εA Ctag εZ Cside p) :
    R18Shape 𝓜.base (rd12C d CW Cpr CU εZ Cside p ε) ε :=
  rd12_r18 hd hCW hCpr hCU hεA hεZ hCside hε hηW hε₁ hA 𝓜.base hRep

/-- **Target: the field `RDHyps2.r18hom`**, a format adapter: `HomRep ↔ R18HomShape` (`readout.md:7, 33`; `AHRDv2Model.lean:222`). -/
theorem rd12_r18hom {d : ℕ} {V : Type} [Fintype V] [DecidableEq V] {m : ℕ}
    {P : DirectedProblem V d} {Qd : AH.Quadrature d m} {t H Qlen r₁ : ℕ} {κ c : ℚ} {B : ℕ}
    (𝓜 : AH.RDModel P Qd t H Qlen r₁ κ c B) (h : HomRep 𝓜) : R18HomShape 𝓜 := by
  intro w ρ η n μ hμ
  obtain ⟨ι, s, cf, δ, cost, β, aux, hc, hk⟩ := h w ρ η n
  rw [hc] at hμ
  exact N.hom_sum s cf δ cost β aux _ hk μ hμ

/-- **Target: `0 ≤ rd12C`**, the `RDConst.Ok` clause `0 ≤ K.Cε` (`AHRDModel.lean:436`). -/
theorem rd12_C_nonneg {d : ℕ} (hd : 1 ≤ d) {CW Cpr CU εZ Cside ε : ℝ} {p : ℕ} (hCpr : 0 ≤ Cpr)
    (hCU : 0 ≤ CU) (hε : 0 < ε) : 0 ≤ rd12C d CW Cpr CU εZ Cside p ε :=
  N.c_nonneg d hd CW Cpr CU εZ Cside p ε hCpr hCU hε

/-- **Check: `R18Shape` is the v2 field `r18`** (definitional; `AHRDv2Model.lean:214`). -/
theorem r18Shape_of_rdHyps2 {d : ℕ} (hd : 2 ≤ d) {V : Type} [Fintype V] [DecidableEq V] {m : ℕ}
    {P : DirectedProblem V d} {Qd : AH.Quadrature d m} {t H Qlen r₁ : ℕ} {κ c : ℚ} {B : ℕ}
    {𝓜 : AH.RDModel2 P Qd t H Qlen r₁ κ c B} {K : AH.RDConst} {ε ξ Ccap : ℝ} {Dp : V → ℝ}
    {rb bexp n : ℕ} {s T : ℝ} {R : ℕ} (h : AH.RDHyps2 hd 𝓜 K ε ξ Ccap Dp rb bexp n s T R) :
    R18Shape 𝓜.base K.Cε ε :=
  h.r18

/-- **Check: `R18HomShape` is the v2 field `r18hom`** (definitional; `AHRDv2Model.lean:222`). -/
theorem r18HomShape_of_rdHyps2 {d : ℕ} (hd : 2 ≤ d) {V : Type} [Fintype V] [DecidableEq V]
    {m : ℕ} {P : DirectedProblem V d} {Qd : AH.Quadrature d m} {t H Qlen r₁ : ℕ} {κ c : ℚ}
    {B : ℕ} {𝓜 : AH.RDModel2 P Qd t H Qlen r₁ κ c B} {K : AH.RDConst} {ε ξ Ccap : ℝ}
    {Dp : V → ℝ} {rb bexp n : ℕ} {s T : ℝ} {R : ℕ}
    (h : AH.RDHyps2 hd 𝓜 K ε ξ Ccap Dp rb bexp n s T R) : R18HomShape 𝓜.base :=
  h.r18hom

/-- **Target: non-vacuity of the representation hypotheses** (LOCAL_WORKFLOW §2 rule 5; `readout.md:33`). -/
theorem rd12_nonvac : NonVacStmt := N.nonvac

end CritFPTAS.RD12L
