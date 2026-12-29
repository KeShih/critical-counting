import CritFPTAS.RD14LDefs
import CritFPTAS.RD14LN_charge_card
import CritFPTAS.RD14LN_poly_absorb
import CritFPTAS.RD14LN_count_dom
import CritFPTAS.RD14LN_reqCount_eq
import CritFPTAS.RD14LN_pathwise_dom
import CritFPTAS.RD14LN_n18_weighted
import CritFPTAS.RD14LN_tilt_of_n18
import CritFPTAS.RD14LN_hlaw_avg
import CritFPTAS.RD14LN_bareE_mono_bare
import CritFPTAS.RD14LN_int_dom
import CritFPTAS.RD14LN_exp_shape
import CritFPTAS.RD14LN_integrand_meas
import CritFPTAS.RD14LN_score_meas
import CritFPTAS.RD14LN_spinDisint_d6
import CritFPTAS.RD14LN_geo_n5
import CritFPTAS.RD14LN_geo_union
import CritFPTAS.RD14LN_nonvac_witness

/-!
# RD14 (obligation `rd14`): assembly

Design report: `formalization/reports/RD14-design.md` (section "agy assembly").  Restates verbatim the 17 frozen node
statements of `RD14LNodes.lean` and the targets of `RD14L.lean`; each node is proved by its node theorem
`N.<node>_proof` (file `RD14LN_<node>.lean`), applied to the assembled upstream nodes in topological order
(`pathwise_dom` ⇐ `charge_card`, `poly_absorb`, `count_dom`, `reqCount_eq`; `tilt_of_n18` ⇐ `n18_weighted`);
the targets are proved from the nodes exactly as in `RD14L.lean`.  Upstream interfaces stay hypotheses
(`SCB26.RD14EntropyDetStmt`, `SCB26.MuPhi2DisintStmt`, `SCLevels.LVN5Stmt`).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.RD14L.N

open Finset Real MeasureTheory
open CritFPTAS.AH CritFPTAS.RD14L

/-- Charging-map card bound (`packets.md:44`). -/
theorem charge_card : ChargeCardStmt := charge_card_proof

/-- `(1+q)^D C^q ≤ (2^D C)^q` (PROBE2-SYNTHESIS §4.1 D2-10). -/
theorem poly_absorb : PolyAbsorbStmt := poly_absorb_proof

/-- The geometric-series domination with `B₀` uniform in `Qlen` (W-D §3.4 steps 2–3). -/
theorem count_dom : CountDomStmt := count_dom_proof

/-- `reqCount = Σ_q B^{-q} I_q` (`packets.md:7`). -/
theorem reqCount_eq {d : ℕ} : ReqCountEqStmt d := reqCount_eq_proof

/-- Pathwise domination of `c₀ reqCount` (W-D §3.4 steps 1–2). -/
theorem pathwise_dom {d : ℕ} (h1 : ChargeCardStmt) (h2 : PolyAbsorbStmt) (h3 : CountDomStmt)
    (h4 : ReqCountEqStmt d) : PathwiseStmt d := pathwise_dom_proof h1 h2 h3 h4

/-- The weighted (N18) tilted mean (`levels.md:263`). -/
theorem n18_weighted : N18WeightedStmt := n18_weighted_proof

/-- (N18) gives SC-B26's tilted hypothesis (W-D §3.4 step 3). -/
theorem tilt_of_n18 {d : ℕ} (h : N18WeightedStmt) : TiltStmt d := tilt_of_n18_proof h

/-- Uniform exponential bound under a subprobability average (`packets.md:15`). -/
theorem hlaw_avg : HLawAvgStmt := hlaw_avg_proof

/-- `bareE` is monotone on bare-simple words (`combination.md:23`). -/
theorem bareE_mono_bare {d : ℕ} : BareEMonoStmt d := bareE_mono_bare_proof

/-- Integrability and integral bound by domination. -/
theorem int_dom : IntDomStmt := int_dom_proof

/-- `K(2n+2)^K e^{KT} ≤ exp(C(L+T))` (`packets.md:11`). -/
theorem exp_shape : ExpShapeStmt := exp_shape_proof

/-- Measurability of the (R10) integrand (`packets.md:11`). -/
theorem integrand_meas {d : ℕ} : IntegrandMeasStmt d := integrand_meas_proof

/-- Measurability of the dominating score integrand (`levels.md:261`). -/
theorem score_meas {d : ℕ} : ScoreMeasStmt d := score_meas_proof

/-- D6 v2 `muPhi2`/`withA20` satisfy `SpinDisint` (SC-B26 node 7; `d6phi3Final.lean:45`). -/
theorem spinDisint_d6 {d : ℕ} (hd : 2 ≤ d) (hD : SCB26.MuPhi2DisintStmt d) :
    SpinDisintD6Stmt d := spinDisint_d6_proof hd hD

/-- `GeoCount` for cap-certified events from LV-N5 (`levels.md:55`). -/
theorem geo_n5 {d : ℕ} (hd : 2 ≤ d) (hN5 : SCLevels.LVN5Stmt d) : GeoN5Stmt d := geo_n5_proof hd hN5

/-- `GeoCount` is closed under unions (`packets.md:94–102`). -/
theorem geo_union {d : ℕ} : GeoUnionStmt d := geo_union_proof

/-- Non-vacuity witness of `R10Inputs` (P16 rule 5). -/
theorem nonvac_witness {d : ℕ} : NonVacStmt d := nonvac_witness_proof

end CritFPTAS.RD14L.N

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.RD14L

open Finset Real MeasureTheory
open CritFPTAS.AH

/-- **(R10)** for a request system (`packets.md:7–13`; W-D §3.4 steps 1–4). -/
theorem rd14_core {d : ℕ} (hd : 2 ≤ d) (hE : SCB26.RD14EntropyDetStmt d) : RD14CoreStmt d := by
  intro Zfam hZ Cs Ch Dn Cg C18 hCg hC18
  obtain ⟨cX, KE, hcX, hKE, hEZ⟩ :=
    hE.1 Zfam hZ (2 * C18) 1 1 (by positivity) one_pos zero_le_one
  have hPW := N.pathwise_dom (d := d) N.charge_card N.poly_absorb N.count_dom N.reqCount_eq
  classical
  refine ⟨fun c₀ => if h : 0 < c₀ then
      Classical.choose (hPW c₀ cX Cs Ch Dn Cg C18 h hcX hCg hC18) else 0,
    fun _ _ => KE + max 0 (Real.log KE), fun _ _ => add_nonneg hKE (le_max_left _ _), ?_⟩
  intro V _ _ m P Qd n s T hadm hs0 hs1 hT t Qlen B S Sp St _ σf τf μ EG ES hIn c₀ hc₀ hB
  have hB' : Classical.choose (hPW c₀ cX Cs Ch Dn Cg C18 hc₀ hcX hCg hC18) ≤ B := by
    simpa only [dif_pos hc₀] using hB
  obtain ⟨cQ, CQ, hcQ, hAt⟩ := (Probe2A5.isPathCost_iff_at Zfam).1 hZ
  have hZw0 : ∀ w : Word d t, 0 ≤ Probe2A5.zWord P Zfam w := fun w => Probe2A5.zWord_nonneg P hAt w
  have hpw := Classical.choose_spec (hPW c₀ cX Cs Ch Dn Cg C18 hc₀ hcX hCg hC18) B hB' V m P t
    Qlen S Sp St σf τf EG ES (Probe2A5.zWord P Zfam) hZw0 hIn.charge hIn.geo
  -- the static score `F_S` and the dominating score `X = F_S + Z`
  have htilt := N.tilt_of_n18 (d := d) N.n18_weighted V P t (Probe2A5.zWord P Zfam) C18 Sp St μ ES
    (Ch * Qlen + 1) hC18 hZw0 hIn.spin hIn.n18
  have hτ := (hEZ V m P Qd n T t hadm).1 Sp St μ
    (fun w σ τ => scoreS (Ch * Qlen + 1) C18 (ES w σ τ))
    (fun w σ τ => scoreS (Ch * Qlen + 1) C18 (ES w σ τ) + Probe2A5.zWord P Zfam w)
    hIn.spin.1 hIn.spin.2 htilt (fun w _ σ τ => by simp only [one_mul]; exact le_rfl)
  -- the dominating integrand `g(σ, τ) = E_bare[e^{c_X X(σ, τ)}]`
  have hg0 : ∀ (σ : Sp) (τ : St), 0 ≤ bareE P Qd n T t (fun w _ => Real.exp (cX *
      (scoreS (Ch * Qlen + 1) C18 (ES w σ τ) + Probe2A5.zWord P Zfam w))) :=
    fun σ τ => bareE_nonneg' P Qd n T t _ (fun _ _ => (Real.exp_pos _).le)
  have hgm := N.score_meas V m P Qd n T t S.Ω Sp St σf τf ES (Ch * Qlen + 1) C18 cX
    (Probe2A5.zWord P Zfam) hIn.statMeas
  have hD := hIn.disint (fun σ τ => bareE P Qd n T t (fun w _ => Real.exp (cX *
      (scoreS (Ch * Qlen + 1) C18 (ES w σ τ) + Probe2A5.zWord P Zfam w))))
    (KE * (2 * (n : ℝ) + 2) ^ KE * Real.exp (KE * T)) (by positivity) hg0 hgm
    (fun τ => (Probe2A5.sum_mul_bareE P Qd n T t (μ τ) (fun σ w _ => Real.exp (cX *
      (scoreS (Ch * Qlen + 1) C18 (ES w σ τ) + Probe2A5.zWord P Zfam w)))).le.trans (hτ τ))
  -- pathwise domination of the (R10) integrand
  have hle : ∀ η, bareE P Qd n T t (fun w ρ => ∑ h : S.Hd, S.hLaw h *
      Real.exp (c₀ * S.reqCount B w ρ η h)) ≤
      bareE P Qd n T t (fun w _ => Real.exp (cX *
        (scoreS (Ch * Qlen + 1) C18 (ES w (σf η) (τf η)) + Probe2A5.zWord P Zfam w))) := by
    intro η
    refine N.bareE_mono_bare V m P Qd n T t _ _ (fun w hw ρ => ?_)
    exact N.hlaw_avg S.hLaw (fun h => S.reqCount B w ρ η h) c₀ _ hIn.hlaw.1 hIn.hlaw.2
      (fun h => hpw w hw ρ η h)
  have hnn : ∀ η, 0 ≤ bareE P Qd n T t (fun w ρ => ∑ h : S.Hd, S.hLaw h *
      Real.exp (c₀ * S.reqCount B w ρ η h)) :=
    fun η => bareE_nonneg' P Qd n T t _ (fun w ρ => Finset.sum_nonneg fun h _ =>
      mul_nonneg (hIn.hlaw.1 h) (Real.exp_pos _).le)
  obtain ⟨hI, hint⟩ := N.int_dom S.μΦ _ _ _
    (N.integrand_meas V m P Qd n T t Qlen B S c₀ hIn.succMeas) hnn hle hD.1 hD.2
  exact ⟨hI, hint.trans (N.exp_shape KE hKE n s T hs0 hs1 hT)⟩

/-- **(R10), the consumer form** `RDHyps2.r10` (`AHRDv2Model.lean:279`; `packets.md:7–13`). -/
theorem rd14_r10 {d : ℕ} (hd : 2 ≤ d) (hE : SCB26.RD14EntropyDetStmt d) : RD14TargetStmt d := by
  intro Zfam hZ Cs Ch Dn Cg C18 hCg hC18
  obtain ⟨B10, C10, hC10, h⟩ := rd14_core hd hE Zfam hZ Cs Ch Dn Cg C18 hCg hC18
  refine ⟨B10, C10, hC10, ?_⟩
  intro V _ _ m P Qd n s T hadm hs0 hs1 hT t H Qlen r₁ κ c B 𝓜 ξ Sp St _ σf τf μ EG ES hIn
  exact h V m P Qd n s T hadm hs0 hs1 hT t Qlen B (𝓜.toReqSys ξ) Sp St σf τf μ EG ES hIn

/-- The field `RDHyps2.r10` is `R10Field` at `K.B10, K.C10` (`AHRDv2Model.lean:279–284`; shape check). -/
theorem rdHyps2_r10_shape {V : Type} [Fintype V] [DecidableEq V] {d m : ℕ} (hd : 2 ≤ d)
    {P : DirectedProblem V d} {Qd : Quadrature d m} {t H Qlen r₁ : ℕ} {κ c : ℚ} {B : ℕ}
    (𝓜 : RDModel2 P Qd t H Qlen r₁ κ c B) (K : RDConst) (ε ξ Ccap : ℝ) (Dp : V → ℝ)
    (rb bexp n : ℕ) (s T : ℝ) (R : ℕ) (hH : RDHyps2 hd 𝓜 K ε ξ Ccap Dp rb bexp n s T R) :
    R10Field 𝓜.base ξ n s T K.B10 K.C10 :=
  hH.r10

/-- D6 v2 hidden laws satisfy `SpinDisint` (`levels.md:3`; SC-B26 node 7). -/
theorem rd14_spinDisint_d6 {d : ℕ} (hd : 2 ≤ d) (hD : SCB26.MuPhi2DisintStmt d) :
    SpinDisintD6Stmt d :=
  N.spinDisint_d6 hd hD

/-- Cap-certified events satisfy `GeoCount` by LV-N5 (`levels.md:55`). -/
theorem rd14_geo_n5 {d : ℕ} (hd : 2 ≤ d) (hN5 : SCLevels.LVN5Stmt d) : GeoN5Stmt d :=
  N.geo_n5 hd hN5

/-- `GeoCount` is closed under unions of certificate kinds (`packets.md:94–102`). -/
theorem rd14_geo_union {d : ℕ} : GeoUnionStmt d :=
  N.geo_union

/-- Non-vacuity of the (R10) inputs (P16 rule 5). -/
theorem rd14_nonvac {d : ℕ} : NonVacStmt d :=
  N.nonvac_witness

end CritFPTAS.RD14L
