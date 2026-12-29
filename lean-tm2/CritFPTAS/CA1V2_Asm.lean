import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_D13
import CritFPTAS.CA1V2_P0
import CritFPTAS.CA1V2_P1
import CritFPTAS.CA1V2_P2
import CritFPTAS.CA1V2_P3
import CritFPTAS.CA1V2_P4
import CritFPTAS.CA1V2_P5
import CritFPTAS.CA1V2_P6
import CritFPTAS.CA1V2_P8
import CritFPTAS.CA1V2_P9
import CritFPTAS.CA1V2_P10
import CritFPTAS.CA1V2_P11
import CritFPTAS.CA1V2_P13
import CritFPTAS.CA1V2_P14
import CritFPTAS.CA1V2_P15
import CritFPTAS.CA1V2_P19
import CritFPTAS.CA1V2_P21_Final
import CritFPTAS.CA1V2_P12_alt_codex
import CritFPTAS.CA1V2_P17
import CritFPTAS.CA1V2_P18
import CritFPTAS.CA1V2_P20
import CritFPTAS.CA1V2_P23
import CritFPTAS.CA1V2_P24
import CritFPTAS.CA1V2_P26

/-!
# Assembly of the fixed CA-1 v2 design (coordinator code)

All fields whose nodes are DONE are discharged by their proofs:
P12 (`out.r18`, Codex alternate `P12.altCodex`), P15 (`out.r19`, `out.b26`),
P19 (the ten `funding` fields), P21 (`regroup`). The four fields still open are
explicit hypotheses, each stated verbatim as its `Each` field type at every
admissible instance of D13's `ca1`:
`agreement` (P7), `out.kbd` (P16), `registers` (P22), `out.normQ` (P25).
Since Revision 5 (shifted level tickets in `D10.stat`), `funding.n18` also
counts `D10.shiftedTokens`; that count is proved (`P19S.shiftedN18_proof`,
Revision 5(b)) at the explicit constant `D0.statShift hd ε = D0.shift hd`,
so it adds no hypothesis here.
-/


namespace CritFPTAS.CA1V2J.Asm
open AH AH.N ReadoutAsm RD14L CA2 MSA

-- P7 and P16
variable
  (h_agreement : ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d), OK (plan hd Q ε h).K ε p x →
      Agreement (make hd Q ε h p x))
  (h_kbd : ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d), OK (plan hd Q ε h).K ε p x →
      let 𝓜 := (make hd Q ε h p x).kit.model
      let K := (plan hd Q ε h).K
      SCB25.KBDBody hd x.P Q 𝓜.base.phiAt K.ρu K.ν K.rv K.CB x.n x.T)

-- P22 and P25
variable
  (h_registers : ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d), OK (plan hd Q ε h).K ε p x →
      let D := make hd Q ε h p x
      Exchange D (middle D (aux hd Q ε h p x)) (readSum D))
  (h_normQ : ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d), OK (plan hd Q ε h).K ε p x →
      let K := (plan hd Q ε h).K
      FieldNormQ (make hd Q ε h p x).kit.model K.ru K.rz K.rvv K.re K.CQs p.Ccap x.n x.s)

include h_agreement h_kbd h_registers h_normQ

/-- Assemble the uniform prices before introducing the instance and its guard. -/
theorem stage2_of : Stage2 ca1 := by
  intro d m hd Q ε h
  constructor
  · exact {
      ok := ok_proof hd Q ε h
      budget := budget_proof hd Q ε h
      tag := tag_proof hd Q ε h
      z := z_proof hd Q ε h
      geo := geo_proof hd Q ε h
      stat := stat_proof hd Q ε h
      rate := rate_proof hd Q ε h }
  intro p x hx
  have missing := missing_proof hd Q ε h p x hx
  have origin := origin_proof hd Q ε h p x hx
  have walls := walls_proof hd Q ε h p x hx
  have paid := paid_proof hd Q ε h p x hx missing origin walls
  have graded := graded_proof hd Q ε h p x hx missing origin walls
  have issue := issue_proof hd Q ε h p x hx
  have wall := wall_proof hd Q ε h p x hx
  exact {
    pref := pref_proof hd Q ε h p x hx
    arrival := arrival_proof hd Q ε h p x hx
    initial := initial_proof hd Q ε h p x hx
    run := run_proof hd Q ε h p x hx
    grouped := grouped_proof hd Q ε h p x hx
    missing := missing
    origin := origin
    walls := walls
    paid := paid
    graded := graded
    grid := grid_proof hd Q ε h p x hx paid graded
    tags := tags_proof hd Q ε h p x hx paid graded
    valued := valued_proof hd Q ε h p x hx
    agreement := h_agreement hd Q ε h p x hx
    analytic := analytic_proof hd Q ε h p x hx
    localJet := localJet_proof hd Q ε h p x hx paid graded
    jetAt := jetAt_proof hd Q ε h p x hx paid graded
    keys := keys_proof hd Q ε h p x hx paid graded
    issue := issue
    wall := wall
    reach := reach_proof hd Q ε h p x hx issue wall
    funding := {
      path := funding.path_proof hd Q ε h p x hx
      ends := funding.ends_proof hd Q ε h p x hx
      routed := funding.routed_proof hd Q ε h p x hx issue wall
      hlaw := funding.hlaw_proof hd Q ε h p x hx
      succMeas := funding.succMeas_proof hd Q ε h p x hx
      geo := funding.geo_proof hd Q ε h p x hx
      n18 := funding.n18_proof hd Q ε h p x hx
      spin := funding.spin_proof hd Q ε h p x hx
      disint := funding.disint_proof hd Q ε h p x hx
      statMeas := funding.statMeas_proof hd Q ε h p x hx }
    product := product_proof hd Q ε h p x hx
    degree := degree_proof hd Q ε h p x hx
    regroup := P21.regroup_proof hd Q ε h p x hx
    registers := h_registers hd Q ε h p x hx
    out := {
      cap := out.cap_proof hd Q ε h p x hx
      kbd := h_kbd hd Q ε h p x hx
      hol := out.hol_proof hd Q ε h p x hx
      deg := out.deg_proof hd Q ε h p x hx
      names := out.names_proof hd Q ε h p x hx paid graded
      aux := out.aux_proof hd Q ε h p x hx paid graded
      r18 := P12.altCodex.out.r18_proof hd Q ε h p x hx
      r18hom := out.r18hom_proof hd Q ε h p x hx paid graded
      length := out.length_proof hd Q ε h p x hx paid graded
      fore := fore_proof hd Q ε h p x hx
      envBd := envBd_proof hd Q ε h p x hx
      bslBd := bslBd_proof hd Q ε h p x hx
      locl := out.locl_proof hd Q ε h p x hx
      pcent := out.pcent_proof hd Q ε h p x hx
      r19 := out.r19_proof hd Q ε h p x hx
      b26 := out.b26_proof hd Q ε h p x hx
      realSD := out.realSD_proof hd Q ε h p x hx
      realQ := realQ_proof hd Q ε h p x hx
      normQ := h_normQ hd Q ε h p x hx
      measR := out.measR_proof hd Q ε h p x hx
      measV := out.measV_proof hd Q ε h p x hx } }

/-- The four open fields suffice for the fixed Milestone A headline. -/
theorem headline_of :
    MilestoneAHeadline κA MilestoneAAsm.pureFixed MilestoneAAsm.mirrorFixed :=
  CA1V2J.headline ca1 (stage2_of h_agreement h_kbd h_registers h_normQ)

end CritFPTAS.CA1V2J.Asm
