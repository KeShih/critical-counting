import CritFPTAS.SCCutsPreStmts
import CritFPTAS.SCCutsPreLemmas
import CritFPTAS.SCCutsPreAsm
import CritFPTAS.SCCutsPreBal
import CritFPTAS.SCCutsPreN_cut_raw_geom
import CritFPTAS.SCCutsPreN_mark_mass
import CritFPTAS.SCCutsPreN_cut_raw
import CritFPTAS.SCCutsPreN_cut_bal
import CritFPTAS.SCCutsPreN_p1_profile
import CritFPTAS.SCCutsPreN_cut_ext
import CritFPTAS.SCCutsPreN_cut_complete
import CritFPTAS.sccutspreN_cut_markov
import CritFPTAS.sccutspreN_p4_fail
import CritFPTAS.SCCutsPreN_p4_charge
import CritFPTAS.SCCutsPreN_p4_ball
import CritFPTAS.SCCutsPreN_p5
import CritFPTAS.SCCutsPreN_p6_cmp
import CritFPTAS.SCCutsPreN_p6_orig
import CritFPTAS.SCCutsPreN_p6_ext
import CritFPTAS.SCCutsPreN_p7
import CritFPTAS.SCCutsPreN_p8
import CritFPTAS.SCCutsPreN_p8_ext
import CritFPTAS.SCCutsPreN_p10_unres
import CritFPTAS.SCCutsPreN_p10
import CritFPTAS.SCCutsPreN_p9_col
import CritFPTAS.SCCutsPreN_p9_norm
import CritFPTAS.SCCutsPreN_p11_r_le_n
import CritFPTAS.SCCutsPreN_p14_tilt
import CritFPTAS.SCCutsPreN_p14_groups
import CritFPTAS.SCCutsPreN_p15_small
import CritFPTAS.SCCutsPreN_p15_large

/-!
# CUTS-PRE (obligation `sccutspre`): assembly (`SCCutsPreFinal`), v1

Restates every frozen node of `SCCutsPreNodes.lean` (26 proved from `N.<node>_proof`, 1 open:
`cut_complete`) and every target of `SCCutsPre.lean` with its frozen proof. Never imports
`SCCutsPreNodes` or `SCCutsPre`. Design log: `reports/SCCUTSPRE-design.md`.
-/

set_option linter.unusedVariables false

namespace CritFPTAS.SCCutsPre.N

open CritFPTAS.SCCutsPre

/-! ## §2: cuts -/

/-- Node `cut_raw_geom` (`SCCutsPreNodes.lean:63`, `cuts.md:41`). -/
theorem cut_raw_geom {d : ℕ} (hd : 2 ≤ d) : CutRawGeomStmt d := cut_raw_geom_proof hd

/-- Node `mark_mass` (`SCCutsPreNodes.lean:67`, `cuts.md:45`). -/
theorem mark_mass {d : ℕ} (hd : 2 ≤ d) : MarkMassStmt d := mark_mass_proof hd

/-- Node `cut_raw` (`SCCutsPreNodes.lean:73`, `cuts.md:43-45`). -/
theorem cut_raw {d : ℕ} (hd : 2 ≤ d) (hgeom : CutRawGeomStmt d) (hmark : MarkMassStmt d)
    (h4c : P4ChargeStmt d) : CutRawStmt d := cut_raw_proof hd hgeom hmark h4c

/-- Node `cut_bal` (`SCCutsPreNodes.lean:79`, `cuts.md:47`). -/
theorem cut_bal {d : ℕ} (hd : 2 ≤ d) : CutBalStmt d := cut_bal_proof hd

/-- Node `p1_profile` (`SCCutsPreNodes.lean:83`, `cuts.md:107`). -/
theorem p1_profile {d : ℕ} (hd : 2 ≤ d) : P1ProfileStmt d := p1_profile_proof hd

/-- Node `cut_complete` (`SCCutsPreNodes.lean:87`, `cuts.md:22`). -/
theorem cut_complete {d : ℕ} (hd : 2 ≤ d) : CutCompleteStmt d := cut_complete_proof hd

/-- Node `cut_ext` (`SCCutsPreNodes.lean:94`, `cuts.md:62`). -/
theorem cut_ext {d : ℕ} (hd : 2 ≤ d) (h4c : P4ChargeStmt d) (h6e : P6ExtStmt d)
    (hraw : CutRawStmt d) (hbal : CutBalStmt d) : CutExtStmt d :=
  cut_ext_proof hd h4c h6e hraw hbal

/-- Node `cut_markov` (`SCCutsPreNodes.lean:100`, `heat.md` §4). -/
theorem cut_markov {d : ℕ} (hd : 2 ≤ d) : CutMarkovStmt d := cut_markov_proof hd

/-! ## (P4) -/

/-- Node `p4_fail` (`SCCutsPreNodes.lean:107`, `cuts.md:34`). -/
theorem p4_fail {d : ℕ} (hd : 2 ≤ d) : P4FailStmt d := p4_fail_proof hd

/-- Node `p4_charge` (`SCCutsPreNodes.lean:113`, `cuts.md:34`). -/
theorem p4_charge {d : ℕ} (hd : 2 ≤ d) (h4f : P4FailStmt d) : P4ChargeStmt d :=
  p4_charge_proof hd h4f

/-- Node `p4_ball` (`SCCutsPreNodes.lean:117`, `cuts.md:39`). -/
theorem p4_ball {d : ℕ} (hd : 2 ≤ d) : P4BallStmt d := p4_ball_proof hd

/-! ## (P5), (P6) -/

/-- Node `p5` (`SCCutsPreNodes.lean:124`, `cuts.md:52-60`). -/
theorem p5 {d : ℕ} (hd : 2 ≤ d) : P5Stmt d := p5_proof hd

/-- Node `p6_cmp` (`SCCutsPreNodes.lean:128`, `cuts.md:67-71`). -/
theorem p6_cmp {d : ℕ} (hd : 2 ≤ d) : P6CmpStmt d := p6_cmp_proof hd

/-- Node `p6_orig` (`SCCutsPreNodes.lean:132`, `cuts.md:66`). -/
theorem p6_orig {d : ℕ} (hd : 2 ≤ d) : P6OrigStmt d := p6_orig_proof hd

/-- Node `p6_ext` (`SCCutsPreNodes.lean:137`, `cuts.md:62`). -/
theorem p6_ext {d : ℕ} (hd : 2 ≤ d) : P6ExtStmt d := p6_ext_proof hd

/-! ## (P7), (P8) -/

/-- Node `p7` (`SCCutsPreNodes.lean:146`, `cuts.md:73-78`). -/
theorem p7 {d : ℕ} (hd : 2 ≤ d) : P7Stmt d := p7_proof hd

/-- Node `p8` (`SCCutsPreNodes.lean:152`, `cuts.md:80-84`). -/
theorem p8 {d : ℕ} (hd : 2 ≤ d) (h7 : P7Stmt d) (h4 : P4Stmt d) (h6 : P6Stmt d)
    (hm : CutMarkovStmt d) : P8Stmt d := p8_proof hd h7 h4 h6 hm

/-- Node `p8_ext` (`SCCutsPreNodes.lean:158`, `cuts.md:84`). -/
theorem p8_ext {d : ℕ} (hd : 2 ≤ d) (h7 : P7Stmt d) (h6 : P6Stmt d) (hm : CutMarkovStmt d) :
    P8ExtStmt d := p8_ext_proof hd h7 h6 hm

/-! ## (P9), (P10), (P11) -/

/-- Node `p10_unres` (`SCCutsPreNodes.lean:167`, `cuts.md:103-105`). -/
theorem p10_unres {d : ℕ} (hd : 2 ≤ d) : P10UnresStmt d := p10_unres_proof hd

/-- Node `p10` (`SCCutsPreNodes.lean:172`, `cuts.md:97-105`). -/
theorem p10 {d : ℕ} (hd : 2 ≤ d) (hu : P10UnresStmt d) : P10Stmt d := p10_proof hd hu

/-- Node `p9_col` (`SCCutsPreNodes.lean:176`, `cuts.md:93-95`). -/
theorem p9_col {d : ℕ} (hd : 2 ≤ d) : P9ColStmt d := p9_col_proof hd

/-- Node `p9_norm` (`SCCutsPreNodes.lean:180`, `cuts.md:90-111`). -/
theorem p9_norm {d : ℕ} (hd : 2 ≤ d) (hH12 : HeatH12Stmt.{0} d) (hm : CutMarkovStmt d)
    (h10 : P10Stmt d) : P9NormStmt d := p9_norm_proof hd hH12 hm h10

/-- Node `p11_r_le_n` (`SCCutsPreNodes.lean:185`, `cuts.md:118`). -/
theorem p11_r_le_n {d : ℕ} (hd : 2 ≤ d) : P11RleNStmt d := p11_r_le_n_proof hd

/-! ## (P14), (P15) -/

/-- Node `p14_tilt` (`SCCutsPreNodes.lean:190`, `cuts.md:134-138`). -/
theorem p14_tilt : P14TiltStmt := p14_tilt_proof

/-- Node `p14_groups` (`SCCutsPreNodes.lean:193`, `cuts.md:138`). -/
theorem p14_groups : P14GroupsStmt := p14_groups_proof

/-- Node `p15_small` (`SCCutsPreNodes.lean:197`, `cuts.md:146`). -/
theorem p15_small {d : ℕ} (hd : 2 ≤ d) (h4 : P4Stmt d) (h4c : P4ChargeStmt d) :
    P15SmallStmt d := p15_small_proof hd h4 h4c

/-- Node `p15_large` (`SCCutsPreNodes.lean:203`, `cuts.md:146-148`). -/
theorem p15_large {d : ℕ} (hd : 2 ≤ d) (hc : P9ColStmt d) (h4c : P4ChargeStmt d) :
    P15LargeStmt d := p15_large_proof hd hc h4c

end CritFPTAS.SCCutsPre.N

noncomputable section

set_option linter.unusedSectionVars false

namespace CritFPTAS.SCCutsPre

/-! ## §2: cuts -/

/-- **[P4-CHARGE]** (target; `SCCutsPre.lean:41`). -/
theorem p4_charge {d : ℕ} (hd : 2 ≤ d) : P4ChargeStmt d := N.p4_charge hd (N.p4_fail hd)

/-- **[CUT-RAW]** (target; `SCCutsPre.lean:44`). -/
theorem cut_raw {d : ℕ} (hd : 2 ≤ d) : CutRawStmt d :=
  N.cut_raw hd (N.cut_raw_geom hd) (N.mark_mass hd) (p4_charge hd)

/-- **[CUT-BAL]** (target; `SCCutsPre.lean:48`). -/
theorem cut_bal {d : ℕ} (hd : 2 ≤ d) : CutBalStmt d := N.cut_bal hd

/-- **[CUT-ORIG]** (target; `SCCutsPre.lean:51`). -/
theorem cut_orig {d : ℕ} (hd : 2 ≤ d) : CutOrigStmt d :=
  Asm.cut_orig_of (cut_raw hd) (cut_bal hd)

/-- `V₀ > 0` (`SCCutsPre.lean:55`). -/
lemma V0c_pos {d : ℕ} (hd : 2 ≤ d) : ∀ (V : Type) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj], (∀ v, G.degree v ≤ d + 1) → ∀ x : V,
      0 < V0c G d x :=
  Asm.V0c_pos_of hd (p4_charge hd)

/-- `V > 0` for every `W ≥ 0` (`SCCutsPre.lean:61`). -/
lemma Vc_pos {d : ℕ} (hd : 2 ≤ d) : ∀ (V : Type) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj], (∀ v, G.degree v ≤ d + 1) → ∀ W : V → ℝ,
      (∀ z, 0 ≤ W z) → ∀ x : V, 0 < Vc G d W x :=
  Asm.Vc_pos_of hd (p4_charge hd)

/-- **[P1]** (target; `SCCutsPre.lean:67`). -/
theorem p1 {d : ℕ} (hd : 2 ≤ d) : P1Stmt d := Asm.p1_of hd (cut_orig hd) (p4_charge hd)

/-- **[P1-PROFILE]** (target; `SCCutsPre.lean:70`). -/
theorem p1_profile {d : ℕ} (hd : 2 ≤ d) : P1ProfileStmt d := N.p1_profile hd

/-- **[CUT-COMPLETE]** (target; `SCCutsPre.lean:73`). -/
theorem cut_complete {d : ℕ} (hd : 2 ≤ d) : CutCompleteStmt d := N.cut_complete hd

/-- **[CUT-MARKOV]** (target; `SCCutsPre.lean:76`). -/
theorem cut_markov {d : ℕ} (hd : 2 ≤ d) : CutMarkovStmt d := N.cut_markov hd

/-! ## (P4)–(P8) -/

/-- **[P4]** (target; `SCCutsPre.lean:81`). -/
theorem p4 {d : ℕ} (hd : 2 ≤ d) : P4Stmt d := Asm.p4_of hd (p4_charge hd) (N.p4_ball hd)

/-- **[P5]** (target; `SCCutsPre.lean:84`). -/
theorem p5 {d : ℕ} (hd : 2 ≤ d) : P5Stmt d := N.p5 hd

/-- **[P6]** (target; `SCCutsPre.lean:87`). -/
theorem p6 {d : ℕ} (hd : 2 ≤ d) : P6Stmt d :=
  Asm.p6_of hd (p4_charge hd) (N.p6_cmp hd) (N.p6_orig hd) (N.p6_ext hd) (p4 hd)

/-- **[CUT-EXT]** (target; `SCCutsPre.lean:91`). -/
theorem cut_ext {d : ℕ} (hd : 2 ≤ d) : CutExtStmt d :=
  N.cut_ext hd (p4_charge hd) (N.p6_ext hd) (cut_raw hd) (cut_bal hd)

/-- **[P7]** (target; `SCCutsPre.lean:95`). -/
theorem p7 {d : ℕ} (hd : 2 ≤ d) : P7Stmt d := N.p7 hd

/-- **[P8]** (target; `SCCutsPre.lean:98`). -/
theorem p8 {d : ℕ} (hd : 2 ≤ d) : P8Stmt d := N.p8 hd (p7 hd) (p4 hd) (p6 hd) (cut_markov hd)

/-- **[P8-EXT]** (target; `SCCutsPre.lean:101`). -/
theorem p8_ext {d : ℕ} (hd : 2 ≤ d) : P8ExtStmt d := N.p8_ext hd (p7 hd) (p6 hd) (cut_markov hd)

/-! ## (P9)–(P11) -/

/-- **[P10]** (target; `SCCutsPre.lean:106`). -/
theorem p10 {d : ℕ} (hd : 2 ≤ d) : P10Stmt d := N.p10 hd (N.p10_unres hd)

/-- **[P9]** (target; `SCCutsPre.lean:109`). -/
theorem p9 {d : ℕ} (hd : 2 ≤ d) : P9Stmt d :=
  ⟨N.p9_norm hd (Asm.heatH12 hd) (cut_markov hd) (p10 hd), N.p9_col hd⟩

/-- **[P11-RN]** (target; `SCCutsPre.lean:113`). -/
theorem p11_r_le_n {d : ℕ} (hd : 2 ≤ d) : P11RleNStmt d := N.p11_r_le_n hd

/-! ## (P14), (P15) -/

/-- **[P14]** (target; `SCCutsPre.lean:118`). -/
theorem p14 : P14Stmt := Asm.p14_of N.p14_groups N.p14_tilt

/-- **[P15]** (target; `SCCutsPre.lean:121`). -/
theorem p15 {d : ℕ} (hd : 2 ≤ d) : P15Stmt d :=
  Asm.p15_of hd (p4_charge hd) (N.p15_small hd (p4 hd) (p4_charge hd))
    (N.p15_large hd (N.p9_col hd) (p4_charge hd))

end CritFPTAS.SCCutsPre
