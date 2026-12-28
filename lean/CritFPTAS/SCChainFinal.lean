import CritFPTAS.SCChainDefs
import CritFPTAS.SCChainN_retain_basic
import CritFPTAS.SCChainN_owner_props
import CritFPTAS.SCChainN_omit_count
import CritFPTAS.SCChainN_mu_small
import CritFPTAS.SCChainN_r1_cube
import CritFPTAS.SCChainN_r2_quad
import CritFPTAS.SCChainN_stat_chain_cov
import CritFPTAS.SCChainN_stat_chain_bd
import CritFPTAS.SCChainN_tilted_chain_mix
import CritFPTAS.SCChainN_r3_chain
import CritFPTAS.SCChainN_win_cov_bound
import CritFPTAS.SCChainN_r4_window
import CritFPTAS.SCChainN_aux_graph_id
import CritFPTAS.SCChainN_occ_lip_covsum
import CritFPTAS.SCChainN_r6_mean_score
import CritFPTAS.SCChainN_r7_active_bias
import CritFPTAS.SCChainN_fw_active_id
import CritFPTAS.SCChainN_r8_active_M
import CritFPTAS.SCChainN_r9_pointwise
import CritFPTAS.SCChainN_r5_close
import CritFPTAS.SCChainN_s15_enlarge

/-!
# SC-CHAIN (obligation `scchain`): final assembly (21 nodes, 3 targets)

Design report: `formalization/reports/SCCHAIN-design.md`. Restates all 21 frozen nodes of
`SCChainNodes.lean` verbatim (namespace `CritFPTAS.SCChain.N`), proved from `SCChainN_*`, and all
3 targets of `SCChain.lean` (`chain_R4`, `chain_bundle`, `chain_R5`) with their frozen proofs.
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace CritFPTAS
namespace SCChain
namespace N

open AH

variable {d : ℕ} (hd : 2 ≤ d)
include hd

/-- Node 1 (`proof/chain.md:5–9`): subset, `ChordFar`, `FarFromD`, `LabelsAdm`, and nonnegative `extAct` for `retainRoots`. -/
theorem retain_basic : RetainBasicStmt d :=
  retain_basic_proof hd

/-- Node 2 (`proof/chain.md:5, 99`): bare-path structure, `ownerAsg` assignment, unique attachment, multiplicity, `lagD`, and `pathBias`. -/
theorem owner_props : OwnerPropsStmt d :=
  owner_props_proof hd

/-- Node 3 (`proof/chain.md:5–7`): omission count bound `b_* ≤ C_m (1 + R_t^{(rf)})`. -/
theorem omit_count (H_short : SCSparse.ShortStmt d) (H_cnt : SCInterp.ExcCountStmt d)
    (H_own : OwnerPropsStmt d) : OmitCountStmt d :=
  omit_count_proof hd H_short H_cnt H_own

/-- Node 4 (`proof/chain.md:22`): small neutral score `‖μ_i‖ ≤ C / √(m + 1)` on retained roots via full forward trees. -/
theorem mu_small (H_own : OwnerPropsStmt d) : MuSmallStmt d :=
  mu_small_proof hd H_own

/-- Node 5 (`proof/chain.md:15–41`): `(R1)` uniform cube smallness and Hessian/gradient variation on `[0, 1]^Y`. -/
theorem r1_cube : R1CubeStmt d :=
  r1_cube_proof hd

omit hd in
/-- Node 6 (`proof/chain.md:41–44`): `(R2)` graph-free quadratic Taylor expansion of `log F` on `[0, 1]^Y`. -/
theorem r2_quad : R2QuadStmt :=
  r2_quad_proof

/-- Node 7 (`proof/chain.md:49–50`): mean `p₀` and geometric covariance `p₀(1 - p₀)(-p)^{|j-k|}` of `AH.statLaw`. -/
theorem stat_chain_cov : StatChainCovStmt d :=
  stat_chain_cov_proof hd

/-- Node 8 (`proof/chain.md:64`): bounded-difference exponential moment under `AH.statLaw` from frozen `SPARSE-EMIT` `StatAzumaHyp`. -/
theorem stat_chain_bd (H_saz : StatAzumaHyp d) : StatChainBdStmt d :=
  stat_chain_bd_proof hd H_saz

/-- Node 9 (`proof/chain.md:55–61`): Dobrushin TV contraction and centered triple-moment bound for the tilted 2-state chain. -/
theorem tilted_chain_mix : TiltedChainMixStmt d :=
  tilted_chain_mix_proof hd

/-- Node 10 (`proof/chain.md:49–69`): `(R3)` graph-free stationary-chain log expectation with deterministic weights `c_k ∈ [0, 1]`. -/
theorem r3_chain (H_r2 : R2QuadStmt) (H_cov : StatChainCovStmt d) (H_bd : StatChainBdStmt d)
    (H_tilt : TiltedChainMixStmt d) : R3ChainStmt d :=
  r3_chain_proof hd H_r2 H_cov H_bd H_tilt

omit hd in
/-- Node 11 (`proof/chain.md:75`): window covariance error `|E[(1 - B_j)(1 - B_k)] - (1 - s^R)| ≤ |j - k| / (R + 1)`. -/
theorem win_cov_bound : WinCovBoundStmt :=
  win_cov_bound_proof

/-- Node 12 (`proof/chain.md:71–81`): `(R4)` pointwise window-average log comparison with `C / (R + 1)` independent of `R, m, s`. -/
theorem r4_window (H_r1 : R1CubeStmt d) (H_r3 : R3ChainStmt d) (H_wc : WinCovBoundStmt) :
    R4WindowStmt d :=
  r4_window_proof hd H_r1 H_r3 H_wc

/-- Node 13 (`proof/chain.md:99–110`): auxiliary-graph partition identity `Z_a = q^{-t} Z_e N / c_*`, `Z(G)`/`Hlab` comparisons, and active marginal. -/
theorem aux_graph_id (H_ret : RetainBasicStmt d) (H_own : OwnerPropsStmt d)
    (H_fwc : SCSparse.FwCondStmt d) : AuxGraphIdStmt d :=
  aux_graph_id_proof hd H_ret H_own H_fwc

/-- Node 14 (`proof/chain.md:113–114`): `ℓ¹` occupancy Lipschitz bound on `X` under root-activity changes via `SCClkRows.covsum`. -/
theorem occ_lip_covsum : OccLipCovsumStmt d :=
  occ_lip_covsum_proof hd

/-- Node 15 (`proof/chain.md:110–115`): `(R6)` neutral mean score bound `‖E_ν μ‖² ≤ C (Z' + log⁺ N)`. -/
theorem r6_mean_score {mQ : ℕ} (Qd : Quadrature d mQ) (H_ret : RetainBasicStmt d)
    (H_aux : AuxGraphIdStmt d) (H_lip : OccLipCovsumStmt d) (H_I6R : SCInterp.I6RStmt d Qd)
    (H_fwc : SCSparse.FwCondStmt d) : R6MeanScoreStmt d :=
  r6_mean_score_proof hd Qd H_ret H_aux H_lip H_I6R H_fwc

/-- Node 16 (`proof/chain.md:119–128`): `(R7)` active exponential moment `log E_a e^{c D_I} ≤ C Z_0` from `(P22)`. -/
theorem r7_active_bias (H_ret : RetainBasicStmt d) (H_own : OwnerPropsStmt d)
    (H_aux : AuxGraphIdStmt d) (H_lip : OccLipCovsumStmt d) (H_P22 : P22Stmt d) :
    R7ActiveBiasStmt d :=
  r7_active_bias_proof hd H_ret H_own H_aux H_lip H_P22

/-- Node 17 (`proof/chain.md:133–139`): active-set algebraic identities for `gradLog` and `hessLog` of `Fw` at `y^I` on `Y_I`. -/
theorem fw_active_id : FwActiveIdStmt d :=
  fw_active_id_proof hd

/-- Node 18 (`proof/chain.md:130–142`): `(R8)` active exponential moment `log E_{ν_a} e^{c Mbar} ≤ C Z_0`. -/
theorem r8_active_M (H_ret : RetainBasicStmt d) (H_own : OwnerPropsStmt d) (H_fid : FwActiveIdStmt d)
    (H_r7 : R7ActiveBiasStmt d) (H_core : SCSparse.SparseCoreStmt d) (H_fwc : SCSparse.FwCondStmt d)
    (H_P3 : SCInterp.P3Stmt d) : R8ActiveMStmt d :=
  r8_active_M_proof hd H_ret H_own H_fid H_r7 H_core H_fwc H_P3

/-- Node 19 (`proof/chain.md:144–152`): `(R9)` pointwise bound `‖μ‖² + |log J(ω)| ≤ C Mbar(ω) + η₉(m) B_ω`. -/
theorem r9_pointwise (H_r1 : R1CubeStmt d) (H_r3 : R3ChainStmt d) : R9PointwiseStmt d :=
  r9_pointwise_proof hd H_r1 H_r3

/-- Node 20 (`proof/chain.md:154–166`): §4.3 KL closure giving `(R5)` before `(S15)` plus the `(1 + τ₀)` density moment. -/
theorem r5_close (H_ret : RetainBasicStmt d) (H_own : OwnerPropsStmt d) (H_mu : MuSmallStmt d)
    (H_aux : AuxGraphIdStmt d) (H_r6 : R6MeanScoreStmt d) (H_r8 : R8ActiveMStmt d)
    (H_r9 : R9PointwiseStmt d) (H_core : SCSparse.SparseCoreStmt d) (H_fwc : SCSparse.FwCondStmt d)
    (H_P3 : SCInterp.P3Stmt d) (H_I4N : I4NeutralStmt d) : R5CloseStmt d :=
  r5_close_proof hd H_ret H_own H_mu H_aux H_r6 H_r8 H_r9 H_core H_fwc H_P3 H_I4N

/-- Node 21 (`proof/chain.md:167–168`): `(S15)` enlargement of `A` to `Aext` preserving `(R5)`, `CoreAt`, and `(S6)`. -/
theorem s15_enlarge {mQ : ℕ} (Qd : Quadrature d mQ) (H_ret : RetainBasicStmt d)
    (H_own : OwnerPropsStmt d) (H_r5 : R5CloseStmt d) (H_aux : AuxGraphIdStmt d)
    (H_I8 : SCInterp.I8Stmt d Qd) (H_I4 : SCInterp.I4Stmt d Qd)
    (H_fwc : SCSparse.FwCondStmt d) : S15EnlargeStmt d Qd :=
  s15_enlarge_proof hd Qd H_ret H_own H_r5 H_aux H_I8 H_I4 H_fwc

end N

open Finset AH

private lemma kMat_nonneg {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) (X : Finset V)
    {d : ℕ} (hd : 2 ≤ d) (par : V → Option V) (m : ℕ) (i j : V) :
    0 ≤ SCSparse.KMat H X d par m i j := by
  unfold SCSparse.KMat
  split_ifs
  · exact le_rfl
  · have hdpos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    have h1 : (0 : ℝ) < 1 - 1 / ((d : ℝ) + 1) := by
      have : (1 : ℝ) / ((d : ℝ) + 1) < 1 := by
        rw [div_lt_one (by positivity)]; linarith
      linarith
    refine mul_nonneg (inv_nonneg.2 (by positivity)) (sum_nonneg fun _ _ => by positivity)

private lemma lag_subsum_le {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    (X Y : Finset V) {d : ℕ} (hd : 2 ≤ d) (par : V → Option V) (l : List V)
    (asg : V → V) (kFun : V → ℕ) (hYX : Y ⊆ X)
    (hlag : ∀ i ∈ Y, ∀ j ∈ Y, SCSparse.lagD l asg i j = idxDist (kFun i) (kFun j))
    {q B C4 : ℝ} (hq0 : 0 ≤ q) (_hq1 : q < 1)
    (hS6 : ∑ i ∈ X, ∑ j ∈ X, q ^ SCSparse.lagD l asg i j * SCSparse.KMat H X d par 0 i j ≤
      C4 / (1 - q) * B) :
    ∑ i ∈ Y, ∑ j ∈ Y.erase i, q ^ idxDist (kFun i) (kFun j) * SCSparse.KMat H X d par 0 i j ≤
      C4 / (1 - q) * B := by
  refine le_trans ?_ hS6
  have h1 :
      ∑ i ∈ Y, ∑ j ∈ Y.erase i, q ^ idxDist (kFun i) (kFun j) * SCSparse.KMat H X d par 0 i j =
      ∑ i ∈ Y, ∑ j ∈ Y.erase i, q ^ SCSparse.lagD l asg i j * SCSparse.KMat H X d par 0 i j :=
    sum_congr rfl fun i hi => sum_congr rfl fun j hj => by
      rw [hlag i hi j (mem_of_mem_erase hj)]
  rw [h1]
  refine sum_le_sum_of_subset_of_nonneg hYX (fun i _ _ =>
    sum_nonneg fun j _ => mul_nonneg (pow_nonneg hq0 _) (kMat_nonneg H X hd par 0 i j)) |>.trans' ?_
  refine sum_le_sum fun i hi => sum_le_sum_of_subset_of_nonneg ((erase_subset i Y).trans hYX)
    (fun j _ _ => mul_nonneg (pow_nonneg hq0 _) (kMat_nonneg H X hd par 0 i j))

private lemma qmid_bounds {d : ℕ} (hd : 2 ≤ d) :
    0 ≤ (1 + pd d) / 2 ∧ (1 + pd d) / 2 < 1 := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hp0 : 0 < pd d := by unfold pd; positivity
  have hp1 : pd d < 1 := by unfold pd; rw [div_lt_one (by linarith)]; linarith
  constructor <;> linarith

variable {d : ℕ} (hd : 2 ≤ d)
include hd

/-- **TARGET (R4)** (`proof/chain.md:71–81`): window average vs `(1 - s^R) log J(ω)`. -/
theorem chain_R4 (H_core : SCSparse.SparseCoreStmt d) (H_saz : StatAzumaHyp d) :
    ChainR4Stmt d := by
  intro a ha
  have hp01 : p0 d < 1 := p0_lt_one (by omega)
  set a' : ℝ := min a (1 - p0 d)
  have ha' : 0 < a' := lt_min ha (by linarith)
  obtain ⟨L₀, hcoreL⟩ := H_core a' ha'
  refine ⟨L₀, fun L hL => ?_⟩
  obtain ⟨τ, cZ, CZ, c', C₃, Ccore, C₄, κ, hτ, hcZ, hc', hC₃, hCcore, hC₄, hκ, hcore⟩ :=
    hcoreL L hL
  obtain ⟨Cμ, hCμ, hmu⟩ := N.mu_small hd (N.owner_props hd)
  obtain ⟨hq0, hq1⟩ := qmid_bounds hd
  set qmid : ℝ := (1 + pd d) / 2
  set Clag : ℝ := C₄ / (1 - qmid)
  have hClag : 0 ≤ Clag := div_nonneg hC₄ (by linarith)
  have hr3 := N.r3_chain hd N.r2_quad (N.stat_chain_cov hd) (N.stat_chain_bd hd H_saz)
    (N.tilted_chain_mix hd)
  obtain ⟨CR4, m₀, hCR4, hr4⟩ :=
    N.r4_window hd (N.r1_cube hd) hr3 N.win_cov_bound Ccore κ Cμ Clag hCcore hκ hCμ hClag
  refine ⟨τ, cZ, CZ, c', C₃, Ccore, κ, CR4, m₀, hτ, hcZ, hc', hC₃, hCcore, hκ, hCR4, ?_⟩
  intro V _ _ P n hn Nlen
  obtain ⟨Zc, hZc, hcoreW⟩ := hcore V P n hn Nlen
  refine ⟨Zc, hZc, fun w t ht hbl par hpar m u hu => ?_⟩
  set wt := SCGreen.wpre w t ht
  set l := SCGreen.barePath P wt
  set H := SCForest.exH P l
  set X := SCForest.exX P l
  set D := SCArms.crowdSet H X par L
  set Y := retainRoots P wt par m
  have hret := N.retain_basic hd V P wt par m L a u
  have hYord : Y ⊆ SCInterp.ordRoots P wt := hret.1
  have hYX : Y ⊆ X := hret.2.1
  have hCF : SCSparse.ChordFar H X par Y (m + 2) := hret.2.2.1
  have hFD : SCSparse.FarFromD H D Y := hret.2.2.2.1
  obtain ⟨hAdm, hExt0⟩ := hret.2.2.2.2 ha hu
  have hown := N.owner_props hd V P wt hbl
  have hAsg := hown.2.2.2.2.1
  have hIdx := hown.2.2.2.2.2.1
  have hMult := hown.2.2.2.2.2.2.1
  have hLag := hown.2.2.2.2.2.2.2.1
  obtain ⟨B, hBge, hBs3, hBall⟩ := hcoreW w t ht hbl par hpar Y Y subset_rfl hYX hFD u hAdm
  refine ⟨B, hBge, hBs3, fun ω => (hBall ω).1, ?_⟩
  intro R η hR hη hm s hs0 hs1 ω
  have hB0 : 0 ≤ B ω := by
    have h1 := hZc.1 w
    have h2 : (0 : ℝ) ≤ ((X \ Y).card : ℝ) := Nat.cast_nonneg _
    linarith [hBge ω]
  have huXY : ∀ i ∈ X \ Y, 0 ≤ u i ∧ u i ≤ 1 := fun i hi =>
    ⟨(hu.2 i hi).1, le_trans (hu.2 i hi).2 (by linarith)⟩
  have hmu' : ∀ i ∈ Y, ‖SCSparse.gradLog (SCSparse.Fw H X d u Y D ω) i (SCSparse.cl u)‖ ≤
      Cμ / Real.sqrt ((m : ℝ) + 1) :=
    hmu V P wt hbl par L m hpar u hu.1 huXY ω
  have hklt : ∀ i ∈ Y, ownerIdxNat P wt i < t := fun i hi => (hIdx i (hYord hi)).1
  have hkm : ∀ k : ℕ, (Y.filter (fun i => ownerIdxNat P wt i = k)).card ≤ d := fun k =>
    ((card_le_card (filter_subset_filter _ hYord)).trans (hMult k)).trans (Nat.sub_le d 1)
  have hlagY : ∀ i ∈ Y, ∀ j ∈ Y,
      SCSparse.lagD l (ownerAsg P wt) i j = idxDist (ownerIdxNat P wt i) (ownerIdxNat P wt j) :=
    fun i hi j hj => hLag i (hYord hi) j (hYord hj)
  have hS6lag := lag_subsum_le H X Y hd par l (ownerAsg P wt) (ownerIdxNat P wt) hYX hlagY
    hq0 hq1 ((hBall ω).2.2.2 (ownerAsg P wt) hAsg qmid hq0 hq1)
  exact hr4 V H X par u Y D ω (ownerIdxNat P wt) t τ (B ω) m hYX hklt hkm hCF hFD hu.1 hExt0
    hτ hB0 (hBall ω).1 hmu' hS6lag R η hR hη hm s hs0 hs1

/-- **TARGET BUNDLE for SC-V6** (`proof/chain.md` (R4)–(R5)+(S15); `proof/pivots.md` §2.2). -/
theorem chain_bundle {mQ : ℕ} (Qd : Quadrature d mQ)
    (H_core : SCSparse.SparseCoreStmt d) (H_short : SCSparse.ShortStmt d)
    (H_fwc : SCSparse.FwCondStmt d) (H_I8 : SCInterp.I8Stmt d Qd)
    (H_I4 : SCInterp.I4Stmt d Qd) (H_I6R : SCInterp.I6RStmt d Qd)
    (H_cnt : SCInterp.ExcCountStmt d) (H_P3 : SCInterp.P3Stmt d)
    (H_saz : StatAzumaHyp d) (H_P22 : P22Stmt d) (H_I4N : I4NeutralStmt d) :
    ChainBundleStmt d Qd := by
  have hret := N.retain_basic hd
  have hown := N.owner_props hd
  have hmu_stmt := N.mu_small hd hown
  have haux := N.aux_graph_id hd hret hown H_fwc
  have hlip := N.occ_lip_covsum hd
  have hr6 := N.r6_mean_score hd Qd hret haux hlip H_I6R H_fwc
  have hr7 := N.r7_active_bias hd hret hown haux hlip H_P22
  have hfid := N.fw_active_id hd
  have hr8 := N.r8_active_M hd hret hown hfid hr7 H_core H_fwc H_P3
  have hr1 := N.r1_cube hd
  have hr3 := N.r3_chain hd N.r2_quad (N.stat_chain_cov hd) (N.stat_chain_bd hd H_saz)
    (N.tilted_chain_mix hd)
  have hr9 := N.r9_pointwise hd hr1 hr3
  have hr5 := N.r5_close hd hret hown hmu_stmt haux hr6 hr8 hr9 H_core H_fwc H_P3 H_I4N
  have hs15 := N.s15_enlarge hd Qd hret hown hr5 haux H_I8 H_I4 H_fwc
  have homit := N.omit_count hd H_short H_cnt hown
  intro a ha
  obtain ⟨L₀, hs15L⟩ := hs15 a ha
  refine ⟨L₀, fun L hL => ?_⟩
  obtain ⟨τ, Ccore, C4, κ, cZ, CZ, CΦ, cA, CA, CS15, Cb, CR0, rb₀, m₀R5,
    hτ, hCcore, hC4, hκ, hcZ, hcA, hCA, hCS15, hCb, hCR0, hs15V⟩ := hs15L L hL
  obtain ⟨Cμ, hCμ, hmu⟩ := hmu_stmt
  obtain ⟨hq0, hq1⟩ := qmid_bounds hd
  set qmid : ℝ := (1 + pd d) / 2
  set Clag : ℝ := C4 / (1 - qmid)
  have hClag : 0 ≤ Clag := div_nonneg hC4 (by linarith)
  obtain ⟨CR4, m₀R4, hCR4, hr4⟩ :=
    N.r4_window hd hr1 hr3 N.win_cov_bound Ccore κ Cμ Clag hCcore hκ hCμ hClag
  choose rf₀ Cbm hCbm homit' using homit
  refine ⟨τ, Ccore, C4, κ, cZ, CZ, CΦ, cA, CA, CR4, CS15, Cb, CR0, rb₀, m₀R5, m₀R4, rf₀, Cbm,
    hτ, hCcore, hC4, hκ, hcZ, hcA, hCA, hCR4, hCS15, hCb, hCR0, hCbm, ?_⟩
  intro V _ _ P Dp n hn hcard hD t
  obtain ⟨Φ, Zc, hΦ1, hΦ16, hZc, hs15W⟩ := hs15V V P Dp n hn hcard hD t
  refine ⟨Φ, Zc, hΦ1, hΦ16, hZc, fun w hlive par hpar m hm => ?_⟩
  have hDp0 : ∀ v, 0 ≤ Dp v := fun v => (P.sdl_sandwich_bounds hD v).1
  have hbl : P.bareLiveP t w := by
    obtain ⟨st, hst⟩ := Option.isSome_iff_exists.1 hlive
    obtain ⟨bs, hbs, -⟩ := P.live_bare w st hst
    simp [DirectedProblem.bareLiveP, hbs]
  refine ⟨fun rf hrf => homit' m V P Dp hDp0 rf hrf t w hlive par hpar, fun u hu => ?_⟩
  obtain ⟨B, Aext, hB1, hBA, hCore, hKstar, hS6, hNpos, hJpos, hlogN, hExp, hRecip, hScal,
    hLin, hQuad⟩ := hs15W w hlive par hpar m hm u hu
  refine ⟨B, Aext, hB1, hBA, hCore, hKstar, hS6, ?_, hNpos, hJpos, hlogN, hExp, hRecip, hScal,
    hLin, hQuad⟩
  intro R η hR hη hm4 s hs0 hs1 ω
  set l := SCGreen.barePath P w
  set H := SCForest.exH P l
  set X := SCForest.exX P l
  set D := SCArms.crowdSet H X par L
  set Y := retainRoots P w par m
  have hret' := hret V P w par m L a u
  have hYord : Y ⊆ SCInterp.ordRoots P w := hret'.1
  have hYX : Y ⊆ X := hret'.2.1
  have hCF : SCSparse.ChordFar H X par Y (m + 2) := hret'.2.2.1
  have hFD : SCSparse.FarFromD H D Y := hret'.2.2.2.1
  have hExt0 : ∀ v, 0 ≤ SCArms.extAct d X u v := (hret'.2.2.2.2 ha hu).2
  have hown' := hown V P w hbl
  have hIdx := hown'.2.2.2.2.2.1
  have hMult := hown'.2.2.2.2.2.2.1
  have hLag := hown'.2.2.2.2.2.2.2.1
  have hB0 : 0 ≤ B ω := le_trans zero_le_one (hB1 ω)
  have huXY : ∀ i ∈ X \ Y, 0 ≤ u i ∧ u i ≤ 1 := fun i hi =>
    ⟨(hu.2 i hi).1, le_trans (hu.2 i hi).2 (by linarith)⟩
  have hmu' : ∀ i ∈ Y, ‖SCSparse.gradLog (SCSparse.Fw H X d u Y D ω) i (SCSparse.cl u)‖ ≤
      Cμ / Real.sqrt ((m : ℝ) + 1) :=
    hmu V P w hbl par L m hpar u hu.1 huXY ω
  have hklt : ∀ i ∈ Y, ownerIdxNat P w i < t := fun i hi => (hIdx i (hYord hi)).1
  have hkm : ∀ k : ℕ, (Y.filter (fun i => ownerIdxNat P w i = k)).card ≤ d := fun k =>
    ((card_le_card (filter_subset_filter _ hYord)).trans (hMult k)).trans (Nat.sub_le d 1)
  have hlagY : ∀ i ∈ Y, ∀ j ∈ Y,
      SCSparse.lagD l (ownerAsg P w) i j = idxDist (ownerIdxNat P w i) (ownerIdxNat P w j) :=
    fun i hi j hj => hLag i (hYord hi) j (hYord hj)
  have hS6lag := lag_subsum_le H X Y hd par l (ownerAsg P w) (ownerIdxNat P w) hYX hlagY
    hq0 hq1 (hS6 ω qmid hq0 hq1)
  exact hr4 V H X par u Y D ω (ownerIdxNat P w) t τ (B ω) m hYX hklt hkm hCF hFD hu.1 hExt0
    hτ hB0 (hCore ω) hmu' hS6lag R η hR hη hm4 s hs0 hs1

/-- **TARGET (R5) + (S15) enlargement** (`proof/chain.md:83–95, 167–168`). -/
theorem chain_R5 {mQ : ℕ} (Qd : Quadrature d mQ)
    (H_core : SCSparse.SparseCoreStmt d) (H_short : SCSparse.ShortStmt d)
    (H_fwc : SCSparse.FwCondStmt d) (H_I8 : SCInterp.I8Stmt d Qd)
    (H_I4 : SCInterp.I4Stmt d Qd) (H_I6R : SCInterp.I6RStmt d Qd)
    (H_cnt : SCInterp.ExcCountStmt d) (H_P3 : SCInterp.P3Stmt d)
    (H_saz : StatAzumaHyp d) (H_P22 : P22Stmt d) (H_I4N : I4NeutralStmt d) :
    ChainR5Stmt d Qd := by
  intro a ha
  obtain ⟨L₀, hL₀⟩ := chain_bundle hd Qd H_core H_short H_fwc H_I8 H_I4 H_I6R H_cnt
    H_P3 H_saz H_P22 H_I4N a ha
  refine ⟨L₀, fun L hL => ?_⟩
  obtain ⟨τ, Ccore, C4, κ, cZ, CZ, CΦ, cA, CA, CR4, CS15, Cb, CR0, rb₀, m₀R5, m₀R4, rf₀, Cbm,
    hτ, hCcore, _, hκ, hcZ, hcA, hCA, _, hCS15, hCb, hCR0, hCbm, hV⟩ := hL₀ L hL
  refine ⟨τ, Ccore, κ, cZ, CZ, CΦ, cA, CA, CS15, Cb, CR0, rb₀, m₀R5, rf₀, Cbm,
    hτ, hCcore, hκ, hcZ, hcA, hCA, hCS15, hCb, hCR0, hCbm, fun V _ _ P Dp n hn hcard hD t => ?_⟩
  obtain ⟨Φ, Zc, hΦ1, hΦ16, hZc, hW⟩ := hV V P Dp n hn hcard hD t
  refine ⟨Φ, Zc, hΦ1, hΦ16, hZc, fun w hlive par hpar m hm => ?_⟩
  obtain ⟨hbS, hU⟩ := hW w hlive par hpar m hm
  refine ⟨hbS, fun u hu => ?_⟩
  obtain ⟨B, Aext, hB1, hBA, hCore, _, _, _, hNpos, hJpos, hlogN, hExp, hRecip, hScal, hLin, hQuad⟩ :=
    hU u hu
  exact ⟨B, Aext, hB1, hBA, hCore, hNpos, hJpos, hlogN, hExp, hRecip, hScal, hLin, hQuad⟩

end SCChain
end CritFPTAS
