import CritFPTAS.SCCutsPivotDefs
import CritFPTAS.SCCutsPivotN_pc_zpiv
import CritFPTAS.SCCutsPivotN_wpiv_bound
import CritFPTAS.SCCutsPivotN_cut_piv
import CritFPTAS.SCCutsPivotN_hc_markov_sep
import CritFPTAS.SCCutsPivotN_pivot_tower_jensen
import CritFPTAS.SCCutsPivotN_p21_to_p22_pt
import CritFPTAS.SCCutsPivotN_ind_path_geom
import CritFPTAS.SCCutsPivotN_hcE_p22_bridge
import CritFPTAS.SCCutsPivotN_pathCost_to_charge
import CritFPTAS.SCCutsPreFinal
import CritFPTAS.SCTransportFinal
import CritFPTAS.snprobFinal
import CritFPTAS.sngreenFinal

/-!
# CUTS-PIVOT (obligation `cutspivot`): final assembly (9 nodes, 3 targets)

Design report: `formalization/reports/CUTSPIVOT-design.md`. Source: `proof/cuts.md` §5 (`(P21)`
folded into `(P22)`, R-8), feeding `SC-CHAIN` (`SCChain.P22Stmt d`).

Restates verbatim every frozen node of `SCCutsPivotNodes.lean` (namespace `N`, proved from
`SCCutsPivotN_*`) and all 3 targets of `SCCutsPivot.lean` (`pc_zpiv`, `p22_graph`, `p22_word`)
with their frozen proofs. Never imports `SCCutsPivotNodes` or `SCCutsPivot`.

## INTERFACE hypotheses (`LOCAL_WORKFLOW.md` §4c)

| hypothesis | source | status |
|---|---|---|
| `H_P2 : P2FStmt d` | `proof/cuts.md:12–22` (CUTS-P2, R-8) | reconciled by `SCCutsPivotIface.p2F_of_cutsp2` |
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset

namespace CritFPTAS.SCCutsPivot.N

open CritFPTAS.SCCutsPivot

/-- Node 1 (`proof/cuts.md:277–279`): `zPiv` is a `(Q1)` path cost. -/
theorem pc_zpiv {d : ℕ} (hd : 2 ≤ d) : PcZPivStmt d :=
  pc_zpiv_proof hd

/-- Node 2 (`proof/cuts.md:277–279`): `wpiv`, `Vpiv`, and multiply-attached root bounds by `zPiv`. -/
theorem wpiv_bound {d : ℕ} (hd : 2 ≤ d) : WpivBoundStmt d :=
  wpiv_bound_proof hd

/-- Node 3 (`proof/cuts.md:277–280`): `(P1)`-admissible full cut whose forward part avoids `P`. -/
theorem cut_piv {d : ℕ} (hd : 2 ≤ d) : CutPivStmt d :=
  cut_piv_proof hd

/-- Node 4 (`proof/cuts.md:280`): hard-core spatial Markov across a vertex separator. -/
theorem hc_markov_sep : HcMarkovSepStmt :=
  hc_markov_sep_proof

/-- Node 5 (`proof/cuts.md:280–283`): tower property + conditional Jensen from `F_i` to `E[Y_i|σ_P]`. -/
theorem pivot_tower_jensen {d : ℕ} (hd : 2 ≤ d) (hsep : HcMarkovSepStmt) :
    PivotTowerJensenStmt d :=
  pivot_tower_jensen_proof hd hsep

/-- Node 6 (`proof/cuts.md:283–289`): pointwise reduction of `(P22)` sum to `(P21)` + `X2` + `𝒴`. -/
theorem p21_to_p22_pt {d : ℕ} (hd : 2 ≤ d) : P21ToP22PtStmt d :=
  p21_to_p22_pt_proof hd

/-- Node 7 (`proof/cuts.md:272,283–288`): lift `P.GS`, live `l`, and `exX` to `↥P.S`. -/
theorem ind_path_geom {d : ℕ} (hd : 2 ≤ d) : IndPathGeomStmt d :=
  ind_path_geom_proof hd

/-- Node 8 (`proof/cuts.md:283–288`): exact MGF and path-bias bridge between `P.S` and `↥P.S`. -/
theorem hcE_p22_bridge {d : ℕ} (hd : 2 ≤ d) (hgeom : IndPathGeomStmt d) :
    HcEP22BridgeStmt d :=
  hcE_p22_bridge_proof hd hgeom

/-- Node 9 (`proof/cuts.md:277`): lift any `(Q1)` path cost on `↥P.S` to a bare-walk `IsCharge`. -/
theorem pathCost_to_charge {d : ℕ} (hd : 2 ≤ d) : PathCostToChargeStmt d :=
  pathCost_to_charge_proof hd

end CritFPTAS.SCCutsPivot.N

namespace CritFPTAS.SCCutsPivot

/-! ## Elementary `logMGF` helpers -/

private lemma sum_mu_exp_pos {Z : Type*} [Fintype Z] [DecidableEq Z] {μ : (Z → Bool) → ℝ}
    (hμ : ∀ σ, 0 ≤ μ σ) (hμ1 : ∑ σ, μ σ = 1) (F : (Z → Bool) → ℝ) :
    0 < ∑ σ, μ σ * Real.exp (F σ) := by
  by_contra hle
  push Not at hle
  have hzero : ∀ σ ∈ (univ : Finset (Z → Bool)), μ σ * Real.exp (F σ) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun σ _ => mul_nonneg (hμ σ) (Real.exp_pos _).le)).1
      (le_antisymm hle (Finset.sum_nonneg fun σ _ => mul_nonneg (hμ σ) (Real.exp_pos _).le))
  have hμ0 : ∀ σ, μ σ = 0 := fun σ =>
    (mul_eq_zero.1 (hzero σ (mem_univ σ))).resolve_right (Real.exp_pos _).ne'
  have : (∑ σ, μ σ) = 0 := Finset.sum_eq_zero fun σ _ => hμ0 σ
  linarith

private lemma logMGF_mono_supp {Z : Type*} [Fintype Z] [DecidableEq Z] {μ : (Z → Bool) → ℝ}
    (hμ : ∀ σ, 0 ≤ μ σ) (hμ1 : ∑ σ, μ σ = 1) {F G : (Z → Bool) → ℝ}
    (hFG : ∀ σ, 0 < μ σ → F σ ≤ G σ) :
    SCPositive.logMGF μ F ≤ SCPositive.logMGF μ G := by
  unfold SCPositive.logMGF
  refine Real.log_le_log (sum_mu_exp_pos hμ hμ1 F) ?_
  refine Finset.sum_le_sum fun σ _ => ?_
  rcases eq_or_lt_of_le (hμ σ) with h0 | hpos
  · rw [← h0]; simp
  · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (hFG σ hpos)) hpos.le

private lemma logMGF_add_const {Z : Type*} [Fintype Z] [DecidableEq Z] {μ : (Z → Bool) → ℝ}
    (hμ : ∀ σ, 0 ≤ μ σ) (hμ1 : ∑ σ, μ σ = 1) (a : ℝ) (F : (Z → Bool) → ℝ) :
    SCPositive.logMGF μ (fun σ => a + F σ) = a + SCPositive.logMGF μ F := by
  unfold SCPositive.logMGF
  have hrew : ∑ σ, μ σ * Real.exp (a + F σ) = Real.exp a * ∑ σ, μ σ * Real.exp (F σ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Real.exp_add]; ring
  rw [hrew, Real.log_mul (Real.exp_pos a).ne' (sum_mu_exp_pos hμ hμ1 F).ne', Real.log_exp]

/-! ## Target 1: `pc_zpiv` -/

/-- **[PC-ZPIV]** (`proof/cuts.md:277–279`): `zPiv` is a `(Q1)` path cost. -/
theorem pc_zpiv {d : ℕ} (hd : 2 ≤ d) : PcZPivStmt d :=
  N.pc_zpiv hd

/-! ## Target 2: `p22_graph` -/

/-- **[P22-GRAPH]** (`proof/cuts.md:270–290`, R-8): graph-level `(P22)` (with `(P21)` folded in)
from `CUTS-P2` (`H_P2 : P2FStmt d`). -/
theorem p22_graph {d : ℕ} (hd : 2 ≤ d) (H_P2 : P2FStmt d) : P22GraphStmt d := by
  obtain ⟨K, C_cut, hK1, H_cut⟩ := N.cut_piv hd
  obtain ⟨Z_p2, c_p2, C_p2, hZp2_pc, hc_p2, hC_p2, H_p2⟩ := H_P2 K C_cut 1 hK1
  obtain ⟨C_w, hC_w, H_w⟩ := N.wpiv_bound hd
  obtain ⟨C_pt, hC_pt, H_pt⟩ := N.p21_to_p22_pt hd
  have hZpiv_pc : SCTransport.IsPathCost d (fun V _ _ G _ P => zPiv G d P) := N.pc_zpiv hd
  let Z_out : SCTransport.PathFam := fun V _ _ G _ P => Z_p2 V G P + zPiv G d P
  have hZout_pc : SCTransport.IsPathCost d Z_out :=
    SCTransport.isPathCost_add hZp2_pc hZpiv_pc
  set c : ℝ := c_p2 / 2 with hc_def
  have hc_pos : 0 < c := by positivity
  set C_out : ℝ := max (max C_p2 (C_p2 * C_w + c * C_pt * C_w)) (c * C_pt) with hCout_def
  have hCout_nn : 0 ≤ C_out :=
    le_trans (mul_nonneg hc_pos.le hC_pt) (le_max_right _ _)
  refine ⟨Z_out, c, C_out, hZout_pc, hc_pos, hCout_nn, ?_⟩
  intro V _ _ G _ hdeg P hPsimp hPne
  have hlam_pos : ∀ v : V, 0 < lamc d := fun _ => lamc_pos hd
  have hμ_prob := SCProb.hcMu_prob G (fun _ => lamc d) (fun v => (hlam_pos v).le)
  have hμ_nn : ∀ σ, 0 ≤ SCCutsPre.muC G d σ := hμ_prob.1
  have hμ_sum : ∑ σ, SCCutsPre.muC G d σ = 1 := hμ_prob.2
  obtain ⟨hwpiv_nn, hVpiv_bds, hX2_le, -, hVpiv_sum⟩ := H_w V G hdeg P
  set X := SCCutsPre.exRoots G P with hX_def
  set X1 := X.filter (fun x => (SCCutsPre.pivots G P x).card = 1) with hX1_def
  set X2 := X.filter (fun x => 2 ≤ (SCCutsPre.pivots G P x).card) with hX2_def
  -- Extract the unique pivot `a i` and the full cut `T i` for each singly attached root `i : ↥X1`
  have hpiv_ex : ∀ i : ↥X1, ∃ a : V, SCCutsPre.pivots G P i.1 = {a} := fun i =>
    Finset.card_eq_one.1 (Finset.mem_filter.1 i.2).2
  choose a ha_eq using hpiv_ex
  have ha_mem : ∀ i : ↥X1, a i ∈ P.toFinset ∧ G.Adj i.1 (a i) := fun i => by
    have : a i ∈ SCCutsPre.pivots G P i.1 := by rw [ha_eq i]; exact Finset.mem_singleton_self _
    exact Finset.mem_filter.1 this
  have hcut_ex : ∀ i : ↥X1, ∃ T : SCCutsPre.Cut V d,
      SCCutsPre.IsAdmCut G d G K C_cut i.1 none
        (SCTransport.rIdx d (Vpiv G d P i.1)) (Vpiv G d P i.1) T ∧
      SCCutsPre.IsCut G d i.1 (some (a i)) (SCCutsPre.fwdPart d T (a i)) ∧
      ∀ γ ∈ (SCCutsPre.fwdPart d T (a i)).S, T.lab γ ∉ P.toFinset := fun i =>
    H_cut V G hdeg P i.1 (a i) (Finset.mem_filter.1 i.2).1 (ha_eq i)
  choose T hT_adm hT_fwd hT_out using hcut_ex
  -- Apply `CUTS-P2` on `↥X1` (multiplicity ≤ 1)
  have hmult1 : ∀ y : V, (univ.filter (fun i : ↥X1 => i.1 = y)).card ≤ 1 := fun y =>
    Finset.card_le_one.2 fun i hi j hj =>
      Subtype.ext ((Finset.mem_filter.1 hi).2.trans (Finset.mem_filter.1 hj).2.symm)
  have hP2_mgf := H_p2 V G hdeg P hPsimp hPne ↥X1 a Subtype.val (fun i => Vpiv G d P i.1) T
    (fun i => (ha_mem i).2.symm)
    (fun i => (Finset.mem_sdiff.1 (Finset.mem_filter.1 i.2).1).1)
    hmult1
    (fun i => (hVpiv_bds i.1).1)
    (fun i => (hVpiv_bds i.1).2)
    hT_adm
  -- Apply tower + Markov separation + conditional Jensen
  have hTJ_mgf := N.pivot_tower_jensen hd N.hc_markov_sep V G P ↥X1 a Subtype.val T
    (fun i => (ha_mem i).1)
    (fun i => (ha_mem i).2.symm)
    (fun i => (hT_adm i).cut)
    hT_fwd
    hT_out
    c_p2 hc_p2.le
  have hP21_mgf := hTJ_mgf.trans hP2_mgf
  -- Combine with the pointwise `(P21) → (P22)` inequality
  have hpt_bd : ∀ σ : V → Bool, 0 < SCCutsPre.muC G d σ →
      c * (∑ u ∈ P.toFinset, if σ u then 0 else
        ∑ x ∈ X.filter (fun x => G.Adj u x),
          (SCCutsPre.condE (SCCutsPre.muC G d) P.toFinset (SCCutsPre.occB x) σ -
            AH.pd d) ^ 2) ≤
      c * (C_pt * ((X2.card : ℝ) + graphPathBias G d P)) +
        c_p2 * ∑ i : ↥X1,
          SCCutsPre.condE (SCCutsPre.muC G d) P.toFinset
            (SCCutsPre.Yrow (SCCutsPre.muC G d) (a i) i.1) σ ^ 2 := by
    intro σ hσ
    have hpt := H_pt V G hdeg P a ha_eq σ hσ
    have hmul := mul_le_mul_of_nonneg_left hpt hc_pos.le
    rw [hc_def] at hmul ⊢
    linarith
  have hcomb := logMGF_mono_supp hμ_nn hμ_sum hpt_bd
  rw [logMGF_add_const hμ_nn hμ_sum] at hcomb
  -- Bound `∑ i : ↥X1, Vpiv G d P i.1 ≤ C_w * zPiv G d P`
  have hVpiv_nn : ∀ x : V, 0 ≤ Vpiv G d P x := fun x =>
    le_trans (SCCutsPre.V0c_pos hd V G hdeg x).le (hVpiv_bds x).1
  have hsum_X1_le : ∑ i : ↥X1, Vpiv G d P i.1 ≤ C_w * zPiv G d P := by
    rw [Finset.sum_coe_sort X1 (fun x => Vpiv G d P x)]
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun x _ _ => hVpiv_nn x).trans hVpiv_sum
  -- Collect constants using nonnegativity of `Z_p2`, `zPiv`, `graphPathBias`
  have hZp2_nn : 0 ≤ Z_p2 V G P := by
    obtain ⟨_, _, _, h⟩ := hZp2_pc
    linarith [(h V G hdeg).1 P]
  have hZpiv_nn : 0 ≤ zPiv G d P := by
    obtain ⟨_, _, _, h⟩ := hZpiv_pc
    linarith [(h V G hdeg).1 P]
  have hBias_nn : 0 ≤ graphPathBias G d P :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hC1 : C_p2 ≤ C_out := le_trans (le_max_left _ _) (le_max_left _ _)
  have hC2 : C_p2 * C_w + c * C_pt * C_w ≤ C_out :=
    le_trans (le_max_right _ _) (le_max_left _ _)
  have hC3 : c * C_pt ≤ C_out := le_max_right _ _
  have hfinal : c * (C_pt * ((X2.card : ℝ) + graphPathBias G d P)) +
      C_p2 * (Z_p2 V G P + ∑ i : ↥X1, Vpiv G d P i.1) ≤
      C_out * (Z_out V G P + graphPathBias G d P) := by
    have h1 : c * (C_pt * (X2.card : ℝ)) ≤ (c * C_pt * C_w) * zPiv G d P := by
      have := mul_le_mul_of_nonneg_left hX2_le (mul_nonneg hc_pos.le hC_pt)
      linarith
    have h2 : C_p2 * ∑ i : ↥X1, Vpiv G d P i.1 ≤ (C_p2 * C_w) * zPiv G d P := by
      have := mul_le_mul_of_nonneg_left hsum_X1_le hC_p2
      linarith
    have h3 : C_p2 * Z_p2 V G P ≤ C_out * Z_p2 V G P :=
      mul_le_mul_of_nonneg_right hC1 hZp2_nn
    have h4 : (C_p2 * C_w + c * C_pt * C_w) * zPiv G d P ≤ C_out * zPiv G d P :=
      mul_le_mul_of_nonneg_right hC2 hZpiv_nn
    have h5 : (c * C_pt) * graphPathBias G d P ≤ C_out * graphPathBias G d P :=
      mul_le_mul_of_nonneg_right hC3 hBias_nn
    change c * (C_pt * ((X2.card : ℝ) + graphPathBias G d P)) +
        C_p2 * (Z_p2 V G P + ∑ i : ↥X1, Vpiv G d P i.1) ≤
      C_out * (Z_p2 V G P + zPiv G d P + graphPathBias G d P)
    linarith
  linarith

/-! ## Target 3: `p22_word` (defeq to `SCChain.P22Stmt d`) -/

/-- **[P22-WORD]** (`proof/cuts.md:283–288`): DirectedProblem-level `(P22)` for `SC-CHAIN`
(defeq to `SCChain.P22Stmt d`). -/
theorem p22_word {d : ℕ} (hd : 2 ≤ d) (H_P2 : P2FStmt d) : P22WordStmt d := by
  obtain ⟨Z_gr, c, C, hZgr_pc, hc, hC, H_gr⟩ := p22_graph hd H_P2
  obtain ⟨c₁, C₁, hc₁, H_pc⟩ := N.pathCost_to_charge hd Z_gr hZgr_pc
  refine ⟨c, C, c₁, C₁, hc, hC, hc₁, ?_⟩
  intro V _ _ P n hn _hcard Nhor
  obtain ⟨Z, hZ, hB⟩ := H_pc V P n hn Nhor
  refine ⟨Z, hZ, ?_⟩
  intro w t ht hlive
  set u := SCGreen.wpre w t ht with hu_def
  set l := SCGreen.barePath P u with hl_def
  have hlive_l : Walks.IsLive P.GS P.root l := by
    obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.1 hlive
    exact (SCGreen.bare_path_mass_spec P u bs hbs).1
  obtain ⟨hdeg', hsimp', hne', -, -, -, -⟩ := N.ind_path_geom hd V P l hlive_l
  obtain ⟨hhcE_eq, hbias_eq⟩ := N.hcE_p22_bridge hd (N.ind_path_geom hd) V P l hlive_l c
  dsimp only
  rw [hhcE_eq, Real.exp_le_exp]
  have hgr := H_gr ↥P.S (indGS P) hdeg' (liftPath P l).reverse hsimp' hne'
  rw [hbias_eq] at hgr
  have hZ_le : Z_gr ↥P.S (indGS P) (liftPath P l).reverse ≤ Z w := hB w t ht hlive
  exact hgr.trans (mul_le_mul_of_nonneg_left (add_le_add hZ_le le_rfl) hC)

end CritFPTAS.SCCutsPivot
