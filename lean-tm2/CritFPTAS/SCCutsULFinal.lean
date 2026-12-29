import CritFPTAS.SCCutsULN_flip_cond_id
import CritFPTAS.SCCutsULN_ul_absorb
import CritFPTAS.SCCutsULN_flip_ratio_lamOK
import CritFPTAS.SCCutsULN_ret_rsc_of_dy
import CritFPTAS.SCCutsULN_sum_v_le_zbat
import CritFPTAS.SCCutsULN_cut_bdry_rx_le
import CritFPTAS.SCCutsULN_ul_p9_group
import CritFPTAS.SCCutsULN_cut_h1_rep
import CritFPTAS.SCCutsULN_disc_p2
import CritFPTAS.SCCutsULN_cut_condE_sep
import CritFPTAS.SCCutsULN_p3_cut_sep
import CritFPTAS.SCCutsULN_p3_bad_roots
import CritFPTAS.SCCutsULN_ind_graph_bridge
import CritFPTAS.SCCutsULN_hcE_exH_eq_hcMu
import CritFPTAS.SCCutsULN_pathCost_to_charge
import CritFPTAS.SCCutsPreFinal
import CritFPTAS.SCLargeFinal
import CritFPTAS.SCTransportFinal
import CritFPTAS.SCForestFinal
import CritFPTAS.snprobFinal
import CritFPTAS.sngreenFinal
import CritFPTAS.WalksPorts

/-!
# CUTS-UL final assembly

Frozen nodes are discharged by their corresponding proof modules in topological order;
the six target statements and proofs are copied from the frozen target module.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset

namespace CritFPTAS.SCCutsUL.N

open CritFPTAS.SCCutsUL

/-! ## Group A: graph-free §3.2 tilt and absorption -/

/-- Single-spin conditional identity under tilt (`proof/cuts.md:149-151`). -/
theorem flip_cond_id : FlipCondIdStmt :=
  flip_cond_id_proof

/-- Graph-free §3.2 DV, Cauchy–Schwarz, and absorption (`proof/cuts.md:149-156`). -/
theorem ul_absorb (hflip : FlipCondIdStmt) : ULAbsorbStmt :=
  ul_absorb_proof hflip

/-! ## Group B: graph-side §3.2 inputs -/

/-- Flip-ratio bound from `LamOK` activities (`proof/cuts.md:138`). -/
theorem flip_ratio_lamOK {d : ℕ} (hd : 2 ≤ d) : FlipRatioLamOKStmt d :=
  flip_ratio_lamOK_proof hd

/-- Monotonicity of retention from `dyScale n` to `Rsc` (`proof/cuts.md:118`). -/
theorem ret_rsc_of_dy {d : ℕ} (hd : 2 ≤ d) : RetRscStmt d :=
  ret_rsc_of_dy_proof hd

/-- Bound `Σ_A V` and `Σ_i V(x_i)` by `C(zBat + ‖W‖₁)` (`proof/cuts.md:117`). -/
theorem sum_v_le_zbat {d : ℕ} (hd : 2 ≤ d) : SumVBatStmt d :=
  sum_v_le_zbat_proof hd

/-- Support scale bound `1 + r_z ≤ C' 2^{⌊log₂ n⌋}` on cut boundary (`proof/cuts.md:138`). -/
theorem cut_bdry_rx_le {d : ℕ} (hd : 2 ≤ d) : CutBdryRxStmt d :=
  cut_bdry_rx_le_proof hd

/-- Per-group bilinear norm bound of `(P9)` for `Mrow` (`proof/cuts.md:138`). -/
theorem ul_p9_group {d : ℕ} (hd : 2 ≤ d) : ULP9GroupStmt d :=
  ul_p9_group_proof hd

/-- Interior `(H1)` representation of `Y_i − M_i` on a cut (`proof/cuts.md:128-132`). -/
theorem cut_h1_rep {d : ℕ} (hd : 2 ≤ d) : CutH1RepStmt d :=
  cut_h1_rep_proof hd

/-! ## Group C: unretained rows of `(P2)` -/

/-- Deterministic bound for unretained `(P2)` rows via `(P8)` (`proof/cuts.md:89`). -/
theorem disc_p2 {d : ℕ} (hd : 2 ≤ d) : DiscP2Stmt d :=
  disc_p2_proof hd

/-! ## Group D: `(P3)` separation, bad roots, subtype & charge bridges -/

/-- Spatial Markov on a forward cut with vacant pivot (`proof/cuts.md:62,156`). -/
theorem cut_condE_sep {d : ℕ} (hd : 2 ≤ d) : CutCondESepStmt d :=
  cut_condE_sep_proof hd

/-- Tower property and conditional Jensen for `(P3)` (`proof/cuts.md:156`). -/
theorem p3_cut_sep {d : ℕ} (hd : 2 ≤ d) (hsep : CutCondESepStmt d) : P3CutSepStmt d :=
  p3_cut_sep_proof hd hsep

/-- Deterministic bound for zero, multiply-attached, crowded, and unretained `(P3)` roots (`proof/cuts.md:62,84`). -/
theorem p3_bad_roots {d : ℕ} (hd : 2 ≤ d) (hsep : CutCondESepStmt d) : P3BadRootsStmt d :=
  p3_bad_roots_proof hd hsep

/-- Exterior graph, BFS forest, and `crowdW` lift to `↥P.S` (`proof/cuts.md:24`). -/
theorem ind_graph_bridge {d : ℕ} (hd : 2 ≤ d) : IndGraphBridgeStmt d :=
  ind_graph_bridge_proof hd

/-- Hard-core expectation on `exH P l` equals `hcMu` on `↥P.S` (`proof/cuts.md:24-26`). -/
theorem hcE_exH_eq_hcMu {d : ℕ} (hd : 2 ≤ d) (hbr : IndGraphBridgeStmt d) : HcEExHEqStmt d :=
  hcE_exH_eq_hcMu_proof hd hbr

/-- Prefix-supremum conversion from `IsPathCost` on `↥P.S` to `IsCharge` (`proof/cuts.md:26`). -/
theorem pathCost_to_charge {d : ℕ} (hd : 2 ≤ d) : PathCostToChargeStmt d :=
  pathCost_to_charge_proof hd

end CritFPTAS.SCCutsUL.N


namespace CritFPTAS.SCCutsUL

/-! ## Elementary proved helpers for assembly -/

section helpers

private lemma logMGF_mono_supp {Z : Type*} [Fintype Z] [DecidableEq Z] {μ : (Z → Bool) → ℝ}
    (hμ : ∀ ω, 0 ≤ μ ω) (hμ1 : ∑ ω, μ ω = 1) {F F' : (Z → Bool) → ℝ}
    (h : ∀ ω, 0 < μ ω → F ω ≤ F' ω) :
    SCPositive.logMGF μ F ≤ SCPositive.logMGF μ F' := by
  unfold SCPositive.logMGF
  refine Real.log_le_log (SCLarge.sum_mu_exp_pos hμ hμ1 F) (Finset.sum_le_sum fun ω _ => ?_)
  rcases (hμ ω).eq_or_lt with h0 | hpos
  · rw [← h0]; simp
  · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (h ω hpos)) hpos.le

private lemma logMGF_add_const {Z : Type*} [Fintype Z] [DecidableEq Z] {μ : (Z → Bool) → ℝ}
    (hμ : ∀ ω, 0 ≤ μ ω) (hμ1 : ∑ ω, μ ω = 1) (a : ℝ) (F : (Z → Bool) → ℝ) :
    SCPositive.logMGF μ (fun ω => a + F ω) = a + SCPositive.logMGF μ F := by
  unfold SCPositive.logMGF
  have hpos := SCLarge.sum_mu_exp_pos hμ hμ1 F
  have hsum : ∑ ω, μ ω * Real.exp (a + F ω) = Real.exp a * ∑ ω, μ ω * Real.exp (F ω) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [Real.exp_add]; ring
  rw [hsum, Real.log_mul (Real.exp_pos a).ne' hpos.ne', Real.log_exp]

private lemma rx_le_of_vi_le {d : ℕ} (hd : 2 ≤ d) {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (W : V → ℝ) (x : V) {Vi : ℝ}
    (hVi : 0 < Vi) (hle : Vi ≤ SCCutsPre.Vc G d W x) :
    SCCutsPre.rx G d W x ≤ SCTransport.rIdx d Vi := by
  unfold SCCutsPre.rx SCTransport.rIdx
  have hd1 : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  have hVcpos : 0 < SCCutsPre.Vc G d W x := lt_of_lt_of_le hVi hle
  refine Nat.ceil_mono ?_
  exact Real.logb_le_logb_of_le hd1 (by positivity)
    (one_div_le_one_div_of_le hVi hle)

private lemma sRow_mem_Icc {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {lam : V → ℝ} (hlam : ∀ v, 0 ≤ lam v) {a x : V} (hax : G.Adj a x) :
    0 ≤ SCCutsPre.sRow (SCProb.hcMu G lam) a x ∧ SCCutsPre.sRow (SCProb.hcMu G lam) a x ≤ 1 := by
  have ⟨hμ, hμ1⟩ := SCProb.hcMu_prob G lam hlam
  have hZpos : 0 < ∑ τ, SCProb.hcWeight G lam τ := by
    have h0 : SCProb.hcWeight G lam (fun _ => false) = 1 := by
      simp [SCProb.hcWeight, SCProb.occSet, IsIndep]
    refine lt_of_lt_of_le one_pos ?_
    rw [← h0]
    refine Finset.single_le_sum (fun τ _ => ?_) (Finset.mem_univ _)
    unfold SCProb.hcWeight
    split_ifs
    · exact Finset.prod_nonneg fun z _ => hlam z
    · exact le_rfl
  have hfalse_pos : 0 < SCProb.hcMu G lam (fun _ => false) := by
    unfold SCProb.hcMu
    have h0 : SCProb.hcWeight G lam (fun _ => false) = 1 := by
      simp [SCProb.hcWeight, SCProb.occSet, IsIndep]
    rw [h0]; exact div_pos one_pos hZpos
  have hExa_lt : SCCutsPre.Ex (SCProb.hcMu G lam) (SCCutsPre.occB a) < 1 := by
    have h1 : 1 - SCCutsPre.Ex (SCProb.hcMu G lam) (SCCutsPre.occB a) =
        ∑ σ, SCProb.hcMu G lam σ * (1 - SCCutsPre.occB a σ) := by
      unfold SCCutsPre.Ex
      calc 1 - ∑ σ, SCProb.hcMu G lam σ * SCCutsPre.occB a σ
          = ∑ σ, SCProb.hcMu G lam σ - ∑ σ, SCProb.hcMu G lam σ * SCCutsPre.occB a σ := by rw [hμ1]
        _ = ∑ σ, (SCProb.hcMu G lam σ - SCProb.hcMu G lam σ * SCCutsPre.occB a σ) :=
            (Finset.sum_sub_distrib _ _).symm
        _ = ∑ σ, SCProb.hcMu G lam σ * (1 - SCCutsPre.occB a σ) :=
            Finset.sum_congr rfl fun σ _ => by ring
    have hpos : 0 < ∑ σ, SCProb.hcMu G lam σ * (1 - SCCutsPre.occB a σ) := by
      refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun σ _ => ?_)
        (Finset.mem_univ (fun _ : V => false)))
      · simpa [SCCutsPre.occB] using hfalse_pos
      · unfold SCCutsPre.occB
        split_ifs <;> linarith [hμ σ]
    linarith
  have hExx_nn : 0 ≤ SCCutsPre.Ex (SCProb.hcMu G lam) (SCCutsPre.occB x) :=
    Finset.sum_nonneg fun σ _ => mul_nonneg (hμ σ) (by unfold SCCutsPre.occB; split_ifs <;> norm_num)
  have hExx_le : SCCutsPre.Ex (SCProb.hcMu G lam) (SCCutsPre.occB x) ≤
      1 - SCCutsPre.Ex (SCProb.hcMu G lam) (SCCutsPre.occB a) := by
    have h1 : 1 - SCCutsPre.Ex (SCProb.hcMu G lam) (SCCutsPre.occB a) =
        ∑ σ, SCProb.hcMu G lam σ * (1 - SCCutsPre.occB a σ) := by
      unfold SCCutsPre.Ex
      calc 1 - ∑ σ, SCProb.hcMu G lam σ * SCCutsPre.occB a σ
          = ∑ σ, SCProb.hcMu G lam σ - ∑ σ, SCProb.hcMu G lam σ * SCCutsPre.occB a σ := by rw [hμ1]
        _ = ∑ σ, (SCProb.hcMu G lam σ - SCProb.hcMu G lam σ * SCCutsPre.occB a σ) :=
            (Finset.sum_sub_distrib _ _).symm
        _ = ∑ σ, SCProb.hcMu G lam σ * (1 - SCCutsPre.occB a σ) :=
            Finset.sum_congr rfl fun σ _ => by ring
    rw [h1]
    refine Finset.sum_le_sum fun σ _ => ?_
    rcases (hμ σ).eq_or_lt with h0 | hpos
    · rw [← h0]; simp
    · refine mul_le_mul_of_nonneg_left ?_ hpos.le
      unfold SCCutsPre.occB
      by_cases hx : σ x = true
      · have hind : IsIndep G (SCProb.occSet σ) := by
          unfold SCProb.hcMu SCProb.hcWeight at hpos
          by_contra hni
          rw [if_neg hni, zero_div] at hpos
          exact lt_irrefl 0 hpos
        have ha : σ a = false := by
          by_contra hna
          have ha' : σ a = true := by cases h : σ a <;> simp_all
          exact hind a (Finset.mem_filter.2 ⟨Finset.mem_univ _, ha'⟩)
            x (Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩) hax
        simp [hx, ha]
      · have hx' : σ x = false := by cases h : σ x <;> simp_all
        simp only [hx', Bool.false_eq_true, ↓reduceIte]
        split_ifs <;> norm_num
  unfold SCCutsPre.sRow
  exact ⟨div_nonneg hExx_nn (by linarith), (div_le_one (by linarith)).2 hExx_le⟩

private lemma abs_Mrow_le_one {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} {lam : V → ℝ} (hlam : ∀ v, 0 ≤ lam v) {a x : V}
    (hax : G.Adj a x) (T : SCCutsPre.Cut V d) (σ : V → Bool) :
    |SCCutsPre.Mrow (SCProb.hcMu G lam) a x T σ| ≤ 1 := by
  have ⟨hμ, _⟩ := SCProb.hcMu_prob G lam hlam
  have ⟨hs0, hs1⟩ := sRow_mem_Icc G hlam hax
  have hY : ∀ τ, |SCCutsPre.Yrow (SCProb.hcMu G lam) a x τ| ≤ 1 := fun τ => by
    unfold SCCutsPre.Yrow SCCutsPre.occB
    rw [abs_le]
    split_ifs <;> constructor <;> linarith
  unfold SCCutsPre.Mrow SCCutsPre.Mcut SCCutsPre.condE
  set den := ∑ τ, if (∀ z ∈ SCCutsPre.bdry d T, τ z = σ z) then SCProb.hcMu G lam τ else 0
  have hden0 : 0 ≤ den := Finset.sum_nonneg fun τ _ => by split_ifs <;> [exact hμ τ; exact le_rfl]
  rcases hden0.eq_or_lt with h0 | hpos
  · rw [← h0, div_zero, abs_zero]; norm_num
  · rw [abs_div, abs_of_pos hpos, div_le_one hpos]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun τ _ => ?_)
    split_ifs
    · rw [abs_mul, abs_of_nonneg (hμ τ)]
      calc SCProb.hcMu G lam τ * |SCCutsPre.Yrow (SCProb.hcMu G lam) a x τ|
          ≤ SCProb.hcMu G lam τ * 1 := mul_le_mul_of_nonneg_left (hY τ) (hμ τ)
        _ = SCProb.hcMu G lam τ := mul_one _
    · simp

private lemma flipDiff_Mrow_eq_zero_of_notMem_bdry {V : Type*} [Fintype V] [DecidableEq V]
    {d : ℕ} (μ : (V → Bool) → ℝ) (a x : V) (T : SCCutsPre.Cut V d) {z : V}
    (hz : z ∉ SCCutsPre.bdry d T) (σ : V → Bool) :
    SCCutsPre.flipDiff μ (SCCutsPre.Mrow μ a x T) z σ = 0 := by
  unfold SCCutsPre.flipDiff
  split_ifs with h
  · have heq : SCCutsPre.Mrow μ a x T (Function.update σ z true) =
        SCCutsPre.Mrow μ a x T (Function.update σ z false) := by
      unfold SCCutsPre.Mrow SCCutsPre.Mcut SCCutsPre.condE
      have hiff : ∀ τ : V → Bool,
          (∀ w ∈ SCCutsPre.bdry d T, τ w = Function.update σ z true w) ↔
          (∀ w ∈ SCCutsPre.bdry d T, τ w = Function.update σ z false w) := fun τ =>
        forall₂_congr fun w hw => by
          have hwz : w ≠ z := fun he => hz (he ▸ hw)
          simp [Function.update, hwz]
      congr 1 <;> refine Finset.sum_congr rfl fun τ _ => by simp only [hiff τ]
    rw [heq, sub_self]
  · rfl

private lemma not_isBal_zero {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : ℕ} (hd : 2 ≤ d) {x : V} {pre : Option V} {T : SCCutsPre.Cut V d}
    (hT : SCCutsPre.IsCut G d x pre T) : ¬ SCCutsPre.IsBal d pre 0 T := by
  intro hbal
  have hSne : T.S.Nonempty := ⟨[], hT.root_mem⟩
  obtain ⟨γ, hγS, hγmax⟩ := Finset.exists_max_image T.S List.length hSne
  have hmem : γ.length + 1 ∈ SCCutsPre.relDepths d pre T [] := by
    unfold SCCutsPre.relDepths
    by_cases hp : ∃ i : Fin (d + 1), γ ++ [i] ∈ T.P
    · obtain ⟨i, hi⟩ := hp
      refine Finset.mem_union_left _ (Finset.mem_image.2 ⟨γ ++ [i], ?_, by simp⟩)
      exact Finset.mem_filter.2 ⟨hi, List.nil_prefix⟩
    · push Not at hp
      refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨γ, ?_, by simp⟩)
      refine Finset.mem_filter.2 ⟨hγS, List.nil_prefix, ?_⟩
      unfold SCCutsPre.missing
      have hkid : SCCutsPre.kidCount d T γ = 0 := by
        unfold SCCutsPre.kidCount
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro i _ hmem_u
        rcases Finset.mem_union.1 hmem_u with hS | hP
        · have hle := hγmax (γ ++ [i]) hS
          simp at hle
        · exact hp i hP
      rw [hkid, Nat.sub_zero]
      unfold SCCutsPre.slotCount
      split_ifs <;> omega
  have hle := hbal [] hT.root_mem (γ.length + 1) hmem (γ.length + 1) hmem
  omega

private lemma zBat_bounds {d : ℕ} (hd : 2 ≤ d) {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v ≤ d + 1)
    (Kth c0 : ℝ) (Cj : ℕ) (Pth : List V) :
    0 ≤ SCBatches.zBat G d Kth c0 Cj Pth ∧
      SCTransport.thetaDy G d Kth (SCTransport.setA G Pth) ≤
        SCBatches.zBat G d Kth c0 Cj Pth := by
  obtain ⟨Ch, -, hchg⟩ := SCCutsPre.p4_charge hd
  have hcc0 : ∀ x, 0 ≤ SCCutsPre.cutCharge G d x := fun x => (hchg V G hdeg).1 x |>.1
  have hzL1 : 1 ≤ SCLarge.zL G d Kth (SCCutsPre.cutCharge G d) Pth :=
    SCLarge.one_le_zL hd G hdeg Kth hcc0 Pth
  have hθ0 : 0 ≤ SCTransport.thetaDy G d Kth (SCTransport.setA G Pth) :=
    SCLarge.thetaDy_nonneg' G d Kth (SCTransport.setA G Pth)
  have hV0 : 0 ≤ ∑ v ∈ SCTransport.setA G Pth, SCCutsPre.V0c G d v :=
    Finset.sum_nonneg fun v _ => SCLarge.V0_nonneg' G d hcc0 v
  have hhFix : 0 ≤ ∑ v ∈ SCTransport.setA G Pth,
      SCTransportB.hFix G d c0 Cj (SCCutsPre.cutCharge G d) v :=
    Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun z _ =>
      mul_nonneg (div_nonneg (SCPos0.posE_nonneg G d z) (by positivity))
        (Finset.sum_nonneg fun j _ => SCPos0.greenLen_nonneg G d j v z)
  have hzTB2_ge : SCTransport.thetaDy G d Kth (SCTransport.setA G Pth) ≤
      SCTransportB.zTB2 G d Kth c0 Cj (SCCutsPre.cutCharge G d) Pth := by
    unfold SCTransportB.zTB2 SCTransportB.zTB1
    unfold SCCutsPre.V0c at hV0
    linarith
  unfold SCBatches.zBat
  exact ⟨by linarith, by linarith⟩

private lemma vi_le_Vc_rowW {d : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {ι : Type*} [Fintype ι]
    (x : ι → V) (Vi : ι → ℝ) (hVi0 : ∀ i, 0 ≤ Vi i) (hVi1 : ∀ i, Vi i ≤ 1)
    (hcc0 : ∀ v, 0 ≤ SCCutsPre.cutCharge G d v) (i : ι) :
    Vi i ≤ SCCutsPre.Vc G d (rowW x Vi) (x i) := by
  unfold SCCutsPre.Vc SCTransport.Vfun
  refine le_min (hVi1 i) ?_
  have hV0_nn : 0 ≤ SCCutsPre.V0c G d (x i) := by
    unfold SCCutsPre.V0c SCTransport.V0 SCTransport.Sop
    refine le_min zero_le_one (Finset.sum_nonneg fun l _ => mul_nonneg (by positivity)
      (Finset.sum_nonneg fun y _ => mul_nonneg (SCPos0.greenLen_nonneg G d l (x i) y) ?_))
    have := SCPos0.posE_nonneg G d y
    have : (0 : ℝ) ≤ (Fintype.card V : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg _)
    linarith [hcc0 y]
  have hW_nn : ∀ y, 0 ≤ rowW x Vi y := fun y => Finset.sum_nonneg fun j _ => hVi0 j
  have hSop_ge : rowW x Vi (x i) ≤ SCTransport.Sop G d (rowW x Vi) (x i) := by
    unfold SCTransport.Sop
    have hcard : 0 < Fintype.card V := Fintype.card_pos_iff.2 ⟨x i⟩
    have h0mem : (0 : ℕ) ∈ range (Fintype.card V) := Finset.mem_range.2 hcard
    have hterm := Finset.single_le_sum (f := fun l : ℕ =>
        (((1 : ℝ) + l) ^ 4)⁻¹ * ∑ y, Walks.greenLen G d l (x i) y * rowW x Vi y)
      (fun l _ => mul_nonneg (by positivity)
        (Finset.sum_nonneg fun y _ => mul_nonneg (SCPos0.greenLen_nonneg G d l (x i) y) (hW_nn y)))
      h0mem
    have hgl0 : ∀ y, Walks.greenLen G d 0 (x i) y = if x i = y then 1 else 0 := by
      intro y
      unfold Walks.greenLen
      by_cases hxy : x i = y
      · subst hxy
        rw [if_pos rfl]
        have hsub : (univ : Finset (G.Path (x i) (x i))).filter (fun p => p.1.length = 0) =
            {⟨SimpleGraph.Walk.nil, SimpleGraph.Walk.IsPath.nil⟩} := by
          ext p
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · intro hp
            cases p with
            | mk w hw =>
              cases w with
              | nil => rfl
              | cons _ _ => simp at hp
          · rintro rfl; rfl
        rw [hsub, Finset.sum_singleton]; simp
      · rw [if_neg hxy]
        refine Finset.sum_eq_zero fun p hp => ?_
        have hlen : p.1.length = 0 := (Finset.mem_filter.1 hp).2
        cases p with
        | mk w hw =>
          cases w with
          | nil => exact absurd rfl hxy
          | cons _ _ => simp at hlen
    have hsum0 : ∑ y, Walks.greenLen G d 0 (x i) y * rowW x Vi y = rowW x Vi (x i) := by
      simp [hgl0]
    simp only [Nat.cast_zero, add_zero, one_pow, inv_one, one_mul, hsum0] at hterm
    exact hterm
  have hVi_le_W : Vi i ≤ rowW x Vi (x i) :=
    Finset.single_le_sum (fun j _ => hVi0 j) (Finset.mem_filter.2 ⟨Finset.mem_univ i, rfl⟩)
  unfold SCCutsPre.V0c at hV0_nn
  linarith

private lemma sum_rowW {V : Type*} [Fintype V] [DecidableEq V] {ι : Type*} [Fintype ι]
    (x : ι → V) (Vi : ι → ℝ) : ∑ z, rowW x Vi z = ∑ i, Vi i := by
  unfold rowW
  exact Finset.sum_fiberwise univ x Vi

private lemma sum_half_pow_le (m : ℕ) :
    ∑ k ∈ range m, ((2 : ℝ)⁻¹) ^ k = 2 - 2 * ((2 : ℝ)⁻¹) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

private lemma sum_half_pow_mul_le (m : ℕ) :
    ∑ k ∈ range m, ((2 : ℝ)⁻¹) ^ k * (k : ℝ) = 2 - (2 * (m : ℝ) + 2) * ((2 : ℝ)⁻¹) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    push_cast
    ring

private lemma sum_geom_lin_le {d : ℕ} (hd : 2 ≤ d) (m L : ℕ) :
    ∑ k ∈ range m, ((d : ℝ)⁻¹) ^ k * ((L + k : ℕ) : ℝ) ≤ 2 * (L : ℝ) + 2 := by
  have hd2 : ((d : ℝ)⁻¹) ≤ (2 : ℝ)⁻¹ :=
    inv_anti₀ (by norm_num) (by exact_mod_cast hd)
  have h1 : ∑ k ∈ range m, ((d : ℝ)⁻¹) ^ k * ((L + k : ℕ) : ℝ) ≤
      ∑ k ∈ range m, ((2 : ℝ)⁻¹) ^ k * ((L : ℝ) + (k : ℝ)) := by
    refine Finset.sum_le_sum fun k _ => ?_
    push_cast
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (inv_nonneg.2 (Nat.cast_nonneg _)) hd2 k) (by positivity)
  have h2 : ∑ k ∈ range m, ((2 : ℝ)⁻¹) ^ k * ((L : ℝ) + (k : ℝ)) =
      (L : ℝ) * (∑ k ∈ range m, ((2 : ℝ)⁻¹) ^ k) +
        ∑ k ∈ range m, ((2 : ℝ)⁻¹) ^ k * (k : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [h2, sum_half_pow_le, sum_half_pow_mul_le] at h1
  have hnn1 : 0 ≤ (L : ℝ) * (2 * ((2 : ℝ)⁻¹) ^ m) := by positivity
  have hnn2 : 0 ≤ (2 * (m : ℝ) + 2) * ((2 : ℝ)⁻¹) ^ m := by positivity
  linarith

end helpers

/-! ## Target 1: `pc_zBat` (proved outright) -/

/-- **[PC-ZBAT]** `zBat` is a path cost (`proof/cuts.md:117`). -/
theorem pc_zBat {d : ℕ} (hd : 2 ≤ d) : PcZBatStmt d := by
  obtain ⟨Ch, hCh, hchg⟩ := SCCutsPre.p4_charge hd
  obtain ⟨K1, hK1, HzL⟩ := SCLarge.pc_zL hd
  obtain ⟨K2, hK2, HzTB2⟩ := SCTransportB.pc_zTB2 hd
  refine ⟨max K1 K2, le_trans hK1 (le_max_left _ _), fun Kth hKth c0 Cj hc0 => ?_⟩
  have h1 := HzL Kth ((le_max_left _ _).trans hKth) Ch
    (fun V _ _ G _ => SCCutsPre.cutCharge G d)
    (fun V _ _ G _ hdeg => (hchg V G hdeg).1)
    (fun V _ _ G _ hdeg => (hchg V G hdeg).2.1)
  have h2 := HzTB2 Kth ((le_max_right _ _).trans hKth) Ch c0 Cj hCh hc0
    (fun V _ _ G _ => SCCutsPre.cutCharge G d)
    (fun V _ _ G _ hdeg => (hchg V G hdeg).1)
    (fun V _ _ G _ hdeg => (hchg V G hdeg).2.1)
  exact SCTransport.isPathCost_add h1 h2

/-! ## Target 2: `ul_main` (unified §3.2 assembly over one law class, merge M-6) -/

/-- **[UL-MAIN]** Unified §3.2 assembly given (P12) and (P13) (`proof/cuts.md` §3.2, merge M-6). -/
theorem ul_main {d : ℕ} (hd : 2 ≤ d) (hP12 : SCBatches.P12BatStmt d)
    (hP13 : SCOverlap.P13OvStmt d) : ULMainStmt d := by
  intro lamLo Kth Cb δ mult Kb Ccut hlo hKth hCb hδ hKb
  obtain ⟨ρ_ov, hρ_ov, H_ov⟩ := hP13 lamLo hlo
  obtain ⟨ρ_h1, hρ_h1, H_h1⟩ := N.cut_h1_rep hd lamLo δ Ccut hlo hδ
  set b : ℝ := min ρ_ov ρ_h1 with hbdef
  have hb : 2 < b := lt_min hρ_ov hρ_h1
  have hb2 : 2 ≤ b := hb.le
  obtain ⟨CH, hCH, P, hPvalid, hP13for⟩ := H_ov b hb (min_le_left _ _)
  obtain ⟨Cl_int, Cc_int, hCc_int, H_h1_row⟩ := H_h1 b hb2 (min_le_right _ _)
  obtain ⟨c0s_12, hc0s_12, hc0s_12_le, H_12⟩ := hP12 lamLo Kth Cb mult hlo hKth hCb b CH hb hCH
  obtain ⟨c0s_13, hc0s_13, H_13⟩ := hP13for Kth Cb δ mult Kb Ccut hKth hCb hδ hKb
  set c0 : ℝ := min c0s_12 c0s_13 with hc0def
  have hc0 : 0 < c0 := lt_min hc0s_12 hc0s_13
  have hc0_12 : c0 ≤ c0s_12 := min_le_left _ _
  have hc0_13 : c0 ≤ c0s_13 := min_le_right _ _
  have hc0_le1 : c0 ≤ 1 := (hc0_12.trans hc0s_12_le).trans (by norm_num)
  obtain ⟨K0, H_12K⟩ := H_12 c0 hc0 hc0_12
  obtain ⟨R0s_12, H_12R⟩ := H_12K K0 le_rfl
  obtain ⟨R0s_13, H_13R⟩ := H_13 c0 hc0 hc0_13 K0
  set R0 : ℕ := max R0s_12 R0s_13 with hR0def
  obtain ⟨Cl_bat, Cj, Cc_bat, cL, CL, hCc_bat, hcL, hCL, H_12_use⟩ :=
    H_12R R0 (le_max_left _ _)
  obtain ⟨cX, CX, hcX, hCX, H_13_use⟩ := H_13R R0 (le_max_right _ _)
  obtain ⟨C_V, hC_V, H_sumV⟩ := N.sum_v_le_zbat hd Kth mult hKth
  obtain ⟨C_rx, hC_rx, H_rx⟩ := N.cut_bdry_rx_le hd Ccut
  obtain ⟨C₉, hC₉, H_p9⟩ := N.ul_p9_group hd lamLo Kth Kb Ccut mult hlo hKth hKb
  set cr : ℝ := min lamLo (lamc d)⁻¹ with hcrdef
  have hcr : 0 < cr := lt_min hlo (inv_pos.2 (lamc_pos hd))
  obtain ⟨C14, hC14, H_p14⟩ := SCCutsPre.p14 cr C₉ C_rx hcr hC₉ hC_rx
  obtain ⟨C15_bat, hC15_bat, H_p15_bat⟩ :=
    SCCutsPre.p15 hd b Cc_bat δ Kth Cl_bat mult hb hCc_bat hδ hKth
  obtain ⟨C15_int, hC15_int, H_p15_int⟩ :=
    SCCutsPre.p15 hd b Cc_int δ Kth Cl_int mult hb hCc_int hδ hKth
  set C15 : ℝ := 2 * (C15_bat + C15_int) * max C_V 1 with hC15def
  have hC15 : 0 ≤ C15 := by positivity
  obtain ⟨t_abs, C_abs, ht_abs, hC_abs, H_abs⟩ :=
    N.ul_absorb N.flip_cond_id cL CL cX (CX * C_V) C14 C15 hcL hCL hcX
      (mul_nonneg hCX hC_V) hC14 hC15
  obtain ⟨N0, hN0_cut, hN0_del⟩ : ∃ N0 : ℕ, Ccut + 4 ≤ N0 ∧ ⌈1 / δ⌉₊ ≤ N0 :=
    ⟨max (Ccut + 4) ⌈1 / δ⌉₊, le_max_left _ _, le_max_right _ _⟩
  refine ⟨c0, Cj, t_abs, C_abs + t_abs * (d : ℝ) ^ N0 * C_V, hc0, ht_abs, by positivity, ?_⟩
  intro V _ _ G _ hdeg Pth lam O W Gm ι _ _ a x pre n Vi T hUL
  have hlam0 : ∀ v, 0 ≤ lam v := fun v => by
    rcases hUL.bat.lam_ok v with h0 | ⟨h1, _⟩
    · rw [h0]
    · linarith
  have ⟨hμ, hμ1⟩ := SCProb.hcMu_prob G lam hlam0
  set B : ℝ := SCBatches.zBat G d Kth c0 Cj Pth + ∑ z, W z with hBdef
  have hW0 : 0 ≤ ∑ z, W z := Finset.sum_nonneg fun z _ => hUL.bat.W_nn z
  have hB0 : 0 ≤ B := add_nonneg (zBat_bounds hd G hdeg Kth c0 Cj Pth).1 hW0
  obtain ⟨hsumVA, hsumVi⟩ :=
    H_sumV V G hdeg Pth W hUL.bat.W_nn c0 Cj ι x hUL.bat.root_A hUL.bat.mult_le
  -- Split rows into bounded depth `I_lo` (`n i < N0`) and large depth `I_hi` (`N0 ≤ n i`).
  set I_lo : Finset ι := univ.filter (fun i => n i < N0) with hIlo
  set I_hi : Finset ι := univ.filter (fun i => N0 ≤ n i) with hIhi
  have hsplit_M : ∀ σ : V → Bool,
      ∑ i, SCCutsPre.Mrow (SCProb.hcMu G lam) (a i) (x i) (T i) σ ^ 2 =
        (∑ i ∈ I_lo, SCCutsPre.Mrow (SCProb.hcMu G lam) (a i) (x i) (T i) σ ^ 2) +
        ∑ i : ↥I_hi, SCCutsPre.Mrow (SCProb.hcMu G lam) (a i.1) (x i.1) (T i.1) σ ^ 2 := by
    intro σ
    rw [Finset.sum_coe_sort I_hi (fun i =>
      SCCutsPre.Mrow (SCProb.hcMu G lam) (a i) (x i) (T i) σ ^ 2)]
    have := Finset.sum_filter_add_sum_filter_not (univ : Finset ι) (fun i => n i < N0)
      (fun i => SCCutsPre.Mrow (SCProb.hcMu G lam) (a i) (x i) (T i) σ ^ 2)
    rw [← this]
    congr 1
    refine Finset.sum_congr (by ext i; simp [I_hi, not_lt]) fun _ _ => rfl
  -- Deterministic bound on `I_lo`
  have hIlo_bd : ∀ σ : V → Bool,
      ∑ i ∈ I_lo, SCCutsPre.Mrow (SCProb.hcMu G lam) (a i) (x i) (T i) σ ^ 2 ≤
        (d : ℝ) ^ N0 * C_V * B := by
    intro σ
    have hpt : ∀ i ∈ I_lo,
        SCCutsPre.Mrow (SCProb.hcMu G lam) (a i) (x i) (T i) σ ^ 2 ≤
          (d : ℝ) ^ N0 * SCCutsPre.Vc G d W (x i) := by
      intro i hi
      have hlt : n i < N0 := (Finset.mem_filter.1 hi).2
      have htr := hUL.trow i
      have hM1 : SCCutsPre.Mrow (SCProb.hcMu G lam) (a i) (x i) (T i) σ ^ 2 ≤ 1 := by
        rw [sq_le_one_iff_abs_le_one]
        exact abs_Mrow_le_one G hlam0 (hUL.bat.row i).dart (T i) σ
      have hinv : ((d : ℝ)⁻¹) ^ N0 ≤ SCCutsPre.Vc G d W (x i) := by
        have h1 : ((d : ℝ)⁻¹) ^ (n i) ≤ Vi i := by
          rw [htr.n_eq]; exact SCCutsPre.inv_pow_rIdx_le hd htr.vi_pos
        have hdi1 : (d : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ d))
        have h2 : ((d : ℝ)⁻¹) ^ N0 ≤ ((d : ℝ)⁻¹) ^ (n i) :=
          pow_le_pow_of_le_one (inv_nonneg.2 (Nat.cast_nonneg _)) hdi1 hlt.le
        exact (h2.trans h1).trans htr.vi_le
      have hdN : 0 < (d : ℝ) ^ N0 := by positivity
      have h1_le : 1 ≤ (d : ℝ) ^ N0 * SCCutsPre.Vc G d W (x i) := by
        have := mul_le_mul_of_nonneg_left hinv hdN.le
        rw [inv_pow, mul_inv_cancel₀ hdN.ne'] at this
        exact this
      exact hM1.trans h1_le
    calc ∑ i ∈ I_lo, SCCutsPre.Mrow (SCProb.hcMu G lam) (a i) (x i) (T i) σ ^ 2
        ≤ ∑ i ∈ I_lo, (d : ℝ) ^ N0 * SCCutsPre.Vc G d W (x i) := Finset.sum_le_sum hpt
      _ = (d : ℝ) ^ N0 * ∑ i ∈ I_lo, SCCutsPre.Vc G d W (x i) := by rw [← Finset.mul_sum]
      _ ≤ (d : ℝ) ^ N0 * ∑ i, SCCutsPre.Vc G d W (x i) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun i _ _ => (SCCutsPre.Vc_pos hd V G hdeg W hUL.bat.W_nn (x i)).le
      _ ≤ (d : ℝ) ^ N0 * (C_V * B) := mul_le_mul_of_nonneg_left hsumVi (by positivity)
      _ = (d : ℝ) ^ N0 * C_V * B := by ring
  -- Subtype data on `ι' = ↥I_hi`
  let ι' := ↥I_hi
  let a' : ι' → V := fun i => a i.1
  let x' : ι' → V := fun i => x i.1
  let pre' : ι' → Option V := fun i => pre i.1
  let n' : ι' → ℕ := fun i => n i.1
  let Vi' : ι' → ℝ := fun i => Vi i.1
  let T' : ι' → SCCutsPre.Cut V d := fun i => T i.1
  have hmult' : ∀ z, (univ.filter (fun i : ι' => x' i = z)).card ≤ mult := fun z => by
    have hinj : ((univ.filter (fun i : ι' => x' i = z)).image Subtype.val).card ≤
        (univ.filter (fun i : ι => x i = z)).card :=
      Finset.card_le_card fun j hj => by
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hj
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hi).2⟩
    rw [Finset.card_image_of_injective _ Subtype.val_injective] at hinj
    exact hinj.trans (hUL.bat.mult_le z)
  have hBat' : SCBatches.BatSet G d lamLo Cb lam O W (SCTransport.setA G Pth) mult a' x' :=
    { lam_ok := hUL.bat.lam_ok
      crit := hUL.bat.crit
      W_nn := hUL.bat.W_nn
      row := fun i => hUL.bat.row i.1
      root_A := fun i => hUL.bat.root_A i.1
      mult_le := hmult' }
  have hrx_le' : ∀ i : ι', SCCutsPre.rx G d W (x' i) ≤ n' i := fun i => by
    have htr := hUL.trow i.1
    rw [show n' i = SCTransport.rIdx d (Vi' i) from htr.n_eq]
    exact rx_le_of_vi_le hd G W (x' i) htr.vi_pos htr.vi_le
  have hret_Rsc' : ∀ i : ι',
      x' i ∉ SCTransport.Hset G d Kth (1 / (SCBatches.Rsc G d c0 W (x' i) : ℝ))
        (SCTransport.setA G Pth) := fun i =>
    N.ret_rsc_of_dy hd V G hdeg Kth c0 (SCTransport.setA G Pth) W (x' i) (n' i)
      hc0 hc0_le1 hUL.bat.W_nn (hrx_le' i) (hUL.ret i.1)
  obtain ⟨sl⟩ := Walks.exists_slotLabel G d hdeg
  obtain ⟨hP12form_bat, hOmit_bat, hL_mgf⟩ :=
    H_12_use V G hdeg sl P hPvalid Pth lam O W ι' a' x' hBat' hret_Rsc'
  have hX_mgf_raw :=
    H_13_use V G hdeg sl Pth lam O W Gm ι' a' x' pre' n' Vi' T' hBat' hret_Rsc'
      (fun i => hUL.trow i.1) (fun i => hUL.pre_vac i.1) (fun i => hUL.full_O i.1)
  have hsumVi' : ∑ i : ι', SCCutsPre.Vc G d W (x' i) ≤ C_V * B := by
    have hle : ∑ i : ι', SCCutsPre.Vc G d W (x' i) ≤ ∑ i : ι, SCCutsPre.Vc G d W (x i) := by
      have heq : ∑ i : ι', SCCutsPre.Vc G d W (x' i) =
          ∑ i ∈ I_hi, SCCutsPre.Vc G d W (x i) :=
        Finset.sum_coe_sort I_hi (fun i => SCCutsPre.Vc G d W (x i))
      rw [heq]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun i _ _ => (SCCutsPre.Vc_pos hd V G hdeg W hUL.bat.W_nn (x i)).le
    exact hle.trans hsumVi
  have hX_mgf : SCPositive.logMGF (SCProb.hcMu G lam)
      (fun σ => cX * SCOverlap.Xsum G d sl P lam c0 K0 R0 W O a' x' T' σ) ≤ (CX * C_V) * B :=
    hX_mgf_raw.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hsumVi' hCX)
  -- Interior (H1) coefficients for each `i : ι'`
  have hInt_ex : ∀ i : ι', ∃ cInt : List V → (V → Bool) → ℝ,
      (∀ σ : V → Bool, 0 < SCProb.hcMu G lam σ →
        SCCutsPre.Yrow (SCProb.hcMu G lam) (a' i) (x' i) σ -
          SCCutsPre.Mrow (SCProb.hcMu G lam) (a' i) (x' i) (T' i) σ =
          ∑ γ ∈ Walks.pfrom G (x' i), cInt γ σ *
            SCProb.hbRes (SCProb.hcMu G lam) (γ.getLastD (x' i)) σ) ∧
      (∀ (γ : List V) (σ : V → Bool),
        0 < SCProb.hcMu G lam (Function.update σ (γ.getLastD (x' i)) true) →
        0 < SCProb.hcMu G lam (Function.update σ (γ.getLastD (x' i)) false) →
        cInt γ (Function.update σ (γ.getLastD (x' i)) true) =
          cInt γ (Function.update σ (γ.getLastD (x' i)) false)) ∧
      (∀ (γ : List V) (σ : V → Bool), cInt γ σ ≠ 0 →
        γ.getLastD (x' i) ∉ SCCutsPre.bdry d (T' i)) ∧
      (∀ σ : V → Bool, 0 < SCProb.hcMu G lam σ →
        SCCutsPre.P12Form G d b Cc_int Cl_int (fun _ : Unit => x' i)
          (fun _ => SCCutsPre.rx G d W (x' i)) (fun _ γ => cInt γ σ)) := by
    intro i
    have htr := hUL.trow i.1
    have hni : max (Ccut + 4) ⌈1 / δ⌉₊ ≤ n' i :=
      (max_le hN0_cut hN0_del).trans (Finset.mem_filter.1 i.2).2
    exact H_h1_row V G hdeg lam W hlam0 hUL.bat.W_nn (a' i) (x' i) (pre' i) (n' i) (Vi' i) (T' i)
      (hUL.bat.row i.1).dart htr.adm.cut htr.adm.depth htr.adm.mass htr.pre_ok htr.n_eq
      htr.vi_pos htr.vi_le htr.comp hni (hUL.lam_int i.1) (hUL.pre_vac i.1)
  choose cInt hcInt_rep hcInt_omit hcInt_supp hcInt_form using hInt_ex
  -- Combined site coefficients `Cf i z σ = Σ_{γ→z} rowCoef - Σ_{γ→z} cInt`
  let Cf : ι' → V → (V → Bool) → ℝ := fun i z σ =>
    (∑ γ ∈ (Walks.pfrom G (x' i)).filter (fun γ => γ.getLastD (x' i) = z),
        SCBatches.rowCoef G d sl P lam c0 K0 R0 W O (a' i) (x' i) γ σ) -
      ∑ γ ∈ (Walks.pfrom G (x' i)).filter (fun γ => γ.getLastD (x' i) = z), cInt i γ σ
  -- Check representation `M = L + Σ_z Cf * hbRes`
  have hrep : ∀ i : ι', ∀ σ : V → Bool, 0 < SCProb.hcMu G lam σ →
      SCCutsPre.Mrow (SCProb.hcMu G lam) (a' i) (x' i) (T' i) σ =
        SCBatches.Lrow G d sl P lam c0 K0 R0 W O (a' i) (x' i) σ +
          ∑ z, Cf i z σ * SCProb.hbRes (SCProb.hcMu G lam) z σ := by
    intro i σ hσ
    have h1 := hcInt_rep i σ hσ
    have hfib : ∀ f : List V → ℝ,
        ∑ z : V, (∑ γ ∈ (Walks.pfrom G (x' i)).filter (fun γ => γ.getLastD (x' i) = z), f γ) *
          SCProb.hbRes (SCProb.hcMu G lam) z σ =
        ∑ γ ∈ Walks.pfrom G (x' i), f γ * SCProb.hbRes (SCProb.hcMu G lam) (γ.getLastD (x' i)) σ := by
      intro f
      have e : ∀ z : V,
          (∑ γ ∈ (Walks.pfrom G (x' i)).filter (fun γ => γ.getLastD (x' i) = z), f γ) *
            SCProb.hbRes (SCProb.hcMu G lam) z σ =
          ∑ γ ∈ (Walks.pfrom G (x' i)).filter (fun γ => γ.getLastD (x' i) = z),
            f γ * SCProb.hbRes (SCProb.hcMu G lam) (γ.getLastD (x' i)) σ := fun z => by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun γ hγ => by rw [(Finset.mem_filter.1 hγ).2]
      simp_rw [e]
      exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
    have hsum_Cf : ∑ z, Cf i z σ * SCProb.hbRes (SCProb.hcMu G lam) z σ =
        (∑ γ ∈ Walks.pfrom G (x' i),
            SCBatches.rowCoef G d sl P lam c0 K0 R0 W O (a' i) (x' i) γ σ *
              SCProb.hbRes (SCProb.hcMu G lam) (γ.getLastD (x' i)) σ) -
          ∑ γ ∈ Walks.pfrom G (x' i),
            cInt i γ σ * SCProb.hbRes (SCProb.hcMu G lam) (γ.getLastD (x' i)) σ := by
      simp only [Cf, sub_mul, Finset.sum_sub_distrib, hfib]
    rw [hsum_Cf]
    unfold SCBatches.Lrow
    linarith only [h1]
  -- Check omission on feasible flips
  have homit : ∀ i : ι', ∀ (z : V) (σ : V → Bool),
      0 < SCProb.hcMu G lam (Function.update σ z true) →
      0 < SCProb.hcMu G lam (Function.update σ z false) →
      Cf i z (Function.update σ z true) = Cf i z (Function.update σ z false) := by
    intro i z σ ht hf
    refine congrArg₂ (· - ·) ?_ ?_
    · refine Finset.sum_congr rfl fun γ hγ => ?_
      have hlast : γ.getLastD (x' i) = z := (Finset.mem_filter.1 hγ).2
      subst hlast
      exact hOmit_bat i γ σ ht
    · refine Finset.sum_congr rfl fun γ hγ => ?_
      have hlast : γ.getLastD (x' i) = z := (Finset.mem_filter.1 hγ).2
      subst hlast
      exact hcInt_omit i γ σ ht hf
  -- Check overlap domination `Σ_{i,z} |Cf| |Δ M| ≤ Xsum`
  have hXdom : ∀ σ : V → Bool, 0 < SCProb.hcMu G lam σ →
      ∑ i : ι', ∑ z : V, |Cf i z σ| *
        |SCCutsPre.flipDiff (SCProb.hcMu G lam)
          (SCCutsPre.Mrow (SCProb.hcMu G lam) (a' i) (x' i) (T' i)) z σ| ≤
        SCOverlap.Xsum G d sl P lam c0 K0 R0 W O a' x' T' σ := by
    intro σ _
    unfold SCOverlap.Xsum
    refine Finset.sum_le_sum fun i _ => ?_
    have hfib :
        ∑ γ ∈ Walks.pfrom G (x' i),
          |SCBatches.rowCoef G d sl P lam c0 K0 R0 W O (a' i) (x' i) γ σ| *
            |SCCutsPre.flipDiff (SCProb.hcMu G lam)
              (SCCutsPre.Mrow (SCProb.hcMu G lam) (a' i) (x' i) (T' i)) (γ.getLastD (x' i)) σ| =
        ∑ z : V, ∑ γ ∈ (Walks.pfrom G (x' i)).filter (fun γ => γ.getLastD (x' i) = z),
          |SCBatches.rowCoef G d sl P lam c0 K0 R0 W O (a' i) (x' i) γ σ| *
            |SCCutsPre.flipDiff (SCProb.hcMu G lam)
              (SCCutsPre.Mrow (SCProb.hcMu G lam) (a' i) (x' i) (T' i)) z σ| := by
      rw [← Finset.sum_fiberwise_of_maps_to (s := Walks.pfrom G (x' i)) (t := univ)
        (g := fun γ => γ.getLastD (x' i)) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun γ hγ => ?_
      rw [(Finset.mem_filter.1 hγ).2]
    rw [hfib]
    refine Finset.sum_le_sum fun z _ => ?_
    by_cases hzb : z ∈ SCCutsPre.bdry d (T' i)
    · have hcInt0 :
          ∑ γ ∈ (Walks.pfrom G (x' i)).filter (fun γ => γ.getLastD (x' i) = z), cInt i γ σ = 0 := by
        refine Finset.sum_eq_zero fun γ hγ => ?_
        by_contra hne
        have hnot := hcInt_supp i γ σ hne
        rw [(Finset.mem_filter.1 hγ).2] at hnot
        exact hnot hzb
      have hCf_eq : Cf i z σ =
          ∑ γ ∈ (Walks.pfrom G (x' i)).filter (fun γ => γ.getLastD (x' i) = z),
            SCBatches.rowCoef G d sl P lam c0 K0 R0 W O (a' i) (x' i) γ σ := by
        dsimp only [Cf]
        rw [hcInt0, sub_zero]
      rw [hCf_eq, ← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _)
    · rw [flipDiff_Mrow_eq_zero_of_notMem_bdry _ _ _ _ hzb σ, abs_zero, mul_zero]
      exact Finset.sum_nonneg fun _ _ => by simp
  -- Check (P14) on `ι'`
  have hP14_use : ∀ s : ℝ, 0 ≤ s →
      ∑ σ, SCProb.tilt (SCProb.hcMu G lam)
          (fun τ => s * ∑ i : ι', SCCutsPre.Mrow (SCProb.hcMu G lam) (a' i) (x' i) (T' i) τ ^ 2) σ *
          ∑ z, (1 + (SCCutsPre.rx G d W z : ℝ)) *
            SCCutsPre.flipDiff (SCProb.hcMu G lam)
              (fun τ => s * ∑ i : ι', SCCutsPre.Mrow (SCProb.hcMu G lam) (a' i) (x' i) (T' i) τ ^ 2)
              z σ ^ 2 ≤
        C14 * s ^ 2 * ∑ σ, SCProb.tilt (SCProb.hcMu G lam)
          (fun τ => s * ∑ i : ι', SCCutsPre.Mrow (SCProb.hcMu G lam) (a' i) (x' i) (T' i) τ ^ 2) σ *
          ∑ i : ι', SCCutsPre.Mrow (SCProb.hcMu G lam) (a' i) (x' i) (T' i) σ ^ 2 := by
    have hfr := N.flip_ratio_lamOK hd lamLo hlo V G lam hUL.bat.lam_ok
    have hsupp : ∀ (σ : V → Bool) (i : ι') (z : V),
        SCCutsPre.flipDiff (SCProb.hcMu G lam)
          (SCCutsPre.Mrow (SCProb.hcMu G lam) (a' i) (x' i) (T' i)) z σ ≠ 0 →
        1 + (SCCutsPre.rx G d W z : ℝ) ≤ C_rx * (2 : ℝ) ^ Nat.log 2 (n' i) := fun σ i z hne =>
      H_rx V G hdeg W hUL.bat.W_nn (a' i) (x' i) (pre' i) (n' i) (Vi' i) (T' i)
        (hUL.trow i.1).adm.cut (hUL.trow i.1).adm.depth (hUL.trow i.1).vi_pos
        (hUL.trow i.1).vi_le (hUL.trow i.1).n_eq (SCProb.hcMu G lam) σ z hne
    have hgrp := H_p9 V G hdeg (SCTransport.setA G Pth) lam Gm ι' a' x' pre' n' Vi' T'
      hUL.bat.lam_ok (fun i => (hUL.bat.row i.1).dart) (fun i => hUL.bat.root_A i.1) hmult'
      (fun i => (hUL.trow i.1).adm) (fun i => (hUL.trow i.1).pre_ok) (fun i => (hUL.trow i.1).n_eq)
      (fun i => ⟨(hUL.trow i.1).vi_pos, (hUL.trow i.1).vi_le.trans (min_le_left _ _)⟩)
      (fun i => hN0_cut.trans (Finset.mem_filter.1 i.2).2)
      (fun i => hUL.lam_int i.1) (fun i => hUL.pre_vac i.1) (fun i => hUL.ret i.1)
    exact H_p14 V (SCProb.hcMu G lam) hμ hμ1 hfr ι'
      (fun i => SCCutsPre.Mrow (SCProb.hcMu G lam) (a' i) (x' i) (T' i))
      (fun i => Nat.log 2 (n' i)) (fun z => 1 + (SCCutsPre.rx G d W z : ℝ))
      (fun z => by positivity) hsupp hgrp
  -- Check (P15) on `ι'`
  have hP15_use : ∀ σ : V → Bool, 0 < SCProb.hcMu G lam σ → ∀ f : V → ℝ,
      (∀ z, 0 ≤ f z ∧ f z ≤ 1) →
      ∑ i : ι', (∑ z, |Cf i z σ| * f z) ^ 2 ≤
        C15 * (B + ∑ z, (1 + (SCCutsPre.rx G d W z : ℝ)) * f z ^ 2) := by
    intro σ hσ f hf
    have hP12_int : SCCutsPre.P12Form G d b Cc_int Cl_int x'
        (fun i => SCCutsPre.rx G d W (x' i)) (fun i γ => cInt i γ σ) :=
      fun i => hcInt_form i σ hσ ()
    have h15b := H_p15_bat V G hdeg Pth W hUL.bat.W_nn ι' x' n'
      (fun i γ => SCBatches.rowCoef G d sl P lam c0 K0 R0 W O (a' i) (x' i) γ σ)
      (fun i => hUL.bat.root_A i.1) hmult' (hP12form_bat σ hσ)
      (fun i => (hUL.trow i.1).comp) hrx_le' (fun i => hUL.ret i.1) f hf
    have h15i := H_p15_int V G hdeg Pth W hUL.bat.W_nn ι' x' n'
      (fun i γ => cInt i γ σ) (fun i => hUL.bat.root_A i.1) hmult' hP12_int
      (fun i => (hUL.trow i.1).comp) hrx_le' (fun i => hUL.ret i.1) f hf
    have hrow_le : ∀ i : ι',
        (∑ z, |Cf i z σ| * f z) ^ 2 ≤
          2 * (∑ γ ∈ Walks.pfrom G (x' i),
              |SCBatches.rowCoef G d sl P lam c0 K0 R0 W O (a' i) (x' i) γ σ| *
                f (γ.getLastD (x' i))) ^ 2 +
          2 * (∑ γ ∈ Walks.pfrom G (x' i), |cInt i γ σ| * f (γ.getLastD (x' i))) ^ 2 := by
      intro i
      have hfib_abs : ∀ g : List V → ℝ,
          ∑ z : V, (∑ γ ∈ (Walks.pfrom G (x' i)).filter (fun γ => γ.getLastD (x' i) = z), |g γ|) * f z =
          ∑ γ ∈ Walks.pfrom G (x' i), |g γ| * f (γ.getLastD (x' i)) := by
        intro g
        have e : ∀ z : V,
            (∑ γ ∈ (Walks.pfrom G (x' i)).filter (fun γ => γ.getLastD (x' i) = z), |g γ|) * f z =
            ∑ γ ∈ (Walks.pfrom G (x' i)).filter (fun γ => γ.getLastD (x' i) = z),
              |g γ| * f (γ.getLastD (x' i)) := fun z => by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun γ hγ => by rw [(Finset.mem_filter.1 hγ).2]
        simp_rw [e]
        exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
      have htri : ∑ z, |Cf i z σ| * f z ≤
          (∑ γ ∈ Walks.pfrom G (x' i),
              |SCBatches.rowCoef G d sl P lam c0 K0 R0 W O (a' i) (x' i) γ σ| *
                f (γ.getLastD (x' i))) +
          ∑ γ ∈ Walks.pfrom G (x' i), |cInt i γ σ| * f (γ.getLastD (x' i)) := by
        rw [← hfib_abs, ← hfib_abs, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun z _ => ?_
        rw [← add_mul]
        refine mul_le_mul_of_nonneg_right ?_ (hf z).1
        refine (abs_sub _ _).trans (add_le_add (Finset.abs_sum_le_sum_abs _ _)
          (Finset.abs_sum_le_sum_abs _ _))
      have hnn : 0 ≤ ∑ z, |Cf i z σ| * f z :=
        Finset.sum_nonneg fun z _ => mul_nonneg (abs_nonneg _) (hf z).1
      set u := ∑ γ ∈ Walks.pfrom G (x' i),
        |SCBatches.rowCoef G d sl P lam c0 K0 R0 W O (a' i) (x' i) γ σ| * f (γ.getLastD (x' i))
      set v := ∑ γ ∈ Walks.pfrom G (x' i), |cInt i γ σ| * f (γ.getLastD (x' i))
      have hsq : (∑ z, |Cf i z σ| * f z) ^ 2 ≤ (u + v) ^ 2 :=
        pow_le_pow_left₀ hnn htri 2
      have h2uv : (u + v) ^ 2 ≤ 2 * u ^ 2 + 2 * v ^ 2 := by
        have h := sq_nonneg (u - v)
        linarith only [h]
      exact hsq.trans h2uv
    have hsum_le := Finset.sum_le_sum fun i (_ : i ∈ univ) => hrow_le i
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum_le
    set R := ∑ z, (1 + (SCCutsPre.rx G d W z : ℝ)) * f z ^ 2
    have hR0 : 0 ≤ R := Finset.sum_nonneg fun z _ => mul_nonneg (by positivity) (sq_nonneg _)
    have hBR : (∑ z ∈ SCTransport.setA G Pth, SCCutsPre.Vc G d W z) + R ≤
        max C_V 1 * (B + R) := by
      have h1 : C_V * B ≤ max C_V 1 * B := mul_le_mul_of_nonneg_right (le_max_left _ _) hB0
      have h2 : R ≤ max C_V 1 * R := le_mul_of_one_le_left hR0 (le_max_right C_V 1)
      rw [mul_add]
      exact add_le_add (hsumVA.trans h1) h2
    calc ∑ i : ι', (∑ z, |Cf i z σ| * f z) ^ 2
        ≤ 2 * (C15_bat * ((∑ z ∈ SCTransport.setA G Pth, SCCutsPre.Vc G d W z) + R)) +
          2 * (C15_int * ((∑ z ∈ SCTransport.setA G Pth, SCCutsPre.Vc G d W z) + R)) :=
          hsum_le.trans (add_le_add (mul_le_mul_of_nonneg_left h15b (by positivity))
            (mul_le_mul_of_nonneg_left h15i (by positivity)))
      _ = 2 * (C15_bat + C15_int) * ((∑ z ∈ SCTransport.setA G Pth, SCCutsPre.Vc G d W z) + R) := by
          ring
      _ ≤ 2 * (C15_bat + C15_int) * (max C_V 1 * (B + R)) :=
          mul_le_mul_of_nonneg_left hBR (by positivity)
      _ = C15 * (B + R) := by simp only [hC15def]; ring
  -- Apply `ul_absorb` to `I_hi`
  have hIhi_mgf := H_abs V (SCProb.hcMu G lam) hμ hμ1 ι'
    (fun i => SCCutsPre.Mrow (SCProb.hcMu G lam) (a' i) (x' i) (T' i))
    (fun i => SCBatches.Lrow G d sl P lam c0 K0 R0 W O (a' i) (x' i))
    Cf (fun z => 1 + (SCCutsPre.rx G d W z : ℝ))
    (SCOverlap.Xsum G d sl P lam c0 K0 R0 W O a' x' T') B
    (fun z => by positivity) hB0 hrep homit hXdom hL_mgf hX_mgf hP14_use hP15_use
  -- Combine `I_lo` and `I_hi`
  have hcomb : SCPositive.logMGF (SCProb.hcMu G lam)
      (fun σ => t_abs * ∑ i, SCCutsPre.Mrow (SCProb.hcMu G lam) (a i) (x i) (T i) σ ^ 2) ≤
      SCPositive.logMGF (SCProb.hcMu G lam)
        (fun σ => (t_abs * (d : ℝ) ^ N0 * C_V * B) +
          t_abs * ∑ i : ι', SCCutsPre.Mrow (SCProb.hcMu G lam) (a' i) (x' i) (T' i) σ ^ 2) := by
    refine logMGF_mono_supp hμ hμ1 fun σ _ => ?_
    rw [hsplit_M σ, mul_add]
    have h := mul_le_mul_of_nonneg_left (hIlo_bd σ) ht_abs.le
    linarith only [h]
  rw [logMGF_add_const hμ hμ1] at hcomb
  linarith only [hcomb, hIhi_mgf]

/-! ## Target 3: `disc_p2` (unretained rows of `(P2)`) -/

/-- **[DISC-P2]** Deterministic bound for unretained `(P2)` rows (`proof/cuts.md:89`). -/
theorem disc_p2 {d : ℕ} (hd : 2 ≤ d) : DiscP2Stmt d :=
  N.disc_p2 hd

/-! ## Target 4: `comp_p2` (comparable retained rows of `(P2)`, export to `CUTS-P2`) -/

/-- **[COMP-P2]** `(P2)` on retained comparable rows (`proof/cuts.md:20,117-156`). -/
theorem comp_p2 {d : ℕ} (hd : 2 ≤ d) (hP12 : SCBatches.P12BatStmt d)
    (hP13 : SCOverlap.P13OvStmt d) : CompP2Stmt d := by
  intro δ hδ K C m Kt hKt
  by_cases hK0 : K = 0
  · subst hK0
    refine ⟨1 / 2, 0, 1, 0, by norm_num, one_pos, le_rfl, ?_⟩
    intro V _ _ G _ hdeg Pth ι _ _ a x Vi T _ _ _ _ _ hadm
    have hempty : compSetP2 G d Kt δ (SCTransport.setA G Pth) x Vi = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro i _
      exact not_isBal_zero hd (hadm i).cut (hadm i).bal
    have hμ_prob := SCProb.hcMu_prob G (fun _ => lamc d) (fun _ => (lamc_pos hd).le)
    simp only [hempty, Finset.sum_empty, mul_zero, zero_mul]
    unfold SCPositive.logMGF SCCutsPre.muC
    simp [Real.exp_zero, hμ_prob.2]
  · have hK1 : 1 ≤ K := Nat.one_le_iff_ne_zero.2 hK0
    obtain ⟨C6, hC6, H6⟩ := SCCutsPre.p6 hd
    obtain ⟨c0, Cj, c, C', hc0, hc, hC', Hul⟩ :=
      ul_main hd hP12 hP13 (lamc d) Kt C6 δ m K C (lamc_pos hd) (by linarith) hC6 hδ hK1
    refine ⟨c0, Cj, c, C', hc0, hc, hC', ?_⟩
    intro V _ _ G _ hdeg Pth ι _ _ a x Vi T hadj hroot hmult hv0 hle1 hadm
    classical
    obtain ⟨Ch, -, hchg⟩ := SCCutsPre.p4_charge hd
    have hcc0 : ∀ v, 0 ≤ SCCutsPre.cutCharge G d v := fun v => (hchg V G hdeg).1 v |>.1
    have hVi_pos : ∀ i, 0 < Vi i := fun i =>
      lt_of_lt_of_le (SCCutsPre.V0c_pos hd V G hdeg (x i)) (hv0 i)
    have hW_nn : ∀ z, 0 ≤ rowW x Vi z := fun z =>
      Finset.sum_nonneg fun i _ => (hVi_pos i).le
    set J := compSetP2 G d Kt δ (SCTransport.setA G Pth) x Vi with hJdef
    let ι' := ↥J
    have hmult' : ∀ z, (univ.filter (fun i : ι' => x i.1 = z)).card ≤ m := fun z => by
      have hinj : ((univ.filter (fun i : ι' => x i.1 = z)).image Subtype.val).card ≤
          (univ.filter (fun i : ι => x i = z)).card :=
        Finset.card_le_card fun j hj => by
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hj
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hi).2⟩
      rw [Finset.card_image_of_injective _ Subtype.val_injective] at hinj
      exact hinj.trans (hmult z)
    have hV0_le_Vc : ∀ z, SCCutsPre.V0c G d z ≤ SCCutsPre.Vc G d (rowW x Vi) z := by
      obtain ⟨CV, _, Hv⟩ := SCTransport.v_bundle hd Ch
      have hVb := Hv V G hdeg (SCCutsPre.cutCharge G d) (hchg V G hdeg).1 (hchg V G hdeg).2.1
        (rowW x Vi) hW_nn
      exact fun z => (hVb.1 z).2.2
    have hUL : ULSet G d (lamc d) Kt C6 δ m K C Pth (fun _ => lamc d) ∅ (rowW x Vi) G
        (fun i : ι' => a i.1) (fun i : ι' => x i.1) (fun _ : ι' => none)
        (fun i : ι' => SCTransport.rIdx d (Vi i.1)) (fun i : ι' => Vi i.1) (fun i : ι' => T i.1) :=
      { bat :=
          { lam_ok := fun _ => Or.inr ⟨le_rfl, le_rfl⟩
            crit := fun _ _ => rfl
            W_nn := hW_nn
            row := fun i =>
              { lam_ok := fun _ => Or.inr ⟨le_rfl, le_rfl⟩
                crit := fun _ _ => rfl
                W_nn := hW_nn
                dart := hadj i.1
                bplus := fun J' =>
                  ((H6 V G hdeg).2.1 (a i.1) (x i.1) J' (hadj i.1)).trans
                    (mul_le_mul_of_nonneg_left (hV0_le_Vc (x i.1)) (by positivity)) }
            root_A := fun i => hroot i.1
            mult_le := hmult' }
        trow := fun i =>
          { adm := hadm i.1
            pre_ok := Or.inl rfl
            n_eq := rfl
            vi_pos := hVi_pos i.1
            vi_le := vi_le_Vc_rowW G x Vi (fun j => (hVi_pos j).le) hle1 hcc0 i.1
            comp := (Finset.mem_filter.1 i.2).2.2
            gm_le := le_rfl
            gm_adj := fun _ _ h _ _ => h
            int_out := fun _ _ _ => Finset.notMem_empty _ }
        pre_vac := fun _ _ h => absurd h (by simp)
        full_O := fun _ _ => rfl
        lam_int := fun _ _ _ => ⟨le_rfl, le_rfl⟩
        ret := fun i => (Finset.mem_filter.1 i.2).2.1 }
    have hres := Hul V G hdeg Pth (fun _ => lamc d) ∅ (rowW x Vi) G ι'
      (fun i : ι' => a i.1) (fun i : ι' => x i.1) (fun _ : ι' => none)
      (fun i : ι' => SCTransport.rIdx d (Vi i.1)) (fun i : ι' => Vi i.1)
      (fun i : ι' => T i.1) hUL
    rw [sum_rowW] at hres
    refine le_trans (le_of_eq ?_) hres
    congr 1
    funext σ
    congr 1
    exact (Finset.sum_coe_sort J (fun i =>
      SCCutsPre.Mrow (SCCutsPre.muC G d) (a i) (x i) (T i) σ ^ 2)).symm

/-! ## Target 5: `p3_graph` (graph-level `(P3)` milestone) -/

/-- **[P3-GRAPH]** Graph-level `(P3)` milestone (`proof/cuts.md:22-28`). -/
theorem p3_graph {d : ℕ} (hd : 2 ≤ d) (hP12 : SCBatches.P12BatStmt d)
    (hP13 : SCOverlap.P13OvStmt d) : P3GraphStmt d := by
  intro lm L Kt hlm hKt
  set lamLo : ℝ := min lm (lamc d) with hlamLo
  have hlo : 0 < lamLo := lt_min hlm (lamc_pos hd)
  have hlo_le : lamLo ≤ lamc d := min_le_right _ _
  obtain ⟨C_ext, H_cext⟩ := SCCutsPre.cut_ext hd L
  obtain ⟨C5, hC5, H_p5⟩ := SCCutsPre.p5 hd L
  obtain ⟨C6, hC6, H_p6⟩ := SCCutsPre.p6 hd
  obtain ⟨C_bad, hC_bad, H_bad⟩ := N.p3_bad_roots hd (N.cut_condE_sep hd) lamLo L hlo
  obtain ⟨c0, Cj, c, C_ul, hc0, hc, hC_ul, H_ul⟩ :=
    ul_main hd hP12 hP13 lamLo Kt C6 1 1 4 C_ext hlo (by linarith) hC6 one_pos (by omega)
  refine ⟨c0, Cj, c, max (C_ul + c * C_bad) ((C_ul + c * C_bad) * C5), hc0, hc, by positivity, ?_⟩
  intro V _ _ G _ hdeg Pth hPsimp hPne par hpar lam hLamExt
  have hLamExt' : SCCutsPre.LamExt G d Pth lamLo lam :=
    ⟨hLamExt.1, fun v hv => by
      rcases hLamExt.2.1 v hv with h0 | ⟨h1, h2⟩
      · exact Or.inl h0
      · exact Or.inr ⟨(min_le_left _ _).trans h1, h2⟩,
     hLamExt.2.2⟩
  have hlam0 : ∀ v, 0 ≤ lam v := fun v => by
    by_cases hP : v ∈ Pth.toFinset
    · rw [hLamExt'.1 v hP]
    · by_cases hX : v ∈ SCCutsPre.exRoots G Pth
      · rcases hLamExt'.2.1 v hX with h0 | ⟨h1, _⟩
        · rw [h0]
        · linarith
      · rw [hLamExt'.2.2 v hP hX]; exact (lamc_pos hd).le
  have ⟨hμ, hμ1⟩ := SCProb.hcMu_prob G lam hlam0
  set H := Walks.exG G Pth.toFinset with hHdef
  set X := SCCutsPre.exRoots G Pth with hXdef
  set S := SCCutsPre.crowdSet H X par L with hSdef
  set W := SCCutsPre.Wext G d Pth par L with hWdef
  have hW_nn : ∀ z, 0 ≤ W z := fun z => by
    unfold W SCCutsPre.Wext
    split_ifs
    · exact add_nonneg
        (tsum_nonneg fun J => mul_nonneg (by positivity)
          (SCCutsPre.N.p6_ext_aux.bExt_nonneg (by omega : 1 ≤ d) hdeg Pth z (J + 1)))
        (SCCutsPre.N.p6_ext_aux.hitMass_nonneg d _ _ z)
    · exact le_rfl
  -- Split `X` into retained good roots `X_good` and bad/unretained roots `X_bad`
  classical
  let goodP : V → Prop := fun x =>
    0 < lam x ∧ (SCCutsPre.pivots G Pth x).card = 1 ∧ x ∉ S ∧
      SCCutsPre.Retained G d Kt (SCTransport.setA G Pth)
        (SCCutsPre.dyScale (SCCutsPre.rx G d W x)) x
  set X_good := X.filter goodP with hXgdef
  set X_bad := X.filter (fun x => ¬ goodP x) with hXbdef
  have hsplit_X : ∀ σ : V → Bool,
      ∑ i ∈ X, (SCCutsPre.condE (SCProb.hcMu G lam) S (SCCutsPre.occB i) σ -
          SCCutsPre.Ex (SCProb.hcMu G lam) (SCCutsPre.occB i)) ^ 2 =
        (∑ i ∈ X_bad, (SCCutsPre.condE (SCProb.hcMu G lam) S (SCCutsPre.occB i) σ -
            SCCutsPre.Ex (SCProb.hcMu G lam) (SCCutsPre.occB i)) ^ 2) +
        ∑ i : ↥X_good, (SCCutsPre.condE (SCProb.hcMu G lam) S (SCCutsPre.occB i.1) σ -
            SCCutsPre.Ex (SCProb.hcMu G lam) (SCCutsPre.occB i.1)) ^ 2 := by
    intro σ
    rw [Finset.sum_coe_sort X_good (fun i =>
      (SCCutsPre.condE (SCProb.hcMu G lam) S (SCCutsPre.occB i) σ -
        SCCutsPre.Ex (SCProb.hcMu G lam) (SCCutsPre.occB i)) ^ 2), add_comm]
    exact (Finset.sum_filter_add_sum_filter_not X goodP _).symm
  -- Deterministic bound on `X_bad` on the support `0 < hcMu G lam σ`
  have hbad_bd : ∀ σ : V → Bool, 0 < SCProb.hcMu G lam σ →
      ∑ i ∈ X_bad, (SCCutsPre.condE (SCProb.hcMu G lam) S (SCCutsPre.occB i) σ -
          SCCutsPre.Ex (SCProb.hcMu G lam) (SCCutsPre.occB i)) ^ 2 ≤
        C_bad * (SCBatches.zBat G d Kt c0 Cj Pth + ∑ z, W z) := by
    intro σ hσ
    have h1 := H_bad V G hdeg Pth hPsimp hPne par hpar Kt (by linarith) lam hLamExt' σ hσ
    have h2 := (zBat_bounds hd G hdeg Kt c0 Cj Pth).2
    have h3 : SCTransport.thetaDy G d Kt (SCTransport.setA G Pth) + ∑ z, W z ≤
        SCBatches.zBat G d Kt c0 Cj Pth + ∑ z, W z := by linarith
    exact h1.trans (mul_le_mul_of_nonneg_left h3 hC_bad)
  -- For each `i : ↥X_good`, extract its unique pivot `a i` and exterior cut `T i`
  have hpiv_ex : ∀ i : ↥X_good, ∃ a : V, SCCutsPre.pivots G Pth i.1 = {a} := fun i =>
    Finset.card_eq_one.1 (Finset.mem_filter.1 i.2).2.2.1
  choose a ha_eq using hpiv_ex
  have ha_mem : ∀ i : ↥X_good, a i ∈ Pth.toFinset ∧ G.Adj i.1 (a i) := fun i => by
    have : a i ∈ SCCutsPre.pivots G Pth i.1 := by rw [ha_eq i]; exact Finset.mem_singleton_self _
    exact Finset.mem_filter.1 this
  have hcut_ex : ∀ i : ↥X_good, ∃ T : SCCutsPre.Cut V d,
      SCCutsPre.IsAdmCut G d H 4 C_ext i.1 (some (a i)) (SCCutsPre.rx G d W i.1)
        (SCCutsPre.Vc G d W i.1) T ∧
      ∀ γ ∈ T.S, γ ≠ [] → T.lab γ ∉ Pth.toFinset ∪ X ∪ S := fun i =>
    H_cext V G hdeg Pth hPsimp hPne par hpar W hW_nn (fun _ => le_rfl) i.1 (a i)
      (Finset.mem_filter.1 i.2).1 (ha_eq i) (Finset.mem_filter.1 i.2).2.2.2.1
  choose T hT_adm hT_out using hcut_ex
  -- Build `ULSet` on `↥X_good`
  let ι' := ↥X_good
  have hLamOK : SCCutsPre.LamOK d lamLo lam := fun v => by
    by_cases hP : v ∈ Pth.toFinset
    · exact Or.inl (hLamExt'.1 v hP)
    · by_cases hX : v ∈ X
      · exact hLamExt'.2.1 v hX
      · rw [hLamExt'.2.2 v hP hX]; exact Or.inr ⟨hlo_le, le_rfl⟩
  have hcrit : ∀ v, v ∉ Pth.toFinset ∪ X → lam v = lamc d := fun v hv => by
    rw [Finset.mem_union, not_or] at hv
    exact hLamExt'.2.2 v hv.1 hv.2
  have hmult1 : ∀ z : V, (univ.filter (fun i : ι' => i.1 = z)).card ≤ 1 := fun z =>
    Finset.card_le_one.2 fun i hi j hj =>
      Subtype.ext ((Finset.mem_filter.1 hi).2.trans (Finset.mem_filter.1 hj).2.symm)
  have hUL : ULSet G d lamLo Kt C6 1 1 4 C_ext Pth lam (Pth.toFinset ∪ X) W H
      a Subtype.val (fun i => some (a i)) (fun i => SCCutsPre.rx G d W i.1)
      (fun i => SCCutsPre.Vc G d W i.1) T :=
    { bat :=
        { lam_ok := hLamOK
          crit := hcrit
          W_nn := hW_nn
          row := fun i =>
            { lam_ok := hLamOK
              crit := hcrit
              W_nn := hW_nn
              dart := (ha_mem i).2.symm
              bplus := fun J => by
                have h6 := (H_p6 V G hdeg).2.2 Pth par L W hW_nn (fun _ => le_rfl) i.1
                  (Finset.mem_filter.1 i.2).1 J
                have hb_eq : SCCutsPre.bExt G d Pth i.1 J =
                    SCCutsPre.bPlus G d (Pth.toFinset ∪ X) (a i) i.1 J := by
                  unfold SCCutsPre.bExt
                  have hcard : (SCCutsPre.pivots G Pth i.1).card = 1 :=
                    (Finset.mem_filter.1 i.2).2.2.1
                  rw [if_neg (by omega), ha_eq i, Finset.sum_singleton]
                rwa [hb_eq] at h6 }
          root_A := fun i => (Finset.mem_sdiff.1 (Finset.mem_filter.1 i.2).1).1
          mult_le := hmult1 }
      trow := fun i =>
        { adm := hT_adm i
          pre_ok := Or.inr rfl
          n_eq := rfl
          vi_pos := SCCutsPre.Vc_pos hd V G hdeg W hW_nn i.1
          vi_le := le_rfl
          comp := by unfold SCCutsPre.Comparable; simp
          gm_le := SCCutsPre.exG_le G Pth.toFinset
          gm_adj := fun u v huv hv hu => by
            rw [Finset.mem_union, not_or] at hv
            refine ⟨huv, ?_, hv.1⟩
            rcases hu with hu | rfl
            · rw [Finset.mem_union, not_or] at hu; exact hu.1
            · exact (Finset.mem_sdiff.1 (Finset.mem_filter.1 i.2).1).2
          int_out := fun γ hγ hne => fun hmem =>
            hT_out i γ hγ hne (Finset.mem_union_left _ hmem) }
      pre_vac := fun i b hb => by
        have hba : a i = b := Option.some.inj hb
        rw [← hba]
        exact hLamExt'.1 (a i) (ha_mem i).1
      full_O := fun _ h => absurd h (by simp)
      lam_int := fun i γ hγ => by
        by_cases hnil : γ = []
        · subst hnil
          rw [(hT_adm i).cut.root_lab]
          have hpos : 0 < lam i.1 := (Finset.mem_filter.1 i.2).2.1
          rcases hLamExt'.2.1 i.1 (Finset.mem_filter.1 i.2).1 with h0 | h12
          · linarith
          · exact h12
        · have hout : (T i).lab γ ∉ Pth.toFinset ∪ X := fun hmem =>
            hT_out i γ hγ hnil (Finset.mem_union_left _ hmem)
          rw [hcrit _ hout]
          exact ⟨hlo_le, le_rfl⟩
      ret := fun i => (Finset.mem_filter.1 i.2).2.2.2.2 }
  -- Apply `ul_main` and `p3_cut_sep` to `X_good`
  have hUL_mgf := H_ul V G hdeg Pth lam (Pth.toFinset ∪ X) W H ι' a Subtype.val
    (fun i => some (a i)) (fun i => SCCutsPre.rx G d W i.1) (fun i => SCCutsPre.Vc G d W i.1) T hUL
  have hS_disj : ∀ i : ι', ∀ γ ∈ (T i).S, (T i).lab γ ∉ S := fun i γ hγ => by
    by_cases hnil : γ = []
    · subst hnil
      rw [(hT_adm i).cut.root_lab]
      exact (Finset.mem_filter.1 i.2).2.2.2.1
    · intro hmem
      exact hT_out i γ hγ hnil (Finset.mem_union_right _ hmem)
  have hsep_mgf := N.p3_cut_sep hd (N.cut_condE_sep hd) V G lam hlam0 S ι' a Subtype.val T
    (fun i => (hT_adm i).cut) (fun i => hLamExt'.1 (a i) (ha_mem i).1) hS_disj c hc.le
  have hgood_mgf := hsep_mgf.trans hUL_mgf
  -- Combine `X_bad` (deterministic) and `X_good` (`hgood_mgf`)
  have hcomb : SCPositive.logMGF (SCProb.hcMu G lam)
      (fun σ => c * ∑ i ∈ X, (SCCutsPre.condE (SCProb.hcMu G lam) S (SCCutsPre.occB i) σ -
          SCCutsPre.Ex (SCProb.hcMu G lam) (SCCutsPre.occB i)) ^ 2) ≤
      SCPositive.logMGF (SCProb.hcMu G lam)
        (fun σ => (c * (C_bad * (SCBatches.zBat G d Kt c0 Cj Pth + ∑ z, W z))) +
          c * ∑ i : ι', (SCCutsPre.condE (SCProb.hcMu G lam) S (SCCutsPre.occB i.1) σ -
              SCCutsPre.Ex (SCProb.hcMu G lam) (SCCutsPre.occB i.1)) ^ 2) := by
    refine logMGF_mono_supp hμ hμ1 fun σ hσ => ?_
    rw [hsplit_X σ, mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_left (hbad_bd σ hσ) hc.le) le_rfl
  rw [logMGF_add_const hμ hμ1] at hcomb
  have hsumW_le : ∑ z, W z ≤ C5 * SCCutsPre.p5Cost G d Pth par L :=
    H_p5 V G hdeg Pth hPsimp hPne par hpar
  have hzBat0 : 0 ≤ SCBatches.zBat G d Kt c0 Cj Pth := (zBat_bounds hd G hdeg Kt c0 Cj Pth).1
  have hp5_0 : 0 ≤ SCCutsPre.p5Cost G d Pth par L := by
    have hWsum0 : 0 ≤ ∑ z, W z := Finset.sum_nonneg fun z _ => hW_nn z
    unfold SCCutsPre.p5Cost
    obtain ⟨Ch, -, hchg⟩ := SCCutsPre.p4_charge hd
    obtain ⟨_, _, _, hN1⟩ := SCPathCount.n1a hd
    have h1 : 1 ≤ SCPathCount.pcN1a d V G Pth := (hN1 V G hdeg).1 Pth
    have h2 : 0 ≤ ∑ a ∈ SCTransport.setA G Pth, SCCutsPre.cutCharge G d a :=
      Finset.sum_nonneg fun a _ => (hchg V G hdeg).1 a |>.1
    have h3 : 0 ≤ ∑ k ∈ range (Fintype.card V + 1), ((d : ℝ)⁻¹) ^ k *
        SCForest.crowdW H X d par (L + k) :=
      Finset.sum_nonneg fun k _ => mul_nonneg (by positivity)
        (SCForest.crowdW_nonneg H X d par (L + k))
    linarith
  have htot : (C_ul + c * C_bad) * (SCBatches.zBat G d Kt c0 Cj Pth + ∑ z, W z) ≤
      max (C_ul + c * C_bad) ((C_ul + c * C_bad) * C5) *
        (SCBatches.zBat G d Kt c0 Cj Pth + SCCutsPre.p5Cost G d Pth par L) := by
    have hA : (C_ul + c * C_bad) * SCBatches.zBat G d Kt c0 Cj Pth ≤
        max (C_ul + c * C_bad) ((C_ul + c * C_bad) * C5) * SCBatches.zBat G d Kt c0 Cj Pth :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hzBat0
    have hB : (C_ul + c * C_bad) * ∑ z, W z ≤
        max (C_ul + c * C_bad) ((C_ul + c * C_bad) * C5) * SCCutsPre.p5Cost G d Pth par L := by
      calc (C_ul + c * C_bad) * ∑ z, W z
          ≤ (C_ul + c * C_bad) * (C5 * SCCutsPre.p5Cost G d Pth par L) :=
            mul_le_mul_of_nonneg_left hsumW_le (by positivity)
        _ = ((C_ul + c * C_bad) * C5) * SCCutsPre.p5Cost G d Pth par L := by ring
        _ ≤ max (C_ul + c * C_bad) ((C_ul + c * C_bad) * C5) * SCCutsPre.p5Cost G d Pth par L :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) hp5_0
    linarith
  linarith

/-! ## Target 6: `p3_word` (DirectedProblem-level `(P3)` milestone, defeq to `SCInterp.P3Stmt d`) -/

/-- **[P3-WORD]** DirectedProblem-level `(P3)` milestone (`proof/cuts.md:22-28`). -/
theorem p3_word {d : ℕ} (hd : 2 ≤ d) (hP12 : SCBatches.P12BatStmt d)
    (hP13 : SCOverlap.P13OvStmt d) : P3WordStmt d := by
  intro lm hlm
  refine ⟨1, fun L hL => ?_⟩
  obtain ⟨K₀, hK₀, hpc_zBat⟩ := pc_zBat hd
  obtain ⟨c0, Cj, c, C_gr, hc0, hc, hC_gr, H_gr⟩ := p3_graph hd hP12 hP13 lm L K₀ hlm hK₀
  -- Build combined path cost `Z_path = zBat + pcN1a + (1 + Σ_A cutCharge)`
  obtain ⟨Ch, -, hchg⟩ := SCCutsPre.p4_charge hd
  have hpc_cc : SCTransport.IsPathCost d
      (fun V _ _ G _ Pth => 1 + ∑ v ∈ SCTransport.setA G Pth, SCCutsPre.cutCharge G d v) :=
    SCTransport.pc_charge hd Ch (fun V _ _ G _ => SCCutsPre.cutCharge G d)
      (fun V _ _ G _ hdeg v => (hchg V G hdeg).1 v |>.1)
      (fun V _ _ G _ hdeg x => (hchg V G hdeg).2.1 x)
  let Zp : SCTransport.PathFam := fun V _ _ G _ Pth =>
    SCBatches.zBat G d K₀ c0 Cj Pth + SCPathCount.pcN1a d V G Pth +
      (1 + ∑ v ∈ SCTransport.setA G Pth, SCCutsPre.cutCharge G d v)
  have hZp_pc : SCTransport.IsPathCost d Zp :=
    SCTransport.isPathCost_add
      (SCTransport.isPathCost_add (hpc_zBat K₀ le_rfl c0 Cj hc0) (SCPathCount.n1a hd)) hpc_cc
  obtain ⟨c_p, C_p, hc_p, H_pc⟩ := N.pathCost_to_charge hd Zp hZp_pc
  obtain ⟨c_f, C_f, C_2f, hc_f, hC_2f, H_f1⟩ := SCForest.forest_F1 hd
  set C_out : ℝ := C_gr * max 1 (C_2f * (2 * (L : ℝ) + 2)) with hCout
  refine ⟨c, C_out, min c_p c_f / 2, max C_p C_f, hc, by positivity, by positivity, ?_⟩
  intro V _ _ P n hn Nhor
  obtain ⟨Z₁, hZ₁, hB₁⟩ := H_pc V P n hn Nhor
  obtain ⟨Z₂, hZ₂, hB₂⟩ := H_f1 V P n hn Nhor
  refine ⟨fun w => Z₁ w + Z₂ w, SCForest.isCharge_add hc_p hc_f hZ₁ hZ₂, ?_⟩
  intro w t ht hlive par hpar b hbX hbOut
  set u := SCGreen.wpre w t ht with hudef
  set l := SCGreen.barePath P u with hldef
  have hlive_l : Walks.IsLive P.GS P.root l := by
    obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.1 hlive
    exact (SCGreen.bare_path_mass_spec P u bs hbs).1
  obtain ⟨hdeg', hsimp', hne', hpar', hcw_eq, -, hXiff, -⟩ :=
    N.ind_graph_bridge hd V P l hlive_l par hpar
  obtain ⟨hLam', hhcE_eq⟩ :=
    N.hcE_exH_eq_hcMu hd (N.ind_graph_bridge hd) V P l hlive_l par hpar L lm hlm b hbX hbOut
  rw [hhcE_eq c, Real.exp_le_exp]
  have hgr := H_gr ↥P.S (indGS P) hdeg' (liftPath P l).reverse hsimp' hne' (liftPar P par) hpar'
    (extLam P l b) ⟨hLam'.1, fun v hv => by
      have hvX : v.1 ∈ SCForest.exX P l := (hXiff v).1 hv
      have hvNotL : v.1 ∉ l.toFinset := (Finset.mem_filter.1 hvX).2.1
      show extLam P l b v = 0 ∨ (lm ≤ extLam P l b v ∧ extLam P l b v ≤ lamc d)
      simp only [extLam, hvNotL, ↓reduceIte]
      exact hbX v.1 hvX, hLam'.2.2⟩
  refine hgr.trans ?_
  -- Bound `zBat + p5Cost` by `max 1 (C_2f * (2L + 2)) * (Z₁ w + Z₂ w)`
  have hZ1_ge : Zp ↥P.S (indGS P) (liftPath P l).reverse ≤ Z₁ w := hB₁ w t ht hlive
  have hcw_sum : ∑ k ∈ range (Fintype.card ↥P.S + 1), ((d : ℝ)⁻¹) ^ k *
      SCForest.crowdW (Walks.exG (indGS P) (liftPath P l).reverse.toFinset)
        (SCCutsPre.exRoots (indGS P) (liftPath P l).reverse) d (liftPar P par) (L + k) ≤
      C_2f * (2 * (L : ℝ) + 2) * Z₂ w := by
    have hpt : ∀ k ∈ range (Fintype.card ↥P.S + 1),
        ((d : ℝ)⁻¹) ^ k *
          SCForest.crowdW (Walks.exG (indGS P) (liftPath P l).reverse.toFinset)
            (SCCutsPre.exRoots (indGS P) (liftPath P l).reverse) d (liftPar P par) (L + k) ≤
        C_2f * Z₂ w * (((d : ℝ)⁻¹) ^ k * ((L + k : ℕ) : ℝ)) := by
      intro k _
      rw [hcw_eq (L + k)]
      have hf1 := hB₂ w t ht hlive par hpar (L + k) (by omega)
      calc ((d : ℝ)⁻¹) ^ k * SCForest.crowdW (SCForest.exH P l) (SCForest.exX P l) d par (L + k)
          ≤ ((d : ℝ)⁻¹) ^ k * (C_2f * ((L + k : ℕ) : ℝ) * Z₂ w) :=
            mul_le_mul_of_nonneg_left hf1 (by positivity)
        _ = C_2f * Z₂ w * (((d : ℝ)⁻¹) ^ k * ((L + k : ℕ) : ℝ)) := by ring
    calc ∑ k ∈ range (Fintype.card ↥P.S + 1), ((d : ℝ)⁻¹) ^ k *
          SCForest.crowdW (Walks.exG (indGS P) (liftPath P l).reverse.toFinset)
            (SCCutsPre.exRoots (indGS P) (liftPath P l).reverse) d (liftPar P par) (L + k)
        ≤ ∑ k ∈ range (Fintype.card ↥P.S + 1),
            C_2f * Z₂ w * (((d : ℝ)⁻¹) ^ k * ((L + k : ℕ) : ℝ)) := Finset.sum_le_sum hpt
      _ = C_2f * Z₂ w * ∑ k ∈ range (Fintype.card ↥P.S + 1),
            ((d : ℝ)⁻¹) ^ k * ((L + k : ℕ) : ℝ) := by rw [← Finset.mul_sum]
      _ ≤ C_2f * Z₂ w * (2 * (L : ℝ) + 2) :=
            mul_le_mul_of_nonneg_left (sum_geom_lin_le hd _ L)
              (mul_nonneg hC_2f (by linarith [hZ₂.1 w]))
      _ = C_2f * (2 * (L : ℝ) + 2) * Z₂ w := by ring
  have hsum_bd : SCBatches.zBat (indGS P) d K₀ c0 Cj (liftPath P l).reverse +
      SCCutsPre.p5Cost (indGS P) d (liftPath P l).reverse (liftPar P par) L ≤
      max 1 (C_2f * (2 * (L : ℝ) + 2)) * (Z₁ w + Z₂ w) := by
    unfold SCCutsPre.p5Cost
    have hz1_0 : 0 ≤ Z₁ w := by linarith [hZ₁.1 w]
    have hz2_0 : 0 ≤ Z₂ w := by linarith [hZ₂.1 w]
    have h1 : Zp ↥P.S (indGS P) (liftPath P l).reverse ≤
        max 1 (C_2f * (2 * (L : ℝ) + 2)) * Z₁ w := by
      have := mul_le_mul_of_nonneg_right (le_max_left 1 (C_2f * (2 * (L : ℝ) + 2))) hz1_0
      linarith
    have h2 : C_2f * (2 * (L : ℝ) + 2) * Z₂ w ≤
        max 1 (C_2f * (2 * (L : ℝ) + 2)) * Z₂ w :=
      mul_le_mul_of_nonneg_right (le_max_right 1 (C_2f * (2 * (L : ℝ) + 2))) hz2_0
    simp only [Zp] at h1
    linarith
  calc C_gr * (SCBatches.zBat (indGS P) d K₀ c0 Cj (liftPath P l).reverse +
        SCCutsPre.p5Cost (indGS P) d (liftPath P l).reverse (liftPar P par) L)
      ≤ C_gr * (max 1 (C_2f * (2 * (L : ℝ) + 2)) * (Z₁ w + Z₂ w)) :=
        mul_le_mul_of_nonneg_left hsum_bd hC_gr
    _ = C_out * (Z₁ w + Z₂ w) := by simp only [hCout]; ring

end CritFPTAS.SCCutsUL

