import CritFPTAS.SCCutsP2Defs
import CritFPTAS.SCCutsP2N_p2_part_cost
import CritFPTAS.SCCutsP2N_logmgf_split3
import CritFPTAS.SCCutsP2N_mrow_sep_frow
import CritFPTAS.SCCutsP2N_frow_sq_bound
import CritFPTAS.SCCutsP2N_condE_sep_fwd
import CritFPTAS.SCCutsP2N_frow_eq_fwdPart
import CritFPTAS.SCCutsPreFinal
import CritFPTAS.SCLargeFinal

/-!
# CUTS-P2 (obligation `cutsp2`): assembly (6 nodes from `SCCutsP2N_*`, 9 targets)

Proves the 9 exports (8 targets and `frow_fwdPart`) of `CUTS-P2` (`proof/cuts.md` §1, `:7–22`,
R-8) from the 6 node proofs (`SCCutsP2N_*`, restated verbatim from the frozen skeleton), root
theorems (`SCCutsPreFinal`, `SCLargeFinal`), and 3 frozen upstream interface hypotheses
(`SCCutsUL.CompP2Stmt`, `SCCutsUL.DiscP2Stmt`, `SCCutsSparse.SparseP2Stmt`).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset

namespace CritFPTAS.SCCutsP2

/-! ## Local log-MGF helpers (monotonicity on the support: root `SCLarge.logE_mono_supp`) -/

section helpers

private lemma logMGF_add_const {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ}
    (hμ : ∀ ω, 0 ≤ μ ω) (hμ1 : ∑ ω, μ ω = 1) (F : Ω → ℝ) (a : ℝ) :
    Real.log (∑ ω, μ ω * Real.exp (F ω + a)) = Real.log (∑ ω, μ ω * Real.exp (F ω)) + a := by
  have hsum : ∑ ω, μ ω * Real.exp (F ω + a) =
      (∑ ω, μ ω * Real.exp (F ω)) * Real.exp a := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [Real.exp_add]; ring
  rw [hsum, Real.log_mul (SCLarge.sum_mu_exp_pos hμ hμ1 F).ne' (Real.exp_pos a).ne', Real.log_exp]

private lemma logMGF_congr_supp {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ}
    (hμ : ∀ ω, 0 ≤ μ ω) {F F' : Ω → ℝ} (h : ∀ ω, 0 < μ ω → F ω = F' ω) :
    Real.log (∑ ω, μ ω * Real.exp (F ω)) = Real.log (∑ ω, μ ω * Real.exp (F' ω)) := by
  congr 1
  refine Finset.sum_congr rfl fun ω _ => ?_
  rcases (hμ ω).eq_or_lt with h0 | hpos
  · simp [← h0]
  · rw [h ω hpos]

end helpers

/-! ## Nodes (statements verbatim from the skeleton, proved from `SCCutsP2N_*`) -/

namespace N

/-- Three-way row partition and `zBat` domination over `thetaDy` and `zSp` (`proof/cuts.md:89,117,240`). -/
theorem p2_part_cost {d : ℕ} (hd : 2 ≤ d) : P2PartCostStmt d := p2_part_cost_proof hd

/-- Graph-free three-way log-MGF combination via Cauchy–Schwarz and shift (`proof/cuts.md:20,89,268`). -/
theorem logmgf_split3 : LogMGFSplit3Stmt := logmgf_split3_proof

/-- Separation identity `M_i = (1 - E[σ_a|σ_{B_i}]) F_i` and vacancy lower bound (`proof/cuts.md:22`). -/
theorem mrow_sep_frow {d : ℕ} (hd : 2 ≤ d) : MrowSepFrowStmt d := mrow_sep_frow_proof hd

/-- Full-cut pointwise bound `F_i² ≤ (1+λ_c)² M_i² + C d² V_i` (`proof/cuts.md:22`). -/
theorem frow_sq_bound {d : ℕ} (hd : 2 ≤ d) (hsep : MrowSepFrowStmt d) : FrowSqBoundStmt d :=
  frow_sq_bound_proof hd hsep

/-- Spatial Markov on a forward cut with vacant predecessor (`proof/cuts.md:17,22,280`). -/
theorem condE_sep_fwd {d : ℕ} (hd : 2 ≤ d) : CondESepFwdStmt d := condE_sep_fwd_proof hd

/-- Critical-law forward-cut `condE` separation and `Frow` completion invariance (`proof/cuts.md:17,22,280`). -/
theorem frow_eq_fwdPart {d : ℕ} (hd : 2 ≤ d) (hsep : CondESepFwdStmt d) : FrowEqFwdPartStmt d :=
  frow_eq_fwdPart_proof hd hsep

end N

/-! ## Target 1: `zBat_isPathCost` -/

/-- `zBat` is a `(Q1)` path cost for `Kt ≥ K₀`, `c0 > 0`, `Cj : ℕ` (`proof/cuts.md:26,117`). -/
theorem zBat_isPathCost {d : ℕ} (hd : 2 ≤ d) : PcZBatStmt d := by
  obtain ⟨Ch, hCh, hchg⟩ := SCCutsPre.p4_charge hd
  obtain ⟨K1, hK1, HzL⟩ := SCLarge.pc_zL hd
  obtain ⟨K2, hK2, HzTB2⟩ := SCTransportB.pc_zTB2 hd
  refine ⟨max K1 K2, le_trans hK1 (le_max_left _ _), fun Kt hKt c0 Cj hc0 => ?_⟩
  have h1 := HzL Kt ((le_max_left _ _).trans hKt) Ch
    (fun V _ _ G _ => SCCutsPre.cutCharge G d)
    (fun V _ _ G _ hdeg => (hchg V G hdeg).1)
    (fun V _ _ G _ hdeg => (hchg V G hdeg).2.1)
  have h2 := HzTB2 Kt ((le_max_right _ _).trans hKt) Ch c0 Cj hCh hc0
    (fun V _ _ G _ => SCCutsPre.cutCharge G d)
    (fun V _ _ G _ hdeg => (hchg V G hdeg).1)
    (fun V _ _ G _ hdeg => (hchg V G hdeg).2.1)
  exact SCTransport.isPathCost_add h1 h2

/-! ## Target 2: `p2_m_full` (`M_i²` on full cuts) -/

/-- Full-cut `(P2)` for `M_i²` with explicit `zBat` (`proof/cuts.md:20`). -/
theorem p2_m_full {d : ℕ} (hd : 2 ≤ d)
    (hComp : SCCutsUL.CompP2Stmt d) (hDisc : SCCutsUL.DiscP2Stmt d)
    (hSparse : SCCutsSparse.SparseP2Stmt d) : P2MFullStmt d := by
  obtain ⟨δ, hδ, hSp_all⟩ := hSparse
  intro K C m Kt hKt
  obtain ⟨c0, Cj, c1, C1, hc0, hc1, hC1, hC_all⟩ := hComp δ hδ K C m Kt hKt
  obtain ⟨c2, C2, hc2, hC2, hS_all⟩ := hSp_all K C m Kt hKt
  obtain ⟨Cd, hCd, hD_all⟩ := hDisc K C m Kt (by linarith)
  set c : ℝ := min c1 c2 / 2 with hcdef
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨c0, Cj, c, c * Cd + (C1 + C2) / 2, hc0, hc, by positivity, ?_⟩
  intro V _ _ G _ hdeg P ι _ a x Vi T hadj hroot hmult hv0 hle1 hadm
  classical
  have hμ := SCProb.hcMu_prob G (fun _ => lamc d) (fun _ => (lamc_pos hd).le)
  let F : SCCutsSparse.CutRows V d ι := ⟨a, x, Vi, T⟩
  have hFok : SCCutsSparse.P2RowsOK G d (SCTransport.setA G P) K C m F :=
    ⟨hadj, hroot, hmult, hv0, hle1, hadm⟩
  obtain ⟨hz0, hth_le, hzsp_le⟩ := (N.p2_part_cost hd).2 V G hdeg P Kt c0 Cj
  have hsumVi_nn : 0 ≤ ∑ i, Vi i := Finset.sum_nonneg fun i _ =>
    le_trans (SCCutsPre.V0c_pos hd V G hdeg (x i)).le (hv0 i)
  set Bval : ℝ := SCBatches.zBat G d Kt c0 Cj P + ∑ i, Vi i with hBdef
  have hB0 : 0 ≤ Bval := add_nonneg hz0 hsumVi_nn
  let A : (V → Bool) → ℝ := fun σ =>
    ∑ i ∈ SCCutsUL.compSetP2 G d Kt δ (SCTransport.setA G P) x Vi,
      SCCutsPre.Mrow (SCCutsPre.muC G d) (a i) (x i) (T i) σ ^ 2
  let B : (V → Bool) → ℝ := fun σ =>
    ∑ i ∈ SCCutsSparse.sparseSet G d Kt δ (SCTransport.setA G P) F,
      SCCutsPre.Mrow (SCCutsPre.muC G d) (a i) (x i) (T i) σ ^ 2
  let D : (V → Bool) → ℝ := fun σ =>
    ∑ i ∈ SCCutsUL.discSetP2 G d Kt (SCTransport.setA G P) x Vi,
      SCCutsPre.Mrow (SCCutsPre.muC G d) (a i) (x i) (T i) σ ^ 2
  have hsplit : ∀ σ,
      (∑ i, SCCutsPre.Mrow (SCCutsPre.muC G d) (a i) (x i) (T i) σ ^ 2) =
        A σ + B σ + D σ := fun σ =>
    (N.p2_part_cost hd).1 V G Kt δ (SCTransport.setA G P) ι F
      (fun i => SCCutsPre.Mrow (SCCutsPre.muC G d) (a i) (x i) (T i) σ ^ 2)
  have hA_mgf : Real.log (∑ σ, SCCutsPre.muC G d σ * Real.exp (c1 * A σ)) ≤ C1 * Bval :=
    hC_all V G hdeg P ι a x Vi T hadj hroot hmult hv0 hle1 hadm
  have hB_mgf : Real.log (∑ σ, SCCutsPre.muC G d σ * Real.exp (c2 * B σ)) ≤ C2 * Bval := by
    have hS := hS_all V G hdeg P ι F hFok
    refine le_trans hS (mul_le_mul_of_nonneg_left (by dsimp [Bval, F]; linarith) hC2)
  have hD_bd : ∀ σ, 0 < SCCutsPre.muC G d σ → D σ ≤ Cd * Bval := fun σ _ => by
    have hD := hD_all V G hdeg (SCTransport.setA G P) ι a x Vi T hadj hroot hmult hv0 hle1 hadm σ
    exact hD.trans (mul_le_mul_of_nonneg_left (hth_le.trans (le_add_of_nonneg_right hsumVi_nn)) hCd)
  have hres := N.logmgf_split3 (SCCutsPre.muC G d) hμ.1 hμ.2 A B D c1 c2 C1 C2 Cd Bval
    hc1 hc2 hC1 hC2 hCd hB0
    (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    hA_mgf hB_mgf hD_bd
  unfold SCPositive.logMGF
  simpa only [hsplit, ← hcdef] using hres

/-! ## Target 3 & 4: `p2_full` and `p2_full_pc` (`M_i² + F_i²` on full cuts) -/

/-- Full-cut `(P2)` for `M_i² + F_i²` with explicit `zBat` (`proof/cuts.md:20`). -/
theorem p2_full {d : ℕ} (hd : 2 ≤ d)
    (hComp : SCCutsUL.CompP2Stmt d) (hDisc : SCCutsUL.DiscP2Stmt d)
    (hSparse : SCCutsSparse.SparseP2Stmt d) : P2FullStmt d := by
  have hFsq : FrowSqBoundStmt d := N.frow_sq_bound hd (N.mrow_sep_frow hd)
  intro K C m Kt hKt
  obtain ⟨c0, Cj, cm, Cm, hc0, hcm, hCm, hm_all⟩ := p2_m_full hd hComp hDisc hSparse K C m Kt hKt
  set L : ℝ := 1 + (1 + lamc d) ^ 2 with hLdef
  have hLpos : 0 < L := by dsimp [L]; positivity
  set c : ℝ := cm / L with hcdef
  have hc : 0 < c := div_pos hcm hLpos
  refine ⟨c0, Cj, c, Cm + c * (C : ℝ) * (d : ℝ) ^ 2, hc0, hc, by positivity, ?_⟩
  intro V _ _ G _ hdeg P ι _ a x Vi T hadj hroot hmult hv0 hle1 hadm
  have hμ := SCProb.hcMu_prob G (fun _ => lamc d) (fun _ => (lamc_pos hd).le)
  have hz0 : 0 ≤ SCBatches.zBat G d Kt c0 Cj P := ((N.p2_part_cost hd).2 V G hdeg P Kt c0 Cj).1
  have hVi0 : ∀ i, 0 ≤ Vi i := fun i => le_trans (SCCutsPre.V0c_pos hd V G hdeg (x i)).le (hv0 i)
  have hpt : ∀ σ, 0 < SCCutsPre.muC G d σ →
      c * ∑ i, (SCCutsPre.Mrow (SCCutsPre.muC G d) (a i) (x i) (T i) σ ^ 2 +
          SCCutsPre.Frow (SCCutsPre.muC G d) (a i) (x i) (T i) σ ^ 2) ≤
        cm * ∑ i, SCCutsPre.Mrow (SCCutsPre.muC G d) (a i) (x i) (T i) σ ^ 2 +
          c * (C : ℝ) * (d : ℝ) ^ 2 * ∑ i, Vi i := by
    intro σ hσ
    have hsum : ∑ i, (SCCutsPre.Mrow (SCCutsPre.muC G d) (a i) (x i) (T i) σ ^ 2 +
          SCCutsPre.Frow (SCCutsPre.muC G d) (a i) (x i) (T i) σ ^ 2) ≤
        L * (∑ i, SCCutsPre.Mrow (SCCutsPre.muC G d) (a i) (x i) (T i) σ ^ 2) +
          (C : ℝ) * (d : ℝ) ^ 2 * ∑ i, Vi i := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have hi := hFsq V G (a i) (x i) K C (Vi i) (T i) (hadj i) (hVi0 i) (hadm i) σ hσ
      dsimp [L]; linarith
    have hmul := mul_le_mul_of_nonneg_left hsum hc.le
    have hcL : c * L = cm := div_mul_cancel₀ cm hLpos.ne'
    calc c * ∑ i, (SCCutsPre.Mrow (SCCutsPre.muC G d) (a i) (x i) (T i) σ ^ 2 +
            SCCutsPre.Frow (SCCutsPre.muC G d) (a i) (x i) (T i) σ ^ 2)
        ≤ c * (L * (∑ i, SCCutsPre.Mrow (SCCutsPre.muC G d) (a i) (x i) (T i) σ ^ 2) +
            (C : ℝ) * (d : ℝ) ^ 2 * ∑ i, Vi i) := hmul
      _ = (c * L) * (∑ i, SCCutsPre.Mrow (SCCutsPre.muC G d) (a i) (x i) (T i) σ ^ 2) +
            c * (C : ℝ) * (d : ℝ) ^ 2 * ∑ i, Vi i := by ring
      _ = cm * ∑ i, SCCutsPre.Mrow (SCCutsPre.muC G d) (a i) (x i) (T i) σ ^ 2 +
            c * (C : ℝ) * (d : ℝ) ^ 2 * ∑ i, Vi i := by rw [hcL]
  have h1 := SCLarge.logE_mono_supp (μ := SCCutsPre.muC G d) hμ.1 hμ.2 hpt
  rw [logMGF_add_const (μ := SCCutsPre.muC G d) hμ.1 hμ.2] at h1
  have h2 := hm_all V G hdeg P a x Vi T hadj hroot hmult hv0 hle1 hadm
  unfold SCPositive.logMGF at h2 ⊢
  have hcoeff : 0 ≤ c * (C : ℝ) * (d : ℝ) ^ 2 := by positivity
  have h3 : c * (C : ℝ) * (d : ℝ) ^ 2 * ∑ i, Vi i ≤
      c * (C : ℝ) * (d : ℝ) ^ 2 * (SCBatches.zBat G d Kt c0 Cj P + ∑ i, Vi i) := by
    nlinarith [mul_nonneg hcoeff hz0]
  calc Real.log (∑ σ, SCCutsPre.muC G d σ * Real.exp (c * ∑ i,
          (SCCutsPre.Mrow (SCCutsPre.muC G d) (a i) (x i) (T i) σ ^ 2 +
            SCCutsPre.Frow (SCCutsPre.muC G d) (a i) (x i) (T i) σ ^ 2)))
      ≤ Real.log (∑ σ, SCCutsPre.muC G d σ * Real.exp (cm * ∑ i,
          SCCutsPre.Mrow (SCCutsPre.muC G d) (a i) (x i) (T i) σ ^ 2)) +
          c * (C : ℝ) * (d : ℝ) ^ 2 * ∑ i, Vi i := h1
    _ ≤ Cm * (SCBatches.zBat G d Kt c0 Cj P + ∑ i, Vi i) +
          c * (C : ℝ) * (d : ℝ) ^ 2 * (SCBatches.zBat G d Kt c0 Cj P + ∑ i, Vi i) :=
        add_le_add h2 h3
    _ = (Cm + c * (C : ℝ) * (d : ℝ) ^ 2) * (SCBatches.zBat G d Kt c0 Cj P + ∑ i, Vi i) := by ring

/-- Full-cut `(P2)` for `M_i² + F_i²` with bundled `(Q1)` path cost (`proof/cuts.md:20,26`). -/
theorem p2_full_pc {d : ℕ} (hd : 2 ≤ d)
    (hComp : SCCutsUL.CompP2Stmt d) (hDisc : SCCutsUL.DiscP2Stmt d)
    (hSparse : SCCutsSparse.SparseP2Stmt d) : P2FullPCStmt d := by
  obtain ⟨K0, hK0, hpc⟩ := zBat_isPathCost hd
  intro K C m
  obtain ⟨c0, Cj, c, C', hc0, hc, hC', H⟩ := p2_full hd hComp hDisc hSparse K C m K0 hK0
  exact ⟨fun V _ _ G _ P => SCBatches.zBat G d K0 c0 Cj P, c, C',
    hpc K0 le_rfl c0 Cj hc0, hc, hC', H⟩

/-! ## Target 5 & 6: `p2_f_full` and `p2_f_full_pc` (R-8 `F_i`-only on full cuts) -/

/-- R-8 `F_i`-only `(P2)` on full cuts with explicit `zBat` (`proof/cuts.md:20`). -/
theorem p2_f_full {d : ℕ} (hd : 2 ≤ d)
    (hComp : SCCutsUL.CompP2Stmt d) (hDisc : SCCutsUL.DiscP2Stmt d)
    (hSparse : SCCutsSparse.SparseP2Stmt d) : P2FFullStmt d := by
  intro K C m Kt hKt
  obtain ⟨c0, Cj, c, C', hc0, hc, hC', H⟩ := p2_full hd hComp hDisc hSparse K C m Kt hKt
  refine ⟨c0, Cj, c, C', hc0, hc, hC', ?_⟩
  intro V _ _ G _ hdeg P ι _ a x Vi T hadj hroot hmult hv0 hle1 hadm
  have hμ := SCProb.hcMu_prob G (fun _ => lamc d) (fun _ => (lamc_pos hd).le)
  refine le_trans (SCLarge.logE_mono_supp hμ.1 hμ.2 fun σ _ => ?_)
    (H V G hdeg P a x Vi T hadj hroot hmult hv0 hle1 hadm)
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun i _ => le_add_of_nonneg_left (sq_nonneg _)) hc.le

/-- R-8 `F_i`-only `(P2)` on full cuts with bundled `(Q1)` path cost (`proof/cuts.md:20,26`). -/
theorem p2_f_full_pc {d : ℕ} (hd : 2 ≤ d)
    (hComp : SCCutsUL.CompP2Stmt d) (hDisc : SCCutsUL.DiscP2Stmt d)
    (hSparse : SCCutsSparse.SparseP2Stmt d) : P2FFullPCStmt d := by
  obtain ⟨K0, hK0, hpc⟩ := zBat_isPathCost hd
  intro K C m
  obtain ⟨c0, Cj, c, C', hc0, hc, hC', H⟩ := p2_f_full hd hComp hDisc hSparse K C m K0 hK0
  exact ⟨fun V _ _ G _ P => SCBatches.zBat G d K0 c0 Cj P, c, C',
    hpc K0 le_rfl c0 Cj hc0, hc, hC', H⟩

/-! ## Target 7 & 8: `p2_fwd` and `p2_fwd_pc` (R-8 forward-only `(P2)` via completion) -/

/-- R-8 forward-only `(P2)` via completion with explicit `zBat` (`proof/cuts.md:20,22`). -/
theorem p2_fwd {d : ℕ} (hd : 2 ≤ d)
    (hComp : SCCutsUL.CompP2Stmt d) (hDisc : SCCutsUL.DiscP2Stmt d)
    (hSparse : SCCutsSparse.SparseP2Stmt d) : P2FwdStmt d := by
  have heq := (N.frow_eq_fwdPart hd (N.condE_sep_fwd hd)).2
  intro C₀ m Kt hKt
  obtain ⟨K, C, hcomp⟩ := SCCutsPre.cut_complete hd C₀
  obtain ⟨c0, Cj, c, C', hc0, hc, hC', H⟩ := p2_f_full hd hComp hDisc hSparse K C m Kt hKt
  refine ⟨c0, Cj, c, C', hc0, hc, hC', ?_⟩
  intro V _ _ G _ hdeg P ι _ a x Vi T0 m0 Tf hadj hroot hmult hv0 hle1 hfwd
  have hμ := SCProb.hcMu_prob G (fun _ => lamc d) (fun _ => (lamc_pos hd).le)
  have hex : ∀ i, ∃ T : SCCutsPre.Cut V d,
      SCCutsPre.IsAdmCut G d G K C (x i) none (SCTransport.rIdx d (Vi i)) (Vi i) T ∧
      SCCutsPre.CutEq d (SCCutsPre.fwdPart d T (a i)) (Tf i) ∧
      SCCutsPre.IsShortening d T (T0 i) := fun i =>
    hcomp V G hdeg (x i) (a i) (hadj i).symm (T0 i) (m0 i)
      (hfwd i).t0_cut (hfwd i).t0_geod (hfwd i).t0_bal (hfwd i).t0_depth (hfwd i).t0_mass
      (Vi i) (hv0 i) (hle1 i) (hfwd i).n_le_m0 (Tf i) (hfwd i).short (hfwd i).adm
  let T : ι → SCCutsPre.Cut V d := fun i => Classical.choose (hex i)
  have hT_adm : ∀ i, SCCutsPre.IsAdmCut G d G K C (x i) none (SCTransport.rIdx d (Vi i)) (Vi i) (T i) :=
    fun i => (Classical.choose_spec (hex i)).1
  have hT_eq : ∀ i, SCCutsPre.CutEq d (SCCutsPre.fwdPart d (T i) (a i)) (Tf i) :=
    fun i => (Classical.choose_spec (hex i)).2.1
  have hcongr : SCPositive.logMGF (SCCutsPre.muC G d)
      (fun σ => c * ∑ i, SCCutsPre.Frow (SCCutsPre.muC G d) (a i) (x i) (Tf i) σ ^ 2) =
    SCPositive.logMGF (SCCutsPre.muC G d)
      (fun σ => c * ∑ i, SCCutsPre.Frow (SCCutsPre.muC G d) (a i) (x i) (T i) σ ^ 2) := by
    unfold SCPositive.logMGF
    refine logMGF_congr_supp hμ.1 fun σ hσ => ?_
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [heq V G (a i) (x i) (T i) (Tf i) (hadj i) (hT_adm i).cut (hT_eq i) σ hσ]
  rw [hcongr]
  exact H V G hdeg P a x Vi T hadj hroot hmult hv0 hle1 hT_adm

/-- R-8 forward-only `(P2)` via completion with bundled `(Q1)` path cost (`proof/cuts.md:20,22,26`). -/
theorem p2_fwd_pc {d : ℕ} (hd : 2 ≤ d)
    (hComp : SCCutsUL.CompP2Stmt d) (hDisc : SCCutsUL.DiscP2Stmt d)
    (hSparse : SCCutsSparse.SparseP2Stmt d) : P2FwdPCStmt d := by
  obtain ⟨K0, hK0, hpc⟩ := zBat_isPathCost hd
  intro C₀ m
  obtain ⟨c0, Cj, c, C', hc0, hc, hC', H⟩ := p2_fwd hd hComp hDisc hSparse C₀ m K0 hK0
  exact ⟨fun V _ _ G _ P => SCBatches.zBat G d K0 c0 Cj P, c, C',
    hpc K0 le_rfl c0 Cj hc0, hc, hC', H⟩

/-! ## Utility target: `frow_fwdPart` (exported for `CUTS-PIVOT`) -/

/-- Critical-law forward-cut `condE` separation and `Frow` completion invariance (`proof/cuts.md:17,22,280`). -/
theorem frow_fwdPart {d : ℕ} (hd : 2 ≤ d) : FrowEqFwdPartStmt d :=
  N.frow_eq_fwdPart hd (N.condE_sep_fwd hd)

end CritFPTAS.SCCutsP2
