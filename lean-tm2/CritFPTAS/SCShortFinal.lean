import CritFPTAS.SCShortDefs
import CritFPTAS.SCShortN_cancel_join
import CritFPTAS.SCShortN_witness_cap
import CritFPTAS.SCShortN_z2_row
import CritFPTAS.SCShortN_z2_col
import CritFPTAS.SCShortN_z3_dom
import CritFPTAS.SCShortN_z1_wit_free
import CritFPTAS.SCShortN_nat_walk_root
import CritFPTAS.SCShortN_site_disp
import CritFPTAS.SCShortN_g9_contact
import CritFPTAS.SCShortN_z4_eq_one
import CritFPTAS.SCShortN_z4_no_stop
import CritFPTAS.SCShortN_psi_deriv_neut
import CritFPTAS.SCShortN_z5_disk_ind
import CritFPTAS.SCShortN_z7_first
import CritFPTAS.SCShortN_z7_second
import CritFPTAS.SCShortN_z6_unswitched
import CritFPTAS.SCShortN_z6_switch_diff
import CritFPTAS.SCShortN_z6_u_forecast
import CritFPTAS.SCShortN_switch_vanish_large_g
import CritFPTAS.SCShortN_tree_ext_sum
import CritFPTAS.SCShortN_z8_slot
import CritFPTAS.SCShortN_z9_sq
import CritFPTAS.SCShortN_z10_cases
import CritFPTAS.SCShortN_z11_cs
import CritFPTAS.SCShortN_s4_contour_count
import CritFPTAS.SCShortN_s4_contour_expand
import CritFPTAS.SCShortN_s4_fourier_tail
import CritFPTAS.SCShortN_s4_fourier_prod
import CritFPTAS.SCShortN_graph_ball_card

/-!
# SC-SHORTENING: assembly (`SCShortFinal`)

Restates the 29 frozen nodes of `SCShortNodes.lean` verbatim, each proved from its
`SCShortN_<node>.lean` theorem `<node>_proof`, and the frozen targets of `SCShort.lean`
verbatim with their frozen proofs. Imports no skeleton (`SCShortNodes`, `SCShort`).
Design log: `formalization/reports/SCSHORT-design.md`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCShort

/-! ## Group 1: §1 Witnesses, `(Z1)`–`(Z3)` -/

/-- Reduced join walk bounds, prefix preservation, and non-backtracking (`proof/geometry.md:14`). -/
theorem cancel_join : CancelJoinStmt := by
  exact cancel_join_proof

/-- Every non-natural arm of length `r` bounds `a_i^+` and `F_i` (`proof/geometry.md:22`). -/
theorem witness_cap : CancelJoinStmt → WitnessCapStmt := by
  exact witness_cap_proof

/-- Row `L²` shortening-weight domination via `b_i^*` (`proof/shortening.md:15`). -/
theorem z2_row (n Cm Cp Cdisp Blast : ℕ) : Z2RowStmt n Cm Cp Cdisp Blast := by
  exact z2_row_proof n Cm Cp Cdisp Blast

/-- Column `L¹` shortening-weight sum bound `≤ C |O_*|` (`proof/shortening.md:15`). -/
theorem z2_col (n Cm Cp Cdisp Blast : ℕ) : Z2ColStmt n Cm Cp Cdisp Blast := by
  exact z2_col_proof n Cm Cp Cdisp Blast

/-- Stopped-root antichain, subtree domination, and depth-stratified `𝒮_{1/2}` sum (`proof/shortening.md:24`). -/
theorem z3_dom (n : ℕ) : Z3Stmt n := by
  exact z3_dom_proof n

/-! ## Group 2: §1.1 Distance lower bound `(I4)` and `(G9)` -/

/-- A close reached regular root cannot carry a non-natural witness (`proof/shortening.md:32`). -/
theorem z1_wit_free (n : ℕ) : Z1WitFreeStmt n := by
  exact z1_wit_free_proof n

/-- Assemble `ProbeG9.RootSteps` at a reached regular root (`proof/shortening.md:32`). -/
theorem nat_walk_root (n : ℕ) : CancelJoinStmt → Z1WitFreeStmt n → NatWalkRootStmt n := by
  exact nat_walk_root_proof n

/-- Site distance lower bound `(I4)` from piece displacement and `ProbeG9.theorem_I4_param` (`proof/shortening.md:32`). -/
theorem site_disp (n : ℕ) : NatWalkRootStmt n → I4Stmt n := by
  exact site_disp_proof n

/-- Slope-form `(G9)` discharge for `SCGeom` and `d6phi2` (`proof/shortening.md:34`). -/
theorem g9_contact (n : ℕ) : I4Stmt n → G9SlopeStmt n := by
  exact g9_contact_proof n

/-! ## Group 3: §2 Complex interpolation `(Z4)`–`(Z7)` -/

/-- Exact evaluation of `(Z4)` at `w = 1` recovering actual shortened quantities (`proof/shortening.md:40`). -/
theorem z4_eq_one (n : ℕ) : Z4AtOneStmt n := by
  exact z4_eq_one_proof n

/-- Unshortened `(Z4)` invariance `z4f = f^0` for all complex `w` (`proof/shortening.md:40`). -/
theorem z4_no_stop (n : ℕ) : Z4NoStopStmt n := by
  exact z4_no_stop_proof n

/-- Coordinatewise Lipschitz bound `d^{-(1-σ/8)L}` for `fullV` near neutrality (`proof/shortening.md:47`). -/
theorem psi_deriv_neut (n : ℕ) : PsiDerivNeutStmt n := by
  exact psi_deriv_neut_proof n

/-- Holomorphy, polydisc stay, and first estimate of `(Z5)` on `‖w‖ ≤ 1 + τ` (`proof/shortening.md:46`). -/
theorem z5_disk_ind (n : ℕ) : Z3Stmt n → PsiDerivNeutStmt n → Z5DiskStmt n := by
  exact z5_disk_ind_proof n

/-- First mixed-difference bound of `(Z7)` for `∇_q f_v` and `∇_q f^0_v` (`proof/shortening.md:75`). -/
theorem z7_first (n : ℕ) : Z5DiskStmt n → PsiDerivNeutStmt n → Z7FirstStmt n := by
  exact z7_first_proof n

/-- Second mixed-difference bound of `(Z7)` for `∇_q (f_v - f^0_v)` (`proof/shortening.md:81`). -/
theorem z7_second (n : ℕ) :
    Z5DiskStmt n → PsiDerivNeutStmt n → Z7FirstStmt n → Z7SecondStmt n := by
  exact z7_second_proof n

/-- Unswitched `(Z6)` bounds for `K_Γ(∞)`, `D_O K_Γ(∞)`, `∇_q`, and `D_O f` (`proof/shortening.md:65`). -/
theorem z6_unswitched (n : ℕ) : Z5DiskStmt n → Z7Stmt n → Z6UnswitchedStmt n := by
  exact z6_unswitched_proof n

/-- Switched `(Z6)` bounds for `K_Γ(g)`, `D_O K_Γ(g)`, `Δ_Γ(g)`, and `∇_q` (`proof/shortening.md:66`). -/
theorem z6_switch_diff (n : ℕ) :
    Z5DiskStmt n → Z7Stmt n → Z6UnswitchedStmt n → Z6SwitchDiffStmt n := by
  exact z6_switch_diff_proof n

/-- Stopped-scalar `(Z6)` bounds for `U(g, w)` and `D_O U(g, w)` (`proof/shortening.md:70`). -/
theorem z6_u_forecast (n : ℕ) :
    Z4AtOneStmt n → Z5DiskStmt n → PsiDerivNeutStmt n → Z6UForecastStmt n := by
  exact z6_u_forecast_proof n

/-- Vanishing of switch differences and `U` when `R < la L (lamK ω g Bbuf)` (`proof/shortening.md:107`). -/
theorem switch_vanish_large_g (n : ℕ) : SwitchVanishStmt n := by
  exact switch_vanish_large_g_proof n

/-! ## Group 4: §3 Difference sums `(Z8)`–`(Z11)` -/

/-- Tree-extension counting bound over one or two added routes (`proof/shortening.md:108`). -/
theorem tree_ext_sum (n : ℕ) : TreeExtSumStmt n := by
  exact tree_ext_sum_proof n

/-- Single-slot weighted difference sum `(Z8)` (`proof/shortening.md:105`). -/
theorem z8_slot (n : ℕ) : Z3Stmt n → TreeExtSumStmt n → Z8Stmt n := by
  exact z8_slot_proof n

/-- Summed `L¹ + L²` bound `(Z9)` per row and over the family (`proof/shortening.md:113`). -/
theorem z9_sq (n : ℕ) : Z9Stmt n := by
  exact z9_sq_proof n

/-- Individual bound, scalar forecast, and `1 + b*` product of `(Z10)` (`proof/shortening.md:119`). -/
theorem z10_cases (n : ℕ) : Z10Stmt n := by
  exact z10_cases_proof n

/-- Changed directional component Cauchy–Schwarz bounds `(Z11)` (`proof/shortening.md:125`). -/
theorem z11_cs (n : ℕ) : Z11Stmt n := by
  exact z11_cs_proof n

/-! ## Group 5: §4 Taylor contours, Fourier threshold law, all-path gate -/

/-- Enumeration and size/cardinality bounds for order-`k` Taylor contours (`proof/shortening.md:136`). -/
theorem s4_contour_count : S4ContourCountStmt := by
  exact s4_contour_count_proof

/-- Exact Taylor-coefficient contour expansion and weight bound of §4 (`proof/shortening.md:134`). -/
theorem s4_contour_expand (n : ℕ) :
    Z5DiskStmt n → S4ContourCountStmt → S4TaylorStmt n := by
  exact s4_contour_expand_proof n

/-- Smooth-tail Fourier inversion and `L¹` norm bound on `[0, ∞)` (`proof/shortening.md:140`). -/
theorem s4_fourier_tail : S4FourierTailStmt := by
  exact s4_fourier_tail_proof

/-- Inclusion-exclusion Fourier phase product for threshold tests (`proof/shortening.md:140`). -/
theorem s4_fourier_prod : S4FourierTailStmt → S4FourierStmt := by
  exact s4_fourier_prod_proof

/-- Bounded-degree graph-ball cardinality bound `|B(z, r)| ≤ (d + 1)^{r + 1}` (`proof/shortening.md:162`). -/
theorem graph_ball_card (n : ℕ) : GraphBallCardStmt n := by
  exact graph_ball_card_proof n

/-! # Targets (verbatim from `SCShort.lean`, frozen proofs) -/

open Finset MeasureTheory
open CritFPTAS.Probe2Layout CritFPTAS.Probe2Layout.PTree
open CritFPTAS.SC.Proj

private theorem dpow_nonneg (n : ℕ) (x : ℝ) : 0 ≤ dpow n x := by
  unfold dpow; positivity

/-! ## §1 Targets: `(Z2)`, `(Z3)` -/

/-- **Target `(Z2)`**: shortening-weight `L²` (`b_i^*`) and `L¹` (`C |O_*|`) bounds (`proof/shortening.md:15`). -/
theorem z2_bounds (n Cm Cp Cdisp Blast : ℕ) : Z2Stmt n Cm Cp Cdisp Blast := by
  intro hn hCm hCp hG2
  have hW : WitnessCapStmt := witness_cap cancel_join
  obtain ⟨δ₀₁, hδ₀₁, hrow⟩ := z2_row n Cm Cp Cdisp Blast hn hCm hCp hG2 hW
  obtain ⟨δ₀₂, hδ₀₂, hcol⟩ := z2_col n Cm Cp Cdisp Blast hn hCm hCp hG2 hW
  refine ⟨min δ₀₁ δ₀₂, lt_min hδ₀₁ hδ₀₂, fun δ hδ hδle => ?_⟩
  obtain ⟨κ, hκ, hrow'⟩ := hrow δ hδ (hδle.trans (min_le_left _ _))
  have hcol' := hcol δ hδ (hδle.trans (min_le_right _ _))
  refine ⟨κ, hκ, fun lam a hlam hlam1 ha hlt1 hlt2 => ?_⟩
  obtain ⟨C₁, hC₁, hR⟩ := hrow' lam a hlam hlam1 ha hlt1
  obtain ⟨C₂, hC₂, hC⟩ := hcol' lam a hlam hlam1 ha hlt2
  refine ⟨max C₁ C₂, le_trans hC₁ (le_max_left _ _), ?_⟩
  intro V _ _ G _ hdeg v N hbb geo hgeo
  obtain ⟨bstar, hb0, hbsq, hRb⟩ := hR V G hdeg v N hbb geo hgeo
  refine ⟨bstar, hb0, ?_, ?_⟩
  · have hz_nonneg : 0 ≤ SCLevels.zN5 G (n + 1) (SCLevels.bbList v N) := by
      unfold SCLevels.zN5
      have hpc : 1 ≤ SCPathCount.pcN1a (n + 1) V G (SCLevels.bbList v N) := by
        obtain ⟨c, C, _, h⟩ := (SCPathCount.n1a_path hn).1
        exact (h V G hdeg).1 (SCLevels.bbList v N)
      have hv0 : 0 ≤ ∑ x ∈ (SCLevels.bbList v N).toFinset, SCCutsPre.V0c G (n + 1) x := by
        refine Finset.sum_nonneg fun x _ => ?_
        unfold SCCutsPre.V0c SCTransport.V0
        refine le_min zero_le_one ?_
        unfold SCTransport.Sop
        refine Finset.sum_nonneg fun l _ => mul_nonneg (by positivity)
          (Finset.sum_nonneg fun y _ => mul_nonneg (SCPos0.greenLen_nonneg G (n + 1) l x y)
            (add_nonneg (add_nonneg (SCPos0.posE_nonneg G (n + 1) y) (by positivity)) ?_))
        unfold SCCutsPre.cutCharge
        have h1 : 0 ≤ ∑' j : ℕ, ((1 + (j : ℝ)) ^ 6)⁻¹ * Walks.failProb G (n + 1) j y :=
          tsum_nonneg fun j => mul_nonneg (by positivity)
            (Walks.failProb_nonneg (G := G) (by omega) hdeg j y)
        have h2 := SCPos0.cycleSum_nonneg G (n + 1) y
        have h3 : 0 ≤ SCGen.degDefect G (n + 1) y := by
          unfold SCGen.degDefect
          have hdy : (G.degree y : ℝ) ≤ ((n + 1 : ℕ) : ℝ) + 1 := by exact_mod_cast hdeg y
          have hdiv : (G.degree y : ℝ) / (((n + 1 : ℕ) : ℝ) + 1) ≤ 1 :=
            (div_le_one (by positivity)).2 hdy
          linarith
        linarith
      linarith
    exact hbsq.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hz_nonneg)
  · intro Ostar mult hOs hmult T0 Rlab rho hinj hFi hHi hrho
    refine ⟨hRb Ostar mult hOs hmult T0 Rlab rho hinj hFi hHi hrho, ?_⟩
    have h1 := hC V G hdeg v N hbb geo hgeo Ostar mult hOs hmult T0 Rlab rho hinj hFi hHi hrho
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _))

/-- **Target `(Z3)`**: stopped-root antichain and subtree domination (`proof/shortening.md:24`). -/
theorem z3_stopped_sum (n : ℕ) : Z3Stmt n := z3_dom n

/-! ## §1.1 Targets: `(I4)` and `(G9)` -/

/-- **Target `SC-SHORTENING.I4`**: site distance lower bound (`proof/shortening.md:30`). -/
theorem i4_dist (n : ℕ) : I4Stmt n :=
  site_disp n (nat_walk_root n cancel_join (z1_wit_free n))

/-- **Target `(G9)`**: slope-form discharge for `SCGeom` and `d6phi2` (`proof/shortening.md:34`). -/
theorem g9_slope (n : ℕ) : G9SlopeStmt n :=
  g9_contact n (i4_dist n)

/-! ## §2 Targets: `(Z4)`, `(Z5)`, `(Z7)`, `(Z6)`, large-`g` switch vanishing -/

/-- **Target `(Z4)` at `w = 1`**: exact recovery of shortened quantities (`proof/shortening.md:40`). -/
theorem z4_at_one (n : ℕ) : Z4AtOneStmt n := z4_eq_one n

/-- **Target `(Z5)`**: holomorphy, polydisc stay, and first estimate on `‖w‖ ≤ 1 + τ` (`proof/shortening.md:46`). -/
theorem z5_disk (n : ℕ) : Z5DiskStmt n :=
  z5_disk_ind n (z3_dom n) (psi_deriv_neut n)

/-- **Target `(Z7)`**: mixed terminal-status differences (`proof/shortening.md:75`). -/
theorem z7_mixed (n : ℕ) : Z7Stmt n := by
  intro hn hK1 hK1r hP lam σ hσ hσ1 hσlam hlam1
  have hZ5 : Z5DiskStmt n := z5_disk n
  have hPsi : PsiDerivNeutStmt n := psi_deriv_neut n
  have hF : Z7FirstStmt n := z7_first n hZ5 hPsi
  have hS : Z7SecondStmt n := z7_second n hZ5 hPsi hF
  obtain ⟨L₀₁, hL₀₁, h1⟩ := hF hn hK1 hK1r hP lam σ hσ hσ1 hσlam hlam1
  obtain ⟨L₀₂, hL₀₂, h2⟩ := hS hn hK1 hK1r hP lam σ hσ hσ1 hσlam hlam1
  refine ⟨max L₀₁ L₀₂, le_trans hL₀₁ (le_max_left _ _), fun L hL => ?_⟩
  obtain ⟨b₀₁, hb₀₁, h1'⟩ := h1 L (le_trans (le_max_left _ _) hL)
  obtain ⟨b₀₂, hb₀₂, h2'⟩ := h2 L (le_trans (le_max_right _ _) hL)
  refine ⟨max b₀₁ b₀₂, le_trans hb₀₁ (le_max_left _ _), fun b hb => ?_⟩
  obtain ⟨τ₁, C₁, hτ₁, hC₁, h1''⟩ := h1' b (le_trans (le_max_left _ _) hb)
  obtain ⟨τ₂, C₂, hτ₂, hC₂, h2''⟩ := h2' b (le_trans (le_max_right _ _) hb)
  refine ⟨min τ₁ τ₂, max C₁ C₂, lt_min hτ₁ hτ₂, le_trans hC₁ (le_max_left _ _), ?_⟩
  intro T0 hbal Ostar mult isWit θ hθ hmult
  dsimp only
  intro st σs ov hov q hq w hw v hv hreach hnb hvq
  have hw1 : ‖w‖ ≤ 1 + τ₁ := hw.trans (by linarith [min_le_left τ₁ τ₂])
  have hw2 : ‖w‖ ≤ 1 + τ₂ := hw.trans (by linarith [min_le_right τ₁ τ₂])
  refine ⟨?_, ?_⟩
  · exact (h1'' T0 hbal Ostar mult isWit θ hθ hmult st σs ov hov q hq w hw1 v hv hreach hnb hvq).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (dpow_nonneg n _))
  · exact (h2'' T0 hbal Ostar mult isWit θ hθ hmult st σs ov hov q hq w hw2 v hv hreach hnb hvq).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (Finset.sum_nonneg (fun _ _ => dpow_nonneg n _)))

/-- **Target `(Z6)`**: shortened coefficient bounds (`proof/shortening.md:63`). -/
theorem z6_short (n : ℕ) : Z6Stmt n := by
  intro hn hK1 hK1r hK6 hP hK4c lam ε hε hε1 hlam hlam1
  have hZ5 : Z5DiskStmt n := z5_disk n
  have hZ7 : Z7Stmt n := z7_mixed n
  have hU1 : Z6UnswitchedStmt n := z6_unswitched n hZ5 hZ7
  have hSw : Z6SwitchDiffStmt n := z6_switch_diff n hZ5 hZ7 hU1
  have hUf : Z6UForecastStmt n := z6_u_forecast n (z4_at_one n) hZ5 (psi_deriv_neut n)
  obtain ⟨L₁, hL₁, f1⟩ := hU1 hn hK1 hK1r hK6 hP lam ε hε hε1 hlam hlam1
  obtain ⟨L₂, hL₂, f2⟩ := hSw hn hK1 hK1r hK6 hP hK4c lam ε hε hε1 hlam hlam1
  obtain ⟨L₃, hL₃, f3⟩ := hUf hn hK1 hK1r hP hK4c lam ε hε hε1 hlam hlam1
  refine ⟨max L₁ (max L₂ L₃), le_trans hL₁ (le_max_left _ _), fun L hL => ?_⟩
  obtain ⟨b₁, hb₁, g1⟩ := f1 L (le_trans (le_max_left _ _) hL)
  obtain ⟨b₂, hb₂, g2⟩ := f2 L (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL)
  obtain ⟨b₃, hb₃, g3⟩ := f3 L (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL)
  refine ⟨max b₁ (max b₂ b₃), le_trans hb₁ (le_max_left _ _), fun b hb => ?_⟩
  obtain ⟨τ₁, C₁, hτ₁, hC₁, e1⟩ := g1 b (le_trans (le_max_left _ _) hb)
  obtain ⟨τ₂, C₂, hτ₂, hC₂, e2⟩ := g2 b (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hb)
  obtain ⟨τ₃, C₃, hτ₃, hC₃, e3⟩ := g3 b (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hb)
  set τ := min τ₁ (min τ₂ τ₃)
  set C := max C₁ (max C₂ C₃)
  have hC1le : C₁ ≤ C := le_max_left _ _
  have hC2le : C₂ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hC3le : C₃ ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨τ, C, lt_min hτ₁ (lt_min hτ₂ hτ₃), hC₁.trans hC1le, ?_⟩
  intro Bbuf ω hω hω1 T0 hbal Ostar mult isWit θ hθ hmult
  dsimp only
  intro J st σu σs hfeas w hw
  have hw1 : ‖w‖ ≤ 1 + τ₁ := hw.trans (by linarith [min_le_left τ₁ (min τ₂ τ₃)])
  have hw2 : ‖w‖ ≤ 1 + τ₂ :=
    hw.trans (by linarith [le_trans (min_le_right τ₁ (min τ₂ τ₃)) (min_le_left τ₂ τ₃)])
  have hw3 : ‖w‖ ≤ 1 + τ₃ :=
    hw.trans (by linarith [le_trans (min_le_right τ₁ (min τ₂ τ₃)) (min_le_right τ₂ τ₃)])
  obtain ⟨h1K, h1q, h1f⟩ := e1 Bbuf ω hω hω1 T0 hbal Ostar mult isWit θ hθ hmult J st σu σs hfeas w hw1
  obtain ⟨h2K, h2q⟩ := e2 Bbuf ω hω hω1 T0 hbal Ostar mult isWit θ hθ hmult J st σu σs hfeas w hw2
  have h3U := e3 Bbuf ω hω hω1 T0 hbal Ostar mult isWit θ hθ hmult J st σu σs hfeas w hw3
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro g z
    cases g with
    | none =>
        refine ⟨(h1K z).1.trans (mul_le_mul_of_nonneg_right hC1le (dpow_nonneg n _)),
          (h1K z).2.trans (mul_le_mul_of_nonneg_right hC1le
            (Finset.sum_nonneg (fun _ _ => dpow_nonneg n _)))⟩
    | some g0 =>
        refine ⟨(h2K g0 z).1.trans (mul_le_mul_of_nonneg_right hC2le (dpow_nonneg n _)),
          (h2K g0 z).2.1.trans (mul_le_mul_of_nonneg_right hC2le
            (Finset.sum_nonneg (fun _ _ => dpow_nonneg n _)))⟩
  · intro g z
    refine ⟨(h2K g z).2.2.trans (mul_le_mul_of_nonneg_right hC2le (dpow_nonneg n _)),
      (h3U g).1.trans (mul_le_mul_of_nonneg_right hC3le (dpow_nonneg n _)),
      (h3U g).2.trans (mul_le_mul_of_nonneg_right hC3le
        (Finset.sum_nonneg (fun _ _ => dpow_nonneg n _)))⟩
  · intro q hq
    refine ⟨?_, ?_⟩
    · intro g z
      cases g with
      | none =>
          refine ⟨(h1q q hq z).1.trans (mul_le_mul_of_nonneg_right hC1le (dpow_nonneg n _)),
            (h1q q hq z).2.trans (mul_le_mul_of_nonneg_right hC1le
              (Finset.sum_nonneg (fun _ _ => dpow_nonneg n _)))⟩
      | some g0 =>
          refine ⟨(h2q q hq g0 z).1.trans (mul_le_mul_of_nonneg_right hC2le (dpow_nonneg n _)),
            (h2q q hq g0 z).2.1.trans (mul_le_mul_of_nonneg_right hC2le
              (Finset.sum_nonneg (fun _ _ => dpow_nonneg n _)))⟩
    · intro g z
      exact (h2q q hq g z).2.2.trans (mul_le_mul_of_nonneg_right hC2le (dpow_nonneg n _))
  · exact h1f.trans (mul_le_mul_of_nonneg_right hC1le
      (Finset.sum_nonneg (fun _ _ => dpow_nonneg n _)))

/-- **Target (large-`g` switch vanishing)**: switch differences vanish for `R < l_a` (`proof/shortening.md:107`). -/
theorem switch_vanish (n : ℕ) : SwitchVanishStmt n := switch_vanish_large_g n

/-! ## §3 Targets: `(Z8)`, `(Z9)`, `(Z10)`, `(Z11)` -/

/-- **Target `(Z8)`**: single-slot weighted difference sum (`proof/shortening.md:105`). -/
theorem z8_single_slot (n : ℕ) : Z8Stmt n :=
  z8_slot n (z3_dom n) (tree_ext_sum n)

/-- **Target `(Z9)`**: summed `L¹ + L²` bound (`proof/shortening.md:113`). -/
theorem z9_l1l2 (n : ℕ) : Z9Stmt n := z9_sq n

/-- **Target `(Z10)`**: individual bound, scalar forecast, and `1 + b*` product (`proof/shortening.md:119`). -/
theorem z10_indiv (n : ℕ) : Z10Stmt n := z10_cases n

/-- **Target `(Z11)`**: changed directional component bounds (`proof/shortening.md:125`). -/
theorem z11_component (n : ℕ) : Z11Stmt n := z11_cs n

/-- **Consumer bridge (`(G5)` root + `(Z11)`)**: direct composition with frozen `SCGeom.g5_root` (`proof/shortening.md:125`). -/
theorem z11_of_g5_root (n : ℕ) (hn : 2 ≤ n + 1) (hG5 : IfG5Root)
    {γ Cf Csf Cpc c' C9 : ℝ} (hγ : 0 < γ) (hCf : 1 ≤ Cf) (hCsf : 0 ≤ Csf) (hCpc : 0 ≤ Cpc)
    (hc' : 0 < c') (hC9 : 0 ≤ C9) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {ι Λ : Type} [Fintype ι] [DecidableEq ι] [Fintype Λ] [DecidableEq Λ]
        (D : SCGen.Diagram ι Λ) (hD : D.Pos) (ℓ₀ : Λ) {T Cset : Finset ι} {R : ι}
        (hT : D.Closed T) (hCset : D.Closed Cset) (hCT : Cset ⊆ T)
        (hper : ∀ x ∈ T, D.Periodic x → x ∈ Cset) (hR : R ∈ Cset) (hcard : T.card ≤ k)
        (m : ι → ℝ) (hm : ∀ x, 0 ≤ m x) (mv g : ℕ) (hmv : m R = mv)
        (B Z Ocard : ℝ) (hBdef : B = ∑ x ∈ Cset.erase R, m x) (hZ : 0 ≤ Z) (hO : 0 ≤ Ocard)
        (aoff : ι → ℝ) (haoff : ∀ x ∈ T \ Cset, D.FwdBd x (aoff x))
        (haoffr : ∀ x ∈ T \ Cset, aoff x ≤ Cf * SCGeom.dneg (Real.log (n + 1 : ℕ)) (γ * m x))
        (hL1 : D.massOn ℓ₀ Cset ≤ Cpc * Z)
        (hSF : ∀ ℓ, (D.pin R ℓ).massOn ℓ₀ Cset ≤ Csf * SCGeom.dneg (Real.log (n + 1 : ℕ)) (γ / 2 * B))
        (Dsup : Λ → ℝ),
        (∀ x, 0 ≤ Dsup x) → (∀ x, 0 ≤ (D.pin R x).massOn ℓ₀ T) →
        (∀ x, D.μ R x = ((n + 1 : ℕ) : ℝ)⁻¹ ^ mv) →
        (∑ x, Real.exp (c' * ((mv : ℝ) + g)) * ((n + 1 : ℕ) : ℝ) ^ mv * Dsup x ^ 2 ≤ C9 * Ocard) →
        z11DiagSum D ℓ₀ T R Dsup ≤
          C * Real.exp (-(min (c' / 4) ((γ / 2) * Real.log (n + 1 : ℕ) / 2)) *
              (∑ x ∈ T, m x + g)) * Real.sqrt (Z * Ocard) := by
  have hC5 : 0 ≤ Cf ^ (2 * k) * Csf * Cpc := by positivity
  obtain ⟨C, hC0, hZ11, _⟩ := z11_component n hn c' (γ / 2) (Cf ^ (2 * k) * Csf * Cpc) C9 0
    hc' (by positivity) hC5 hC9
  refine ⟨C, hC0, ?_⟩
  intro ι Λ _ _ _ _ D hD ℓ₀ T Cset R hT hCset hCT hper hR hcard m hm mv g hmv B Z Ocard
    hBdef hZ hO aoff haoff haoffr hL1 hSF Dsup hDs hmass hμ hDsq
  have hLlog : 0 ≤ Real.log (n + 1 : ℕ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n + 1 by omega))
  have hg5 := hG5 (le_of_lt hγ) hLlog hCf hCsf hCpc D hD ℓ₀ hT hCset hCT hper hR m hm B Z
    hBdef hZ aoff haoff haoffr hL1 hSF
  have hRT : R ∈ T := hCT hR
  have hmv_le : (mv : ℝ) ≤ ∑ x ∈ T, m x := by
    rw [← hmv]
    exact Finset.single_le_sum (fun x _ => hm x) hRT
  have hCf_pow : Cf ^ (2 * T.card) ≤ Cf ^ (2 * k) :=
    pow_le_pow_right₀ hCf (by omega)
  have hdneg_nonneg : 0 ≤ SCGeom.dneg (Real.log (n + 1 : ℕ)) (γ / 2 * (∑ x ∈ T, m x - m R)) := by
    unfold SCGeom.dneg; positivity
  have hg5' : ∑ x, D.μ R x * ((D.pin R x).massOn ℓ₀ T) ^ 2 ≤
      (Cf ^ (2 * k) * Csf * Cpc) * (1 + (mv : ℝ)) ^ 0 *
        SCGeom.dneg (Real.log (n + 1 : ℕ)) (γ / 2 * (∑ x ∈ T, m x - mv)) * Z := by
    rw [pow_zero, mul_one, ← hmv]
    have h1 : Cf ^ (2 * T.card) * Csf * Cpc * Z *
        SCGeom.dneg (Real.log (n + 1 : ℕ)) (γ / 2 * (∑ x ∈ T, m x - m R)) ≤
        Cf ^ (2 * k) * Csf * Cpc * SCGeom.dneg (Real.log (n + 1 : ℕ)) (γ / 2 * (∑ x ∈ T, m x - m R)) * Z := by
      have hprod : Cf ^ (2 * T.card) * Csf * Cpc ≤ Cf ^ (2 * k) * Csf * Cpc :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCf_pow hCsf) hCpc
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hprod hZ) hdneg_nonneg
      linarith
    exact hg5.trans h1
  exact hZ11 D ℓ₀ T R mv g (∑ x ∈ T, m x) Z Ocard Dsup hmv_le hZ hO hDs hmass hμ hg5' hDsq

/-- **Consumer bridge (`(G5)` second chain + `(Z11)` link)**: direct composition with frozen `SCGeom.g5_second_chain` (`proof/shortening.md:128`). -/
theorem z11_of_g5_second_chain (n : ℕ) (hn : 2 ≤ n + 1) (hG5 : IfG5SecondChain)
    {γ c₁ Cf Cb Cpc Csf Cq7 Cpiv c' C9 : ℝ}
    (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hc₁ : 0 < c₁) (hc₁γ : c₁ ≤ γ / 2)
    (hCf : 1 ≤ Cf) (hCb : 1 ≤ Cb) (hCpc : 0 ≤ Cpc) (hCsf : 0 ≤ Csf)
    (hCq7 : 0 ≤ Cq7) (hCpiv : 0 ≤ Cpiv) (hc' : 0 < c') (hC9 : 0 ≤ C9) (k : ℕ) :
    ∀ {ι Λ P I J K : Type} [Fintype ι] [DecidableEq ι] [Fintype Λ] [DecidableEq Λ]
      [Fintype P] [DecidableEq P] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
      [Fintype K] [DecidableEq K]
      (D : SCGen.Diagram ι Λ) (hD : D.Pos) (ℓ₀ : Λ) {T Cset : Finset ι} {R : ι}
      (hT : D.Closed T) (hCset : D.Closed Cset) (hCT : Cset ⊆ T)
      (hper : ∀ x ∈ T, D.Periodic x → x ∈ Cset) (hR : R ∈ Cset) (hcard : T.card ≤ k)
      (m : ι → ℝ) (hm : ∀ x, 0 ≤ m x) (B Z Ocard : ℝ) (hBdef : B = ∑ x ∈ Cset.erase R, m x)
      (hZ : 0 ≤ Z) (hO : 0 ≤ Ocard)
      (len : ℕ) (u : Fin (len + 1) → ι) (hu_inj : Function.Injective u) (huT : ∀ j, u j ∈ T)
      (huC : ∀ j, u j ∉ Cset) (hstep : ∀ j : Fin len, D.π (u j.castSucc) = u j.succ)
      (hlast : D.π (u (Fin.last len)) = R)
      (t : Fin (len + 1) → ℝ) (ht : ∀ j, 0 ≤ t j)
      (aoff : ι → ℝ) (haoff : ∀ x ∈ T \ Cset, D.FwdBd x (aoff x))
      (haoffr : ∀ x ∈ T \ Cset, aoff x ≤ Cf * SCGeom.dneg (Real.log (n + 1 : ℕ)) (γ * m x))
      (hbwd : ∀ j y, ∑ ℓ, D.A (u j) y ℓ * D.μ (D.π (u j)) ℓ ≤
        Cb * SCGeom.dneg (Real.log (n + 1 : ℕ)) (γ * t j))
      (hL1 : D.massOn ℓ₀ Cset ≤ Cpc * Z)
      (hSF : ∀ ℓ, (D.pin R ℓ).massOn ℓ₀ Cset ≤ Csf * SCGeom.dneg (Real.log (n + 1 : ℕ)) (γ / 2 * B))
      (pivR : Λ → I)
      (hG7 : ∑ i, (∑ ℓ ∈ univ.filter (fun ℓ => pivR ℓ = i),
          D.μ R ℓ * (D.pin R ℓ).massOn ℓ₀ Cset) ^ 2 ≤
        Cq7 * SCGeom.dneg (Real.log (n + 1 : ℕ)) (c₁ * (m R + B)) * Z)
      (pref : Λ → P) (piv : P → I) (hpiv : ∀ ℓ, piv (pref ℓ) = pivR ℓ)
      (Ã : Λ → P → ℝ) (hÃ0 : ∀ x p, 0 ≤ Ã x p)
      (hrel : ∀ x ℓ, D.A (u (Fin.last len)) x ℓ ≤ Ã x (pref ℓ))
      (hÃa : ∀ p, ∑ x, D.μ (u (Fin.last len)) x * Ã x p ≤
        Cf * SCGeom.dneg (Real.log (n + 1 : ℕ)) (γ * m (u (Fin.last len))))
      (hÃb : ∀ x, ∑ p, Ã x p * SCGeom.dneg (Real.log (n + 1 : ℕ)) (t (Fin.last len)) ≤ Cb)
      (pivv : Λ → J) (hpivv : ∀ i, ∑ x ∈ univ.filter (fun x => pivv x = i), D.μ (u 0) x ≤ Cpiv)
      (shift : J → K) (hsh : Function.Injective shift) (g : ℕ) (Dlink : K → ℝ),
      (∀ j, 0 ≤ Dlink j) →
      (∀ i, 0 ≤ ∑ x ∈ univ.filter (fun x => pivv x = i), D.μ (u 0) x * (D.pin (u 0) x).massOn ℓ₀ T) →
      (∑ j, Real.exp (c' * (g : ℝ)) * Dlink j ^ 2 ≤ C9 * Ocard) →
      z11LinkSum D ℓ₀ T (u 0) pivv shift Dlink ≤
        Real.sqrt ((Cpiv * ((Cf ^ 2 * Cb) ^ k * (Csf * Cpc + Cq7))) * C9) *
          Real.exp (-(c' / 2) * g) *
          SCGeom.dneg (Real.log (n + 1 : ℕ)) ((γ * c₁ / 2) / 2 * ∑ x ∈ T, m x) *
          Real.sqrt (Z * Ocard) := by
  intro ι Λ P I J K _ _ _ _ _ _ _ _ _ _ _ _ D hD ℓ₀ T Cset R hT hCset hCT hper hR hcard
    m hm B Z Ocard hBdef hZ hO len u hu_inj huT huC hstep hlast t ht aoff haoff haoffr hbwd
    hL1 hSF pivR hG7 pref piv hpiv Ã hÃ0 hrel hÃa hÃb pivv hpivv shift hsh g Dlink hDl hpos hDsq
  set C5 := Cpiv * ((Cf ^ 2 * Cb) ^ k * (Csf * Cpc + Cq7))
  have hC5 : 0 ≤ C5 := by positivity
  obtain ⟨_, _, _, hZ11link⟩ := z11_component n hn c' (γ * c₁ / 2) C5 C9 0
    hc' (by positivity) hC5 hC9
  have hLlog : 0 ≤ Real.log (n + 1 : ℕ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n + 1 by omega))
  have hg5 := hG5 hγ hγ1 hc₁ hc₁γ hLlog hCf hCb hCpc hCsf hCq7 hCpiv D hD ℓ₀ hT hCset hCT
    hper hR m hm B Z hBdef hZ len u hu_inj huT huC hstep hlast t ht aoff haoff haoffr hbwd
    hL1 hSF pivR hG7 pref piv hpiv Ã hÃ0 hrel hÃa hÃb pivv hpivv
  have hbase : 1 ≤ Cf ^ 2 * Cb := by nlinarith
  have hpow : (Cf ^ 2 * Cb) ^ T.card ≤ (Cf ^ 2 * Cb) ^ k := pow_le_pow_right₀ hbase hcard
  have hdneg_nonneg : 0 ≤ SCGeom.dneg (Real.log (n + 1 : ℕ)) (γ * c₁ / 2 * ∑ x ∈ T, m x) := by
    unfold SCGeom.dneg; positivity
  have hg5' : ∑ i, (∑ x ∈ univ.filter (fun x => pivv x = i),
        D.μ (u 0) x * (D.pin (u 0) x).massOn ℓ₀ T) ^ 2 ≤
      C5 * SCGeom.dneg (Real.log (n + 1 : ℕ)) (γ * c₁ / 2 * ∑ x ∈ T, m x) * Z := by
    have h1 : Cpiv * ((Cf ^ 2 * Cb) ^ T.card * (Csf * Cpc + Cq7) * Z *
        SCGeom.dneg (Real.log (n + 1 : ℕ)) (γ * c₁ / 2 * ∑ x ∈ T, m x)) ≤
        C5 * SCGeom.dneg (Real.log (n + 1 : ℕ)) (γ * c₁ / 2 * ∑ x ∈ T, m x) * Z := by
      have hfac : 0 ≤ Csf * Cpc + Cq7 := by positivity
      have h2 := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow hfac) hZ)
          hdneg_nonneg) hCpiv
      linarith
    exact hg5.trans h1
  exact hZ11link D ℓ₀ T (u 0) pivv shift hsh g (∑ x ∈ T, m x) Z Ocard Dlink
    hZ hO hDl hpos hg5' hDsq

/-! ## §4 Targets: Taylor contours, Fourier threshold law, all-path witness gate -/

/-- **Target §4 Taylor**: exact contour expansion and weight bound (`proof/shortening.md:134`). -/
theorem s4_taylor (n : ℕ) : S4TaylorStmt n :=
  s4_contour_expand n (z5_disk n) s4_contour_count

/-- **Target §4 Fourier**: phase representation of threshold test products (`proof/shortening.md:140`). -/
theorem s4_fourier : S4FourierStmt :=
  s4_fourier_prod s4_fourier_tail

/-- **Target §4 all-path gate**: zero-change gate, candidate count, and ball cardinality (`proof/shortening.md:161`). -/
theorem s4_allpath (n : ℕ) : S4AllPathStmt n := by
  classical
  intro hn hK1r hP hN5
  refine ⟨?_, ?_, graph_ball_card n⟩
  · intro L b T0 N Ostar mult isWit θ Blast lam hL hb hOs hθ hnowit
    have hW0 : ∀ v : Pos n, z1W (n + 1) Blast lam T0 Ostar mult isWit v = 0 := by
      intro v
      unfold z1W
      suffices h : ∑ w ∈ subPos T0 v, ∑ o ∈ Ostar,
          (if isWit w o then
            (mult o : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (-(1 - lam) * ((w.length - v.length : ℕ) : ℝ))
          else 0) = 0 by rw [h]; ring
      apply Finset.sum_eq_zero
      intro w hw
      apply Finset.sum_eq_zero
      intro o ho
      have hwT : w ∈ allPos T0 := (Finset.mem_filter.mp hw).1
      have hnot : ¬ isWit w o := fun h => hnowit ⟨w, hwT, o, hOs ho, h⟩
      simp [hnot]
    have hS0 : stopSet L b T0 (z1W (n + 1) Blast lam T0 Ostar mult isWit) θ = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro v hv
      have hle : θ v ≤ z1W (n + 1) Blast lam T0 Ostar mult isWit v := (Finset.mem_filter.mp hv).2.2
      rw [hW0 v] at hle
      linarith [(hθ v).1]
    have hst : stoppedFn L b T0 (z1W (n + 1) Blast lam T0 Ostar mult isWit) θ = fun _ => false := by
      funext v
      simp [stoppedFn, hS0]
    refine ⟨hS0, fun st σs ov hov w v hnb => ?_⟩
    rw [hst] at hov ⊢
    exact z4_no_stop n hn hK1r hP L b T0 st σs ov hL hb hov w v hnb
  · obtain ⟨C, hC0, hN5'⟩ := hN5
    have hW : WitnessCapStmt := witness_cap cancel_join
    set C1 : ℝ := C * (4 : ℝ) ^ 6 * ((n + 1 : ℕ) : ℝ) ^ 3
    set C2 : ℝ := 6 + 4 * Real.log (n + 1 : ℕ)
    have hd1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n + 1 by omega)
    have hdpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by linarith
    have hlog0 : 0 ≤ Real.log (n + 1 : ℕ) := Real.log_nonneg hd1
    refine ⟨C1, C2, by positivity, by positivity, ?_⟩
    intro V _ _ G _ hdeg v N hbb geo hgeo δ hδ hδ1 R
    have hsub : ((range (N + 1)).filter (fun i =>
        ∃ A : List V, A.length ≤ R + 2 ∧ ∃ o ∈ range (N + 1),
          IsNonNatArm G v geo δ 0 i o A)) ⊆
        (range (N + 1)).filter (fun i =>
          SC.Phi.Geo3.aPlus G v N i ≤ ((2 * R + 3 : ℕ) : ℕ∞)) := by
      intro i hi
      obtain ⟨hiR, A, hAlen, o, hoR, hArm⟩ := Finset.mem_filter.mp hi
      refine Finset.mem_filter.mpr ⟨hiR, ?_⟩
      have hiN : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hiR)
      have hoN : o ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hoR)
      have hA2 : 2 ≤ A.length := hArm.2.2.2.2.1
      set r := A.length - 1
      have hr1 : 1 ≤ r := by omega
      have hAr : A.length = r + 1 := by omega
      have haP := (hW G v N hbb geo hgeo δ 0 i o r A hδ hδ1 hiN hoN hr1 hAr hArm).1
      have hle : ((2 * r + 0 + 1 : ℕ) : ℕ∞) ≤ ((2 * R + 3 : ℕ) : ℕ∞) := by
        exact_mod_cast (show 2 * r + 0 + 1 ≤ 2 * R + 3 by omega)
      exact haP.trans hle
    have hcard : (((range (N + 1)).filter (fun i =>
        ∃ A : List V, A.length ≤ R + 2 ∧ ∃ o ∈ range (N + 1),
          IsNonNatArm G v geo δ 0 i o A)).card : ℝ) ≤
        ((SCLevels.capCntP G v N (2 * R + 3) : ℕ) : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    have hcnt := (hN5' V G hdeg v N hbb (2 * R + 3)).2
    have hfac_pos : 0 < (1 + ((2 * R + 3 : ℕ) : ℝ)) ^ 6 *
        ((n + 1 : ℕ) : ℝ) ^ (2 * (2 * R + 3) + 1) := by positivity
    have hCZ_nonneg : 0 ≤ C * SCLevels.zN5 G (n + 1) (SCLevels.bbList v N) := by
      have h0 : (0 : ℝ) ≤ ((SCLevels.capCntP G v N (2 * R + 3) : ℕ) : ℝ) := Nat.cast_nonneg _
      have h1 : 0 ≤ (C * SCLevels.zN5 G (n + 1) (SCLevels.bbList v N)) *
          ((1 + ((2 * R + 3 : ℕ) : ℝ)) ^ 6 *
            ((n + 1 : ℕ) : ℝ) ^ (2 * (2 * R + 3) + 1)) := by
        linarith
      exact nonneg_of_mul_nonneg_left h1 hfac_pos
    have hpoly : (1 + ((2 * R + 3 : ℕ) : ℝ)) ^ 6 ≤ (4 : ℝ) ^ 6 * Real.exp (6 * (1 + (R : ℝ))) := by
      have h1 : 1 + ((2 * R + 3 : ℕ) : ℝ) ≤ 4 * (1 + (R : ℝ)) := by push_cast; linarith
      have h2 : 1 + (R : ℝ) ≤ Real.exp (1 + (R : ℝ)) := by linarith [Real.add_one_le_exp (1 + (R : ℝ))]
      calc (1 + ((2 * R + 3 : ℕ) : ℝ)) ^ 6
          ≤ (4 * (1 + (R : ℝ))) ^ 6 := pow_le_pow_left₀ (by positivity) h1 6
        _ = (4 : ℝ) ^ 6 * (1 + (R : ℝ)) ^ 6 := mul_pow _ _ _
        _ ≤ (4 : ℝ) ^ 6 * (Real.exp (1 + (R : ℝ))) ^ 6 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h2 6) (by positivity)
        _ = (4 : ℝ) ^ 6 * Real.exp (6 * (1 + (R : ℝ))) := by
            rw [← Real.exp_nat_mul]; push_cast; ring_nf
    have hexp_d : ((n + 1 : ℕ) : ℝ) ^ (2 * (2 * R + 3) + 1) =
        ((n + 1 : ℕ) : ℝ) ^ 3 * Real.exp (4 * Real.log (n + 1 : ℕ) * (1 + (R : ℝ))) := by
      have he : 2 * (2 * R + 3) + 1 = 3 + 4 * (1 + R) := by omega
      rw [he, pow_add, ← Real.rpow_natCast ((n + 1 : ℕ) : ℝ) (4 * (1 + R)),
        Real.rpow_def_of_pos hdpos]
      congr 1
      push_cast; ring_nf
    have hcomb : (1 + ((2 * R + 3 : ℕ) : ℝ)) ^ 6 *
        ((n + 1 : ℕ) : ℝ) ^ (2 * (2 * R + 3) + 1) ≤
        (4 : ℝ) ^ 6 * ((n + 1 : ℕ) : ℝ) ^ 3 * Real.exp (C2 * (1 + (R : ℝ))) := by
      rw [hexp_d]
      calc (1 + ((2 * R + 3 : ℕ) : ℝ)) ^ 6 *
            (((n + 1 : ℕ) : ℝ) ^ 3 * Real.exp (4 * Real.log (n + 1 : ℕ) * (1 + (R : ℝ))))
          ≤ ((4 : ℝ) ^ 6 * Real.exp (6 * (1 + (R : ℝ)))) *
            (((n + 1 : ℕ) : ℝ) ^ 3 * Real.exp (4 * Real.log (n + 1 : ℕ) * (1 + (R : ℝ)))) :=
              mul_le_mul_of_nonneg_right hpoly (by positivity)
        _ = (4 : ℝ) ^ 6 * ((n + 1 : ℕ) : ℝ) ^ 3 *
            (Real.exp (6 * (1 + (R : ℝ))) * Real.exp (4 * Real.log (n + 1 : ℕ) * (1 + (R : ℝ)))) := by
              ring
        _ = (4 : ℝ) ^ 6 * ((n + 1 : ℕ) : ℝ) ^ 3 * Real.exp (C2 * (1 + (R : ℝ))) := by
              rw [← Real.exp_add]; congr 2; dsimp [C2]; ring
    calc (((range (N + 1)).filter (fun i =>
            ∃ A : List V, A.length ≤ R + 2 ∧ ∃ o ∈ range (N + 1),
              IsNonNatArm G v geo δ 0 i o A)).card : ℝ)
        ≤ ((SCLevels.capCntP G v N (2 * R + 3) : ℕ) : ℝ) := hcard
      _ ≤ (C * SCLevels.zN5 G (n + 1) (SCLevels.bbList v N)) *
            ((1 + ((2 * R + 3 : ℕ) : ℝ)) ^ 6 * ((n + 1 : ℕ) : ℝ) ^ (2 * (2 * R + 3) + 1)) := by
            linarith
      _ ≤ (C * SCLevels.zN5 G (n + 1) (SCLevels.bbList v N)) *
            ((4 : ℝ) ^ 6 * ((n + 1 : ℕ) : ℝ) ^ 3 * Real.exp (C2 * (1 + (R : ℝ)))) :=
            mul_le_mul_of_nonneg_left hcomb hCZ_nonneg
      _ = C1 * Real.exp (C2 * (1 + (R : ℝ))) * SCLevels.zN5 G (n + 1) (SCLevels.bbList v N) := by
            dsimp [C1]; ring

end CritFPTAS.SCShort
