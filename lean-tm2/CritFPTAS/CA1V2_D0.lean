import CritFPTAS.CA1V2_D0Role
import CritFPTAS.CA1V2_P16_alt_agyR2_Z4Env_Z2
import CritFPTAS.CA1V2_DartBase
import CritFPTAS.CA1V2_D0TimeGeom

/-! D0 estimates for the readout, after fixing the layout and Z2 rates. -/
noncomputable section
namespace CritFPTAS.CA1V2J
open AH CA2
namespace D0
open ConcreteCA1.L SC.Phi SCTransport SCLevelsN1518
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
set_option linter.defProp false
variable {d : ℕ}

/-! ## A common list price for both R19 and U7 -/

def rows (hd : 2 ≤ d) (ε : ℝ) : ConcreteD.RowCst :=
  { rawRows hd (cap hd ε) with C15 := perLevel hd, κ := levelRate hd }

theorem levels17 (hd : 2 ≤ d) : SCLevels.LVN17Stmt d :=
  SCLevels.lv_n17 hd (SCCutsPre.p4 hd)
    (SCCutsP2.p2_f_full_pc hd (SCCutsUL.comp_p2 hd (Comp2.p12 hd) (Comp2.p13 hd))
      (SCCutsUL.disc_p2 hd) (Comp2.sparseP2 hd)) (SCCutsP2.frow_fwdPart hd)

def static17 (hd : 2 ≤ d) (ε : ℝ) :=
  ConcreteD.Adv.n17_transfer hd (ConcreteD4.N.n17_rows4_proof hd) (levels17 hd)
    (rows hd ε) (by change 3 ≤ CmT; decide) ((show 3 ≤ 97 by decide).trans (cap_ge hd ε))
    (rowPath_cost hd) (Nat.cast_nonneg _) (perLevel_pos hd) (levelRate_pos hd) le_rfl

def padding (hd : 2 ≤ d) (ε : ℝ) : ℕ :=
  sitePrice d (small hd ε) + (layout hd ε).Bbuf + 4

def stops17 (hd : 2 ≤ d) (ε : ℝ) :=
  let rc := rows hd ε
  ConcreteEU4.N.n17_of_lvn17 hd (levels17 hd) rc.K rc.Cadm 4 rc.CB (padding hd ε)
    CmT (cap hd ε) rc.K₂ rc.C₂ (copies d) (rowPath hd) (coeff3 hd) (perLevel hd) (levelRate hd)
    le_rfl (by decide) ((show 3 ≤ 97 by decide).trans (cap_ge hd ε)) (rowPath_cost hd)
    (fun η _ => coeff3_nonneg hd η) (perLevel_pos hd) (levelRate_pos hd)

def path (hd : 2 ≤ d) (ε : ℝ) : PathFam := fun V _ _ G _ l =>
  (static17 hd ε).choose V G l + (stops17 hd ε).choose V G l + rowPath hd V G l + 2

theorem path_cost (hd : 2 ≤ d) (ε : ℝ) : IsPathCost d (path hd ε) :=
  isPathCost_add_const (isPathCost_add (isPathCost_add
    (static17 hd ε).choose_spec.choose_spec.choose_spec.choose_spec.1
    (stops17 hd ε).choose_spec.1) (rowPath_cost hd)) (by norm_num : (0 : ℝ) ≤ 2)

def read13 (hd : 2 ≤ d) (ε : ℝ) :=
  let f := (static17 hd ε).choose_spec
  let s := f.choose_spec.choose_spec.choose_spec.2.2
  let wc := ConcreteD.Adv.wcover_rows_proof (d := d)
  let bc := ConcreteD.Adv.bcover_rows_proof (d := d)
  RD13L.rd13_fields_dom hd (path hd ε) (path_cost hd ε) f.choose wc.choose bc.choose
    bc.choose_spec.choose s.1 wc.choose_spec.1 bc.choose_spec.choose_spec.1
    bc.choose_spec.choose_spec.2.1 f.choose_spec.choose f.choose_spec.choose_spec.choose s.2.1 s.2.2.1

theorem path_bounds (hd : 2 ≤ d) (ε : ℝ) :
    ConcreteEU4.ZLe d (static17 hd ε).choose (path hd ε) ∧
    ConcreteEU4.ZLe d (stops17 hd ε).choose (path hd ε) ∧
    ConcreteEU4.ZLe d (rowPath hd) (path hd ε) := by
  have ha := (static17 hd ε).choose_spec.choose_spec.choose_spec.choose_spec.1
  have hb := (stops17 hd ε).choose_spec.1
  have hc := rowPath_cost hd
  refine ⟨?_, ?_, ?_⟩ <;> intro V _ _ G _ hdeg l <;>
    have h₁ := (ha.choose_spec.choose_spec.2 V G hdeg).1 l <;>
    have h₂ := (hb.choose_spec.choose_spec.2 V G hdeg).1 l <;>
    have h₃ := (hc.choose_spec.choose_spec.2 V G hdeg).1 l <;>
    unfold path <;> linarith only [h₁,h₂,h₃]

theorem path_N5 (hd : 2 ≤ d) (ε : ℝ) : ConcreteEU4.ZDom d (path hd ε) :=
  ConcreteEU4.zDom_of_le (stops17 hd ε).choose_spec.2.1 (path_bounds hd ε).2.1

/-! ## Prices for U3, U5 and U7 -/

def words (hd : 2 ≤ d) (ε : ℝ) :=
  SC.Words.w3_forall (g := gap d (small hd ε)) (c₁ := span d (small hd ε))
    hd ((show 2 ≤ 6 by decide).trans (le_max_left _ _))

def proj5 (hd : 2 ≤ d) (ε : ℝ) : ℝ :=
  SC.Proj.CK5 (d-1) (layout hd ε).Lblk (layout hd ε).Bbuf

def proj6 (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε) :=
  blocks_spec_k6 hd (small_pos hd h) (len d (small hd ε)) (le_max_right _ _)
    (bblkT d (small hd ε)) le_rfl

def count5 (hd : 2 ≤ d) (ε : ℝ) :=
  ConcreteEU4.N.fcount_of_n5 hd (SCLevels.lv_n5 hd (SCCutsPre.p4 hd))
    (copies d) (cap hd ε) ((show 1 ≤ 97 by decide).trans (cap_ge hd ε))

def countRho (hd : 2 ≤ d) (ε : ℝ) :=
  ConcreteEU4.N.rhocount_of_n5 hd (SCLevels.lv_n5 hd (SCCutsPre.p4 hd))
    (copies d) CmT (cap hd ε) (by decide) ((show 1 ≤ 97 by decide).trans (cap_ge hd ε))

theorem stopSlope_pos (hd : 2 ≤ d) : 0 < (stopSlope hd : ℝ) :=
  Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 4) (stopSlope_ge hd))

def n9loss (hd : 2 ≤ d) : ℝ :=
  SCLevels.epsN9 d (1/2 - 1/(4 : ℕ)) CmT (1/(stopSlope hd : ℝ))

theorem n9loss_pos (hd : 2 ≤ d) : 0 < n9loss hd := by
  have := stopSlope_pos hd
  have := log_pos_of_two_le hd
  unfold n9loss SCLevels.epsN9 CmT
  have hx : 0 < (1/2 - 1/(4 : ℕ) : ℝ) := by norm_num
  positivity

def count9 (hd : 2 ≤ d) :=
  ConcreteEU4.N.n9p_of_lvn9w hd
    (SCLevels.lv_n9w hd (k3iface_nonroot hd) (SCCutsPre.cut_markov hd))
    (ConcreteEU4.N.kl_lift_jointLaw2 hd) 4 (SCCutsPre.p1 hd).choose 4 3 (copies d)
    CmT (stopSlope hd) (copies d) (n9loss hd) le_rfl (by decide) (by decide)
    ((show 1 ≤ 4 by decide).trans (stopSlope_ge hd)) (Nat.cast_nonneg _) (n9loss_pos hd) le_rfl

def stopRate (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε) :=
  (stops17 hd ε).choose_spec.2.2 (small hd ε) (levelRate hd / 2) (small_pos hd h)
    (half_pos (levelRate_pos hd)) (half_lt_self (levelRate_pos hd))

def upperB (hd : 2 ≤ d) (ε : ℝ) : ℝ := 3 * Real.log d / (cap hd ε : ℝ)

theorem upperB_lt (hd : 2 ≤ d) {ε : ℝ} (h : 0 < ε) :
    upperB hd ε * stopSlope hd < beta hd ε := by
  have hb := beta_pos hd h
  have hc : 0 < (cap hd ε : ℝ) :=
    Nat.cast_pos.mpr ((show 0 < 97 by decide).trans_le (cap_ge hd ε))
  have ht : 3 * Real.log d * stopSlope hd / beta hd ε < (cap hd ε : ℝ) := by
    unfold cap
    rw [Nat.cast_add]
    exact lt_add_of_pos_of_le (Nat.cast_pos.mpr (by decide : 0 < initialCap)) (Nat.le_ceil _)
  unfold upperB
  rw [div_mul_eq_mul_div, div_lt_iff₀ hc, mul_comm (beta hd ε)]
  exact (div_lt_iff₀ hb).mp ht

theorem list_absorbed (hd : 2 ≤ d) :
    4 * listRate d ≤ stopSlope hd * (levelRate hd / 2) := by
  have ht : 8 * listRate d / levelRate hd ≤ (stopSlope hd : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (by unfold stopSlope; omega))
  linarith only [(div_le_iff₀ (levelRate_pos hd)).mp ht]

def reserve (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε) : ℝ :=
  (1 + |proj5 hd ε| + |(proj6 hd ε h).choose| + |(layout hd ε).BZ12| +
    |(words hd ε).choose| + |coeff3 hd (small hd ε)| + 1 / small hd ε) *
    ((d : ℝ) + 2) ^ padding hd ε

theorem reserve_pos (hd : 2 ≤ d) {ε : ℝ} (h : 0 < ε) : 0 < reserve hd ε h := by
  have := small_pos hd h
  unfold reserve
  positivity

def stops (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε) : ConcreteD.StopsCst where
  CB := 3
  M := stopSlope hd
  Nst := firstTest hd + padding hd ε
  A0 := 4
  M1 := stopSlope hd
  Ce := |proj5 hd ε| + reserve hd ε h
  eps := early hd ε
  β := beta hd ε
  κ := levelRate hd / 64
  κ₁ := levelRate hd / 16
  lo := 0
  hi := 1
  Cobs := reserve hd ε h
  Cg := listRate d
  bp := upperB hd ε
  C5 := (count5 hd ε).choose
  C15 := perLevel hd + reserve hd ε h
  κN := levelRate hd / 2
  CK := |proj5 hd ε|
  α := alphaK5T d (small hd ε)
  ω := omegaT d (early hd ε)
  CJ := copies d
  b := 3 * Real.log d / 97
  Crho := (countRho hd ε).choose
  C9 := (count9 hd).choose
  c1 := Real.log d / 8
  c2 := Real.log d / (64 * CmT * (stopSlope hd : ℝ))
  Kw := (words hd ε).choose
  Cb := reserve hd ε h
  δW := levelRate hd / 16
  δ' := small hd ε
  ε' := small hd ε
  κ'' := levelRate hd / 4
  κ' := levelRate hd / 2
  c17 := (stopRate hd ε h).choose
  C17 := (stopRate hd ε h).choose_spec.choose
  CZ2 := reserve hd ε h
  Cx := reserve hd ε h
  ηx := small hd ε / 2
  Kmult := copies d
  c0 := padding hd ε

theorem small_le_early (hd : 2 ≤ d) {ε : ℝ} (h : 0 < ε) : small hd ε ≤ early hd ε :=
  (div_le_self (beta_pos hd h).le (by linarith [Nat.cast_nonneg (α := ℝ) (cap hd ε)] :
    (1 : ℝ) ≤ 64 * ((cap hd ε : ℝ) + 1))).trans (min_le_left _ _)

theorem projection_loss (hd : 2 ≤ d) {ε : ℝ} (h : 0 < ε) :
    (1 - alphaK5T d (small hd ε) * (1 - omegaT d (early hd ε))) * Real.log d ≤ early hd ε := by
  have hl := log_pos_of_two_le hd
  have he := early_pos hd h
  have ho : 0 ≤ 1 - omegaT d (early hd ε) := by
    linarith only [(paramOK_T hd he).lt_quarter]
  have ha : alphaK5T d (early hd ε) ≤ alphaK5T d (small hd ε) :=
    sub_le_sub_left (div_le_div_of_nonneg_right (small_le_early hd h) (by positivity)) _
  exact (mul_le_mul_of_nonneg_right (sub_le_sub_left (mul_le_mul_of_nonneg_right ha ho) _)
    hl.le).trans ((u5_side hd he).trans (half_le_self he.le))

theorem stops_side (hd : 2 ≤ d) {ε : ℝ} (h : 0 < ε) : (stops hd ε h).Side d := by
  have hg := stopSlope_ge hd
  have hm := stopSlope_pos hd
  have h1 := (show 1 ≤ 4 by decide).trans hg
  have he := early_pos hd h
  have hr := reserve_pos hd h
  have hk := levelRate_pos hd
  have hp := small_pos hd h
  have hl := log_pos_of_two_le hd
  have hc : 0 < (CmT : ℝ) := by norm_num [CmT]
  have hj : early hd ε ≤ Real.log d / 64 :=
    (min_le_left _ _ : early hd ε ≤ loss d ε).trans (min_le_right _ _)
  have hj' : early hd ε ≤ Real.log d / (64 * CmT * (stopSlope hd : ℝ)) :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hx : 0 ≤ listRate d := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ d + 2 by linarith [Nat.cast_nonneg (α := ℝ) d])
    unfold listRate
    positivity
  unfold ConcreteD.StopsCst.Side
  simp only [stops, Nat.cast_ofNat]
  refine ⟨h1,(beta_pos hd h).le,by positivity,by linarith only [hk],by linarith only [hk],
    hx,list_absorbed hd,hr.le,upperB_lt hd h,(count5 hd ε).choose_spec.1,
    add_nonneg (perLevel_pos hd).le hr.le,hd,by decide,hg,h1,he.le,abs_nonneg _,
    le_add_of_nonneg_right hr.le,projection_loss hd h,by positivity,?_,?_,?_,by positivity,?_,
    (countRho hd ε).choose_spec.1,Nat.cast_nonneg _,(count9 hd).choose_spec.1,
    (words hd ε).choose_spec.1,hr.le,by positivity,by linarith only [hk],by linarith only [hk],
    hp,le_rfl,(stopRate hd ε h).choose_spec.choose_spec.1,
    (stopRate hd ε h).choose_spec.choose_spec.2.1,hr.le,hr.le,(half_pos hp).le,half_lt_self hp⟩
  · linarith only [hl,hj]
  · rw [mul_div_cancel_right₀ _ hm.ne']
    linarith only [hl,hj]
  · linarith only [hl]
  · exact lt_min (by linarith only [hl,hj]) (by linarith only [he,hj'])

def u7 (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε) :=
  let est := ConcreteEU4.u7m3_at (stops hd ε h) (stops_side hd h)
  est.choose_spec.2 est.choose est.choose_spec.1 le_rfl

def obstacle (hd : 2 ≤ d) (ε : ℝ) : ℝ := (padding hd ε : ℝ) + 1

def b26 (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε) :=
  let e := (u7 hd ε h).choose_spec.choose_spec.choose_spec.choose_spec
  SCB26.target_b26_iface hd (path_cost hd ε) e.1 e.2.1
    (show 0 < obstacle hd ε by unfold obstacle; positivity)

/-! ## Constants of the fixed smooth densities (shortening.md:13,143)

`ContDiffBump.normed` reads the opaque choice `someContDiffBumpBase ℝ`, so
no bound on its derivatives or Fourier decay follows from the layout.
Fix their sizes here, before the tube and the radii (BUMP-check (a1)). -/
section Bumps
open MeasureTheory

/-- Literal copy of `D8.minusBump` (equal by `rfl`). -/
def minusBump0 : ContDiffBump (1/8 : ℝ) := ⟨1/32, 1/16, by norm_num, by norm_num⟩

/-- Suprema on `[0,1]` of the derivatives of both normalized bumps. -/
def bumpDeriv : ℝ :=
  sSup ((fun s => |deriv (SC.Phi.N2.thBump.normed volume) s|) '' Set.Icc (0:ℝ) 1) +
  sSup ((fun s => |deriv (minusBump0.normed volume) s|) '' Set.Icc (0:ℝ) 1)

/-- `D8.density` at `thDens = thBump.normed volume`; equal to
`P25.fourierBound (plan …)` by `rfl`. -/
def fourierSup : ℝ :=
  ⨆ ξ : ℝ, ‖((Real.pi * (1 + ξ^2) : ℝ) : ℂ) * FourierTransform.fourier
    (fun t : ℝ => ((Real.smoothTransition (t+1) *
      SCShort.thTail (SC.Phi.N2.thBump.normed volume) t : ℝ) : ℂ)) ξ‖

def bumpCost : ℝ := bumpDeriv + fourierSup

end Bumps

/-! ## Universal 1D bounds for the fixed smooth bump and promotion step

Moved unchanged from `CA1V2_P16_alt_agy_RowBounds.lean` (section `SmoothConsts`) in
Revision 7, with `D8.minusBump` replaced by `minusBump0` (equal by `rfl`), so that the
tube can read the `d`-only constant `outputConst`. RowBounds re-exports these names. -/

section SmoothConsts
open MeasureTheory

private lemma hStep_smooth : ContDiff ℝ 2 SC.Phi.N2.hStep :=
  (SC.Phi.N2.K0_ok.2.2.2.2.2.2.1 2)

private lemma hStep_mem_Icc (s : ℝ) : 0 ≤ SC.Phi.N2.hStep s ∧ SC.Phi.N2.hStep s ≤ 1 :=
  SC.Phi.N2.K0_ok.2.2.2.2.2.2.2.1 s

private lemma thBump_smooth : ContDiff ℝ 2 (SC.Phi.N2.thBump.normed volume) :=
  SC.Phi.N2.thBump.contDiff_normed

private lemma minusBump_smooth : ContDiff ℝ 2 (minusBump0.normed volume) :=
  minusBump0.contDiff_normed

private lemma compact_bound_Icc {f : ℝ → ℝ} (hf : Continuous f) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ s ∈ Set.Icc (0 : ℝ) 1, |f s| ≤ M := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (0 : ℝ) 1) hf.continuousOn
  refine ⟨max 1 M, le_max_left _ _, fun s hs => ?_⟩
  simpa only [Real.norm_eq_abs] using (hM s hs).trans (le_max_right _ _)

private lemma exists_smooth_consts :
    ∃ Mf Mfd Mhd : ℝ, 1 ≤ Mf ∧ 1 ≤ Mfd ∧ 1 ≤ Mhd ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1,
        |SC.Phi.N2.thBump.normed volume s| ≤ Mf ∧
        |minusBump0.normed volume s| ≤ Mf ∧
        |deriv (SC.Phi.N2.thBump.normed volume) s| ≤ Mfd ∧
        |deriv (minusBump0.normed volume) s| ≤ Mfd ∧
        |deriv SC.Phi.N2.hStep s| ≤ Mhd) := by
  obtain ⟨M1, hM1, hb1⟩ := compact_bound_Icc thBump_smooth.continuous
  obtain ⟨M2, hM2, hb2⟩ := compact_bound_Icc minusBump_smooth.continuous
  obtain ⟨M3, hM3, hb3⟩ := compact_bound_Icc (thBump_smooth.continuous_deriv (by norm_num))
  obtain ⟨M4, hM4, hb4⟩ := compact_bound_Icc (minusBump_smooth.continuous_deriv (by norm_num))
  obtain ⟨M5, hM5, hb5⟩ := compact_bound_Icc (hStep_smooth.continuous_deriv (by norm_num))
  refine ⟨max M1 M2, max M3 M4, M5, le_trans hM1 (le_max_left _ _),
    le_trans hM3 (le_max_left _ _), hM5, fun s hs =>
    ⟨(hb1 s hs).trans (le_max_left _ _), (hb2 s hs).trans (le_max_right _ _),
     (hb3 s hs).trans (le_max_left _ _), (hb4 s hs).trans (le_max_right _ _), hb5 s hs⟩⟩

def bumpMax : ℝ := exists_smooth_consts.choose
def bumpDerivMax : ℝ := exists_smooth_consts.choose_spec.choose
def stepDerivMax : ℝ := exists_smooth_consts.choose_spec.choose_spec.choose

lemma smooth_consts_spec :
    1 ≤ bumpMax ∧ 1 ≤ bumpDerivMax ∧ 1 ≤ stepDerivMax ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1,
        |SC.Phi.N2.thBump.normed volume s| ≤ bumpMax ∧
        |minusBump0.normed volume s| ≤ bumpMax ∧
        |deriv (SC.Phi.N2.thBump.normed volume) s| ≤ bumpDerivMax ∧
        |deriv (minusBump0.normed volume) s| ≤ bumpDerivMax ∧
        |deriv SC.Phi.N2.hStep s| ≤ stepDerivMax) :=
  exists_smooth_consts.choose_spec.choose_spec.choose_spec

lemma bumpMax_ge_one : 1 ≤ bumpMax := smooth_consts_spec.1
lemma bumpDerivMax_ge_one : 1 ≤ bumpDerivMax := smooth_consts_spec.2.1
lemma stepDerivMax_ge_one : 1 ≤ stepDerivMax := smooth_consts_spec.2.2.1

/-- Explicit `d`-only constant bounding `unitOutput` relative to `sup ‖R‖`. -/
def outputConst (d : ℕ) : ℝ :=
  3 * max (bumpDerivMax) (max stepDerivMax 1) * (1 + bumpMax) * bumpMax ^ (2 * (d + 1)) +
    4 * stepDerivMax * (1 + bumpMax) * bumpMax ^ (2 * (d + 1))

lemma outputConst_nonneg (d : ℕ) : 0 ≤ outputConst d := by
  have h1 : 0 ≤ bumpMax := by linarith [bumpMax_ge_one]
  have h2 : 0 ≤ bumpDerivMax := by linarith [bumpDerivMax_ge_one]
  have h3 : 0 ≤ stepDerivMax := by linarith [stepDerivMax_ge_one]
  unfold outputConst
  positivity

end SmoothConsts

/-! ## B26, the two copies, ties and activity

Specialize the instance theorem at the B26 output first. Its six numbers
include the W9 decoration radius. Use the same two losses for B30 and H60.
-/
section Tube
variable (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε)

def base0 : ℝ := 1 + (2 ^ d + reserve hd ε h + tagPrice d (small hd ε) + 4 * (d : ℝ))

theorem base0_ge : 1 ≤ base0 hd ε h :=
  le_add_of_nonneg_right (by
    have := reserve_pos hd h
    have := tagPrice_pos hd (small hd ε)
    positivity)

def kbd :=
  let b := (b26 hd ε h).choose_spec.choose_spec.choose_spec
  SCB25.target_kbd_inst hd (fun {_} => SC.Words.w9_witness)
    (layout hd ε).g (padding hd ε) b.2.2.2.1 b.2.2.1 (SCB25.cPiB25_nonneg d) (base0_ge hd ε h)

def kbdSpec :=
  (kbd hd ε h).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec

def b30 :=
  SCB25.b30Main_of_target (d := d) (layout hd ε).g (layout hd ε).Caux _ (obstacle hd ε)
    (SCB25.cPiB25_nonneg d) (by unfold obstacle; positivity) (kbdSpec hd ε h).2.1

def tieCount : ℝ :=
  ((words hd ε).choose / (min (small hd ε / 2) 1) ^ 5) ^ 2

def ties :=
  SCB25.ties_inst SCTies.h60_fixed_recv (show 0 ≤ tieCount hd ε by unfold tieCount; positivity)
    (half_pos (small_pos hd h)).le (half_lt_self (small_pos hd h))
    (show 0 ≤ CextT d by unfold CextT; positivity) (SCB25.cPiB25_nonneg d)
    (kbdSpec hd ε h).2.2.1 ((kbdSpec hd ε h).2.2.2.1.trans (by norm_num))

def tolerance : SCB25.KBDTol :=
  let k := (kbd hd ε h).choose_spec
  let b := b30 hd ε h
  ⟨k.choose, k.choose_spec.choose, k.choose_spec.choose_spec.choose_spec.choose,
   k.choose_spec.choose_spec.choose_spec.choose_spec.choose, b.choose, b.choose_spec.choose,
   b.choose_spec.choose_spec.choose, b.choose_spec.choose_spec.choose_spec.choose,
   (ties hd ε h).choose⟩

theorem tolerance_pos : (tolerance hd ε h).Pos := by
  obtain ⟨_,a,b,c,_,e,f,_⟩ := kbdSpec hd ε h
  obtain ⟨g,i,j,k,_⟩ := (b30 hd ε h).choose_spec.choose_spec.choose_spec.choose_spec
  exact ⟨a,b,c,e,f,g,i,j,k,(ties hd ε h).choose_spec.1⟩

/-- The stage constant of the W5 replay, per unit of degree: three
choices times the replay unit `3 * (2048 * b)^2`, with `b` the W3/W4
stage base (`w4C d` with the span, sign and run factors). It depends on
d alone and is paid before the reference activity. -/
def stageUnit (d : ℕ) : ℝ :=
  3 * (3 * (2048 * max 1 (w4C d * ((d:ℝ)+2) * (2 * (d:ℝ)) ^ 2 * KrunT ^ 4)) ^ 2)

/-- A reference activity for the three load bounds. Include the cost
of tags, shortening, projections and the replay stages in the prefactor
before selecting the reference activity. -/
def envelope : ℝ :=
  2 + reserve hd ε h + tieCount hd ε + |SCAn.A20.a20C (layout hd ε).ε0| +
    |(u7 hd ε h).choose_spec.choose_spec.choose| + |(u7 hd ε h).choose_spec.choose_spec.choose_spec.choose| +
    |stageUnit d|

theorem envelope_pos : 0 < envelope hd ε h := by
  have := reserve_pos hd h
  unfold envelope tieCount
  positivity

def reference (τ : SCB25.KBDTol) : ℝ :=
  min (small hd ε) (min τ.q τ.ρ) /
    (2 * (1 + envelope hd ε h + |(words hd ε).choose / epsM4T τ ^ 5|))

def source (τ : SCB25.KBDTol) : ConcreteB.SrcConst where
  ρ₀ := reference hd ε h τ
  Ccyc := envelope hd ε h
  Cscal := envelope hd ε h
  CUs := reserve hd ε h
  ηE := min (τ.η / 2) (small hd ε / 65536)
  Cenl := envelope hd ε h
  εM4 := epsM4T τ
  CεM4 := max 1 ((words hd ε).choose / epsM4T τ ^ 5)
  CmM4 := padding hd ε
  ρmax := min τ.ρ (reference hd ε h τ)

/-- Leave room for the trajectory loss and time support on the same row. -/
theorem etaE_fine (τ : SCB25.KBDTol) :
    (source hd ε h τ).ηE ≤ small hd ε / 65536 :=
  min_le_right _ _

theorem etaE_half (τ : SCB25.KBDTol) :
    (source hd ε h τ).ηE ≤ small hd ε / 2 :=
  (etaE_fine hd ε h τ).trans (by linarith only [small_pos hd h])

theorem etaE_le_small (τ : SCB25.KBDTol) :
    (source hd ε h τ).ηE ≤ small hd ε :=
  (etaE_half hd ε h τ).trans (half_le_self (small_pos hd h).le)

theorem source_ok (τ : SCB25.KBDTol) (hτ : τ.Pos) : (source hd ε h τ).Ok := by
  obtain ⟨_,_,_,_,hr,hη,_,_,_,hq⟩ := hτ
  have hp := small_pos hd h
  have he := envelope_pos hd ε h
  have h0 : 0 < reference hd ε h τ := by unfold reference; positivity
  exact ⟨h0,he.le,he.le,(reserve_pos hd h).le,lt_min (half_pos hη) (div_pos hp (by norm_num)),he.le,
    lt_min (half_pos hη) one_pos,le_max_left _ _,
    show 1 ≤ padding hd ε by unfold padding; omega,lt_min hr h0⟩

def activity :=
  ConcreteC4.N.act_exists (source hd ε h (tolerance hd ε h))
    (source_ok hd ε h _ (tolerance_pos hd ε h)) _ (tolerance_pos hd ε h)

/-- The unified continuation rate of the named R2 kernel (W3 continuations, K5 links, K6 arms). -/
def contRate : ℝ :=
  max (thetaW d * Real.exp (small hd ε)) ((d : ℝ)⁻¹ * Real.exp (early hd ε))

/-- The (W3) span coefficient of a marked word (`SC.Words.span_free`). -/
def namedG : ℕ := span d (small hd ε) + 2 * gap d (small hd ε) + 4

/-- The per-degree price reserved by `reference` (`degPrice / activity`). -/
def namedΓ : ℝ := 1 + envelope hd ε h + |(words hd ε).choose / epsM4T (tolerance hd ε h) ^ 5|

/-- The R2 load constant: replay stage, count and channel ceiling of the first degree. -/
def namedC : ℝ :=
  stageUnit d * namedΓ hd ε h * max 1 (Real.sqrt 3 * (6 * ((d : ℝ) - 1) *
    (1 + Real.sqrt (reserve hd ε h / (1 - Real.exp (-(small hd ε))) ^ 2) +
      |proj5 hd ε| + outputConst d * reserve hd ε h)))

/-- The cap of the P16 constant inequality (T2). -/
def namedCap : ℝ :=
  Real.sqrt ((tolerance hd ε h).χ / (2 * namedC hd ε h ^ 2 *
    (64 * ((namedG hd ε : ℝ) + 1) ^ 2 / (1 - contRate hd ε) ^ 4 * envelope hd ε h + 1)))

/-- RD12 uses the W3 bound for this gap and this span. Allow both
physical signs per occurrence in the final power. -/
def fibrePrice : ℝ :=
  RD12L.w3CW (words hd ε).choose (small hd ε) (w4C d * ((d : ℝ) + 2)) (2 * (d : ℝ)) KrunT

/- The three forecast prices at radius one. This gives uniform upper
bounds throughout [0,1], so none of these constants uses the tube. -/
def forecastDeg : ℝ :=
  let s := Real.exp (-(small hd ε / 4))
  let A := (2 : ℝ) ^ d * fibrePrice hd ε ^ 2
  let B := ((d : ℝ) - 1) * |proj5 hd ε|
  (4 * A * (1 + B * s / (1 - s) ^ 2)) *
    Real.exp ((small hd ε / 2 + 1) * (namedG hd ε : ℝ) + 2 * 1)

def forecastPref : ℝ :=
  let g := gap d (small hd ε)
  (1 - Real.exp (-(small hd ε / 4)))⁻¹ * (4 * (d : ℝ) * (1 + (g : ℝ)) ^ 3) *
    Real.exp ((small hd ε / 2 + 1) * ((g + 1 : ℕ) : ℝ))

def forecastN16 : ℝ :=
  max (1 + Real.exp 1 * (1 - Real.exp (-((stops hd ε h).δW / 2)))⁻¹)
    (Real.sqrt (reserve hd ε h / (1 - Real.exp (-(small hd ε))) ^ 2))

def forecastVar : ℝ :=
  let iL := (1 - thetaW d * Real.exp (2 * small hd ε))⁻¹
  let iG := (1 - (d : ℝ)⁻¹ * Real.exp (2 * early hd ε))⁻¹
  (d : ℝ) * (2 * forecastPref hd ε * forecastDeg hd ε * iL * iG) * forecastN16 hd ε h

def forecastDisc : ℝ :=
  let g := gap d (small hd ε)
  let iL := (1 - thetaW d * Real.exp (2 * small hd ε))⁻¹
  let iG := (1 - (d : ℝ)⁻¹ * Real.exp (2 * early hd ε))⁻¹
  let ker := forecastDeg hd ε *
    (8 * (namedG hd ε : ℝ) * iL * iG +
      4 * iL ^ 2 * iG + 4 * iL * iG ^ 2 + 2 * (4 * (g : ℝ) + 1) * iL * iG)
  ((d : ℝ) - 1) * (d : ℝ) * forecastPref hd ε * forecastN16 hd ε h * ker *
    Real.sqrt (2 * SCB25.cPiB25 d * (envelope hd ε h + 1))

/-- The geometric, quadratic variation and collision budgets for (B28).
The factor four allows the enlarged score to keep one quarter of the static score. -/
def forecastCap : ℝ :=
  min 1 (min (1 / (2 * (1 + |forecastDeg hd ε|)))
    (min (Real.sqrt ((tolerance hd ε h).ξ /
      (8 * (1 + forecastVar hd ε h ^ 2) * (envelope hd ε h + 1))))
      ((tolerance hd ε h).χ / (32 * (1 + |forecastDisc hd ε h|)))))

theorem forecastCap_pos : 0 < forecastCap hd ε h := by
  have he := envelope_pos hd ε h
  have hχ := (tolerance_pos hd ε h).1
  have hξ := (tolerance_pos hd ε h).2.2.2.1
  exact lt_min one_pos (lt_min (by positivity) (lt_min (Real.sqrt_pos.mpr (by positivity))
    (by positivity)))

/-! Uniform link costs. The U5 and high-level moment witnesses are fixed
before the analytic radius. In particular no graph, input, observation,
word, quadrature or tentative radius occurs among their parameters. -/

namespace Link
open Finset ConcreteD SCLevels
open scoped Classical

/- The shifted N15 constants have the same numerical parameters as the
shifted laws used for the stopped links. The admissibility price of a
certified row is twice the original certificate price plus six. -/
def adm (hd : 2 ≤ d) : ℕ := 2 * ((SCCutsPre.p1 hd).choose + 3)

def δeffSh : ℝ :=
  min (D0.markLoss hd)
    (lv_n14 hd (openNodes_proof hd) (D0.geometry hd) (D0.walkLen hd)
      (D0.geometry_ok hd) (D0.geometry_tree hd)).choose

lemma δeffSh_pos : 0 < δeffSh hd :=
  lt_min (D0.markLoss_pos hd)
    (lv_n14 hd (openNodes_proof hd) (D0.geometry hd) (D0.walkLen hd)
      (D0.geometry_ok hd) (D0.geometry_tree hd)).choose_spec.1

lemma δeffSh_le_markLoss : δeffSh hd ≤ D0.markLoss hd := min_le_left _ _

lemma δeffSh_le_n14 :
    δeffSh hd ≤ (lv_n14 hd (openNodes_proof hd) (D0.geometry hd) (D0.walkLen hd)
      (D0.geometry_ok hd) (D0.geometry_tree hd)).choose := min_le_right _ _

/-- Auxiliary `M0` for shifted `(N15)`. -/
def M0Sh : ℕ :=
  ⌈3 * Real.log d / (2 * (ConcreteCA1.L.CmT : ℝ) * δeffSh hd)⌉₊ + 1

lemma one_le_M0Sh : 1 ≤ M0Sh hd := Nat.le_add_left 1 _

lemma M0Sh_gt : 3 * Real.log d / (2 * (ConcreteCA1.L.CmT : ℝ) * δeffSh hd) < (M0Sh hd : ℝ) := by
  unfold M0Sh; push_cast
  linarith [Nat.le_ceil (3 * Real.log d / (2 * (ConcreteCA1.L.CmT : ℝ) * δeffSh hd))]

/-- Auxiliary `(N9w)` slack `ε` for shifted `(N15)`. -/
def epsSh : ℝ := epsN9 d (1 / 4) ConcreteCA1.L.CmT (1 / (M0Sh hd : ℝ))

lemma epsSh_pos : 0 < epsSh hd := by
  have hL : 0 < Real.log d := Real.log_pos (by exact_mod_cast (by omega : 1 < d))
  have hM0 : (0 : ℝ) < (M0Sh hd : ℝ) := Nat.cast_pos.mpr (one_le_M0Sh hd)
  have hCm : (0 : ℝ) < (ConcreteCA1.L.CmT : ℝ) := by norm_num [ConcreteCA1.L.CmT]
  unfold epsSh epsN9
  exact lt_min (by positivity) (by positivity)

private def lv15Inst :=
  lvn15_nonroot hd 4 (adm hd) 4 3 (D0.copies d) le_rfl (by decide)
    ConcreteCA1.L.CmT (M0Sh hd) (by change 1 ≤ 97; decide) (one_le_M0Sh hd) (epsSh hd) (epsSh_pos hd)
    (by
      have h4 : (1 / 2 - 1 / ((4 : ℕ) : ℝ)) = (1 / 4 : ℝ) := by norm_num
      rw [h4]; exact le_rfl)

private def C5Sh : ℝ := (lv15Inst hd).choose
private def C1Sh : ℝ := (lv15Inst hd).choose_spec.choose
private def C2Sh : ℝ := (lv15Inst hd).choose_spec.choose_spec.choose
private def C3Sh : ℝ := (lv15Inst hd).choose_spec.choose_spec.choose_spec.choose

private lemma lv15Inst_nonneg :
    0 ≤ C5Sh hd ∧ 0 ≤ C1Sh hd ∧ 0 ≤ C2Sh hd ∧ 0 ≤ C3Sh hd := by
  obtain ⟨h1, h2, h3, h4, _⟩ := (lv15Inst hd).choose_spec.choose_spec.choose_spec.choose_spec
  exact ⟨h1, h2, h3, h4⟩

private def n14Step1 :=
  (lv_n14 hd (openNodes_proof hd) (D0.geometry hd) (D0.walkLen hd)
    (D0.geometry_ok hd) (D0.geometry_tree hd)).choose_spec.2
    (δeffSh hd) (δeffSh_pos hd) (δeffSh_le_n14 hd)

/-- `(N14)` decay rate at `δeffSh hd`. -/
def c14Sh : ℝ := (n14Step1 hd).choose

lemma c14Sh_pos : 0 < c14Sh hd := (n14Step1 hd).choose_spec.1

private def n14Inst :=
  (n14Step1 hd).choose_spec.2
    (3 * (D0.copies d : ℝ) * C5Sh hd)
    (b5N5 d / ((M0Sh hd : ℝ) * (ConcreteCA1.L.CmT : ℝ)))
    (D0.copies d)
    (by have := (lv15Inst_nonneg hd).1; positivity)
    (by unfold b5N5; positivity)
    (by unfold D0.copies D0.roles; exact Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))

/-- `(N14)` threshold depth `r₁₄` for shifted `(N15)`. -/
def r14Sh : ℕ := (n14Inst hd).choose

/-- `(N14)` prefactor `C₁₄` for shifted `(N15)`. -/
def C14Sh : ℝ := (n14Inst hd).choose_spec.choose

lemma r14Sh_pos : 1 ≤ r14Sh hd := (n14Inst hd).choose_spec.choose_spec.1
lemma C14Sh_nonneg : 0 ≤ C14Sh hd := (n14Inst hd).choose_spec.choose_spec.2.1
def κ_sh : ℝ :=
  Probe3LEVELS.kappa0
    (c1N9 d (1 / 4) (epsSh hd))
    (c2N9 d (1 / 4) ConcreteCA1.L.CmT 1 (epsSh hd))
    (c2N9 d (1 / 4) ConcreteCA1.L.CmT (1 / (M0Sh hd : ℝ)) (epsSh hd))
    ((b2N13 d : ℝ) * D0.markLoss hd)
    (b5N5 d)
    (δeffSh hd)
    (c14Sh hd)
    ConcreteCA1.L.CmT D0.initialCap (M0Sh hd)

/-- Positivity of `κ_sh hd` whenever `D0.markLoss hd ≤ D0.shiftedMarkCap hd`. -/
theorem κ_sh_pos (hδ : D0.markLoss hd ≤ D0.shiftedMarkCap hd) : 0 < κ_sh hd := by
  have hL : 0 < Real.log d := Real.log_pos (by exact_mod_cast (by omega : 1 < d))
  have hCm : (1 : ℝ) ≤ (ConcreteCA1.L.CmT : ℝ) := by norm_num [ConcreteCA1.L.CmT]
  have hM0_1 : (1 : ℝ) ≤ (M0Sh hd : ℝ) := by exact_mod_cast (one_le_M0Sh hd)
  have hδ0 : 0 < D0.markLoss hd := D0.markLoss_pos hd
  have hδe : 0 < δeffSh hd := δeffSh_pos hd
  have hδe_le : δeffSh hd ≤ D0.markLoss hd := δeffSh_le_markLoss hd
  have hε2 : epsSh hd ≤ (1 / (M0Sh hd : ℝ)) * Real.log d / (24 * (ConcreteCA1.L.CmT : ℝ)) := min_le_right _ _
  have hL3 : 3 * Real.log d < (M0Sh hd : ℝ) * (2 * (ConcreteCA1.L.CmT : ℝ) * δeffSh hd) := by
    have hgt := M0Sh_gt hd
    rwa [div_lt_iff₀ (by positivity)] at hgt
  have hεδ : 36 * epsSh hd ≤ δeffSh hd := by
    have h1 : epsSh hd * (24 * (ConcreteCA1.L.CmT : ℝ) * (M0Sh hd : ℝ)) ≤ Real.log d := by
      have : (1 / (M0Sh hd : ℝ)) * Real.log d / (24 * (ConcreteCA1.L.CmT : ℝ)) =
          Real.log d / (24 * (ConcreteCA1.L.CmT : ℝ) * (M0Sh hd : ℝ)) := by field_simp
      rw [this] at hε2
      rwa [le_div_iff₀ (by positivity)] at hε2
    have hpos : 0 < 24 * (ConcreteCA1.L.CmT : ℝ) * (M0Sh hd : ℝ) := by positivity
    by_contra hcon; push Not at hcon
    have := mul_lt_mul_of_pos_right hcon hpos
    nlinarith
  set m0 := min (c1N9 d (1 / 4) 0) (c2N9 d (1 / 4) ConcreteCA1.L.CmT 1 0)
  have hδ1 : D0.markLoss hd ≤ m0 / (2 * ((b2N13 d : ℝ) + 1)) :=
    hδ.trans (min_le_left _ _)
  have hδ2 : D0.markLoss hd ≤ 6 * (m0 - 2 * (b5N5 d / (D0.initialCap : ℝ))) :=
    hδ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ3 : D0.markLoss hd ≤ 6 * (c1N9 d (1 / 4) 0 - b5N5 d / (ConcreteCA1.L.CmT : ℝ)) :=
    hδ.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hδ1' : D0.markLoss hd * (2 * ((b2N13 d : ℝ) + 1)) ≤ m0 :=
    (le_div_iff₀ (by positivity)).mp hδ1
  have hc1e : c1N9 d (1 / 4) (epsSh hd) = c1N9 d (1 / 4) 0 - 3 * epsSh hd := by unfold c1N9; ring
  have hc2e : c2N9 d (1 / 4) ConcreteCA1.L.CmT 1 (epsSh hd) = c2N9 d (1 / 4) ConcreteCA1.L.CmT 1 0 - 3 * epsSh hd := by
    unfold c2N9; ring
  have hmine : min (c1N9 d (1 / 4) (epsSh hd)) (c2N9 d (1 / 4) ConcreteCA1.L.CmT 1 (epsSh hd)) =
      m0 - 3 * epsSh hd := by
    rw [hc1e, hc2e, min_sub_sub_right]
  have hc3 : (1 / (M0Sh hd : ℝ)) * Real.log d / (8 * (ConcreteCA1.L.CmT : ℝ)) ≤
      c2N9 d (1 / 4) ConcreteCA1.L.CmT (1 / (M0Sh hd : ℝ)) (epsSh hd) :=
    c2N9_apriori hd (by change 1 ≤ 97; decide) (by rw [div_le_one (by linarith)]; exact hM0_1)
      le_rfl hε2
  unfold κ_sh
  apply Probe3LEVELS.kappa0_pos
  · rw [hmine]; linarith
  · rw [hmine]; nlinarith [Nat.cast_nonneg (α := ℝ) (b2N13 d)]
  · rw [hc1e]; linarith
  · exact lt_of_lt_of_le (by positivity) hc3
  · rw [show b5N5 d = 3 * Real.log d from rfl,
      div_lt_iff₀ (by positivity : (0 : ℝ) < (M0Sh hd : ℝ) * (ConcreteCA1.L.CmT : ℝ))]
    nlinarith
  · exact c14Sh_pos hd
def Cg_sh (_hd : 2 ≤ d) : ℝ := 2 * Real.log d + 2 * Real.log ((d : ℝ) + 1) + Real.log ((d : ℝ) + 2) + 1

lemma Cg_sh_nonneg : 0 ≤ Cg_sh hd := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have h1 : 0 ≤ Real.log d := Real.log_nonneg hd1
  have h1' : 0 ≤ Real.log ((d : ℝ) + 1) := Real.log_nonneg (by linarith)
  have h2 : 0 ≤ Real.log ((d : ℝ) + 2) := Real.log_nonneg (by linarith)
  unfold Cg_sh; positivity

private def C5LowSh : ℝ :=
  (SCLevels.lv_n5 hd (SCCutsPre.p4 hd)).choose * (d : ℝ) *
    ((Nat.factorial 6 : ℕ) : ℝ) * Real.exp (Real.log d) / (Real.log d) ^ 6

private lemma C5LowSh_nonneg : 0 ≤ C5LowSh hd := by
  have hC := (SCLevels.lv_n5 hd (SCCutsPre.p4 hd)).choose_spec.1
  have hL : 0 < Real.log d := Real.log_pos (by exact_mod_cast (by omega : 1 < d))
  unfold C5LowSh; positivity

private def CidxSh (_hd : 2 ≤ d) : ℝ := 27 * ((d : ℝ) + 2) ^ 2
private def C13BaseSh : ℝ := CidxSh hd * D0.recordConst hd
private def C14BaseSh : ℝ := 9 * ((d : ℝ) + 2) ^ 2 * C14Sh hd

/-- Single-word prefactor for shifted `(N15)`. -/
def C_word : ℝ :=
  let m0 : ℝ := D0.copies d
  let highC := Probe3LEVELS.Cn15 m0 (C5Sh hd) (C1Sh hd)
    (C2Sh hd * (d : ℝ) ^ 8) (C3Sh hd * (d : ℝ) ^ 8) m0 (C13BaseSh hd) (C14BaseSh hd)
  let lowN5 := m0 * C5LowSh hd *
    (9 * Real.exp ((b5N5 d / (ConcreteCA1.L.CmT : ℝ) + max (κ_sh hd) 0) * r14Sh hd) +
      3 * Real.exp ((b5N5 d / (D0.initialCap : ℝ) + max (κ_sh hd) 0) * r14Sh hd))
  let lowRec := 9 * m0 * C13BaseSh hd *
    Real.exp (((b2N13 d : ℝ) * D0.markLoss hd + max (κ_sh hd) 0) * r14Sh hd)
  max highC (lowN5 + lowRec)

/-- **All-words prefactor `C_sh hd` for shifted `(N15)`** (depends only on `d`). -/
def C_sh : ℝ := 2 * C_word hd

lemma C_word_nonneg : 0 ≤ C_word hd := by
  have hm0 : (0 : ℝ) ≤ (D0.copies d : ℝ) := Nat.cast_nonneg _
  have hC5l := C5LowSh_nonneg hd
  have hC13 : 0 ≤ C13BaseSh hd := mul_nonneg (by unfold CidxSh; positivity) (D0.recordConst_nonneg hd)
  refine le_trans ?_ (le_max_right _ _)
  positivity

lemma C_sh_nonneg : 0 ≤ C_sh hd := mul_nonneg (by norm_num) (C_word_nonneg hd)

/-- Shifted slope `M_sh hd ≥ D0.stopSlope hd` satisfying `4 * Cg_sh hd ≤ M_sh hd * κ_sh hd`. -/
def M_sh : ℕ :=
  max (D0.stopSlope hd) (⌈4 * Cg_sh hd / κ_sh hd⌉₊ + 1)

lemma stopSlope_le_M_sh : D0.stopSlope hd ≤ M_sh hd := le_max_left _ _

lemma one_le_M_sh : 1 ≤ M_sh hd :=
  (show 1 ≤ 4 by decide).trans ((D0.stopSlope_ge hd).trans (stopSlope_le_M_sh hd))

lemma four_Cg_le_M_sh_κ (hδ : D0.markLoss hd ≤ D0.shiftedMarkCap hd) :
    4 * Cg_sh hd ≤ (M_sh hd : ℝ) * κ_sh hd := by
  have hκ := κ_sh_pos hd hδ
  have hceil : 4 * Cg_sh hd / κ_sh hd ≤ (M_sh hd : ℝ) := by
    have h1 : ⌈4 * Cg_sh hd / κ_sh hd⌉₊ ≤ M_sh hd :=
      (Nat.le_succ _).trans (le_max_right _ _)
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr h1)
  exact (div_le_iff₀ hκ).mp hceil

/-- Shifted `hiSq` exponential rate `κ₁_sh hd = κ_sh hd / 8`. -/
def κ₁_sh : ℝ := κ_sh hd / 8

/-- Auxiliary inner rate `κ_sh_in hd = κ_sh hd / 32` (`2 * κ_sh_in < κ₁_sh < κ_sh / 4`). -/
def κ_sh_in : ℝ := κ_sh hd / 32

lemma κ_sh_in_pos (hδ : D0.markLoss hd ≤ D0.shiftedMarkCap hd) : 0 < κ_sh_in hd :=
  div_pos (κ_sh_pos hd hδ) (by norm_num)

lemma two_κ_in_lt_κ₁ (hδ : D0.markLoss hd ≤ D0.shiftedMarkCap hd) : 2 * κ_sh_in hd < κ₁_sh hd := by
  unfold κ_sh_in κ₁_sh; linarith [κ_sh_pos hd hδ]

lemma κ₁_lt_κ_div_four (hδ : D0.markLoss hd ≤ D0.shiftedMarkCap hd) : κ₁_sh hd < κ_sh hd / 4 := by
  unfold κ₁_sh; linarith [κ_sh_pos hd hδ]

/-- Auxiliary `β_sh` so `D0.upperB hd ε * M_sh hd < β_sh hd ε`. -/
def β_sh (ε : ℝ) : ℝ := D0.upperB hd ε * (M_sh hd : ℝ) + 1

lemma upperB_nonneg (ε : ℝ) (_h : 0 < ε) : 0 ≤ D0.upperB hd ε := by
  have hl : 0 < Real.log d := Real.log_pos (by exact_mod_cast (by omega : 1 < d))
  unfold D0.upperB
  positivity

lemma β_sh_nonneg (ε : ℝ) (h : 0 < ε) : 0 ≤ β_sh hd ε := by
  unfold β_sh
  have := upperB_nonneg hd ε h
  positivity

lemma upperB_mul_M_sh_lt_β_sh (ε : ℝ) : D0.upperB hd ε * (M_sh hd : ℝ) < β_sh hd ε := by
  unfold β_sh; linarith

/-- Shifted base level `Nst_sh hd ε`, equal to `D4.firstLevel (plan hd Q ε h)`. -/
def Nst_sh (ε : ℝ) : ℕ :=
  D0.firstTest hd + (D0.sitePrice d (D0.small hd ε) + (D0.layout hd ε).Bbuf + 4)

private theorem M_eq : M_sh hd = D0.stopSlope hd :=
  max_eq_left (D0.shiftedSlope_le hd)

def Cobs_sh (pad : ℕ) : ℝ := 2 * Real.exp (Cg_sh hd * pad)

lemma Cobs_sh_nonneg (pad : ℕ) : 0 ≤ Cobs_sh hd pad := by
  unfold Cobs_sh; positivity

/-- Shifted `(N15)` prefactor with padding `pad`. -/
def C15_sh (pad : ℕ) : ℝ := C_sh hd * Real.exp (Cg_sh hd * pad)

lemma C15_sh_nonneg (pad : ℕ) : 0 ≤ C15_sh hd pad :=
  mul_nonneg (C_sh_nonneg hd) (Real.exp_pos _).le

/- The high-level moment is the U3 moment with the U7 span discount.
All other fields of the auxiliary U7 system have zero contribution. -/
private theorem dsc_span_exp_moment (d CB M Nst c0 : ℕ) (β κ κ₁ Cobs Cg bp C5 C15 κN δ' : ℝ)
    (hM : 1 ≤ M) (hβ : 0 ≤ β) (hκ : 0 < κ) (hκκ : 2 * κ < κ₁) (hκ₁N : κ₁ < κN / 4)
    (hCg : 0 ≤ Cg) (hMCg : 4 * Cg ≤ M * κN) (hCobs : 0 ≤ Cobs) (hbp : bp * M < β)
    (hC5 : 0 ≤ C5) (hC15 : 0 ≤ C15) (hδ' : 0 < δ') :
    ∃ cU CU : ℝ, 0 < cU ∧ 0 ≤ CU ∧
      ∀ {Ω ι Λ Y Ex P K : Type} [Fintype Ω] [Fintype ι] [Fintype Λ] [Fintype Ex] [Nonempty Ex]
        [Fintype K] [DecidableEq K] (μ : Ω → ℝ) (X : SCStops.Sys Ω ι Λ Y Ex P K) (Z : ℝ),
        SCStops.IsProb μ → 0 ≤ Z → X.OffCount c0 → X.TUnit → X.ObsCard Cobs Cg →
        (∀ k, X.FCount (univ.filter fun i => X.win i = k) bp C5 Z) →
        (∀ k, X.N15Iface M Nst (univ.filter fun i => X.win i = k) X.obs μ C15 Cg κN Z) →
        ∑ σ, μ σ * Real.exp (cU *
            ∑ i, Real.exp (-(δ' * (X.spanK (X.win i) : ℝ))) *
              X.dsc CB M Nst β κ κ₁ i σ ^ 2) ≤
          Real.exp (CU * Z) := by
  obtain ⟨c3, C3, hc3, hC3, hu3⟩ := SCStops.u3mom CB M Nst β κ κ₁ Cobs Cg bp C5 C15 κN
    hM hβ hκ hκκ hκ₁N hCg hMCg hCobs hbp hC5 hC15
  obtain ⟨cU, CU, hcU, hCU, hu7⟩ := SCStops.Sys.u7_moment
    c3 C3 1 0 1 0 0 0 0 δ' c0 hc3 hC3 one_pos le_rfl one_pos le_rfl le_rfl le_rfl le_rfl hδ'
  refine ⟨cU, CU, hcU, hCU, ?_⟩
  intro Ω ι Λ Y Ex P K _ _ _ _ _ _ _ μ X Z hμ hZ hoff hT hO hF hN15
  let X' : SCStops.Sys Ω ι Λ Y Ex P K :=
    { X with
      gaps := fun _ => ∅
      tr := fun _ _ _ => SCStops.pD d
      short := fun _ => false
      bstar := fun _ => 0
      extra := fun _ => 0 }
  have hdsc_eq : ∀ i σ, X'.dsc CB M Nst β κ κ₁ i σ = X.dsc CB M Nst β κ κ₁ i σ :=
    fun _ _ => rfl
  have hn17_zero : ∀ σ, X'.n17score d 0 0 σ = 0 := by
    intro σ
    unfold SCStops.Sys.n17score
    refine sum_eq_zero fun i _ => ?_
    have hBn : X'.Bn d i σ = 0 := by simp [SCStops.Sys.Bn, X']
    have hJn : X'.Jn d i σ = 0 := by simp [SCStops.Sys.Jn, X']
    have hdt : ∀ r, X'.dtr i r σ = 0 := fun r => by simp [SCStops.Sys.dtr, X']
    have hAn : ∀ r, X'.An i r σ = 0 := fun r => by simp [SCStops.Sys.An, hdt]
    have hEn : ∀ r, X'.En i r σ = 0 := fun r => by simp [SCStops.Sys.En, hdt]
    simp [hBn, hJn, hAn, hEn]
  have hu7_in : X'.U7In d μ 0 0 1 0 0 0 0 Z 0 := by
    refine ⟨?_, ?_, ?_⟩
    · unfold SCStops.Sys.N17Iface
      simp only [hn17_zero, mul_zero, Real.exp_zero, mul_one, hμ.2, zero_mul, le_refl]
    · intro k; simp [X']
    · intro k; simp [X']
  have hTsq0 : ∀ k, ∑ σ, μ σ * Real.exp (1 * ∑ i ∈ univ.filter (fun i => X'.win i = k),
      ∑ g ∈ X'.gaps i, X'.Tsq 0 i g σ) ≤ Real.exp (0 * Z) := by
    intro k
    simp only [X', sum_empty, sum_const_zero, mul_zero, zero_mul, Real.exp_zero, mul_one, hμ.2, le_refl]
  have hmain := hu7 μ X' d CB M Nst β κ κ₁ 0 0 0 0 Z 0 hμ hZ le_rfl le_rfl hoff
    (fun k => hu3 μ X' (univ.filter fun i => X'.win i = k) Z hμ hZ ⟨hT, hO, hF k, hN15 k⟩)
    hTsq0 hu7_in
  rw [add_zero] at hmain
  refine le_trans (sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (hμ.1 σ)) hmain
  refine mul_le_mul_of_nonneg_left ?_ hcU.le
  unfold SCStops.Sys.EU
  rw [hn17_zero, add_zero, add_zero]
  have hsum_eq : ∑ i, Real.exp (-(δ' * (X'.spanK (X'.win i) : ℝ))) *
        (X'.dsc CB M Nst β κ κ₁ i σ ^ 2 + ∑ g ∈ X'.gaps i, X'.Tsq 0 i g σ + X'.bstar i ^ 2 +
          X'.extra i ^ 2) =
      ∑ i, Real.exp (-(δ' * (X.spanK (X.win i) : ℝ))) * X.dsc CB M Nst β κ κ₁ i σ ^ 2 := by
    refine sum_congr rfl fun i _ => ?_
    simp [X', hdsc_eq]
  rw [hsum_eq]
  linarith

/-- Exponential-moment witness `(cU, CU)` produced by `dsc_span_exp_moment` for any `(CB, pad)`,
independent of `maxM`, `Q`, `p`, `x`, `w`. -/
theorem shMomSpec (ε : ℝ) (h : 0 < ε) (hδ : D0.markLoss hd ≤ D0.shiftedMarkCap hd) (CB pad : ℕ) :
    ∃ cU CU : ℝ, 0 < cU ∧ 0 ≤ CU ∧ ∀ {Ω ι Λ Y Ex P K : Type}
      [Fintype Ω] [Fintype ι] [Fintype Λ] [Fintype Ex] [Nonempty Ex]
      [Fintype K] [DecidableEq K]
      (μ : Ω → ℝ) (X : SCStops.Sys Ω ι Λ Y Ex P K) (Z : ℝ),
      SCStops.IsProb μ → 0 ≤ Z → X.OffCount (D0.padding hd ε) → X.TUnit →
      X.ObsCard (Cobs_sh hd pad) (Cg_sh hd) →
      (∀ k, X.FCount (univ.filter fun i => X.win i = k) (D0.upperB hd ε) (D0.count5 hd ε).choose Z) →
      (∀ k, X.N15Iface (M_sh hd) (Nst_sh hd ε) (univ.filter fun i => X.win i = k) X.obs μ
        (C15_sh hd pad) (Cg_sh hd) (κ_sh hd) Z) →
      ∑ σ, μ σ * Real.exp (cU * ∑ i, Real.exp (-(D0.small hd ε * (X.spanK (X.win i) : ℝ))) *
          X.dsc CB (M_sh hd) (Nst_sh hd ε) (β_sh hd ε) (κ_sh_in hd) (κ₁_sh hd) i σ ^ 2) ≤
        Real.exp (CU * Z) :=
  dsc_span_exp_moment d CB (M_sh hd) (Nst_sh hd ε) (D0.padding hd ε)
    (β_sh hd ε) (κ_sh_in hd) (κ₁_sh hd) (Cobs_sh hd pad) (Cg_sh hd)
    (D0.upperB hd ε) (D0.count5 hd ε).choose (C15_sh hd pad) (κ_sh hd) (D0.small hd ε)
    (one_le_M_sh hd) (β_sh_nonneg hd ε h) (κ_sh_in_pos hd hδ)
    (two_κ_in_lt_κ₁ hd hδ) (κ₁_lt_κ_div_four hd hδ) (Cg_sh_nonneg hd)
    (four_Cg_le_M_sh_κ hd hδ) (Cobs_sh_nonneg hd pad) (upperB_mul_M_sh_lt_β_sh hd ε)
    (D0.count5 hd ε).choose_spec.1 (C15_sh_nonneg hd pad) (D0.small_pos hd h)

/- A sparse U5 system reads at most one root, one-step branches,
and the terminal leaves for each possible chain prefix. -/
open SC.Proj Probe2Layout Probe2Layout.PTree in
def tips (n L : ℕ) : Finset (Pos n) :=
  insert [] ((univ.image fun j : Fin (n+1) => [j]) ∪ leaves (PTree.full L : PTree n))

def C_la {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) : ℝ :=
  (d : ℝ) ^ (4 * D0.buffer d (D0.small hd ε) + D0.len d (D0.small hd ε) + 5)

lemma C_la_pos {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) : 0 < C_la hd ε := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  unfold C_la; positivity

def C_u6 {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (_h : 0 < ε) : ℝ :=
  let Lblk := D0.len d (D0.small hd ε)
  C_la hd ε * (1 + (2 * (1 + 272 * 3 * (d : ℝ)) + 3 * (64 * (d : ℝ) * (Lblk : ℝ))))

lemma C_u6_nonneg {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε) : 0 ≤ C_u6 hd ε h := by
  have := (C_la_pos hd ε).le
  unfold C_u6; dsimp only; positivity

def shift : ℕ := (D0.layout hd ε).Lblk + (D0.layout hd ε).bblk + 4
def cj : ℝ := ((tips (d-1) (D0.len d (D0.small hd ε))).card : ℝ)
def ce : ℝ := (|D0.proj5 hd ε| + C_u6 hd ε h) * (d : ℝ) ^ shift hd ε

lemma ce_nn : 0 ≤ ce hd ε h :=
  mul_nonneg (add_nonneg (abs_nonneg _) (C_u6_nonneg hd ε h))
    (pow_nonneg (Nat.cast_nonneg _) _)

set_option linter.defProp false in
def countSparse :=
  ConcreteEU4.N.n9p_of_lvn9w hd
    (lv_n9w hd (k3iface_nonroot hd) (SCCutsPre.cut_markov hd))
    (ConcreteEU4.N.kl_lift_jointLaw2 hd) 4 (adm hd) 4 3
    (D0.copies d) ConcreteCA1.L.CmT (D0.stopSlope hd) (cj hd ε) (D0.n9loss hd) le_rfl
    (by decide) (by decide) ((show 1 ≤ 4 by decide).trans (D0.stopSlope_ge hd))
    (Nat.cast_nonneg _) (D0.n9loss_pos hd) le_rfl

local notation "C₀" => (D0.stops hd ε h)
local notation "M₀" => (D0.stopSlope hd)
local notation "N₀" => (Nst_sh hd ε)
local notation "s₀" => (D0.small hd ε)
local notation "e₀" => (D0.early hd ε)
local notation "c₁" => (Real.log d / 8)
local notation "c₂" => (Real.log d / (64 * ConcreteCA1.L.CmT * (M₀ : ℝ)))
local notation "b₀" => (3 * Real.log d / 97)

def loss := e₀ + 4 * s₀ * ((M₀ : ℝ) + 1)
def cAmp := ce hd ε h * Real.exp (4 * s₀ * ((M₀ : ℝ) + N₀))

local notation "e₁" => (loss hd ε)
local notation "c₀" => (cAmp hd ε h)

include h in
lemma loss_le : e₁ ≤ 3 * e₀ / 2 := by
  have hb : D0.beta hd ε ≤ e₀ := min_le_left _ _
  have he : e₀ ≤ Real.log d / 64 := (min_le_left _ _).trans (min_le_right _ _)
  have hp := D0.early_pos hd h
  have hc : 0 < (D0.cap hd ε : ℝ) := Nat.cast_pos.mpr (by have := D0.cap_ge hd ε; omega)
  have hM : (M₀ : ℝ) ≤ D0.cap hd ε := by
    have hu := D0.upperB_lt hd h
    rw [D0.upperB,div_mul_eq_mul_div,div_lt_iff₀ hc] at hu
    apply (mul_le_mul_iff_right₀ (D0.beta_pos hd h)).mp
    exact (mul_le_mul_of_nonneg_right (by linarith only [hb,he,hp]) (D0.stopSlope_pos hd).le).trans hu.le
  have h1 : s₀ * ((D0.cap hd ε : ℝ) + 1) = D0.beta hd ε / 64 := by
    unfold D0.small
    field_simp
  have h2 := mul_le_mul_of_nonneg_left (add_le_add_left hM 1) (D0.small_pos hd h).le
  unfold loss
  linarith only [h1,h2,hb,hp]

set_option linter.defProp false in
def ampDyn :=
  let h₀ := D0.stops_side hd h
  let h₁ := h₀.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  let hCG : 2 * Cg_sh hd ≤ (M₀ : ℝ) * κ_sh hd := by
    rw [← M_eq hd]
    linarith only [Cg_sh_nonneg hd, four_Cg_le_M_sh_κ hd (D0.markLoss_le_shiftedMarkCap hd)]
  let he : e₀ ≤ Real.log d / 64 := (min_le_left _ _).trans (min_le_right _ _)
  let hp := D0.early_pos hd h
  let hx := loss_le hd ε h
  let hA : b₀ * ((4:ℕ):ℝ) + 2 * e₁ < 2 * Real.log d := by
    push_cast
    linarith only [he,hx,hp]
  let hB : b₀ * (M₀ : ℝ) / M₀ + 2 * e₁ < 2 * Real.log d := by
    rw [mul_div_cancel_right₀ _ (D0.stopSlope_pos hd).ne']
    linarith only [he,hx,hp]
  let hE : 2 * e₁ / ((4:ℕ):ℝ) < min (c₁ - b₀) c₂ := by
    have h2 : e₀ ≤ c₂ := (min_le_right _ _).trans (min_le_left _ _)
    push_cast
    exact lt_min (by linarith only [he,hx,hp]) (by linarith only [h2,hx,hp])
  let hp' : 0 ≤ e₁ := add_nonneg hp.le (mul_nonneg (mul_nonneg (by norm_num)
    (D0.small_pos hd h).le) (by positivity))
  SCStops.Sys.u5_dyn d 4 M₀ N₀ M₀ c₀ e₁ (C₀).b (C₀).Crho
    (cj hd ε) (countSparse hd ε).choose c₁ c₂ (C15_sh hd 0) (Cg_sh hd) (κ_sh hd)
    hd (by decide) (D0.stopSlope_ge hd) h₀.1 (mul_nonneg (ce_nn hd ε h) (Real.exp_pos _).le)
    hp' h₁.1 hA hB h₁.2.2.2.1 h₁.2.2.2.2.1 hE (κ_sh_pos hd (D0.markLoss_le_shiftedMarkCap hd)) (Cg_sh_nonneg hd) hCG
    (D0.countRho hd ε).choose_spec.1 (Nat.cast_nonneg _) (countSparse hd ε).choose_spec.1
    (C15_sh_nonneg hd 0)

/-- U5 and high-level level-sum prices. -/
def rate := (ampDyn hd ε h).choose
def coeff := (ampDyn hd ε h).choose_spec.2 (rate hd ε h)
    (ampDyn hd ε h).choose_spec.1 le_rfl
def high := shMomSpec hd ε h (D0.markLoss_le_shiftedMarkCap hd) 0 0

def mixture (a A : ℝ) :=
  min 1 ((D0.u7 hd ε h).choose_spec.choose / (A + 1)) * a / (2 * (D0.u7 hd ε h).choose)

def lowCost := (mixture hd ε h (coeff hd ε h).choose (coeff hd ε h).choose_spec.choose)⁻¹
def highCost := 2 * (mixture hd ε h (high hd ε h).choose (high hd ε h).choose_spec.choose)⁻¹

def prefactor := max (SCStops.cKap 0 (rate hd ε h))
  (C_u6 hd ε h * SCStops.cKap (κ_sh_in hd) (κ₁_sh hd))
def budget := 2 * ((1 + lowCost hd ε h) + (1 + highCost hd ε h) * 2)

def alpha := Real.sqrt ((D0.tolerance hd ε h).χ /
  (128 * (1 + (2 / (1 - Real.exp (-(D0.small hd ε)))) ^ 2) * (1 + budget hd ε h)))

def mass := ((d : ℝ) - 1) * |D0.proj5 hd ε| +
  ((d : ℝ) - 1) * Real.exp 1 * prefactor hd ε h / alpha hd ε h

def gapRate := Real.exp (-4 * D0.small hd ε) * Real.exp (D0.small hd ε)

def degree :=
  let s := Real.exp (-(D0.small hd ε / 4))
  let A := (2 : ℝ) ^ d * D0.fibrePrice hd ε ^ 2
  (4 * A * (1 + mass hd ε h * s / (1 - s) ^ 2)) *
    Real.exp ((D0.small hd ε / 2 + 1) * (D0.namedG hd ε : ℝ) + 2 * 1)

def total :=
  let a := Real.exp (2 * D0.small hd ε)
  2 * D0.forecastPref hd ε * degree hd ε h * (1 - thetaW d * a * a)⁻¹ *
    (1 - gapRate hd ε * a)⁻¹

def terminal := (d : ℝ) * D0.forecastN16 hd ε h *
  ((D0.tolerance hd ε h).χ / 64 + 4 * (D0.envelope hd ε h + 1)) + 2 * Real.exp 1

def cap := min (1 / (2 * (1 + |degree hd ε h|)))
  ((D0.tolerance hd ε h).χ / (64 * (1 + |((d : ℝ) - 1) * total hd ε h * terminal hd ε h|)))

theorem cap_pos : 0 < cap hd ε h := by
  have hχ := (D0.tolerance_pos hd ε h).1
  exact lt_min (by positivity) (by positivity)
end Link

/-- Per-site price of a permanent signature (P16K2). -/
def sigPrice : ℝ :=
  namedC hd ε h * (1 + envelope hd ε h) * ((namedG hd ε : ℝ) + 1) *
    Real.exp (small hd ε * ((namedG hd ε : ℝ) + 1))

/-- Signature bound for the first permanent site. -/
def sigCap : ℝ :=
  (tolerance hd ε h).χ * min 1 (base0 hd ε h * (tolerance hd ε h).ρ) /
    (8 * SCB25.cPiB25 d * sigPrice hd ε h)

/-- Square-load bound at the marker exponent, with b20C expanded. -/
def loadCap : ℝ :=
  (activity hd ε h).choose * Real.sqrt ((tolerance hd ε h).χ /
    (8 * (4 + 2 / min (1 / 8) (min ((tolerance hd ε h).η / 2) (small hd ε / 65536) / 4)) *
      (1 + (tolerance hd ε h).ξ30)))

/-- Quadratic price of the predictable terms. The geometric row and column sums
use the distance from the issuing time to an occupied time. -/
def predSqPrice : ℝ :=
  let r := (source hd ε h (tolerance hd ε h)).ηE
  (4 + 2 / min (1 / 8) (r / 4)) * (((d : ℝ) - 1) * forecastVar hd ε h) ^ 2 *
    (2 * (1 - Real.exp (-(small hd ε)))⁻¹) ^ 2 * (2 * (envelope hd ε h + 1))

def predSqCap : ℝ :=
  Real.sqrt ((tolerance hd ε h).χ / (1024 * (1 + |predSqPrice hd ε h|)))

theorem predSqCap_pos : 0 < predSqCap hd ε h := by
  have hχ := (tolerance_pos hd ε h).1
  exact Real.sqrt_pos.mpr (by positivity)

/-- Static self-return price with its radius, prefix and degree factors
removed. The length cost is paid by the gap series. -/
def shortStaticCoeff : ℝ :=
  let L := layout hd ε
  let S := small hd ε
  let e0 := S / (2 * tagPrice d S)
  let a := SCGeom.c1G7 ConcreteCA1.L.gammaT / 8 * Real.log d / 4
  let B := Real.log d / 64
  let D := L.Dc - 1
  let A := reserve hd ε h *
    Real.exp (a * (2 * (4 * (L.Bbuf : ℝ) + (L.Lblk : ℝ) + 5)))
  let I := (1 - thetaW d * Real.exp (2 * S) * Real.exp S)⁻¹
  let J := (1 - (d : ℝ)⁻¹ * Real.exp (2 * early hd ε) * Real.exp S * Real.exp (6 * B))⁻¹
  let U := 2 * 1 * (d : ℝ) ^ D * ((D : ℝ) + 1) ^ 3 *
    (Real.exp B / B) ^ 4 * (Real.exp B / B) * Real.exp (6 * B * ((L.Dc : ℝ) + 2))
  ((d : ℝ) - 1) * (2 * (d : ℝ) * (d : ℝ) * SCAn.A20.a20C e0 * outputConst d * A) *
    2 * I * J * (1 - Real.exp (-(a / 2)))⁻¹ * U

def shortStaticPrice : ℝ :=
  |shortStaticCoeff hd ε h| * Real.exp (small hd ε + 1) * forecastPref hd ε *
    forecastDeg hd ε ^ 2

def shortStaticCap : ℝ :=
  Real.sqrt ((tolerance hd ε h).χ / (256 * (1 + |shortStaticPrice hd ε h|)))

theorem shortStaticCap_pos : 0 < shortStaticCap hd ε h := by
  have hχ := (tolerance_pos hd ε h).1
  exact Real.sqrt_pos.mpr (by positivity)

/-! Short-return error prices. The square moment uses the same geometric
parameters as the capped arms. The two shifted moments use the same
coefficients as the stopped links. -/
namespace ShortErr

def shParam : GeomG37.Param where
  D0 := (layout hd ε).Dc - 1
  Cdisp := 0
  Csup := 1
  Cext := 2
  Cpiv := 1
  Cf := 1
  Cb := 1
  hCsup := zero_le_one
  hCext := by norm_num
  hCpiv := zero_le_one
  hCf := zero_le_one
  hCb := zero_le_one

def pairCost : ℝ :=
  (GeomG37.g3_second_sh (Cm := ConcreteCA1.L.CmT) hd (by decide)
    (c := SCGeom.gammaG1 ConcreteCA1.L.CmT ^ 2 / 64)
    (by
      have hγ := (SCGeom.gammaG1_pos_le (by decide : 1 ≤ ConcreteCA1.L.CmT)).1
      positivity)
    (by
      have hγ := (SCGeom.gammaG1_pos_le (by decide : 1 ≤ ConcreteCA1.L.CmT)).1
      nlinarith [sq_pos_of_pos hγ])
    (shParam hd ε)).choose

def loopSq : ℝ :=
  pairCost hd ε * (1 - Real.exp (-(ConcreteCA1.L.gammaT ^ 2 / 256 * Real.log d)))⁻¹ ^ 2

def markerCoef : ℝ :=
  let m := Link.shMomSpec hd ε h (markLoss_le_shiftedMarkCap hd) 3 (layout hd ε).Dc
  let hi := (Link.mixture hd ε h m.choose m.choose_spec.choose)⁻¹
  let lo := (SCStops.Sys.u3_low 3 (stopSlope hd) (Link.Nst_sh hd ε) (beta hd ε)
    (upperB hd ε) (count5 hd ε).choose (beta_pos hd h).le (upperB_lt hd h)
    (count5 hd ε).choose_spec.1).choose * SCStops.WtB (small hd ε) (padding hd ε) *
    envelope hd ε h
  2 * (Link.highCost hd ε h + hi + |lo|)

def markerRate : ℝ := Real.sqrt ((tolerance hd ε h).χ / (32 * markerCoef hd ε h))

end ShortErr

namespace ShortErr
open Finset SC.Proj Probe2Layout Probe2Layout.PTree
open scoped Classical

/-- Uniform Poisson operator price for a terminal word. -/
def poisson : ℝ :=
  let U : Finset (Finset (Pos (d - 1))) :=
    (nodes (PTree.full (len d (small hd ε)) : PTree (d - 1))).powerset
  have hn : U.Nonempty := ⟨∅, mem_powerset.mpr (empty_subset _)⟩
  U.sup' hn fun S =>
    SCAn.Poisson.poissonConst (𝕜 := ℂ)
      (SCAn.Poisson.hcWt (tG (d - 1)) S (fun _ => lamc (d - 1 + 1)))
      (SCAn.Poisson.hcAgree (tG (d - 1)) S) S

def alternate (d : ℕ) : ℝ := SCGeom.c1G7 ConcreteCA1.L.gammaT / 8 * Real.log d / 4

def common : ℝ :=
  let L := layout hd ε
  let n := len d (small hd ε)
  let a := reserve hd ε h *
    Real.exp (alternate d * (2 * (4 * (L.Bbuf : ℝ) + (L.Lblk : ℝ) + 5)))
  let b := 2 * poisson hd ε * (2 + 2 * (d : ℝ) ^ n)
  let c := 2 * poisson hd ε * (1 + (d : ℝ) ^ n * (128 * (d : ℝ) * (n : ℝ) + 1))
  let k := (d : ℝ) ^ n * (64 * (d : ℝ) * (n : ℝ) * b + c)
  outputConst d * a + outputConst d * 2 * (6 * k) *
    SCStops.cKap (3 * Link.κ_sh_in hd / 2) (Link.κ₁_sh hd)

/-- Replace the prospective radius by one only in the positive prefactor. -/
def menu : ℝ :=
  (d : ℝ) * common hd ε h *
    Real.exp (small hd ε + 1 * (2 + 5 * (stopSlope hd : ℝ) + Link.Nst_sh hd ε))

def price : ℝ :=
  let s := Real.exp (2 * small hd ε)
  let A := ((d : ℝ) - 1) * SCAn.A20.a20C (layout hd ε).ε0 * forecastPref hd ε * menu hd ε h
  2 * (d : ℝ) * A * (2 * Link.degree hd ε h ^ 2) *
    (1 - thetaW d * s * s)⁻¹ * (1 - Link.gapRate hd ε * s)⁻¹ *
    (1 - Real.exp (-(alternate d / 4)))⁻¹

def cost : ℝ :=
  price hd ε h * ((tolerance hd ε h).χ / 64 + 2 * markerCoef hd ε h + 2 * loopSq hd ε)

def cap : ℝ :=
  Real.sqrt ((tolerance hd ε h).χ / (128 * (1 + |cost hd ε h|)))

theorem cap_pos : 0 < cap hd ε h := by
  have hχ := (tolerance_pos hd ε h).1
  exact Real.sqrt_pos.mpr (by positivity)

end ShortErr

/-! Matrix prices at radii fixed before the readout. -/
namespace Dart

open Finset SC.Proj Probe2Layout Probe2Layout.PTree
open scoped Classical
open P16.altAgyR2

local notation "s₀" => (D0.small hd ε)
local notation "Lblk" => (D0.len d (D0.small hd ε))
local notation "bblk" => (ConcreteCA1.L.bblkT d (D0.small hd ε))
local notation "Blast" => (D0.last d (D0.small hd ε))
local notation "χ₀" => (SCB25.KBDTol.χ (D0.tolerance hd ε h))

def lastMax : ℝ :=
  let U : Finset (Finset (Pos (d - 1))) := (nodes (PTree.full Blast : PTree (d - 1))).powerset
  have hUne : U.Nonempty := ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset _)⟩
  4 * U.sup' hUne fun S =>
    SCAn.Poisson.poissonConst (𝕜 := ℝ)
      (SCAn.Poisson.hcWt (tG (d - 1)) S (fun _ => lamc (d - 1 + 1)))
      (SCAn.Poisson.hcAgree (tG (d - 1)) S) S

def CbC : ℝ := 2 * ShortErr.poisson hd ε * (2 + 2 * (d : ℝ) ^ Lblk)

def CbCDiff : ℝ := 2 * ShortErr.poisson hd ε * (3476 * (d : ℝ) ^ (3 * Lblk)) * s₀

def Cz4K : ℝ :=
  max (max (CbC hd ε) (lastMax hd ε) * (d : ℝ) ^ Blast + D0.reserve hd ε h)
    (6912 * s₀ * max (CbC hd ε) (lastMax hd ε) * (d : ℝ) ^ Blast + CbCDiff hd ε)

def CmixF : ℝ := 17280 * (s₀ ^ 2 / (d : ℝ)) * (d : ℝ) ^ (4 * (Lblk + bblk + 2))

def CflipA : ℝ :=
  640 * (Lblk : ℝ) * (d : ℝ) ^ (Lblk + (4 * (Lblk + bblk + 2))) * s₀

def CmixA : ℝ :=
  (32 : ℝ) ^ Lblk * ((Lblk : ℝ) + (Lblk : ℝ) ^ 2) *
    (40000 * (d : ℝ) * CmixF hd ε +
      420000000 * (d : ℝ) ^ 2 * ((10 * s₀ / (d : ℝ)) * (d : ℝ) ^ (4 * (Lblk + bblk + 2))) * (9 * s₀ / (d : ℝ))) *
    (d : ℝ) ^ (2 * Lblk)

def CflipBC : ℝ :=
  2 * ShortErr.poisson hd ε *
    ((10 * s₀ / (d : ℝ)) * (d : ℝ) ^ (4 * (Lblk + bblk + 2)) +
      (d : ℝ) ^ Lblk * (2 * CflipA hd ε + (10 * s₀ / (d : ℝ)) * (d : ℝ) ^ (Lblk + (4 * (Lblk + bblk + 2)))))

def CmixBC : ℝ :=
  2 * ShortErr.poisson hd ε *
    (CmixF hd ε +
      (d : ℝ) ^ Lblk * (2 * CmixA hd ε + CmixF hd ε * (d : ℝ) ^ Lblk +
        2 * CflipA hd ε * (9 * s₀ / (d : ℝ)) * (d : ℝ) ^ Lblk +
        2 * (1728 * s₀) * ((10 * s₀ / (d : ℝ)) * (d : ℝ) ^ (Lblk + (4 * (Lblk + bblk + 2)))))) *
    (d : ℝ) ^ Lblk

def CmixQ : ℝ := 3 * CmixA hd ε + 12 * (1728 * s₀) * CflipA hd ε

def CflipC : ℝ :=
  (3 * CflipA hd ε * max (CbC hd ε) (lastMax hd ε) + CflipBC hd ε + 2 * Cz4K hd ε h) *
    (d : ℝ) ^ (3 * Blast)

def CmixC : ℝ :=
  (CmixQ hd ε * max (CbC hd ε) (lastMax hd ε) + CmixBC hd ε +
    3 * CflipA hd ε * CbCDiff hd ε + (6912 * s₀) * CflipBC hd ε +
    2 * CflipC hd ε h + 2 * Cz4K hd ε h) * (d : ℝ) ^ (3 * Blast)

def CflipF : ℝ := (10 * s₀ / (d : ℝ)) * (d : ℝ) ^ (4 * (Lblk + bblk + 2))

def CmixDF : ℝ := 120 * CflipF hd ε * (d : ℝ)

def CdiffAD : ℝ :=
  (Lblk : ℝ) * 32 ^ Lblk * (20000 * (d : ℝ)) * (d : ℝ) ^ Lblk

def CmixAD : ℝ :=
  ((Lblk : ℝ) * 32 ^ Lblk * (40000 * (d : ℝ) * (CmixDF hd ε * (d : ℝ) ^ Lblk) +
      20000000 * (d : ℝ) ^ 2 * (CflipF hd ε * (d : ℝ) ^ Lblk) * (d : ℝ) ^ Lblk) +
    (Lblk : ℝ) ^ 2 * 32 ^ Lblk * (20000 * (d : ℝ) * (CflipF hd ε * (d : ℝ) ^ Lblk)) *
      (20000 * (d : ℝ) * (d : ℝ) ^ Lblk))

def CdiffBCD : ℝ :=
  2 * ShortErr.poisson hd ε * (1 + (d : ℝ) ^ Lblk * (2 * CdiffAD hd ε + (d : ℝ) ^ Lblk))

def CmixBCD : ℝ :=
  2 * ShortErr.poisson hd ε * (CmixDF hd ε + (d : ℝ) ^ Lblk *
    (2 * CmixAD hd ε + CmixDF hd ε * (d : ℝ) ^ Lblk +
      2 * CflipA hd ε * (d : ℝ) ^ Lblk +
      2 * CdiffAD hd ε * (CflipF hd ε * (d : ℝ) ^ Lblk)))

def CdiffCD : ℝ :=
  (4 * CdiffAD hd ε * max (CbC hd ε) (lastMax hd ε) + CdiffBCD hd ε) * (d : ℝ) ^ (3 * Blast)

def CmixQD : ℝ :=
  3 * CmixAD hd ε + 12 * CdiffAD hd ε * CflipA hd ε

def CmixCD : ℝ :=
  (CmixQD hd ε * max (CbC hd ε) (lastMax hd ε) + CmixBCD hd ε +
    3 * CflipA hd ε * CdiffBCD hd ε + 4 * CdiffAD hd ε * CflipBC hd ε +
    2 * CflipC hd ε h + 2 * CdiffCD hd ε) * (d : ℝ) ^ (3 * Blast)

def CmixDO : ℝ := CmixC hd ε h + CmixCD hd ε h

def CmatZ4 : ℝ :=
  4 * outputConst d * (d : ℝ) * (2 * Cz4K hd ε h + CflipC hd ε h + CmixDO hd ε h)

def Cz4All : ℝ := max (max (9 * s₀ / (d : ℝ)) 6913) (CmatZ4 hd ε h)

def cZ8 (Cg : ℕ) : ℝ := etaZ8 hd ε / (3 * ((Cg : ℝ) + 2))

def CetaZ8 (Cg : ℕ) : ℝ :=
  8 * ((Cg : ℝ) + 2) * Real.exp (cZ8 hd ε Cg * (Cg : ℝ)) *
    (720 * Real.exp (etaZ8 hd ε / 3) / (etaZ8 hd ε / 3) ^ 6)

def CgZ4 : ℕ :=
  2 * D0.len d (D0.small hd ε) + 8 * D0.buffer d (D0.small hd ε) + 10

def z2 : ℝ := (z2_explicit_at_D0 hd ε h 1).choose

def reqCoef := 2 * z2 hd ε h + 8 * (1 - Real.exp (-s₀))⁻¹ * namedΓ hd ε h

def reqRate := Real.sqrt ((χ₀ / 8) / (32 * reqCoef hd ε h))

def zBase : ℝ :=
  let g := CgZ4 hd ε
  let a := ((d : ℝ) - 1) * Cz4All hd ε h
  let b := ((d : ℝ) - 1) * (CetaZ8 hd ε g * Cz4All hd ε h) * (reqRate hd ε h)⁻¹
  (a + b) * Real.exp (Real.log d + s₀ * (4 * g + 8))

def total : ℝ :=
  let L := layout hd ε
  let w := reserve hd ε h *
    Real.exp (Real.log d / 2 * (4 * (L.Bbuf : ℝ) + (L.Lblk : ℝ) + 5))
  (outputConst d * (2 * Cz4K hd ε h + 2 * CflipC hd ε h) + outputConst d * w) *
    d * Real.exp (5 * beta hd ε + s₀ * Link.Nst_sh hd ε)

def armGate : ℝ :=
  let b := 2 * ShortErr.poisson hd ε * (1 + (d : ℝ) ^ Lblk * (128 * (d : ℝ) * (Lblk : ℝ) + 1))
  let k := (d : ℝ) ^ Lblk * (64 * (d : ℝ) * (Lblk : ℝ) * CbC hd ε + b)
  2 * (outputConst d * 2 * (6 * k)) * SCStops.cKap (7 * Link.κ_sh hd / 128) (Link.κ₁_sh hd)

def terminalRate := Real.sqrt ((χ₀ / 16) / (32 * ShortErr.markerCoef hd ε h))

def uCoef := (d : ℝ) * ((total hd ε h + armGate hd ε) * (1 + (terminalRate hd ε h)⁻¹))

def scale : ℝ := Real.sqrt (χ₀ / (512 * (Link.budget hd ε h + ShortErr.markerCoef hd ε h)))

def optCoef := (d : ℝ) * ((total hd ε h + armGate hd ε) * (1 + 4 / scale hd ε h))

def reqAggregate := DartBase.aggregate d s₀ (uCoef hd ε h) (zBase hd ε h)

def matrixScale := 1 + 2 * reqAggregate hd ε h

def scalarBase : ℝ :=
  let δ := (source hd ε h (tolerance hd ε h)).ηE
  (d : ℝ) * (1 + 4 / scale hd ε h) *
    Real.exp (1 + δ + 20 * s₀) * ShortErr.menu hd ε h

def scalarColumn : ℝ :=
  let g := 12 * (1 / (1 - Real.exp (-s₀))) ^ 2
  let r := Real.exp (-(SCGeom.gammaG1 ConcreteCA1.L.CmT * Real.log d / 2))
  let b := (1 - r) / (4 * SCGeom.CG1 d 1 (((d : ℝ) + 1) / d))
  scalarBase hd ε h * g / b

def front (α : ℝ) : ℝ :=
  max 1 (((d : ℝ) - 1) * |proj5 hd ε| +
    ((d : ℝ) - 1) * Real.exp 1 * Link.prefactor hd ε h / α)

def frontMass := front hd ε h (scale hd ε h / 4)

def replayUnit (d : ℕ) : ℝ :=
  3 * (2048 * max 1 (w4C d * ((d:ℝ)+2) * (2 * (d:ℝ)) ^ 2 * KrunT ^ 4)) ^ 2

def degree (u : ℝ) :=
  let s := Real.exp (-(s₀ / 4))
  let A := (2 : ℝ) ^ d * fibrePrice hd ε ^ 2
  (4 * A * (1 + 1 * s / (1 - s) ^ 2)) *
    Real.exp ((s₀ / 2 + u) * (namedG hd ε : ℝ) + 2 * u) *
    Real.exp (2 * s₀ * (namedG hd ε : ℝ))

def pref (u : ℝ) :=
  let g := gap d s₀
  (1 - Real.exp (-(s₀ / 4)))⁻¹ * (4 * (d : ℝ) * (1 + (g : ℝ)) ^ 3) *
    Real.exp ((s₀ / 2 + u) * ((g + 1 : ℕ) : ℝ)) *
    Real.exp (2 * s₀ * ((g + 1 + 1 : ℕ) : ℝ))

def series (u : ℝ) :=
  let s := Real.exp (2 * s₀)
  2 * pref hd ε u * degree hd ε u * (1 - thetaW d * s * s)⁻¹ *
    (1 - Link.gapRate hd ε * s)⁻¹

def profileDegree (K u : ℝ) := degree hd ε u * (K * replayUnit d)

def profilePrice (K u : ℝ) :=
  2 * SCAn.A20.a20C (layout hd ε).ε0 * series hd ε u * (K * replayUnit d)

def base := 1 + |profilePrice hd ε (frontMass hd ε h) 1|

def cap (Z : ℝ) :=
  min (1 / (2 * (1 + |profileDegree hd ε (frontMass hd ε h) 1|)))
    (DartBase.cap d ((layout hd ε).Dc + 1) s₀ (optCoef hd ε h) (base hd ε h) Z)

theorem base_pos : 0 < base hd ε h := by
  unfold base
  positivity

theorem cap_pos (Z : ℝ) (hz : 0 < Z) : 0 < cap hd ε h Z :=
  lt_min (by positivity) (DartBase.cap_pos _ _ _ _ _ _ hz)

def scalarCap : ℝ :=
  let v : ℕ := 3 * (d + 2) * d ^ (layout hd ε).Dc
  (s₀ / 128) / (1 + |4 * (v : ℝ) * (d * scalarColumn hd ε h) * base hd ε h|)

theorem scalarCap_pos : 0 < scalarCap hd ε h := by
  have hs := D0.small_pos hd h
  unfold scalarCap
  dsimp only
  positivity

/-- Choose the deletion budget before the quadrature or any input. -/
def ratio : ℝ := Real.exp (s₀ / 128)

def common : ℝ :=
  let δ := (source hd ε h (tolerance hd ε h)).ηE
  let r := min ((tolerance hd ε h).ξ / 4)
    ((χ₀ / 16) ^ 2 / ((d : ℝ) ^ 2 * SCB25.cPiB25 d))
  min r (min (χ₀ / (64 * (1 + 2 / (ratio hd ε - 1)^2)))
    (χ₀ / (64 * (4 + 2 / min (1/8) (δ/4)))))

theorem common_pos : 0 < common hd ε h := by
  have hχ := (tolerance_pos hd ε h).1
  have hξ := (tolerance_pos hd ε h).2.2.2.1
  have hη := (tolerance_pos hd ε h).2.2.2.2.2.1
  have hd' : 0 < d := by omega
  have hC : 0 < SCB25.cPiB25 d := by unfold SCB25.cPiB25; positivity
  have hδ : 0 < (source hd ε h (tolerance hd ε h)).ηE :=
    lt_min (half_pos hη) (div_pos (small_pos hd h) (by norm_num))
  have hδ' := lt_min (show 0 < (1/8 : ℝ) by norm_num) (div_pos hδ (by norm_num : (0:ℝ)<4))
  unfold common
  dsimp only
  refine lt_min (lt_min ?_ ?_) (lt_min ?_ ?_) <;> positivity

def payment : ℝ := min (scalarCap hd ε h) (cap hd ε h (common hd ε h / 4))

theorem payment_pos : 0 < payment hd ε h :=
  lt_min (scalarCap_pos hd ε h)
    (cap_pos hd ε h _ (div_pos (common_pos hd ε h) (by norm_num)))

end Dart

/-! Uniform tilt and budget for time marks of optional components. -/
namespace Time

local notation "s₀" => (D0.small hd ε)
local notation "β₀" => (D0.beta hd ε)
local notation "g₀" => (D0.gap d s₀)
local notation "χ₀" => (SCB25.KBDTol.χ (D0.tolerance hd ε h))

def height := D0.span d s₀ + 2 * g₀ + 4

def speed : ℝ := min β₀ (min (s₀ / 2) (Real.log (3/2) / (height hd ε : ℝ)))

def tilted : ℝ :=
  thetaW d * Real.exp (2 * s₀) * Real.exp (2 * s₀) * Real.exp (speed hd ε)

include h in
theorem speed_pos : 0 < speed hd ε := by
  have hl := Real.log_pos (by norm_num : (1:ℝ) < 3 / 2)
  have hH : 0 < height hd ε := by unfold height; omega
  exact lt_min (D0.beta_pos hd h) (lt_min (half_pos (D0.small_pos hd h))
    (div_pos hl (Nat.cast_pos.mpr hH)))

theorem speed_beta : speed hd ε ≤ β₀ := min_le_left _ _

theorem speed_half : speed hd ε ≤ s₀ / 2 := (min_le_right _ _).trans (min_le_left _ _)

theorem speed_height : Real.exp (speed hd ε * (height hd ε : ℝ)) ≤ 3 / 2 := by
  have hH : (0:ℝ) < height hd ε := Nat.cast_pos.mpr (by unfold height; omega)
  have hx : speed hd ε ≤ Real.log (3/2) / (height hd ε : ℝ) :=
    (min_le_right _ _).trans (min_le_right _ _)
  exact (Real.exp_le_exp.mpr ((le_div_iff₀ hH).mp hx)).trans_eq
    (Real.exp_log (by norm_num : (0:ℝ) < 3 / 2))

theorem tilted_pos : 0 < tilted hd ε :=
  mul_pos (mul_pos (mul_pos (thetaW_pos hd) (Real.exp_pos _)) (Real.exp_pos _)) (Real.exp_pos _)

include h in
theorem tilted_lt : tilted hd ε < 1 := by
  have he := small_le_early hd h
  have ha : early hd ε ≤ (1 - thetaW d * Real.sqrt d) / 64 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  have ht := le_mul_of_one_le_right (thetaW_pos hd).le (Real.one_le_sqrt.mpr hd')
  let a := 2 * s₀ + 2 * s₀ + speed hd ε
  have hw : thetaW d < Real.exp (-a) := by
    refine lt_of_lt_of_le ?_ (Real.add_one_le_exp (-a))
    unfold a
    linarith only [he,ha,ht,speed_half hd ε,D0.small_pos hd h]
  rw [Real.exp_neg, ← one_div, lt_div_iff₀ (Real.exp_pos _)] at hw
  unfold a at hw
  rw [Real.exp_add, Real.exp_add, ← mul_assoc, ← mul_assoc] at hw
  exact hw

def slice : ℝ :=
  3 * (2 * SCAn.A20.a20C (PhiConst2.ε0 (layout hd ε)) * Dart.pref hd ε 1) *
    Dart.profileDegree hd ε (Dart.frontMass hd ε h) 1 *
      Real.exp (speed hd ε * ((g₀ + 2 : ℕ) : ℝ)) / 2

def foreSq : ℝ :=
  8 * ((d : ℝ) * forecastN16 hd ε h)^2 * (envelope hd ε h + 1) +
    4 * Real.exp (2 * 1) * 4096 / χ₀

def reqScale : ℝ := 1 + χ₀ / foreSq hd ε h

def foreRow : ℝ := ((d : ℝ) - 1) * Real.exp (1 + s₀ + 20 * s₀)

def poly : ℝ := 1 + 4 / β₀ + 8 / β₀^2

def geomPrice : ℝ :=
  let D := (layout hd ε).Dc + 1
  let K := extPrice d
  g4 d D K ^ 5 * max 1 (max (Real.sqrt (foreSq hd ε h))
    (Real.sqrt (2 * (g3first d D K + g3second hd D K)) * poly hd ε))

def rowPrice : ℝ :=
  2 * geomPrice hd ε h * slice hd ε h * max (Dart.optCoef hd ε h) (foreRow hd ε)

def total : ℝ :=
  rowPrice hd ε h * (576 * 4 * (1 - tilted hd ε)⁻¹ *
    (2 * (1 - Real.exp (-(s₀ / 2)))⁻¹ ^ 3) * (120 * (1 - Real.exp (-β₀))⁻¹ ^ 6) *
    (1 - Real.exp (-β₀))⁻¹ * (1 - Real.exp (-(4 * s₀)))⁻¹)

def kernel : ℝ := 2 * (1 - Real.exp (-speed hd ε))⁻¹

def target : ℝ :=
  let r := min ((tolerance hd ε h).ξ / 4)
    ((χ₀ / 16) ^ 2 / ((d : ℝ) ^ 2 * SCB25.cPiB25 d))
  min (Dart.common hd ε h / 2) (r / ((g₀ : ℝ) + 1)^2)

def cap : ℝ :=
  min (1 / (2 * (1 + |total hd ε h|)))
    (Real.sqrt (target hd ε h) / (4 * kernel hd ε * (1 + |total hd ε h|)))

include h in
theorem kernel_pos : 0 < kernel hd ε :=
  mul_pos (by norm_num) (inv_pos.mpr
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (speed_pos hd ε h)))))

theorem target_pos : 0 < target hd ε h := by
  have hc := Dart.common_pos hd ε h
  have hr : 0 < min ((tolerance hd ε h).ξ / 4)
      ((χ₀ / 16)^2 / ((d : ℝ)^2 * SCB25.cPiB25 d)) :=
    hc.trans_le (min_le_left _ _)
  exact lt_min (half_pos hc) (div_pos hr (by positivity))

theorem cap_pos : 0 < cap hd ε h := by
  have ht := target_pos hd ε h
  have hk := kernel_pos hd ε h
  exact lt_min (by positivity) (by positivity)

end Time

/-! Wall constants for the primary wall with its incoming ports. -/
namespace Wall

open Finset
local notation "s₀" => (D0.small hd ε)

private def alphabet (d : ℕ) : Finset (Ev d) :=
  ({.rowA, .rowB0, .rowB2, .rowB3, .rowC0, .rowC4, .rowD2, .rowE2,
    .sM, .sTp, .sTm, .exh .L 0, .exh .R 0} : Finset (Ev d)) ∪
  ((univ : Finset (Fin (d-1))).biUnion fun i =>
    ({.rowB1 0 i, .rowC2 i, .rowC3 0 i, .rowD1 i, .rowE1 i,
      .succ .L 0 i, .succ .R 0 i} : Finset (Ev d)) ∪
    univ.image (fun j => Ev.rowC1 i 0 j)) ∪
  (sdProducts d).toFinset.image (fun p => Ev.sD p.1 p.2.1 p.2.2)

def base (d g : ℕ) (s : ℝ) : ℝ :=
  let a : ℝ := min (1/64) (s/64)
  let r : ℝ := 1 + (1 + ((alphabet d).card:ℝ) * (1-Real.exp (-a))⁻¹)^4
  max 1 (max 1 (a⁻¹ ^ 3 * (d : ℝ) * 2) *
    ((((64:ℝ) * 6^(d-1)) / a)^2 * r^2) *
    Real.exp (a * (900*((g : ℝ)+1)+4)))

def prefixChange : ℝ :=
  let g := Dart.CgZ4 hd ε
  let c := ((d : ℝ) - 1) * (Dart.CetaZ8 hd ε g * Dart.Cz4All hd ε h)
  let z := c * Real.exp (-(3 * P16.altAgyR2.aZ2 hd ε / 4 * ((0:ℕ):ℝ)))
  Real.exp (32 * s₀ * g) * (Real.exp 1 * z * (Dart.reqRate hd ε h)⁻¹)

def growth : ℝ :=
  let m := max 4 (D0.base0 hd ε h * SCB25.KBDTol.ρ (D0.tolerance hd ε h))⁻¹
  let a := m * (3 * Dart.replayUnit d) *
    Real.exp (1 + s₀ * (100*(((D0.layout hd ε).g:ℝ)+1) + (((D0.layout hd ε).g:ℝ)+4) + 1))
  a * base d (D0.layout hd ε).g s₀ * max 1 (D0.Link.mass hd ε h + prefixChange hd ε h) ^ 2

def cost : ℝ :=
  2 * SCB25.cPiB25 d * growth hd ε h * ((1 - Real.exp (-(s₀ / 16)))⁻¹)^2

def cap : ℝ := (2 * (1 + |growth hd ε h|))⁻¹

theorem cap_pos : 0 < cap hd ε h := by
  unfold cap
  positivity

end Wall

/-! Required terminal and history coefficients, fixed before the tube. -/
namespace Fine

local notation "s₀" => (D0.small hd ε)
local notation "σ₀" => (s₀ / 65536)
local notation "ρ₀" => (D0.Dart.reqRate hd ε h)
local notation "a₂" => (P16.altAgyR2.aZ2 hd ε)
local notation "G₀" => (D0.Dart.CgZ4 hd ε)
local notation "Z₀" => (D0.Dart.Cz4All hd ε h)
local notation "Z₁" => (D0.Dart.CetaZ8 hd ε G₀ * Z₀)

/-- The two Z4 bounds have a common coefficient after taking the maximum. -/
def zBase : ℝ :=
  max ((d:ℝ) * (((d:ℝ)-1) * Z₀)) (((d:ℝ)-1) * Z₁ * ρ₀⁻¹)

def shortC : ℝ :=
  1 + D0.Dart.uCoef hd ε h +
    zBase hd ε h * Real.exp (σ₀ * (17 * (G₀:ℝ) + 19) + 2 * s₀)

def zRadius0 : ℝ :=
  ((d:ℝ)-1) * Z₁ * Real.exp (-(3 * a₂ / 4 * ((0:ℕ):ℝ)))

def channel : ℝ :=
  Real.sqrt 3 * (6 * ((d:ℝ)-1) *
    (1 + Real.sqrt (D0.reserve hd ε h / (1 - Real.exp (-s₀)) ^ 2) +
      |D0.proj5 hd ε| + D0.outputConst d * D0.reserve hd ε h))

def amplitude0 : ℝ :=
  Real.exp (s₀ * ((0:ℕ):ℝ)) *
    (channel hd ε h * (Real.exp (s₀ * ((0:ℕ):ℝ) / 2) * ρ₀⁻¹))

def foreLimit : ℝ :=
  let z := Real.exp σ₀ * zRadius0 hd ε h * (1 - Real.exp (-(a₂ / 2)))⁻¹ * ρ₀⁻¹
  let f := 2 + 2 * (Real.exp σ₀ * (1 - Real.exp (-((D0.stops hd ε h).δW / 2)))⁻¹)
  1 + (d:ℝ) * (z + f * amplitude0 hd ε h)

/-- Energy multiplier for the vertex weights after normalizing the menu. -/
def foreSq : ℝ := ρ₀ ^ 2 * D0.Dart.reqCoef hd ε h

/-- Upper bound for the unnormalized forecast sum at span zero. -/
def foreRow : ℝ := Real.exp (17 * σ₀ + 2 * s₀) * foreLimit hd ε h

def foreBase : ℝ := (foreRow hd ε h) ^ 2 * foreSq hd ε h

def rowC : ℝ := shortC hd ε h + foreRow hd ε h

def pref (u : ℝ) : ℝ :=
  let g := D0.gap d s₀
  d * ((1 - Real.exp (-(s₀ / 4)))⁻¹ * (4 * (d : ℝ) * (1 + (g : ℝ)) ^ 3) *
    Real.exp ((s₀ / 2 + u) * ((g + 1 : ℕ) : ℝ)))

def frontBase : ℝ := max 1 (D0.Link.mass hd ε h + D0.Wall.prefixChange hd ε h)

def degree (u : ℝ) : ℝ :=
  let s := Real.exp (-(s₀ / 4))
  let A := (2 : ℝ)^d * D0.fibrePrice hd ε ^ 2
  let b := (4 * A * (1 + 1 * s / (1 - s) ^ 2)) *
    Real.exp ((s₀ / 2 + u) * (D0.namedG hd ε : ℝ) + 2 * u)
  (b * frontBase hd ε h) * (SCAn.A20.a20C (s₀ / (2 * D0.tagPrice d s₀))) ^ 2

def mark : ℝ := max 4 (D0.base0 hd ε h * SCB25.KBDTol.ρ (D0.tolerance hd ε h))⁻¹

def rates : P16.P16K3.ReqSeries.Rates :=
  ⟨s₀,σ₀,D0.beta hd ε,thetaW d,mark hd ε h * degree hd ε h σ₀,
    D0.namedG hd ε,D0.gap d s₀⟩

def C0 : ℝ := (1 + Real.exp 1 * pref hd ε σ₀) * rowC hd ε h

end Fine


namespace Time

def g10Early : ℝ :=
  (geomPrice hd ε h)^2 *
    Real.exp (ConcreteCA1.L.gammaT * ((D0.layout hd ε).K9 : ℝ) * Real.log d)

end Time

namespace Req

/-- Endpoint geometry before absorbing the orbit polynomial. -/
def Cgeom : ℝ :=
  max 1 (max (Time.geomPrice hd ε h) (Time.g10Early hd ε h)) * Time.reqScale hd ε h

/-- Retain the decay 63β after absorbing the degree-four polynomial. -/
def geomLoss : ℝ := Cgeom hd ε h * P16.P16K3.ReqLedger.loss (D0.beta hd ε)

def Cwall : ℝ := Wall.cost hd ε h

def wallCap : ℝ := Wall.cap hd ε h

end Req
section IncomingEarly
open P16.P16K3
local notation "Cᵢ" => (Fine.C0 hd ε h)

/-- Expand the volume in P25 to avoid importing it at D0. -/
def Cin : ℝ :=
  let D := disp d (small hd ε)
  let vol := 3 * (d + 2) * d ^ D
  1 + 240 * ((16 + 2 * vol : ℕ) : ℝ) * Cᵢ * Time.g4 d (D + 1) (Time.extPrice d)

end IncomingEarly

namespace Req
open P16.P16K3
local notation "ζ₀" => (SCB25.KBDTol.χ (D0.tolerance hd ε h))
local notation "s₀" => (D0.small hd ε)
local notation "σ₀" => (s₀ / 65536)
local notation "p₀" => (Fine.rates hd ε h)
local notation "g₀" => (Dart.CgZ4 hd ε)
local notation "a₈" => (Dart.cZ8 hd ε g₀)
local notation "d₀" => (Fine.degree hd ε h σ₀)
local notation "f₀" => (Fine.pref hd ε σ₀)

def orbit : ℝ := Role.orbit p₀ (Fine.C0 hd ε h) (Cgeom hd ε h)
def ledger : ℝ :=
  Role.cap p₀ ζ₀ (D0.Cin hd ε h) (Cwall hd ε h) (Wall.growth hd ε h)
    (Fine.C0 hd ε h) (Cgeom hd ε h)

def gradesCap : ℝ := (2 * (1 + d₀))⁻¹
def gradesPrice : ℝ :=
  f₀ * (2 * d₀ * ((1 - thetaW d * Real.exp (2 * s₀))⁻¹ * (1 - Real.exp (-3*s₀))⁻¹))

def armMenu : ℝ :=
  let e := min (s₀ / 16) (a₈ / 4)
  let z := 12 * (1 / (1 - Real.exp (-e))) ^ 2
  let b := Real.exp (s₀ + s₀ * g₀) * z
  (d:ℝ) * ((2 * (d+1) + 1 : ℕ) : ℝ) * (b * Real.exp (8*s₀) * (1 + 4/s₀ + 8/s₀^2))

def armK : ℝ :=
  Real.exp (3*s₀ + 24*σ₀*g₀) * f₀ * Time.extPrice d * armMenu hd ε * Cgeom hd ε h

def arm : ℝ :=
  4 * ((4 * 17^2 * 240) * armK hd ε h * ReqSeries.U { p₀ with β := s₀ / 16 })

def stop : ℝ := 4 * orbit hd ε h * ReqSeries.U p₀ / Wall.prefixChange hd ε h
def fore : ℝ := Real.exp (3 * s₀) * gradesPrice hd ε h
def matrix : ℝ := 1 * gradesPrice hd ε h

def column : ℝ :=
  let z := Dart.Cz4All hd ε h
  let r := 2 * ((d:ℝ)-1) * z * Dart.CetaZ8 hd ε g₀
  let f := (d:ℝ) + (D0.roles d:ℝ) * (1 / (1 - Real.exp (-((s₀ / 128) / 2)))) ^ 2
  ((1 + ((d:ℝ)-1) * z) * r) * (2 * (f * Dart.z2 hd ε h)) * d

def linear : ℝ :=
  let N := (2*(d+1)) * (2*(d+1)+1) * 2
  column hd ε h * (fore hd ε h + (N:ℝ) * matrix hd ε h * Real.exp (s₀ * (14 * g₀ + 64)))
def mixed : ℝ :=
  stop hd ε h * Real.sqrt (Real.exp (s₀ * (4 * g₀ + 1)) ^ 2 * column hd ε h) +
    arm hd ε h * Real.sqrt (column hd ε h * (d * Real.exp a₈))
def direct : ℝ :=
  let m := mixed hd ε h
  let pay := min (ζ₀ / 32 / (1 + |m|)) (1 / (1 + |linear hd ε h + m / 2|))
  min 1 (pay^2)

/-- Positivity of the radius can be checked before the estimates on the rates.
Those estimates will select the first branch. -/
def ensured (r : ℝ) : ℝ := if 0 < r then r else 1

theorem ensured_pos (r : ℝ) : 0 < ensured r := by
  unfold ensured
  split <;> first | assumption | exact one_pos

def cap : ℝ := min (wallCap hd ε h)
    (min (ensured (ledger hd ε h)) (min (ensured (gradesCap hd ε h)) (ensured (direct hd ε h))))

theorem cap_pos : 0 < cap hd ε h :=
  lt_min (Wall.cap_pos hd ε h) (lt_min (ensured_pos _) (lt_min (ensured_pos _) (ensured_pos _)))

end Req


def optionalCap : ℝ :=
  min (Link.cap hd ε h) (min (predSqCap hd ε h) (min (shortStaticCap hd ε h) (ShortErr.cap hd ε h)))

theorem optionalCap_pos : 0 < optionalCap hd ε h :=
  lt_min (Link.cap_pos hd ε h) (lt_min (predSqCap_pos hd ε h) (lt_min (shortStaticCap_pos hd ε h) (ShortErr.cap_pos hd ε h)))

def coarseTube : ℝ :=
  min ((activity hd ε h).choose / (2 * (1 + envelope hd ε h + (auxPrice d (small hd ε) : ℝ))))
    (min (namedCap hd ε h) (min (forecastCap hd ε h) (min (min (sigCap hd ε h) (loadCap hd ε h)) (min (optionalCap hd ε h) (min (Dart.payment hd ε h) (min (Time.cap hd ε h) (small hd ε / 65536)))))))

def tube : ℝ := min (coarseTube hd ε h) (Req.cap hd ε h)

theorem tube_le_req : tube hd ε h ≤ Req.cap hd ε h := min_le_right _ _

theorem tube_le_coarse : tube hd ε h ≤ coarseTube hd ε h := min_le_left _ _

theorem tube_le_act : tube hd ε h ≤
    (activity hd ε h).choose / (2 * (1 + envelope hd ε h + (auxPrice d (small hd ε) : ℝ))) :=
  (tube_le_coarse hd ε h).trans (min_le_left _ _)

theorem tube_le_cap : tube hd ε h ≤ namedCap hd ε h :=
  (tube_le_coarse hd ε h).trans ((min_le_right _ _).trans (min_le_left _ _))

theorem tube_le_forecastCap : tube hd ε h ≤ forecastCap hd ε h :=
  (tube_le_coarse hd ε h).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))

theorem tube_le_sig_load : tube hd ε h ≤ min (sigCap hd ε h) (loadCap hd ε h) :=
  (tube_le_coarse hd ε h).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))

theorem tube_le_fine_tail : tube hd ε h ≤ min (optionalCap hd ε h) (min (Dart.payment hd ε h) (min (Time.cap hd ε h) (small hd ε / 65536))) :=
  (tube_le_coarse hd ε h).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))

theorem tube_le_fine : tube hd ε h ≤ small hd ε / 65536 :=
  (tube_le_fine_tail hd ε h).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _)))

theorem tube_le_all : tube hd ε h ≤ min (optionalCap hd ε h) (min (Dart.payment hd ε h) (Time.cap hd ε h)) := by
  have hh := tube_le_fine_tail hd ε h
  have hr := hh.trans (min_le_right _ _)
  exact le_min (hh.trans (min_le_left _ _)) (le_min (hr.trans (min_le_left _ _))
    (hr.trans ((min_le_right _ _).trans (min_le_left _ _))))

theorem tube_le_time : tube hd ε h ≤ Time.cap hd ε h :=
  (tube_le_all hd ε h).trans ((min_le_right _ _).trans (min_le_right _ _))

theorem tube_le_tail : tube hd ε h ≤ min (optionalCap hd ε h) (Dart.payment hd ε h) :=
  le_min ((tube_le_all hd ε h).trans (min_le_left _ _))
    ((tube_le_all hd ε h).trans ((min_le_right _ _).trans (min_le_left _ _)))

theorem tube_le_optionalCap : tube hd ε h ≤ optionalCap hd ε h :=
  (tube_le_tail hd ε h).trans (min_le_left _ _)

theorem tube_le_dart : tube hd ε h ≤ Dart.cap hd ε h (Dart.common hd ε h / 4) :=
  (tube_le_tail hd ε h).trans ((min_le_right _ _).trans (min_le_right _ _))

theorem tube_le_scalar : tube hd ε h ≤ Dart.scalarCap hd ε h :=
  (tube_le_tail hd ε h).trans ((min_le_right _ _).trans (min_le_left _ _))

theorem tube_le_linkCap : tube hd ε h ≤ Link.cap hd ε h :=
  (tube_le_optionalCap hd ε h).trans (min_le_left _ _)

theorem tube_le_predSqCap : tube hd ε h ≤ predSqCap hd ε h :=
  (tube_le_optionalCap hd ε h).trans ((min_le_right _ _).trans (min_le_left _ _))

theorem tube_le_shortStaticCap : tube hd ε h ≤ shortStaticCap hd ε h :=
  (tube_le_optionalCap hd ε h).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))

theorem tube_le_shortErrCap : tube hd ε h ≤ ShortErr.cap hd ε h :=
  (tube_le_optionalCap hd ε h).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _)))

theorem tube_pos : 0 < tube hd ε h := by
  refine lt_min ?_ (Req.cap_pos hd ε h)
  unfold coarseTube
  have he := envelope_pos hd ε h
  have hχ := (tolerance_pos hd ε h).1
  have hρ := (tolerance_pos hd ε h).2.2.2.2.1
  have hη := (tolerance_pos hd ε h).2.2.2.2.2.1
  have hξ := (tolerance_pos hd ε h).2.2.2.2.2.2.2.1
  have hB := zero_lt_one.trans_le (base0_ge hd ε h)
  have hs := small_pos hd h
  have hC : 0 < namedC hd ε h := by
    unfold namedC namedΓ stageUnit; positivity
  have hP : 0 < sigPrice hd ε h := by unfold sigPrice; positivity
  have hc : (0 : ℝ) < SCB25.cPiB25 d := by unfold SCB25.cPiB25; positivity
  have hm : 0 < min 1 (base0 hd ε h * (tolerance hd ε h).ρ) := lt_min one_pos (by positivity)
  have hm' : 0 < min (1 / 8 : ℝ) (min ((tolerance hd ε h).η / 2) (small hd ε / 65536) / 4) :=
    lt_min (by norm_num) (by have := lt_min (half_pos hη) (show 0 < small hd ε / 65536 by positivity); positivity)
  refine lt_min (div_pos (activity hd ε h).choose_spec.1 (by positivity))
    (lt_min (Real.sqrt_pos.mpr (by positivity)) (lt_min (forecastCap_pos hd ε h)
      (lt_min (lt_min (by unfold sigCap; positivity) ?_) (lt_min (optionalCap_pos hd ε h) (lt_min (Dart.payment_pos hd ε h) (lt_min (Time.cap_pos hd ε h) (div_pos hs (by norm_num))))))))
  exact mul_pos (activity hd ε h).choose_spec.1 (Real.sqrt_pos.mpr (by positivity))

/-- The old defining equation as an inequality (proof repairs of Revision 7). -/
theorem tube_mul_divisor_le : tube hd ε h * (2 * (1 + envelope hd ε h + (auxPrice d (small hd ε) : ℝ))) ≤
    (activity hd ε h).choose := by
  have hb : 0 < 2 * (1 + envelope hd ε h + (auxPrice d (small hd ε) : ℝ)) := by
    have := envelope_pos hd ε h
    positivity
  calc tube hd ε h * (2 * (1 + envelope hd ε h + (auxPrice d (small hd ε) : ℝ)))
      ≤ (activity hd ε h).choose / (2 * (1 + envelope hd ε h + (auxPrice d (small hd ε) : ℝ))) *
          (2 * (1 + envelope hd ε h + (auxPrice d (small hd ε) : ℝ))) :=
        mul_le_mul_of_nonneg_right (tube_le_act hd ε h) hb.le
    _ = (activity hd ε h).choose := div_mul_cancel₀ _ hb.ne'

end Tube

/-! ## Contours and counting

The size charged per unit of retained degree includes the complete
window union, side roles, the auxiliary cut, both signs and the typed
separators. The issuer bound counts all eight trials, including rejected
alternatives of an absence test. The event distance includes both the
test depth and the window.
-/
section Counts
variable (hd : 2 ≤ d) (ε : ℝ)

def lengthPrice : ℕ := 2 * padding hd ε + (layout hd ε).Caux + 1

/-- The neighbour gap enters `D6.shortScale`, the depth of every short
window probe, so it is paid here before the contour length. -/
def margin : ℕ := lengthPrice hd ε + (layout hd ε).K9 + firstTest hd +
  stopSlope hd + cap hd ε + (layout hd ε).Dstar d + neighbourGap hd + 1

def radius : ℕ := 2 * (margin hd ε + 1) * (slope hd ε + 1)

def contour : ℕ :=
  let slots := (d + 2) * (roles d + 1) * (layout hd ε).Dstar d
  let steps := (radius hd ε + 1) * (slots + 1)
  let plates := (lengthPrice hd ε + 1) * ((layout hd ε).Caux + 1)
  8 * (2 * steps + 1) * (2 * plates + 1) + 1

/-- At length q the string contributes at most (d+2)^q choices.
Pay for the ball around the token, trial and role already in the base.
The polynomial allows both endpoints and offsets on the two traversals. -/
def trial : ℕ :=
  8 * (roles d + 1) * (d + 2) ^ (radius hd ε + 2)

def multiplicity (d : ℕ) : ℕ := 2 * (roles d + 1) + 4

def n5 := RD14L.rd14_geo_n5 hd (SCLevels.lv_n5 hd (SCCutsPre.p4 hd))

/-- Deterministic part of the odd/even split. At depth r allow the two
ends, neighbours and both directions of short identifications. The
ball factor covers a fixed added radius and also bounds the exponential
rate for linear growth in r. -/
def supplement : ℝ :=
  2 + (1 + |(n5 hd).choose| + |coeff3 hd 1|) * (copies d + 1 : ℝ) *
    ((d : ℝ) + 2) ^ (2 * radius hd ε + 4)

def geo : ℝ := (n5 hd).choose + supplement hd ε

/-- The rate of the shifted (N18) count (rev5): `e^{3R}` for the polynomial factors, `d^{2 C_* r}`
for short slabs, `(d+2)^{g}` lists (levels.md §4.3) and the (N13) rate `b₂ δ r`, all at `r, g ≤ R`. -/
def shiftRate (hd : 2 ≤ d) : ℝ :=
  4 + 2 * ((geometry hd).Cstar : ℝ) * Real.log d + Real.log ((d : ℝ) + 2) +
    (b2N13 d : ℝ) * markLoss hd

/-- The prefactor of the shifted (N18) count: the short-slab price `d C` and the list count times
the (N13) record constant. -/
def shiftPrice (hd : 2 ≤ d) : ℝ :=
  3 * ((d : ℝ) * (comparison hd).choose + 9 * ((d : ℝ) + 2) ^ 2 * recordConst hd)

/-- **The explicit shifted (N18) constant** `C_shift`, fixed before every input. -/
def shift (hd : 2 ≤ d) : ℝ := shiftRate hd + shiftPrice hd

theorem shiftRate_nonneg (hd : 2 ≤ d) : 0 ≤ shiftRate hd := by
  have h1 : 0 ≤ Real.log d := Real.log_nonneg (by exact_mod_cast (show 1 ≤ d by omega))
  have h2 : 0 ≤ Real.log ((d : ℝ) + 2) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) d])
  have h3 := (markLoss_pos hd).le
  unfold shiftRate
  positivity

theorem shiftPrice_nonneg (hd : 2 ≤ d) : 0 ≤ shiftPrice hd := by
  have h1 : 0 ≤ (comparison hd).choose := zero_le_one.trans (comparison hd).choose_spec.1
  have h2 := recordConst_nonneg hd
  unfold shiftPrice
  positivity

theorem shift_nonneg (hd : 2 ≤ d) : 0 ≤ shift hd :=
  add_nonneg (shiftRate_nonneg hd) (shiftPrice_nonneg hd)

/-- Constant of the shifted (N18) count of the shifted level tickets
(Revision 5, `D10.shiftedTokens`): the explicit `shift hd` of `CA1V2_P19_Shifted.shifted_n18`. -/
def statShift (hd : 2 ≤ d) (_ε : ℝ) : ℝ := shift hd

theorem statShift_nonneg : 0 ≤ statShift hd ε := shift_nonneg hd

def stat : ℝ := ((rows hd ε).co + 1 : ℝ) * (max (perLevel hd) 0 + 2) + supplement hd ε +
  statShift hd ε

theorem supplement_pos : 0 < supplement hd ε := by unfold supplement; positivity
theorem geo_nonneg : 0 ≤ geo hd ε :=
  add_nonneg (n5 hd).choose_spec.1 (supplement_pos hd ε).le
theorem stat_nonneg : 0 ≤ stat hd ε :=
  add_nonneg (add_nonneg (mul_nonneg (by positivity) (add_nonneg (le_max_right _ _) (by norm_num)))
    (supplement_pos hd ε).le) (statShift_nonneg hd ε)

def requests := rates hd (path hd ε) (path_cost hd ε) (trial hd ε) (radius hd ε)
  (multiplicity d) (geo hd ε) (stat hd ε) (geo_nonneg hd ε) (stat_nonneg hd ε)

def staticPrice : ℝ :=
  2 * RD12L.rd12C d (fibrePrice hd ε) (2 ^ d) |proj5 hd ε| (small hd ε) (4 * (d : ℝ)) 3 ε

theorem staticPrice_nonneg (h : 0 < ε) : 0 ≤ staticPrice hd ε :=
  mul_nonneg (by norm_num)
    (RD12L.rd12_C_nonneg (le_trans (by decide : 1 ≤ 2) hd) (by positivity) (abs_nonneg _) h)

end Counts

/-! ## Packet radii and restoration of the private shifts

The variation bound is per letter, before multiplying by the inverse
proposal probability. Neither the number of register states nor the
public table length occurs in the scale.
-/
section Packet
variable (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε)

def variation : ℝ :=
  let branch := (trial hd ε : ℝ) * (copies d + 1 : ℝ)
  let localCost := envelope hd ε h + |fibrePrice hd ε| + |staticPrice hd ε| +
    |(layout hd ε).BZ12| + |(layout hd ε).CZ12| + |(tube hd ε h)⁻¹| +
    |bumpCost| + Real.exp |SC.Z12.z12Ceps (small hd ε) (layout hd ε).CZ12|
  1 + (1 + branch + |localCost|) ^ contour hd ε

theorem variation_ge : 1 ≤ variation hd ε h := by
  unfold variation
  exact le_add_of_nonneg_right (by positivity)

def attenuation (B : ℕ) : ℝ :=
  1 / (16 * ((B : ℝ) + 1) * variation hd ε h)

attribute [local irreducible] variation tube

private theorem attenuation_aux (B : ℕ) (v : ℝ) (hv : 1 ≤ v) :
    0 < 1 / (16 * ((B : ℝ) + 1) * v) ∧
    1 / (16 * ((B : ℝ) + 1) * v) ≤ 1 / (16 * ((B : ℝ) + 1)) := by
  have hp := zero_lt_one.trans_le hv
  exact ⟨one_div_pos.mpr (mul_pos (by positivity) hp),
    one_div_le_one_div_of_le (by positivity) (le_mul_of_one_le_right (by positivity) hv)⟩

private theorem trial_aux (B : ℕ) (v : ℝ) (hv : 1 ≤ v) :
    (B : ℝ) * v * (1 / (16 * ((B : ℝ) + 1) * v)) ≤ 1/16 := by
  have hp := zero_lt_one.trans_le hv
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith only [hp]

theorem attenuation_bounds (B : ℕ) :
    0 < attenuation hd ε h B ∧ attenuation hd ε h B ≤ 1 / (16 * ((B : ℝ) + 1)) := by
  unfold attenuation
  exact attenuation_aux B (variation hd ε h) (variation_ge hd ε h)

theorem trial_norm (B : ℕ) :
    (B : ℝ) * variation hd ε h * attenuation hd ε h B ≤ 1/16 := by
  unfold attenuation
  exact trial_aux B (variation hd ε h) (variation_ge hd ε h)

def disc (B : ℕ) : ℝ := min (attenuation hd ε h B) (min 1 (tube hd ε h / 2))

theorem disc_pos (B : ℕ) : 0 < disc hd ε h B := by
  unfold disc
  exact lt_min (attenuation_bounds hd ε h B).1 (lt_min one_pos (half_pos (tube_pos hd ε h)))

private theorem disc_le (B : ℕ) : disc hd ε h B ≤ 1 := by
  unfold disc
  exact (min_le_right _ _).trans (min_le_left _ _)

/-- The factor 5 comes from the outer direct sum. The cap dominates CH
since ReadoutAdm bounds (Caux+1) CH by Ccap. Round both cutoffs up
and allow a counter for each role, including the grade restoration. -/
def scale (B : ℕ) (Ccap : ℝ) : ℝ :=
  Real.log 5 + 2 * ((contour hd ε : ℝ) + 1) * (max 0 Ccap + 1) *
    (1 + (roles d : ℝ) + |Real.log (attenuation hd ε h B)|)

theorem scale_nonneg (B : ℕ) (Ccap : ℝ) : 0 ≤ scale hd ε h B Ccap := by
  have hc := le_max_left (0 : ℝ) Ccap
  unfold scale
  exact add_nonneg (Real.log_nonneg (by norm_num)) (by positivity)

def readout : RDConst where
  ρu := tube hd ε h
  ν := tube hd ε h
  rv := tube hd ε h
  CB := (kbd hd ε h).choose
  Clen := lengthPrice hd ε
  Caux := (layout hd ε).Caux
  Creq := 2 * contour hd ε
  Cball := radius hd ε
  Wmax := reserve hd ε h
  Bmax := reserve hd ε h
  ru := disc hd ε h
  rz := disc hd ε h
  rvv := disc hd ε h
  re := disc hd ε h
  CQs := scale hd ε h
  Cε := staticPrice hd ε
  c19 := (read13 hd ε).choose
  C19 := (read13 hd ε).choose_spec.choose
  c26 := (read13 hd ε).choose_spec.choose_spec.choose
  C26 := (read13 hd ε).choose_spec.choose_spec.choose_spec.choose
  B10 := (requests hd ε).choose
  C10 := (requests hd ε).choose_spec.choose

theorem readout_ok : (readout hd ε h).Ok := by
  have ht := tube_pos hd ε h
  have hr := (reserve_pos hd h).le
  have h13 := (read13 hd ε).choose_spec.choose_spec.choose_spec.choose_spec
  exact ⟨ht,ht,ht,zero_le_one.trans (kbdSpec hd ε h).1,hr,hr,
    fun B => let hp := disc_pos hd ε h B
             ⟨hp,hp,disc_le hd ε h B,hp,hp⟩,
    scale_nonneg hd ε h,staticPrice_nonneg hd ε h,h13.1,h13.2.1,h13.2.2.1,
    (requests hd ε).choose_spec.choose_spec.1⟩

end Packet
end D0

variable {d m : ℕ}
set_option linter.unusedVariables false

/-- Global choice at a positive loss. All the estimates are uniform in the
quadrature. The only instance updates of the block are Hc and M20. -/
def plan (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) : Plan d where
  block := D0.layout hd ε
  Cm := ConcreteCA1.L.CmT
  Cp := D0.cap hd ε
  M := D0.stopSlope hd
  beta := D0.beta hd ε
  lossW := D0.small hd ε
  lossTag := D0.small hd ε
  Ctag := D0.tagPrice d (D0.small hd ε)
  site := D0.sitePrice d (D0.small hd ε)
  charge := D0.contour hd ε
  stepRadius := D0.radius hd ε
  multiplicity := D0.multiplicity d
  trialBase := D0.trial hd ε
  atten := D0.attenuation hd ε h
  K := D0.readout hd ε h

def Cg (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) : ℝ := D0.geo hd ε

def C18 (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) : ℝ := D0.stat hd ε

def Z (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) : SCTransport.PathFam :=
  D0.path hd ε

end CritFPTAS.CA1V2J
