import CritFPTAS.CA1V2_P25
import CritFPTAS.SCAnPoisson

/-!
# CA-1 v2, P25 (`altAgy`). Explicit base, smooth, and hard-core Poisson bounds

Establishes completely explicit (non-`Classical.choose`) bounds for:
1. Plan base `base hd ε h` and `D0.contour hd ε / 4` comparisons;
2. 1D bump values (`thBump.normed ≤ 4`, `minusBump.normed ≤ 16`) and
   promotion step derivative (`|deriv hStep| ≤ 144`), plus `D8.output` bounds
   (unconditional for `.phys`/`.aux`, linear in `bumpDerivMax` for `.mat`);
3. Hard-core Poisson solver operator norm `poissonConst` on `|S| ≤ k` free sites
   with critical activity `lamc d ∈ [1/d, 4]` via canonical-path Poincaré
   inequality (`≤ (1 + 2 * k) * (5 * d) ^ (2 * k)`).
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P25.altAgy.RowsBase

open Finset MeasureTheory AH ReadoutAsm CA2 SC.Phi SC.Words SC.Proj SCShort
open Probe2Layout Probe2Layout.PTree SCAn.Poisson

set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

/-! ## 1. Plan base and contour budget comparisons -/

section PlanBase
variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)

/-- Explicit public copy of `P25.Budget.base` (which is `private` in `CA1V2_P25_Budget`). -/
def fees : ℝ :=
  D0.envelope hd ε h + |D0.fibrePrice hd ε| + |D0.staticPrice hd ε| +
    |(D0.layout hd ε).BZ12| + |(D0.layout hd ε).CZ12| + |(D0.tube hd ε h)⁻¹| +
    |D0.bumpCost| + Real.exp |SC.Z12.z12Ceps (D0.small hd ε) (D0.layout hd ε).CZ12|

def base : ℝ :=
  1 + (D0.trial hd ε : ℝ) * (D0.copies d + 1 : ℝ) + |fees hd ε h|

/-- `Budget.allowance` equals `base ^ (D0.contour / 4)` definitionally. -/
theorem allowance_eq : Budget.allowance hd ε h = base hd ε h ^ (D0.contour hd ε / 4) := rfl

theorem variation_eq : D0.variation hd ε h = 1 + base hd ε h ^ D0.contour hd ε := rfl

theorem base_ge : 4 * ((d : ℝ) + 2) + 18 ≤ base hd ε h := by
  have ht : 4 * (d + 2) + 18 ≤ D0.trial hd ε := by
    unfold D0.trial D0.roles
    refine le_trans ?_ (Nat.le_mul_of_pos_right _ (by positivity))
    omega
  have hl : 4 * ((d : ℝ) + 2) + 18 ≤ (D0.trial hd ε : ℝ) := by exact_mod_cast ht
  unfold base
  refine hl.trans ((le_mul_of_one_le_right (Nat.cast_nonneg _)
    (by simp : (1 : ℝ) ≤ D0.copies d + 1)).trans ?_)
  exact (le_add_of_nonneg_left zero_le_one).trans (le_add_of_nonneg_right (abs_nonneg _))

theorem eighteen_le_base : (18 : ℝ) ≤ base hd ε h :=
  (le_add_of_nonneg_left (by positivity)).trans (base_ge hd ε h)

theorem one_le_base : (1 : ℝ) ≤ base hd ε h :=
  (by norm_num : (1 : ℝ) ≤ 18).trans (eighteen_le_base hd ε h)

theorem base_pos : 0 < base hd ε h :=
  lt_of_lt_of_le zero_lt_one (one_le_base hd ε h)

theorem proj5_le_base : |D0.proj5 hd ε| ≤ base hd ε h := by
  have hres : |D0.proj5 hd ε| ≤ D0.reserve hd ε h := by
    have hp : (1 : ℝ) ≤ ((d : ℝ) + 2) ^ D0.padding hd ε :=
      one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) d])
    have hs := D0.small_pos hd h
    have h1 : |D0.proj5 hd ε| ≤ 1 + |D0.proj5 hd ε| + |(D0.proj6 hd ε h).choose| +
        |(D0.layout hd ε).BZ12| + |(D0.words hd ε).choose| +
        |D0.coeff3 hd (D0.small hd ε)| + 1 / D0.small hd ε := by
      linarith [abs_nonneg (D0.proj6 hd ε h).choose, abs_nonneg (D0.layout hd ε).BZ12,
        abs_nonneg (D0.words hd ε).choose, abs_nonneg (D0.coeff3 hd (D0.small hd ε)),
        one_div_pos.mpr hs]
    exact h1.trans (le_mul_of_one_le_right (by linarith [abs_nonneg (D0.proj5 hd ε)]) hp)
  have henv : D0.reserve hd ε h ≤ D0.envelope hd ε h := by
    unfold D0.envelope
    have ht : 0 ≤ D0.tieCount hd ε := by unfold D0.tieCount; positivity
    linarith [abs_nonneg (SCAn.A20.a20C (D0.layout hd ε).ε0),
      abs_nonneg (D0.u7 hd ε h).choose_spec.choose_spec.choose,
      abs_nonneg (D0.u7 hd ε h).choose_spec.choose_spec.choose_spec.choose,
      abs_nonneg (D0.stageUnit d)]
  have hfee : D0.envelope hd ε h ≤ fees hd ε h := by
    unfold fees
    linarith [abs_nonneg (D0.fibrePrice hd ε), abs_nonneg (D0.staticPrice hd ε),
      abs_nonneg (D0.layout hd ε).BZ12, abs_nonneg (D0.layout hd ε).CZ12,
      abs_nonneg (D0.tube hd ε h)⁻¹, abs_nonneg D0.bumpCost,
      (Real.exp_pos |SC.Z12.z12Ceps (D0.small hd ε) (D0.layout hd ε).CZ12|).le]
  exact ((hres.trans henv).trans (hfee.trans (le_abs_self _))).trans
    (le_add_of_nonneg_left (by positivity))

theorem contour_div4_ge_d_pow_blast :
    let K := D0.layout hd ε
    16 * (d + 2) * (d ^ (K.Blast + 1)) * (d ^ (3 * K.Blast + 3)) ≤ D0.contour hd ε / 4 := by
  dsimp only
  let K := D0.layout hd ε
  have hCaux : 3 * (d + 2) * d ^ (K.Blast + 1) ≤ K.Caux := by
    have htag : ((3 * (d + 2) * d ^ (K.Blast + 1) : ℕ) : ℝ) ≤ D0.tagPrice d (D0.small hd ε) := by
      unfold D0.tagPrice
      change ((3 * (d + 2) * d ^ (D0.disp d (D0.small hd ε)) : ℕ) : ℝ) ≤ _
      push_cast
      have h1 : (1 : ℝ) ≤ (D0.roles d : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) (D0.roles d)]
      exact le_mul_of_one_le_right (by positivity) h1
    have hceil : 3 * (d + 2) * d ^ (K.Blast + 1) ≤ ⌈D0.tagPrice d (D0.small hd ε)⌉₊ :=
      Nat.cast_le (α := ℝ) |>.mp (htag.trans (Nat.le_ceil _))
    change _ ≤ D0.auxPrice d (D0.small hd ε)
    unfold D0.auxPrice
    omega
  have hDstar : d ^ (3 * K.Blast + 3) = K.Dstar d := rfl
  have hplates : 3 * (d + 2) * d ^ (K.Blast + 1) ≤ (D0.lengthPrice hd ε + 1) * (K.Caux + 1) :=
    hCaux.trans ((Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
  have hsteps : d ^ (3 * K.Blast + 3) ≤
      (D0.radius hd ε + 1) * ((d + 2) * (D0.roles d + 1) * K.Dstar d + 1) := by
    rw [hDstar]
    have h1 : K.Dstar d ≤ (d + 2) * (D0.roles d + 1) * K.Dstar d :=
      Nat.le_mul_of_pos_left _ (by positivity)
    exact h1.trans ((Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
  have hN : D0.contour hd ε =
      8 * (2 * ((D0.radius hd ε + 1) * ((d + 2) * (D0.roles d + 1) * K.Dstar d + 1)) + 1) *
        (2 * ((D0.lengthPrice hd ε + 1) * (K.Caux + 1)) + 1) + 1 := rfl
  have hdiv : 2 * (2 * ((D0.radius hd ε + 1) * ((d + 2) * (D0.roles d + 1) * K.Dstar d + 1)) + 1) *
      (2 * ((D0.lengthPrice hd ε + 1) * (K.Caux + 1)) + 1) ≤ D0.contour hd ε / 4 := by
    rw [hN]
    set X := 2 * ((D0.radius hd ε + 1) * ((d + 2) * (D0.roles d + 1) * K.Dstar d + 1)) + 1
    set Y := 2 * ((D0.lengthPrice hd ε + 1) * (K.Caux + 1)) + 1
    have h4 : 8 * X * Y + 1 = 4 * (2 * X * Y) + 1 := by ring
    rw [h4]; omega
  calc 16 * (d + 2) * d ^ (K.Blast + 1) * d ^ (3 * K.Blast + 3)
      = 16 * ((d + 2) * d ^ (K.Blast + 1) * d ^ (3 * K.Blast + 3)) := by ring
    _ ≤ 24 * ((d + 2) * d ^ (K.Blast + 1) * d ^ (3 * K.Blast + 3)) :=
        Nat.mul_le_mul_right _ (by decide)
    _ = 2 * (2 * d ^ (3 * K.Blast + 3)) * (2 * (3 * (d + 2) * d ^ (K.Blast + 1))) := by ring
    _ ≤ 2 * (2 * ((D0.radius hd ε + 1) * ((d + 2) * (D0.roles d + 1) * K.Dstar d + 1)) + 1) *
          (2 * ((D0.lengthPrice hd ε + 1) * (K.Caux + 1)) + 1) := by
        apply Nat.mul_le_mul
        · apply Nat.mul_le_mul_left
          exact (Nat.mul_le_mul_left 2 hsteps).trans (Nat.le_succ _)
        · exact (Nat.mul_le_mul_left 2 hplates).trans (Nat.le_succ _)
    _ ≤ D0.contour hd ε / 4 := hdiv

theorem Lblk_ge_eight : 8 ≤ (D0.layout hd ε).Lblk := le_max_left _ _

theorem bblk_ge_two : 2 ≤ (D0.layout hd ε).bblk :=
  (ConcreteCA1.L.blocks_pos d (D0.small hd ε)).2

theorem Blast_eq :
    (D0.layout hd ε).Blast = 4 * ((D0.layout hd ε).Lblk + (D0.layout hd ε).bblk + 1) := rfl

end PlanBase

/-! ## 2. Explicit 1D smooth bounds and `D8.output` bounds -/

section SmoothBounds

/-- Universal bump-derivative supremum on `[0, 1]` matching `RefutePlan.bumpDerivMax`. -/
def bumpDerivMax : ℝ :=
  sSup ((fun s => |deriv (SC.Phi.N2.thBump.normed volume) s|) '' Set.Icc (0 : ℝ) 1) +
  sSup ((fun s => |deriv (D8.minusBump.normed volume) s|) '' Set.Icc (0 : ℝ) 1)

private lemma contDiffBump_normed_le {c : ℝ} (f : ContDiffBump c) (s : ℝ) :
    0 ≤ f.normed volume s ∧ f.normed volume s ≤ 1 / (2 * f.rIn) := by
  have h1 : 2 * f.rIn ≤ ∫ x : ℝ, f x := by
    have hsub : Set.Icc (c - f.rIn) (c + f.rIn) = Metric.closedBall c f.rIn :=
      (Real.closedBall_eq_Icc (x := c) (r := f.rIn)).symm
    have hint : Integrable f := f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport
    have hle1 : ∫ x in Set.Icc (c - f.rIn) (c + f.rIn), (1 : ℝ) ≤
        ∫ x in Set.Icc (c - f.rIn) (c + f.rIn), f x := by
      refine setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne))
        hint.integrableOn measurableSet_Icc fun x hx => ?_
      rw [hsub] at hx
      rw [f.one_of_mem_closedBall hx]
    have hle2 : ∫ x in Set.Icc (c - f.rIn) (c + f.rIn), f x ≤ ∫ x : ℝ, f x :=
      setIntegral_le_integral hint (Filter.Eventually.of_forall f.nonneg')
    have hvol : ∫ _x in Set.Icc (c - f.rIn) (c + f.rIn), (1 : ℝ) = 2 * f.rIn := by
      rw [setIntegral_const, smul_eq_mul, mul_one,
        Real.volume_real_Icc_of_le (by linarith [f.rIn_pos])]
      ring
    linarith
  have hint_pos : 0 < ∫ x : ℝ, f x := lt_of_lt_of_le (by linarith [f.rIn_pos]) h1
  have hnonneg : 0 ≤ f.normed volume s := by
    rw [ContDiffBump.normed_def]
    exact div_nonneg (f.nonneg' s) hint_pos.le
  refine ⟨hnonneg, ?_⟩
  rw [ContDiffBump.normed_def]
  calc f s / ∫ x : ℝ, f x
      ≤ 1 / ∫ x : ℝ, f x := div_le_div_of_nonneg_right f.le_one hint_pos.le
    _ ≤ 1 / (2 * f.rIn) := one_div_le_one_div_of_le (by linarith [f.rIn_pos]) h1

theorem thBump_normed_abs_le (s : ℝ) : |SC.Phi.N2.thBump.normed volume s| ≤ 4 := by
  have h := contDiffBump_normed_le SC.Phi.N2.thBump s
  rw [abs_of_nonneg h.1]
  have hr : (2 * SC.Phi.N2.thBump.rIn : ℝ) = 1 / 4 := by norm_num [SC.Phi.N2.thBump]
  rw [hr] at h
  linarith [h.2]

theorem minusBump_normed_abs_le (s : ℝ) : |D8.minusBump.normed volume s| ≤ 16 := by
  have h := contDiffBump_normed_le D8.minusBump s
  rw [abs_of_nonneg h.1]
  have hr : (2 * D8.minusBump.rIn : ℝ) = 1 / 16 := by norm_num [D8.minusBump]
  rw [hr] at h
  linarith [h.2]

theorem thBump_deriv_abs_le {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    |deriv (SC.Phi.N2.thBump.normed volume) s| ≤ bumpDerivMax := by
  have hbdd_th : BddAbove ((fun t => |deriv (SC.Phi.N2.thBump.normed volume) t|) '' Set.Icc (0 : ℝ) 1) :=
    (isCompact_Icc.image (((SC.Phi.N2.thBump.contDiff_normed (n := 1)).continuous_deriv le_rfl).abs)).bddAbove
  have hbdd_mi : BddAbove ((fun t => |deriv (D8.minusBump.normed volume) t|) '' Set.Icc (0 : ℝ) 1) :=
    (isCompact_Icc.image (((D8.minusBump.contDiff_normed (n := 1)).continuous_deriv le_rfl).abs)).bddAbove
  have hmi_nn : 0 ≤ sSup ((fun t => |deriv (D8.minusBump.normed volume) t|) '' Set.Icc (0 : ℝ) 1) :=
    (abs_nonneg _).trans (le_csSup hbdd_mi ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩)
  exact (le_csSup hbdd_th ⟨s, hs, rfl⟩).trans (le_add_of_nonneg_right hmi_nn)

theorem minusBump_deriv_abs_le {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    |deriv (D8.minusBump.normed volume) s| ≤ bumpDerivMax := by
  have hbdd_th : BddAbove ((fun t => |deriv (SC.Phi.N2.thBump.normed volume) t|) '' Set.Icc (0 : ℝ) 1) :=
    (isCompact_Icc.image (((SC.Phi.N2.thBump.contDiff_normed (n := 1)).continuous_deriv le_rfl).abs)).bddAbove
  have hbdd_mi : BddAbove ((fun t => |deriv (D8.minusBump.normed volume) t|) '' Set.Icc (0 : ℝ) 1) :=
    (isCompact_Icc.image (((D8.minusBump.contDiff_normed (n := 1)).continuous_deriv le_rfl).abs)).bddAbove
  have hth_nn : 0 ≤ sSup ((fun t => |deriv (SC.Phi.N2.thBump.normed volume) t|) '' Set.Icc (0 : ℝ) 1) :=
    (abs_nonneg _).trans (le_csSup hbdd_th ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩)
  exact (le_csSup hbdd_mi ⟨s, hs, rfl⟩).trans (le_add_of_nonneg_left hth_nn)

theorem bumpDerivMax_nonneg : 0 ≤ bumpDerivMax :=
  (abs_nonneg _).trans (thBump_deriv_abs_le ⟨le_rfl, zero_le_one⟩)

private lemma exp_neg_inv_div_sq_le {x : ℝ} (hx : 0 < x) :
    Real.exp (-x⁻¹) / x ^ 2 ≤ 2 := by
  have hy : 0 < x⁻¹ := inv_pos.mpr hx
  have hquad : (x⁻¹) ^ 2 / 2 ≤ Real.exp (x⁻¹) := by
    have := Real.quadratic_le_exp_of_nonneg hy.le
    linarith
  rw [Real.exp_neg, div_le_iff₀ (sq_pos_of_pos hx), inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  have hx2 : x ^ 2 * (x⁻¹) ^ 2 = 1 := by field_simp [hx.ne']
  nlinarith [mul_le_mul_of_nonneg_left hquad (sq_nonneg x)]

private lemma smoothTransition_deriv_open {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    |deriv Real.smoothTransition t| ≤ 36 := by
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  have hu_eq : expNegInvGlue =ᶠ[nhds t] fun x => Real.exp (-x⁻¹) :=
    Filter.eventually_of_mem (Ioi_mem_nhds ht0) fun x hx => by
      simp [expNegInvGlue, not_le.mpr (Set.mem_Ioi.mp hx)]
  have hv_eq : (fun x => expNegInvGlue (1 - x)) =ᶠ[nhds t] fun x => Real.exp (-(1 - x)⁻¹) :=
    Filter.eventually_of_mem (Iio_mem_nhds ht1) fun x hx => by
      simp [expNegInvGlue, not_le.mpr (sub_pos.mpr (Set.mem_Iio.mp hx))]
  have hu_d : HasDerivAt expNegInvGlue (Real.exp (-t⁻¹) / t ^ 2) t := by
    have h1 : HasDerivAt (fun x : ℝ => -x⁻¹) (t ^ 2)⁻¹ t := by
      have hi := (hasDerivAt_inv ht0.ne').fun_neg
      simpa only [neg_neg] using hi
    have h2 := h1.exp
    rw [mul_comm, ← div_eq_inv_mul] at h2
    exact h2.congr_of_eventuallyEq hu_eq
  have hv_d : HasDerivAt (fun x => expNegInvGlue (1 - x))
      (-(Real.exp (-(1 - t)⁻¹) / (1 - t) ^ 2)) t := by
    have h0 : HasDerivAt (fun x : ℝ => 1 - x) (-1) t := by
      have := (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t)
      simpa only [zero_sub] using this
    have h1 : HasDerivAt (fun x : ℝ => -(1 - x)⁻¹) (-((1 - t) ^ 2)⁻¹) t := by
      have hi := ((hasDerivAt_inv h1t.ne').comp t h0).fun_neg
      have hval : -(-(((1 - t) ^ 2)⁻¹) * -1) = -((1 - t) ^ 2)⁻¹ := by ring
      rwa [hval] at hi
    have h2 := h1.exp
    have hval2 : Real.exp (-(1 - t)⁻¹) * -((1 - t) ^ 2)⁻¹ =
        -(Real.exp (-(1 - t)⁻¹) / (1 - t) ^ 2) := by
      rw [div_eq_mul_inv]; ring
    rw [hval2] at h2
    exact h2.congr_of_eventuallyEq hv_eq
  set u := Real.exp (-t⁻¹)
  set v := Real.exp (-(1 - t)⁻¹)
  have hu_val : expNegInvGlue t = u := hu_eq.self_of_nhds
  have hv_val : expNegInvGlue (1 - t) = v := hv_eq.self_of_nhds
  have hu_pos : 0 < u := Real.exp_pos _
  have hv_pos : 0 < v := Real.exp_pos _
  have hsum_pos : 0 < u + v := add_pos hu_pos hv_pos
  have hf_d : HasDerivAt Real.smoothTransition
      (((u / t ^ 2) * (u + v) - u * (u / t ^ 2 - v / (1 - t) ^ 2)) / (u + v) ^ 2) t := by
    have hden : HasDerivAt (fun x => expNegInvGlue x + expNegInvGlue (1 - x))
        (u / t ^ 2 - v / (1 - t) ^ 2) t := by
      simpa only [sub_eq_add_neg] using hu_d.fun_add hv_d
    have hq := hu_d.fun_div hden (by rw [hu_val, hv_val]; exact hsum_pos.ne')
    rw [hu_val, hv_val] at hq
    exact hq
  rw [hf_d.deriv]
  have hsimp : ((u / t ^ 2) * (u + v) - u * (u / t ^ 2 - v / (1 - t) ^ 2)) / (u + v) ^ 2 =
      (u / t ^ 2) * (v / (u + v)) / (u + v) + (v / (1 - t) ^ 2) * (u / (u + v)) / (u + v) := by
    field_simp [hsum_pos.ne']; ring
  rw [hsimp]
  have h1 : 0 ≤ (u / t ^ 2) * (v / (u + v)) / (u + v) := by positivity
  have h2 : 0 ≤ (v / (1 - t) ^ 2) * (u / (u + v)) / (u + v) := by positivity
  rw [abs_of_nonneg (add_nonneg h1 h2)]
  have huv_lb : (1 / 9 : ℝ) ≤ u + v := by
    have he3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have he2 : Real.exp 2 < 9 := by
      have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      rw [this]; nlinarith [Real.exp_pos 1]
    have hinv : (1 / 9 : ℝ) ≤ Real.exp (-2) := by
      rw [Real.exp_neg, one_div]; exact inv_anti₀ (Real.exp_pos 2) he2.le
    rcases le_total (1 / 2 : ℝ) t with ht | ht
    · have : Real.exp (-2) ≤ u := Real.exp_le_exp.mpr (by
        have : t⁻¹ ≤ 2 := by rw [inv_le_iff_one_le_mul₀' ht0]; linarith
        linarith)
      linarith
    · have : Real.exp (-2) ≤ v := Real.exp_le_exp.mpr (by
        have : (1 - t)⁻¹ ≤ 2 := by rw [inv_le_iff_one_le_mul₀' h1t]; linarith
        linarith)
      linarith
  have hdiv_le : ∀ a : ℝ, 0 ≤ a → a ≤ 2 → a / (u + v) ≤ 18 := fun a ha0 ha2 => by
    rw [div_le_iff₀ hsum_pos]; nlinarith
  have hv_frac : v / (u + v) ≤ 1 := (div_le_one hsum_pos).mpr (by linarith)
  have hu_frac : u / (u + v) ≤ 1 := (div_le_one hsum_pos).mpr (by linarith)
  have ht_bd := exp_neg_inv_div_sq_le ht0
  have h1t_bd := exp_neg_inv_div_sq_le h1t
  have ha1 : (u / t ^ 2) * (v / (u + v)) ≤ 2 := by nlinarith [div_nonneg hu_pos.le (sq_nonneg t)]
  have ha2 : (v / (1 - t) ^ 2) * (u / (u + v)) ≤ 2 := by nlinarith [div_nonneg hv_pos.le (sq_nonneg (1 - t))]
  linarith [hdiv_le _ (by positivity) ha1, hdiv_le _ (by positivity) ha2]

/-- Explicit elementary bound `|deriv Real.smoothTransition t| ≤ 36` for all `t : ℝ`. -/
theorem smoothTransition_deriv_abs_le (t : ℝ) : |deriv Real.smoothTransition t| ≤ 36 := by
  have hne : ∀ x : ℝ, x ≠ 0 → x ≠ 1 → |deriv Real.smoothTransition x| ≤ 36 := by
    intro x hx0 hx1
    rcases lt_or_gt_of_ne hx0 with hlt0 | hgt0
    · have hev : Real.smoothTransition =ᶠ[nhds x] fun _ => (0 : ℝ) :=
        Filter.eventually_of_mem (Iio_mem_nhds hlt0) fun y hy =>
          Real.smoothTransition.zero_of_nonpos hy.le
      rw [hev.deriv_eq, deriv_const, abs_zero]; norm_num
    · rcases lt_or_gt_of_ne hx1 with hlt1 | hgt1
      · exact smoothTransition_deriv_open hgt0 hlt1
      · have hev : Real.smoothTransition =ᶠ[nhds x] fun _ => (1 : ℝ) :=
          Filter.eventually_of_mem (Ioi_mem_nhds hgt1) fun y hy =>
            Real.smoothTransition.one_of_one_le hy.le
        rw [hev.deriv_eq, deriv_const, abs_zero]; norm_num
  have hcont : Continuous fun x : ℝ => |deriv Real.smoothTransition x| :=
    ((Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl).abs
  have hclosed : IsClosed {x : ℝ | |deriv Real.smoothTransition x| ≤ 36} :=
    isClosed_le hcont continuous_const
  have hdense : Dense ({(0 : ℝ), 1}ᶜ : Set ℝ) := by
    rw [dense_iff_closure_eq]
    have hfin : ({(0 : ℝ), 1} : Set ℝ).Finite := Set.toFinite _
    ext x; simp only [Set.mem_univ, iff_true]
    rw [Metric.mem_closure_iff]
    intro ε hε
    rcases lt_or_gt_of_ne (by linarith : x + ε / 4 ≠ x + ε / 2) with _ | _
    · by_cases h1 : x + ε / 4 = 0 ∨ x + ε / 4 = 1
      · by_cases h2 : x + ε / 2 = 0 ∨ x + ε / 2 = 1
        · refine ⟨x + ε / 3, ?_, ?_⟩
          · intro hm
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
            rcases hm with h0 | h0 <;> (rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> linarith)
          · rw [Real.dist_eq, abs_of_neg (by linarith)]; linarith
        · refine ⟨x + ε / 2, ?_, ?_⟩
          · intro hm; exact h2 (by simpa using hm)
          · rw [Real.dist_eq, abs_of_neg (by linarith)]; linarith
      · refine ⟨x + ε / 4, ?_, ?_⟩
        · intro hm; exact h1 (by simpa using hm)
        · rw [Real.dist_eq, abs_of_neg (by linarith)]; linarith
    · exfalso; linarith
  have hsub : ({(0 : ℝ), 1}ᶜ : Set ℝ) ⊆ {x : ℝ | |deriv Real.smoothTransition x| ≤ 36} := by
    intro x hx
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hx
    exact hne x hx.1 hx.2
  have huniv := hdense.closure_eq ▸ closure_minimal hsub hclosed
  exact huniv (Set.mem_univ t)

theorem hStep_deriv_abs_le (s : ℝ) : |deriv SC.Phi.N2.hStep s| ≤ 144 := by
  have hcomp : HasDerivAt SC.Phi.N2.hStep
      (deriv Real.smoothTransition (4 * s - 1) * 4) s := by
    have h1 : HasDerivAt (fun x : ℝ => 4 * x - 1) 4 s := by
      simpa using ((hasDerivAt_id s).const_mul 4).sub_const 1
    have h2 : DifferentiableAt ℝ Real.smoothTransition (4 * s - 1) :=
      ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp)) _
    exact h2.hasDerivAt.comp s h1
  rw [hcomp.deriv, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  linarith [smoothTransition_deriv_abs_le (4 * s - 1)]

/-! ### Explicit `D8.output` bounds (splitting `.phys`/`.aux` from `.mat`) -/

section OutputBounds
variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d)
local notation "L₀" => plan hd Q ε h
local notation "K₀" => D6.Grid L₀ p x

private lemma incTags_card_le (y : x.V) :
    (SC.Cover.incTags x.P.GS y).card ≤ 2 * (d + 1) := by
  classical
  have hsub : SC.Cover.incTags x.P.GS y ⊆
      (x.P.GS.neighborFinset y).image (fun v => (y, v)) ∪
      (x.P.GS.neighborFinset y).image (fun v => (v, y)) := by
    intro e he
    obtain ⟨hadj, hy⟩ := (mem_filter.mp he).2
    rcases hy with rfl | rfl
    · exact mem_union_left _ (mem_image.mpr ⟨e.2, (x.P.GS.mem_neighborFinset _ _).mpr hadj, rfl⟩)
    · exact mem_union_right _
        (mem_image.mpr ⟨e.1, (x.P.GS.mem_neighborFinset _ _).mpr hadj.symm, rfl⟩)
  calc (SC.Cover.incTags x.P.GS y).card
      ≤ ((x.P.GS.neighborFinset y).image (fun v => (y, v)) ∪
          (x.P.GS.neighborFinset y).image (fun v => (v, y))).card := card_le_card hsub
    _ ≤ (x.P.GS.neighborFinset y).card + (x.P.GS.neighborFinset y).card :=
        (card_union_le _ _).trans (add_le_add card_image_le card_image_le)
    _ = x.P.GS.degree y + x.P.GS.degree y := by rw [SimpleGraph.card_neighborFinset_eq_degree]
    _ ≤ (d + 1) + (d + 1) := add_le_add (x.P.GS_degree_le y) (x.P.GS_degree_le y)
    _ = 2 * (d + 1) := by ring

private lemma WqT_props (y : x.V) (T : Finset x.V) (q : D8.Dart x) :
    Continuous (D8.WqT K₀ y T q) ∧ Differentiable ℝ (D8.WqT K₀ y T q) ∧
    (∀ s, 0 ≤ D8.WqT K₀ y T q s ∧ D8.WqT K₀ y T q s ≤ 1) ∧
    (∀ s, |deriv (D8.WqT K₀ y T q) s| ≤ 144) := by
  have hsm : ContDiff ℝ 2 SC.Phi.N2.hStep := SC.Phi.N2.K0_ok.2.2.2.2.2.2.1 2
  have hmem : ∀ s, 0 ≤ SC.Phi.N2.hStep s ∧ SC.Phi.N2.hStep s ≤ 1 :=
    SC.Phi.N2.K0_ok.2.2.2.2.2.2.2.1
  have hK : (K₀).hProm = SC.Phi.N2.hStep := rfl
  unfold D8.WqT
  rw [hK]
  split
  · refine ⟨continuous_const.sub hsm.continuous,
      differentiable_const _ |>.sub (hsm.differentiable (by norm_num)),
      fun s => ⟨by linarith [(hmem s).2], by linarith [(hmem s).1]⟩, fun s => ?_⟩
    have hd' : deriv (fun t => 1 - SC.Phi.N2.hStep t) s = -deriv SC.Phi.N2.hStep s := by
      have h1 := ((hasDerivAt_const s (1 : ℝ)).sub
        (hsm.differentiable (by norm_num) s).hasDerivAt).deriv
      simp at h1; exact h1
    rw [hd', abs_neg]
    exact hStep_deriv_abs_le s
  · refine ⟨continuous_const, differentiable_const _, fun _ => by norm_num, fun _ => by
      rw [deriv_const, abs_zero]; norm_num⟩

private lemma fqT_props (y : x.V) (q : D8.Dart x) :
    Continuous (D8.fqT y q) ∧ Differentiable ℝ (D8.fqT y q) ∧
    (∀ s, |D8.fqT y q s| ≤ 16) ∧
    (∀ s ∈ Set.Icc (0 : ℝ) 1, |deriv (D8.fqT y q) s| ≤ bumpDerivMax) := by
  unfold D8.fqT
  split
  · refine ⟨(SC.Phi.N2.thBump.contDiff_normed (n := 1)).continuous,
      (SC.Phi.N2.thBump.contDiff_normed (n := 1)).differentiable (by simp),
      fun s => (thBump_normed_abs_le s).trans (by norm_num),
      fun s hs => thBump_deriv_abs_le hs⟩
  · refine ⟨(D8.minusBump.contDiff_normed (n := 1)).continuous,
      (D8.minusBump.contDiff_normed (n := 1)).differentiable (by simp),
      fun s => minusBump_normed_abs_le s,
      fun s hs => minusBump_deriv_abs_le hs⟩

private lemma integral_WqT_le (y : x.V) (T : Finset x.V) (q : D8.Dart x) :
    |∫ s in (0 : ℝ)..1, D8.WqT K₀ y T q s| ≤ 1 := by
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (C := 1) (f := D8.WqT K₀ y T q) (fun s _ => by
      have hm := (WqT_props hd Q ε h p x y T q).2.2.1 s
      rw [Real.norm_eq_abs, abs_of_nonneg hm.1]; exact hm.2)
  simpa [Real.norm_eq_abs] using hle

private lemma Lq_abs_le (y : x.V) (T : Finset x.V) (q : D8.Dart x) (s : ℝ) :
    |SCCube.Lq (D8.WqT K₀ y T) (D8.fqT y) q s| ≤ 16 := by
  unfold SCCube.Lq
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (integral_WqT_le hd Q ε h p x y T q)).trans
    ((fqT_props x y q).2.2.1 s)

private lemma Gq_abs_le (y : x.V) (T : Finset x.V) (q : D8.Dart x)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    |SCCube.Gq (D8.WqT K₀ y T) (D8.fqT y) q s| ≤ 17 := by
  unfold SCCube.Gq
  have hbd : ∀ t ∈ Set.uIoc (0 : ℝ) s,
      ‖D8.WqT K₀ y T q t - SCCube.Lq (D8.WqT K₀ y T) (D8.fqT y) q t‖ ≤ 17 := by
    intro t _
    rw [Real.norm_eq_abs]
    have hm := (WqT_props hd Q ε h p x y T q).2.2.1 t
    have h1 : |D8.WqT K₀ y T q t| ≤ 1 := by rw [abs_of_nonneg hm.1]; exact hm.2
    linarith [abs_sub (D8.WqT K₀ y T q t) (SCCube.Lq (D8.WqT K₀ y T) (D8.fqT y) q t),
      Lq_abs_le hd Q ε h p x y T q t]
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const hbd
  rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hs.1] at hle
  exact hle.trans (mul_le_of_le_one_right (by norm_num) hs.2)

private lemma prod_Lq_le (y : x.V) (T : Finset x.V) (S : Finset (D8.Dart x)) (u : D8.Dart x → ℝ) :
    |∏ q ∈ S, SCCube.Lq (D8.WqT K₀ y T) (D8.fqT y) q (u q)| ≤ 16 ^ S.card := by
  rw [Finset.abs_prod, ← prod_const]
  exact prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun q _ => Lq_abs_le hd Q ε h p x y T q (u q))

private lemma prod_WqT_le (y : x.V) (T : Finset x.V) (S : Finset (D8.Dart x)) (u : D8.Dart x → ℝ) :
    |∏ q ∈ S, D8.WqT K₀ y T q (u q)| ≤ 1 := by
  rw [Finset.abs_prod]
  exact prod_le_one₀ (fun _ _ => abs_nonneg _) fun q _ => by
    have hm := (WqT_props hd Q ε h p x y T q).2.2.1 (u q)
    rw [abs_of_nonneg hm.1]; exact hm.2

private lemma k8Field_norm_le (Qz : Finset (D8.Dart x)) (y : x.V) (T : Finset x.V)
    (c : ℂ) (q : D8.Dart x) {u : D8.Dart x → ℝ} (hu : ∀ a, u a ∈ Set.Icc (0 : ℝ) 1) :
    ‖@SCCube.k8Field (D8.Dart x) _ D8.ordVV Qz (fun _ => c) (D8.WqT K₀ y T) (D8.fqT y) q u‖ ≤
      ‖c‖ * (17 * 16 ^ Qz.card) := by
  unfold SCCube.k8Field
  split
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have hL := (prod_Lq_le hd Q ε h p x y T (Qz.filter (fun a => D8.ordVV.lt a q)) u).trans
      (pow_le_pow_right₀ (by norm_num) (card_le_card (filter_subset _ _)))
    have hG := Gq_abs_le hd Q ε h p x y T q (hu q)
    have hW := prod_WqT_le hd Q ε h p x y T (Qz.filter (fun a => D8.ordVV.lt q a)) u
    calc _ ≤ (16 ^ Qz.card * 17) * 1 :=
        mul_le_mul (mul_le_mul hL hG (abs_nonneg _) (by positivity)) hW (abs_nonneg _) (by positivity)
      _ = 17 * 16 ^ Qz.card := by ring
  · rw [norm_zero]; positivity

private lemma Bmat_diag_norm_le (Qz : Finset (D8.Dart x)) (y : x.V) (T : Finset x.V)
    (c : ℂ) (q : D8.Dart x) (u : D8.Dart x → ℝ) :
    ‖SCCube.Bmat (fun _ : Unit => @SCCube.k8Field (D8.Dart x) _ D8.ordVV Qz
        (fun _ => c) (D8.WqT K₀ y T) (D8.fqT y)) () q q u‖ ≤
      ‖c‖ * (17 * 16 ^ Qz.card) := by
  let _ : LinearOrder (D8.Dart x) := D8.ordVV
  rw [SCCube.Bmat, norm_neg]
  by_cases hq : q ∈ Qz
  · rw [SCCube.pderiv_k8Field Qz (fun _ => c) (D8.WqT K₀ y T) (D8.fqT y) q hq (fun _ _ => rfl)
      (WqT_props hd Q ε h p x y T q).1 (fqT_props x y q).1 u,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul]
    have hL := (prod_Lq_le hd Q ε h p x y T (Qz.filter (· < q)) u).trans
      (pow_le_pow_right₀ (by norm_num) (card_le_card (filter_subset _ _)))
    have hWL : |D8.WqT K₀ y T q (u q) - SCCube.Lq (D8.WqT K₀ y T) (D8.fqT y) q (u q)| ≤ 17 := by
      have hm := (WqT_props hd Q ε h p x y T q).2.2.1 (u q)
      have h1 : |D8.WqT K₀ y T q (u q)| ≤ 1 := by rw [abs_of_nonneg hm.1]; exact hm.2
      linarith [abs_sub (D8.WqT K₀ y T q (u q)) (SCCube.Lq (D8.WqT K₀ y T) (D8.fqT y) q (u q)),
        Lq_abs_le hd Q ε h p x y T q (u q)]
    have hW := prod_WqT_le hd Q ε h p x y T (Qz.filter (q < ·)) u
    calc _ ≤ ‖c‖ * ((16 ^ Qz.card * 17) * 1) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul (mul_le_mul hL hWL (abs_nonneg _) (by positivity)) hW
            (abs_nonneg _) (by positivity)) (norm_nonneg _)
      _ = ‖c‖ * (17 * 16 ^ Qz.card) := by ring
  · have hzero : (fun t : ℝ => SCCube.k8Field Qz (fun _ => c) (D8.WqT K₀ y T) (D8.fqT y) q
        (Function.update u q t)) = fun _ => 0 := by
      funext t; unfold SCCube.k8Field; rw [if_neg hq]
    unfold SCCube.pderiv
    rw [hzero, deriv_const, norm_zero]; positivity

private lemma Bmat_norm_le (Qz : Finset (D8.Dart x)) (y : x.V) (T : Finset x.V)
    (c : ℂ) (q e : D8.Dart x) {u : D8.Dart x → ℝ} (hu : ∀ a, u a ∈ Set.Icc (0 : ℝ) 1) :
    ‖SCCube.Bmat (fun _ : Unit => @SCCube.k8Field (D8.Dart x) _ D8.ordVV Qz
        (fun _ => c) (D8.WqT K₀ y T) (D8.fqT y)) () q e u‖ ≤
      ‖c‖ * (max bumpDerivMax 144 * 17 * 16 ^ Qz.card) := by
  let _ : LinearOrder (D8.Dart x) := D8.ordVV
  let W := D8.WqT K₀ y T
  let f := D8.fqT y
  let M := max bumpDerivMax 144
  have hM1 : 1 ≤ M := (by norm_num : (1 : ℝ) ≤ 144).trans (le_max_right _ _)
  by_cases hq : q ∈ Qz
  · by_cases he : e ∈ Qz
    · rcases lt_trichotomy e q with hlt | rfl | hgt
      · rw [SCCube.Bmat, norm_neg]
        have heS : e ∈ Qz.filter (· < q) := mem_filter.mpr ⟨he, hlt⟩
        have hfn : (fun t : ℝ => SCCube.k8Field Qz (fun _ => c) W f q (Function.update u e t)) =
            fun t : ℝ => (c * (((∏ a ∈ (Qz.filter (· < q)).erase e, SCCube.Lq W f a (u a)) *
              SCCube.Gq W f q (u q) * ∏ a ∈ Qz.filter (q < ·), W a (u a) : ℝ) : ℂ)) *
              ((SCCube.Lq W f e t : ℝ) : ℂ) := by
          funext t
          unfold SCCube.k8Field
          rw [if_pos hq, ← Finset.mul_prod_erase _ _ heS, Function.update_self,
            Function.update_of_ne hlt.ne']
          have h1 : ∏ a ∈ (Qz.filter (· < q)).erase e, SCCube.Lq W f a (Function.update u e t a) =
              ∏ a ∈ (Qz.filter (· < q)).erase e, SCCube.Lq W f a (u a) :=
            prod_congr rfl fun a ha => by rw [Function.update_of_ne (ne_of_mem_erase ha)]
          have h2 : ∏ a ∈ Qz.filter (q < ·), W a (Function.update u e t a) =
              ∏ a ∈ Qz.filter (q < ·), W a (u a) :=
            prod_congr rfl fun a ha => by
              rw [Function.update_of_ne (lt_trans hlt (mem_filter.mp ha).2).ne']
          rw [h1, h2]; push_cast; ring
        have hLdiff : DifferentiableAt ℝ (SCCube.Lq W f e) (u e) :=
          ((fqT_props x y e).2.1 (u e)).const_mul _
        have hderiv : SCCube.pderiv (SCCube.k8Field Qz (fun _ => c) W f q) e u =
            (c * (((∏ a ∈ (Qz.filter (· < q)).erase e, SCCube.Lq W f a (u a)) *
              SCCube.Gq W f q (u q) * ∏ a ∈ Qz.filter (q < ·), W a (u a) : ℝ) : ℂ)) *
              ((deriv (SCCube.Lq W f e) (u e) : ℝ) : ℂ) := by
          unfold SCCube.pderiv; rw [hfn]
          exact ((hLdiff.hasDerivAt.ofReal_comp).const_mul _).deriv
        rw [hderiv, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul]
        have hL := (prod_Lq_le hd Q ε h p x y T ((Qz.filter (· < q)).erase e) u).trans
          (pow_le_pow_right₀ (by norm_num) (card_le_card ((erase_subset _ _).trans (filter_subset _ _))))
        have hG := Gq_abs_le hd Q ε h p x y T q (hu q)
        have hW := prod_WqT_le hd Q ε h p x y T (Qz.filter (q < ·)) u
        have hD : |deriv (SCCube.Lq W f e) (u e)| ≤ M := by
          unfold SCCube.Lq
          rw [deriv_const_mul _ ((fqT_props x y e).2.1 (u e)), abs_mul]
          exact ((mul_le_of_le_one_left (abs_nonneg _) (integral_WqT_le hd Q ε h p x y T e)).trans
            ((fqT_props x y e).2.2.2 (u e) (hu e))).trans (le_max_left _ _)
        calc _ ≤ ‖c‖ * ((16 ^ Qz.card * 17) * 1) * M :=
            mul_le_mul (mul_le_mul_of_nonneg_left
              (mul_le_mul (mul_le_mul hL hG (abs_nonneg _) (by positivity)) hW
                (abs_nonneg _) (by positivity)) (norm_nonneg _)) hD (abs_nonneg _) (by positivity)
          _ = ‖c‖ * (M * 17 * 16 ^ Qz.card) := by ring
      · exact (Bmat_diag_norm_le hd Q ε h p x Qz y T c e u).trans
          (mul_le_mul_of_nonneg_left (by nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 16) Qz.card])
            (norm_nonneg _))
      · rw [SCCube.Bmat, norm_neg]
        have heS : e ∈ Qz.filter (q < ·) := mem_filter.mpr ⟨he, hgt⟩
        have hfn : (fun t : ℝ => SCCube.k8Field Qz (fun _ => c) W f q (Function.update u e t)) =
            fun t : ℝ => (c * (((∏ a ∈ Qz.filter (· < q), SCCube.Lq W f a (u a)) *
              SCCube.Gq W f q (u q) * ∏ a ∈ (Qz.filter (q < ·)).erase e, W a (u a) : ℝ) : ℂ)) *
              ((W e t : ℝ) : ℂ) := by
          funext t
          unfold SCCube.k8Field
          rw [if_pos hq, ← Finset.mul_prod_erase _ _ heS, Function.update_self,
            Function.update_of_ne hgt.ne]
          have h1 : ∏ a ∈ Qz.filter (· < q), SCCube.Lq W f a (Function.update u e t a) =
              ∏ a ∈ Qz.filter (· < q), SCCube.Lq W f a (u a) :=
            prod_congr rfl fun a ha => by
              rw [Function.update_of_ne (lt_trans (mem_filter.mp ha).2 hgt).ne]
          have h2 : ∏ a ∈ (Qz.filter (q < ·)).erase e, W a (Function.update u e t a) =
              ∏ a ∈ (Qz.filter (q < ·)).erase e, W a (u a) :=
            prod_congr rfl fun a ha => by rw [Function.update_of_ne (ne_of_mem_erase ha)]
          rw [h1, h2]; push_cast; ring
        have hderiv : SCCube.pderiv (SCCube.k8Field Qz (fun _ => c) W f q) e u =
            (c * (((∏ a ∈ Qz.filter (· < q), SCCube.Lq W f a (u a)) *
              SCCube.Gq W f q (u q) * ∏ a ∈ (Qz.filter (q < ·)).erase e, W a (u a) : ℝ) : ℂ)) *
              ((deriv (W e) (u e) : ℝ) : ℂ) := by
          unfold SCCube.pderiv; rw [hfn]
          exact ((((WqT_props hd Q ε h p x y T e).2.1 (u e)).hasDerivAt.ofReal_comp).const_mul _).deriv
        rw [hderiv, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul]
        have hL := (prod_Lq_le hd Q ε h p x y T (Qz.filter (· < q)) u).trans
          (pow_le_pow_right₀ (by norm_num) (card_le_card (filter_subset _ _)))
        have hG := Gq_abs_le hd Q ε h p x y T q (hu q)
        have hW := prod_WqT_le hd Q ε h p x y T ((Qz.filter (q < ·)).erase e) u
        have hD : |deriv (W e) (u e)| ≤ M :=
          ((WqT_props hd Q ε h p x y T e).2.2.2 (u e)).trans (le_max_right _ _)
        calc _ ≤ ‖c‖ * ((16 ^ Qz.card * 17) * 1) * M :=
            mul_le_mul (mul_le_mul_of_nonneg_left
              (mul_le_mul (mul_le_mul hL hG (abs_nonneg _) (by positivity)) hW
                (abs_nonneg _) (by positivity)) (norm_nonneg _)) hD (abs_nonneg _) (by positivity)
          _ = ‖c‖ * (M * 17 * 16 ^ Qz.card) := by ring
    · rw [SCCube.Bmat, norm_neg]
      have hconst : (fun t : ℝ => SCCube.k8Field Qz (fun _ => c) W f q (Function.update u e t)) =
          fun _ => SCCube.k8Field Qz (fun _ => c) W f q u := by
        funext t; unfold SCCube.k8Field; rw [if_pos hq, if_pos hq]
        have hne : q ≠ e := fun h' => he (h' ▸ hq)
        have h1 : ∏ a ∈ Qz.filter (· < q), SCCube.Lq W f a (Function.update u e t a) =
            ∏ a ∈ Qz.filter (· < q), SCCube.Lq W f a (u a) :=
          prod_congr rfl fun a ha => by
            rw [Function.update_of_ne (show a ≠ e from fun h' => he (h' ▸ (mem_filter.mp ha).1))]
        have h2 : ∏ a ∈ Qz.filter (q < ·), W a (Function.update u e t a) =
            ∏ a ∈ Qz.filter (q < ·), W a (u a) :=
          prod_congr rfl fun a ha => by
            rw [Function.update_of_ne (show a ≠ e from fun h' => he (h' ▸ (mem_filter.mp ha).1))]
        rw [Function.update_of_ne hne, h1, h2]
      unfold SCCube.pderiv; rw [hconst, deriv_const, norm_zero]; positivity
  · rw [SCCube.Bmat, norm_neg]
    have hzero : (fun t : ℝ => SCCube.k8Field Qz (fun _ => c) W f q (Function.update u e t)) =
        fun _ => 0 := by funext t; unfold SCCube.k8Field; rw [if_neg hq]
    unfold SCCube.pderiv; rw [hzero, deriv_const, norm_zero]; positivity

private lemma phase_norm_eq (η : Ω L₀ p x) (q : D8.Dart x) :
    ‖D8.phase L₀ p x η q‖ = 2 := by
  unfold D8.phase Hid2.phases Hid2.phaseVal
  rw [norm_mul, Complex.norm_ofNat, Complex.norm_exp_I_mul_ofReal, mul_one]

private lemma matrixW_norm_le (η : Ω L₀ p x) (q : D8.Dart x) :
    ‖D8.matrixW L₀ p x η q‖ ≤ 2 := by
  unfold D8.matrixW
  dsimp only
  split
  · simp [D7.W, SC.Phi.wV, norm_unitRoot]
  · simp

private lemma cube_mem_Icc (η : Ω L₀ p x) (q : D8.Dart x) :
    D8.cube L₀ p x η q ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- Unconditional explicit bound on `D8.output` for `.phys` and `.aux` rows
(zero dependency on `someContDiffBumpBase ℝ`). -/
theorem output_norm_le_phys_aux (η : Ω L₀ p x) (r : RowD)
    (hch : r.ch = .phys ∨ r.ch = .aux) (D : D8.SlotD x.V d) (pins : D8.Mask d)
    (z : Pos (d - 1)) (pm : D8.Dart x → Bool) (R : (D8.Dart x → Bool) → ℂ)
    {M : ℝ} (hM : 0 ≤ M) (hR : ∀ s, ‖R s‖ ≤ M) :
    ‖D8.output L₀ p x η r D pins z pm R‖ ≤ 51 * 16 ^ (2 * (d + 1)) * M := by
  let y := D8.zVD D z
  let T := (pins.filter fun γ => γ ≠ [] ∧ γ.dropLast = z).image (D8.zVD D)
  let Qz := SC.Cover.incTags x.P.GS y
  have hcard : Qz.card ≤ 2 * (d + 1) := incTags_card_le x y
  have hpow : (16 : ℝ) ^ Qz.card ≤ 16 ^ (2 * (d + 1)) := pow_le_pow_right₀ (by norm_num) hcard
  rcases hch with h1 | h1
  · unfold D8.output; simp only [h1, SCCube.k8Rt, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc ‖R pm‖ * |∏ q ∈ Qz, SCCube.Lq (D8.WqT K₀ y T) (D8.fqT y) q (D8.cube L₀ p x η q)|
        ≤ M * 16 ^ (2 * (d + 1)) :=
          mul_le_mul (hR pm) ((prod_Lq_le hd Q ε h p x y T Qz _).trans hpow) (abs_nonneg _) hM
      _ ≤ 51 * 16 ^ (2 * (d + 1)) * M := by nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 16) (2 * (d + 1))]
  · unfold D8.output; simp only [h1, norm_mul]
    have hph : ‖D8.phase L₀ p x η (D4.undart x (r.phase.getD 0)) - 1‖ ≤ 3 :=
      (norm_sub_le _ _).trans (by rw [phase_norm_eq, norm_one]; norm_num)
    have hB := Bmat_diag_norm_le hd Q ε h p x Qz y T (R pm)
      (D4.undart x (r.phase.getD 0)) (D8.cube L₀ p x η)
    calc _ ≤ 3 * (‖R pm‖ * (17 * 16 ^ Qz.card)) := mul_le_mul hph hB (norm_nonneg _) (by norm_num)
      _ ≤ 3 * (M * (17 * 16 ^ (2 * (d + 1)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (hR pm) (by nlinarith) (by positivity) hM) (by norm_num)
      _ = 51 * 16 ^ (2 * (d + 1)) * M := by ring

/-- Explicit bound on `D8.output` for all channels (including `.mat`, linear in
`max bumpDerivMax 144`). -/
theorem output_norm_le (η : Ω L₀ p x) (r : RowD) (D : D8.SlotD x.V d) (pins : D8.Mask d)
    (z : Pos (d - 1)) (pm : D8.Dart x → Bool) (R : (D8.Dart x → Bool) → ℂ)
    {M : ℝ} (hM : 0 ≤ M) (hR : ∀ s, ‖R s‖ ≤ M) :
    ‖D8.output L₀ p x η r D pins z pm R‖ ≤
      136 * max bumpDerivMax 144 * 16 ^ (2 * (d + 1)) * M := by
  let Bmax := max bumpDerivMax 144
  have hB1 : (144 : ℝ) ≤ Bmax := le_max_right _ _
  have hBM : 0 ≤ (16 : ℝ) ^ (2 * (d + 1)) * M := by positivity
  cases hch : r.ch with
  | phys =>
    refine (output_norm_le_phys_aux hd Q ε h p x η r (Or.inl hch) D pins z pm R hM hR).trans ?_
    change 51 * 16 ^ (2 * (d + 1)) * M ≤ 136 * Bmax * 16 ^ (2 * (d + 1)) * M
    have : 51 ≤ 136 * Bmax := by linarith
    have := mul_le_mul_of_nonneg_right this hBM
    linarith
  | aux =>
    refine (output_norm_le_phys_aux hd Q ε h p x η r (Or.inr hch) D pins z pm R hM hR).trans ?_
    change 51 * 16 ^ (2 * (d + 1)) * M ≤ 136 * Bmax * 16 ^ (2 * (d + 1)) * M
    have : 51 ≤ 136 * Bmax := by linarith
    have := mul_le_mul_of_nonneg_right this hBM
    linarith
  | fore => unfold D8.output; simp only [hch, norm_zero]; positivity
  | stop => unfold D8.output; simp only [hch, norm_zero]; positivity
  | mat =>
    let y := D8.zVD D z
    let T := (pins.filter fun γ => γ ≠ [] ∧ γ.dropLast = z).image (D8.zVD D)
    let Qz := SC.Cover.incTags x.P.GS y
    have hcard : Qz.card ≤ 2 * (d + 1) := incTags_card_le x y
    have hpow : (16 : ℝ) ^ Qz.card ≤ 16 ^ (2 * (d + 1)) := pow_le_pow_right₀ (by norm_num) hcard
    have hu := cube_mem_Icc hd Q ε h p x η
    unfold D8.output; simp only [hch]
    rw [norm_mul, norm_mul, phase_norm_eq]
    have hW := matrixW_norm_le hd Q ε h p x η (D4.undart x (r.matIO.getD (0, 0)).1)
    have hpre : 2 * ‖D8.matrixW L₀ p x η (D4.undart x (r.matIO.getD (0, 0)).1)‖ ≤ 4 := by linarith
    split
    · have hB := Bmat_norm_le hd Q ε h p x Qz y T (R pm)
        (D4.undart x (r.matIO.getD (0, 0)).1) (D4.undart x (r.matIO.getD (0, 0)).2) hu
      calc _ ≤ 4 * (‖R pm‖ * (Bmax * 17 * 16 ^ Qz.card)) :=
          mul_le_mul hpre hB (norm_nonneg _) (by norm_num)
        _ ≤ 4 * (M * (Bmax * 17 * 16 ^ (2 * (d + 1)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (hR pm)
            (mul_le_mul_of_nonneg_left hpow (by positivity)) (by positivity) hM) (by norm_num)
        _ = 68 * (Bmax * (16 ^ (2 * (d + 1)) * M)) := by ring
        _ ≤ 136 * (Bmax * (16 ^ (2 * (d + 1)) * M)) :=
          mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg (by positivity) hBM)
        _ = 136 * Bmax * 16 ^ (2 * (d + 1)) * M := by ring
    · split
      · rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
        have hd' : |deriv (K₀).hProm (D8.cube L₀ p x η (D4.undart x (r.matIO.getD (0, 0)).2))| ≤ Bmax :=
          (hStep_deriv_abs_le _).trans hB1
        have hdiff : ‖R (Function.update pm (D4.undart x (r.matIO.getD (0, 0)).2) true) -
            R (Function.update pm (D4.undart x (r.matIO.getD (0, 0)).2) false)‖ ≤ 2 * M :=
          (norm_sub_le _ _).trans (by
            have h1 := hR (Function.update pm (D4.undart x (r.matIO.getD (0, 0)).2) true)
            have h2 := hR (Function.update pm (D4.undart x (r.matIO.getD (0, 0)).2) false)
            linarith)
        have hF := (k8Field_norm_le hd Q ε h p x Qz y T _
          (D4.undart x (r.matIO.getD (0, 0)).1) hu).trans
          (mul_le_mul hdiff (mul_le_mul_of_nonneg_left hpow (by norm_num)) (by positivity) (by positivity))
        calc _ ≤ 4 * (Bmax * (2 * M * (17 * 16 ^ (2 * (d + 1))))) :=
            mul_le_mul hpre (mul_le_mul hd' hF (norm_nonneg _) (by positivity))
              (mul_nonneg (abs_nonneg _) (norm_nonneg _)) (by norm_num)
          _ = 136 * Bmax * 16 ^ (2 * (d + 1)) * M := by ring
      · rw [norm_zero, mul_zero]; positivity

end OutputBounds
end SmoothBounds

/-! ## 3. Explicit hard-core Poisson operator norm bound -/

section ExplicitPoisson

private lemma lamc_bounds {d : ℕ} (hd : 2 ≤ d) :
    (1 : ℝ) / d ≤ lamc d ∧ lamc d ≤ 4 := by
  constructor
  · have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
    have hd0 : (0 : ℝ) < (d : ℝ) := by linarith
    rw [lamc, div_le_div_iff₀ hd0 (pow_pos hd1 _)]
    have hpow : ((d : ℝ) - 1) ^ d ≤ (d : ℝ) ^ d :=
      pow_le_pow_left₀ hd1.le (by linarith) d
    rw [pow_succ]
    nlinarith [pow_nonneg hd1.le d]
  · exact CriticalCounting.lamC_le_four hd

private lemma hcWt_bounds {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {S : Finset V} {d : ℕ} (hd : 2 ≤ d) (I : hcΩ G S) :
    ((d : ℝ)⁻¹) ^ S.card ≤ hcWt G S (fun _ => lamc d) I ∧
    hcWt G S (fun _ => lamc d) I ≤ 4 ^ S.card := by
  obtain ⟨hl, hu⟩ := lamc_bounds hd
  have hsub : I.1 ⊆ S := ((mem_indepSets_iff G).1 I.2).1
  have hcard : I.1.card ≤ S.card := card_le_card hsub
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  have hinv : (d : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hd1
  unfold hcWt
  rw [prod_const]
  constructor
  · exact (pow_le_pow_of_le_one (by positivity) hinv hcard).trans
      (pow_le_pow_left₀ (by positivity) (by simpa [one_div] using hl) _)
  · exact (pow_le_pow_left₀ (lamc_pos hd).le hu _).trans
      (pow_le_pow_right₀ (by norm_num) hcard)

private lemma hcWt_sum_bounds {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {S : Finset V} {d : ℕ} (hd : 2 ≤ d) :
    (1 : ℝ) ≤ ∑ I : hcΩ G S, hcWt G S (fun _ => lamc d) I ∧
    ∑ I : hcΩ G S, hcWt G S (fun _ => lamc d) I ≤ 5 ^ S.card := by
  have hpos : ∀ I : hcΩ G S, 0 < hcWt G S (fun _ => lamc d) I :=
    hcWt_pos G fun _ _ => lamc_pos hd
  have hem : (∅ : Finset V) ∈ indepSets G S := by
    rw [mem_indepSets_iff]; exact ⟨empty_subset _, fun _ ha => absurd ha (notMem_empty _)⟩
  constructor
  · have h1 := single_le_sum (f := hcWt G S (fun _ => lamc d)) (fun I _ => (hpos I).le)
      (mem_univ (⟨∅, hem⟩ : hcΩ G S))
    simpa [hcWt] using h1
  · calc ∑ I : hcΩ G S, hcWt G S (fun _ => lamc d) I
        ≤ ∑ I ∈ S.powerset, ∏ _v ∈ I, lamc d := by
          let f : hcΩ G S → Finset V := Subtype.val
          have hf : ∀ I ∈ (univ : Finset (hcΩ G S)), f I ∈ S.powerset := fun I _ =>
            mem_powerset.mpr ((mem_indepSets_iff G).1 I.2).1
          calc ∑ I : hcΩ G S, hcWt G S (fun _ => lamc d) I
              = ∑ J ∈ univ.image f, ∏ _v ∈ J, lamc d := by
                rw [sum_image (fun a _ b _ h => Subtype.ext h)]; rfl
            _ ≤ ∑ J ∈ S.powerset, ∏ _v ∈ J, lamc d :=
                sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr hf)
                  (fun _ _ _ => prod_nonneg fun _ _ => (lamc_pos hd).le)
      _ = ∏ _v ∈ S, (1 + lamc d) := by
          rw [prod_one_add]
      _ ≤ ∏ _v ∈ S, (5 : ℝ) :=
          prod_le_prod₀ (fun _ _ => by linarith [lamc_pos hd]) (fun _ _ => by linarith [(lamc_bounds hd).2])
      _ = 5 ^ S.card := by rw [prod_const]

/-- For a single flip `J = I \ {v}`, the local Dirichlet energy controls `‖g I - g J‖^2`. -/
private lemma hc_step_energy {V 𝕜 : Type*} [DecidableEq V] [RCLike 𝕜]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V} {d : ℕ} (hd : 2 ≤ d)
    (g : hcΩ G S → 𝕜) {v : V} {I J : hcΩ G S} (hne : I ≠ J) (hag : hcAgree G S v I J) :
    let μ := hcWt G S (fun _ => lamc d)
    let E_v := ∑ ω : hcΩ G S, μ ω * ‖g ω - condExp μ (hcAgree G S) v g ω‖ ^ 2
    ‖g I - g J‖ ^ 2 ≤ 2 * ((d : ℝ) ^ S.card) * E_v := by
  dsimp only
  set μ := hcWt G S (fun _ => lamc d)
  set c := condExp μ (hcAgree G S) v g I
  have hcJ : condExp μ (hcAgree G S) v g J = c := by
    have hcl : cls (hcAgree G S) v J = cls (hcAgree G S) v I := by
      ext ω; simp only [mem_cls]
      exact ⟨fun h => (hcAgree_equiv G S v).trans hag h,
        fun h => (hcAgree_equiv G S v).trans ((hcAgree_equiv G S v).symm hag) h⟩
    simp only [c, condExp_apply, hcl]
  have hpos : ∀ ω, 0 < μ ω := hcWt_pos G fun _ _ => lamc_pos hd
  have hlbI : ((d : ℝ)⁻¹) ^ S.card ≤ μ I := (hcWt_bounds G hd I).1
  have hlbJ : ((d : ℝ)⁻¹) ^ S.card ≤ μ J := (hcWt_bounds G hd J).1
  have hsum : μ I * ‖g I - c‖ ^ 2 + μ J * ‖g J - c‖ ^ 2 ≤
      ∑ ω : hcΩ G S, μ ω * ‖g ω - condExp μ (hcAgree G S) v g ω‖ ^ 2 := by
    have hsub : ({I, J} : Finset (hcΩ G S)) ⊆ univ := subset_univ _
    have h1 := sum_le_sum_of_subset_of_nonneg
      (f := fun ω : hcΩ G S => μ ω * ‖g ω - condExp μ (hcAgree G S) v g ω‖ ^ 2)
      hsub (fun ω _ _ => mul_nonneg (hpos ω).le (sq_nonneg _))
    rw [sum_pair hne, hcJ] at h1
    exact h1
  have htri : ‖g I - g J‖ ^ 2 ≤ 2 * (‖g I - c‖ ^ 2 + ‖g J - c‖ ^ 2) := by
    have h1 : ‖g I - g J‖ ≤ ‖g I - c‖ + ‖g J - c‖ := by
      have : g I - g J = (g I - c) - (g J - c) := by ring
      rw [this]; exact norm_sub_le _ _
    have h2 : ‖g I - g J‖ ^ 2 ≤ (‖g I - c‖ + ‖g J - c‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    nlinarith [sq_nonneg (‖g I - c‖ - ‖g J - c‖)]
  have hinv_d : (((d : ℝ)⁻¹) ^ S.card) * ((d : ℝ) ^ S.card) = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ (by positivity), one_pow]
  have hmul : ((d : ℝ)⁻¹) ^ S.card * (‖g I - c‖ ^ 2 + ‖g J - c‖ ^ 2) ≤
      μ I * ‖g I - c‖ ^ 2 + μ J * ‖g J - c‖ ^ 2 := by
    rw [mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right hlbI (sq_nonneg _))
      (mul_le_mul_of_nonneg_right hlbJ (sq_nonneg _))
  have hscale := mul_le_mul_of_nonneg_left (hmul.trans hsum)
    (show (0 : ℝ) ≤ 2 * (d : ℝ) ^ S.card by positivity)
  have hlhs : 2 * (d : ℝ) ^ S.card * (((d : ℝ)⁻¹) ^ S.card * (‖g I - c‖ ^ 2 + ‖g J - c‖ ^ 2)) =
      2 * (‖g I - c‖ ^ 2 + ‖g J - c‖ ^ 2) := by
    calc _ = 2 * (((d : ℝ)⁻¹) ^ S.card * (d : ℝ) ^ S.card) * (‖g I - c‖ ^ 2 + ‖g J - c‖ ^ 2) := by ring
      _ = _ := by rw [hinv_d]; ring
  rw [hlhs] at hscale
  exact htri.trans hscale

/-- Path-to-`∅` Poincaré bound on `hcΩ G S`: every `‖g I - g ∅‖^2` is controlled by
the total Glauber Dirichlet energy. -/
private lemma hc_path_to_empty {V 𝕜 : Type*} [DecidableEq V] [RCLike 𝕜]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V} {d : ℕ} (hd : 2 ≤ d)
    (g : hcΩ G S → 𝕜) (I : hcΩ G S) :
    let μ := hcWt G S (fun _ => lamc d)
    let hem : (∅ : Finset V) ∈ indepSets G S := by
      rw [mem_indepSets_iff]; exact ⟨empty_subset _, fun _ ha => absurd ha (notMem_empty _)⟩
    let E := ∑ v ∈ S, ∑ ω : hcΩ G S, μ ω * ‖g ω - condExp μ (hcAgree G S) v g ω‖ ^ 2
    ‖g I - g ⟨∅, hem⟩‖ ^ 2 ≤ 2 * (S.card : ℝ) * (d : ℝ) ^ S.card * E := by
  dsimp only
  set μ := hcWt G S (fun _ => lamc d)
  let hem : (∅ : Finset V) ∈ indepSets G S := by
    rw [mem_indepSets_iff]; exact ⟨empty_subset _, fun _ ha => absurd ha (notMem_empty _)⟩
  let e_v : V → ℝ := fun v => ∑ ω : hcΩ G S, μ ω * ‖g ω - condExp μ (hcAgree G S) v g ω‖ ^ 2
  have he_nn : ∀ v, 0 ≤ e_v v := fun v => sum_nonneg fun ω _ =>
    mul_nonneg (hcWt_pos G (fun _ _ => lamc_pos hd) ω).le (sq_nonneg _)
  -- Induction on `I.1` gives `‖g I - g ∅‖ ≤ ∑_{v ∈ I.1} √(2 * d^|S| * e_v v)`.
  have hlin : ∀ (J : Finset V) (hJ : J ∈ indepSets G S),
      ‖g ⟨J, hJ⟩ - g ⟨∅, hem⟩‖ ≤ ∑ v ∈ J, Real.sqrt (2 * (d : ℝ) ^ S.card * e_v v) := by
    intro J
    induction J using Finset.induction_on with
    | empty => intro _; simp
    | insert a s ha ih =>
      intro hJ
      have hs : s ∈ indepSets G S := by
        rw [mem_indepSets_iff] at hJ ⊢
        exact ⟨(subset_insert a s).trans hJ.1, fun u hu v hv =>
          hJ.2 u (mem_insert_of_mem hu) v (mem_insert_of_mem hv)⟩
      have hne : (⟨insert a s, hJ⟩ : hcΩ G S) ≠ ⟨s, hs⟩ := by
        intro heq
        have hsub : insert a s = s := congrArg Subtype.val heq
        exact ha (hsub ▸ mem_insert_self a s)
      have hag : hcAgree G S a ⟨insert a s, hJ⟩ ⟨s, hs⟩ := by
        unfold hcAgree; simp [erase_insert ha, erase_eq_of_notMem ha]
      have hstep := hc_step_energy G hd g hne hag
      have hstep_r : ‖g ⟨insert a s, hJ⟩ - g ⟨s, hs⟩‖ ≤
          Real.sqrt (2 * (d : ℝ) ^ S.card * e_v a) := by
        rw [← Real.sqrt_sq (norm_nonneg _)]
        exact Real.sqrt_le_sqrt hstep
      rw [sum_insert ha]
      have htri : ‖g ⟨insert a s, hJ⟩ - g ⟨∅, hem⟩‖ ≤
          ‖g ⟨insert a s, hJ⟩ - g ⟨s, hs⟩‖ + ‖g ⟨s, hs⟩ - g ⟨∅, hem⟩‖ := by
        have : g ⟨insert a s, hJ⟩ - g ⟨∅, hem⟩ =
            (g ⟨insert a s, hJ⟩ - g ⟨s, hs⟩) + (g ⟨s, hs⟩ - g ⟨∅, hem⟩) := by ring
        rw [this]; exact norm_add_le _ _
      exact htri.trans (add_le_add hstep_r (ih hs))
  have h1 := hlin I.1 I.2
  have hsub : I.1 ⊆ S := ((mem_indepSets_iff G).1 I.2).1
  have hcs := sq_sum_le_card_mul_sum_sq (s := I.1)
    (f := fun v => Real.sqrt (2 * (d : ℝ) ^ S.card * e_v v))
  have hsq : ‖g I - g ⟨∅, hem⟩‖ ^ 2 ≤
      (I.1.card : ℝ) * ∑ v ∈ I.1, (Real.sqrt (2 * (d : ℝ) ^ S.card * e_v v)) ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans hcs
  have hsimp : ∑ v ∈ I.1, (Real.sqrt (2 * (d : ℝ) ^ S.card * e_v v)) ^ 2 =
      2 * (d : ℝ) ^ S.card * ∑ v ∈ I.1, e_v v := by
    rw [mul_sum]
    refine sum_congr rfl fun v _ => Real.sq_sqrt (by positivity [he_nn v])
  rw [hsimp] at hsq
  have hle_card : (I.1.card : ℝ) ≤ S.card := by exact_mod_cast card_le_card hsub
  have hle_sum : ∑ v ∈ I.1, e_v v ≤ ∑ v ∈ S, e_v v :=
    sum_le_sum_of_subset_of_nonneg hsub fun v _ _ => he_nn v
  have hnn : 0 ≤ ∑ v ∈ I.1, e_v v := sum_nonneg fun v _ => he_nn v
  calc ‖g I - g ⟨∅, hem⟩‖ ^ 2
      ≤ (I.1.card : ℝ) * (2 * (d : ℝ) ^ S.card * ∑ v ∈ I.1, e_v v) := hsq
    _ ≤ (S.card : ℝ) * (2 * (d : ℝ) ^ S.card * ∑ v ∈ S, e_v v) :=
        mul_le_mul hle_card (mul_le_mul_of_nonneg_left hle_sum (by positivity))
          (by positivity) (Nat.cast_nonneg _)
    _ = 2 * (S.card : ℝ) * (d : ℝ) ^ S.card * ∑ v ∈ S, e_v v := by ring

/-- Explicit operator-norm bound on `poissonConst` for hard-core systems on `|S| ≤ k`
free sites at critical activity `lamc d` (`d ≥ 2`). -/
theorem hc_poissonConst_explicit {V 𝕜 : Type*} [DecidableEq V] [RCLike 𝕜]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V} {d k : ℕ}
    (hd : 2 ≤ d) (hS : S.card ≤ k) :
    poissonConst (𝕜 := 𝕜) (hcWt G S (fun _ => lamc d)) (hcAgree G S) S ≤
      (1 + 2 * (k : ℝ)) * (5 * (d : ℝ)) ^ (2 * k) := by
  classical
  set μ := hcWt G S (fun _ => lamc d)
  set T := poissonOp (𝕜 := 𝕜) μ (hcAgree G S) S
  set P0 := meanProj (𝕜 := 𝕜) μ
  have hμ : ∀ ω, 0 < μ ω := hcWt_pos G fun _ _ => lamc_pos hd
  have hEq : ∀ v ∈ S, Equivalence (hcAgree G S v) := fun v _ => hcAgree_equiv G S v
  have hconn : ∀ a b : hcΩ G S,
      Relation.ReflTransGen (fun x y => ∃ v ∈ S, hcAgree G S v x y) a b := by
    let hem : (∅ : Finset V) ∈ indepSets G S := by
      rw [mem_indepSets_iff]; exact ⟨empty_subset _, fun _ ha => absurd ha (notMem_empty _)⟩
    have toEmpty : ∀ (J : Finset V) (hJ : J ∈ indepSets G S),
        Relation.ReflTransGen (fun x y : hcΩ G S => ∃ v ∈ S, hcAgree G S v x y)
          ⟨J, hJ⟩ ⟨∅, hem⟩ := by
      intro J
      induction J using Finset.induction_on with
      | empty => intro _; exact Relation.ReflTransGen.refl
      | insert a s ha ih =>
        intro hJ
        have haS : a ∈ S := ((mem_indepSets_iff G).1 hJ).1 (mem_insert_self a s)
        have hs : s ∈ indepSets G S := by
          rw [mem_indepSets_iff] at hJ ⊢
          exact ⟨(subset_insert a s).trans hJ.1, fun u hu v hv =>
            hJ.2 u (mem_insert_of_mem hu) v (mem_insert_of_mem hv)⟩
        have hag : hcAgree G S a ⟨insert a s, hJ⟩ ⟨s, hs⟩ := by
          unfold hcAgree; simp [erase_insert ha, erase_eq_of_notMem ha]
        exact Relation.ReflTransGen.head ⟨a, haS, hag⟩ (ih hs)
    have fromEmpty : ∀ (J : Finset V) (hJ : J ∈ indepSets G S),
        Relation.ReflTransGen (fun x y : hcΩ G S => ∃ v ∈ S, hcAgree G S v x y)
          ⟨∅, hem⟩ ⟨J, hJ⟩ := by
      intro J
      induction J using Finset.induction_on with
      | empty => intro _; exact Relation.ReflTransGen.refl
      | insert a s ha ih =>
        intro hJ
        have haS : a ∈ S := ((mem_indepSets_iff G).1 hJ).1 (mem_insert_self a s)
        have hs : s ∈ indepSets G S := by
          rw [mem_indepSets_iff] at hJ ⊢
          exact ⟨(subset_insert a s).trans hJ.1, fun u hu v hv =>
            hJ.2 u (mem_insert_of_mem hu) v (mem_insert_of_mem hv)⟩
        have hag : hcAgree G S a ⟨s, hs⟩ ⟨insert a s, hJ⟩ := by
          unfold hcAgree; simp [erase_insert ha, erase_eq_of_notMem ha]
        exact (ih hs).tail ⟨a, haS, hag⟩
    intro a b
    exact (toEmpty a.1 a.2).trans (fromEmpty b.1 b.2)
  have hU := isUnit_poissonOp_add_meanProj (𝕜 := 𝕜) hμ hEq hconn
  -- Bound the continuous linear map norm via `opNorm_le_bound`.
  unfold poissonConst
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => ?_
  set g := poissonSolve (𝕜 := 𝕜) μ (hcAgree G S) S h
  have hTg : (T + P0) g = h := by
    have := Ring.mul_inverse_cancel (T + P0) hU
    simpa [poissonSolve, g] using LinearMap.congr_fun this h
  set Z : ℝ := ∑ ω : hcΩ G S, μ ω
  obtain ⟨hZ1, hZ5⟩ := hcWt_sum_bounds G (S := S) hd
  have hZpos : 0 < Z := lt_of_lt_of_le zero_lt_one hZ1
  -- Quadratic form identity: `Re ⟨g, (T + P0) g⟩_μ = E(g) + Z * ‖mean g‖^2`.
  set E : ℝ := ∑ v ∈ S, ∑ ω : hcΩ G S, μ ω * ‖g ω - condExp μ (hcAgree G S) v g ω‖ ^ 2
  set m : 𝕜 := ((Z : ℝ) : 𝕜)⁻¹ * ∑ ω : hcΩ G S, (μ ω : 𝕜) * g ω
  have hP0_val : ∀ ω, P0 g ω = m := fun ω => by
    simp only [P0, meanProj_apply, m, Z]; push_cast; rfl
  have hQuadT : ∑ ω : hcΩ G S, (μ ω : 𝕜) * (starRingEnd 𝕜) (g ω) * T g ω = (E : 𝕜) := by
    simp_rw [T, poissonOp_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    push_cast [E]
    refine sum_congr rfl fun v hv => ?_
    have hPc : ∀ a b, hcAgree G S v a b → condExp μ (hcAgree G S) v g a =
        condExp μ (hcAgree G S) v g b := by
      intro a b hab
      have hcl : cls (hcAgree G S) v a = cls (hcAgree G S) v b := by
        ext x; simp only [mem_cls]
        exact ⟨fun h => (hEq v hv).trans ((hEq v hv).symm hab) h,
          fun h => (hEq v hv).trans hab h⟩
      rw [condExp_apply, condExp_apply, hcl]
    have horth := sum_mul_sub_condExp (𝕜 := 𝕜) hμ (hEq v hv)
      (fun ω => (starRingEnd 𝕜) (condExp μ (hcAgree G S) v g ω)) g
      (fun a b hab => by simp only [hPc a b hab])
    have e : ∑ ω, (μ ω : 𝕜) * (starRingEnd 𝕜) (g ω) * (g ω - condExp μ (hcAgree G S) v g ω) =
        ∑ ω, (μ ω : 𝕜) * (starRingEnd 𝕜) (g ω - condExp μ (hcAgree G S) v g ω) *
          (g ω - condExp μ (hcAgree G S) v g ω) := by
      have : ∑ ω, (μ ω : 𝕜) * (starRingEnd 𝕜) (g ω) * (g ω - condExp μ (hcAgree G S) v g ω) =
          ∑ ω, (μ ω : 𝕜) * (starRingEnd 𝕜) (g ω - condExp μ (hcAgree G S) v g ω) *
            (g ω - condExp μ (hcAgree G S) v g ω) +
          ∑ ω, (μ ω : 𝕜) * (starRingEnd 𝕜) (condExp μ (hcAgree G S) v g ω) *
            (g ω - condExp μ (hcAgree G S) v g ω) := by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun ω _ => ?_
        rw [map_sub]; ring
      rw [this, horth, add_zero]
    rw [e]
    push_cast
    refine sum_congr rfl fun ω _ => ?_
    rw [mul_assoc, RCLike.conj_mul]
  have hQuadP0 : ∑ ω : hcΩ G S, (μ ω : 𝕜) * (starRingEnd 𝕜) (g ω) * P0 g ω =
      ((Z * ‖m‖ ^ 2 : ℝ) : 𝕜) := by
    simp_rw [hP0_val]
    rw [← sum_mul]
    have hconj : ∑ ω : hcΩ G S, (μ ω : 𝕜) * (starRingEnd 𝕜) (g ω) =
        (Z : 𝕜) * (starRingEnd 𝕜) m := by
      have h1 : (starRingEnd 𝕜) m = ((Z : ℝ) : 𝕜)⁻¹ *
          ∑ ω : hcΩ G S, (μ ω : 𝕜) * (starRingEnd 𝕜) (g ω) := by
        simp only [m, map_mul, map_inv₀, map_sum, RCLike.conj_ofReal]
      rw [h1, ← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast hZpos.ne'), one_mul]
    rw [hconj, mul_assoc, RCLike.conj_mul]
    push_cast; ring
  have hQuad : ∑ ω : hcΩ G S, (μ ω : 𝕜) * (starRingEnd 𝕜) (g ω) * h ω =
      ((E + Z * ‖m‖ ^ 2 : ℝ) : 𝕜) := by
    have : ∑ ω : hcΩ G S, (μ ω : 𝕜) * (starRingEnd 𝕜) (g ω) * h ω =
        ∑ ω : hcΩ G S, (μ ω : 𝕜) * (starRingEnd 𝕜) (g ω) * T g ω +
        ∑ ω : hcΩ G S, (μ ω : 𝕜) * (starRingEnd 𝕜) (g ω) * P0 g ω := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun ω _ => ?_
      rw [← hTg, LinearMap.add_apply, Pi.add_apply, mul_add]
    rw [this, hQuadT, hQuadP0]; push_cast; rfl
  -- Variance identity: `∑ μ ω ‖g ω‖^2 = ∑ μ ω ‖g ω - m‖^2 + Z ‖m‖^2` and
  -- `∑ μ ω ‖g ω - m‖^2 ≤ ∑ μ ω ‖g ω - g ∅‖^2`.
  let hem : (∅ : Finset V) ∈ indepSets G S := by
    rw [mem_indepSets_iff]; exact ⟨empty_subset _, fun _ ha => absurd ha (notMem_empty _)⟩
  have horth_m : ∀ c : 𝕜, ∑ ω : hcΩ G S, μ ω * ‖g ω - c‖ ^ 2 =
      ∑ ω : hcΩ G S, μ ω * ‖g ω - m‖ ^ 2 + Z * ‖m - c‖ ^ 2 := by
    intro c
    have h_eq : ((∑ ω : hcΩ G S, μ ω * ‖g ω - c‖ ^ 2 : ℝ) : 𝕜) =
        ((∑ ω : hcΩ G S, μ ω * ‖g ω - m‖ ^ 2 + Z * ‖m - c‖ ^ 2 : ℝ) : 𝕜) := by
      push_cast
      have h1 : ∀ ω : hcΩ G S, (μ ω : 𝕜) * ((‖g ω - c‖ : ℝ) : 𝕜) ^ 2 =
          (μ ω : 𝕜) * (starRingEnd 𝕜) (g ω - m) * (g ω - m) +
          (μ ω : 𝕜) * (starRingEnd 𝕜) (g ω - m) * (m - c) +
          (μ ω : 𝕜) * (starRingEnd 𝕜) (m - c) * (g ω - m) +
          (μ ω : 𝕜) * (starRingEnd 𝕜) (m - c) * (m - c) := fun ω => by
        rw [← RCLike.conj_mul]
        have : g ω - c = (g ω - m) + (m - c) := by ring
        rw [this, map_add]; ring
      have hmean0 : ∑ ω : hcΩ G S, (μ ω : 𝕜) * (g ω - m) = 0 := by
        simp only [mul_sub, sum_sub_distrib, ← sum_mul]
        have : (∑ ω : hcΩ G S, (μ ω : 𝕜)) * m = ∑ ω : hcΩ G S, (μ ω : 𝕜) * g ω := by
          have hZeq : ∑ ω : hcΩ G S, (μ ω : 𝕜) = (Z : 𝕜) := by simp [Z]
          rw [hZeq]
          dsimp only [m]
          rw [← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast hZpos.ne'), one_mul]
        rw [this, sub_self]
      have hmean0c : ∑ ω : hcΩ G S, (μ ω : 𝕜) * (starRingEnd 𝕜) (g ω - m) = 0 := by
        have := congrArg (starRingEnd 𝕜) hmean0
        simpa only [map_sum, map_mul, map_zero, RCLike.conj_ofReal] using this
      simp_rw [h1, sum_add_distrib]
      have hcross1 : ∑ ω : hcΩ G S, (μ ω : 𝕜) * (starRingEnd 𝕜) (g ω - m) * (m - c) = 0 := by
        rw [← sum_mul, hmean0c, zero_mul]
      have hcross2 : ∑ ω : hcΩ G S, (μ ω : 𝕜) * (starRingEnd 𝕜) (m - c) * (g ω - m) = 0 := by
        have : ∑ ω : hcΩ G S, (μ ω : 𝕜) * (starRingEnd 𝕜) (m - c) * (g ω - m) =
            (starRingEnd 𝕜) (m - c) * ∑ ω : hcΩ G S, (μ ω : 𝕜) * (g ω - m) := by
          rw [mul_sum]; refine sum_congr rfl fun ω _ => by ring
        rw [this, hmean0, mul_zero]
      rw [hcross1, hcross2, add_zero, add_zero]
      congr 1
      · refine sum_congr rfl fun ω _ => by rw [mul_assoc, RCLike.conj_mul]
      · simp_rw [mul_assoc, RCLike.conj_mul, ← sum_mul]
        have hZeq : ∑ ω : hcΩ G S, (μ ω : 𝕜) = (Z : 𝕜) := by simp [Z]
        rw [hZeq]
    exact_mod_cast h_eq
  set L2 : ℝ := ∑ ω : hcΩ G S, μ ω * ‖g ω‖ ^ 2
  have hL2_nn : 0 ≤ L2 := sum_nonneg fun ω _ => mul_nonneg (hμ ω).le (sq_nonneg _)
  have hL2_var : L2 = ∑ ω : hcΩ G S, μ ω * ‖g ω - m‖ ^ 2 + Z * ‖m‖ ^ 2 := by
    have h0 := horth_m 0
    simp only [sub_zero] at h0
    exact h0
  have hvar_le : ∑ ω : hcΩ G S, μ ω * ‖g ω - m‖ ^ 2 ≤
      ∑ ω : hcΩ G S, μ ω * ‖g ω - g ⟨∅, hem⟩‖ ^ 2 := by
    have := horth_m (g ⟨∅, hem⟩)
    linarith [mul_nonneg hZpos.le (sq_nonneg ‖m - g ⟨∅, hem⟩‖)]
  have hpath_sum : ∑ ω : hcΩ G S, μ ω * ‖g ω - g ⟨∅, hem⟩‖ ^ 2 ≤
      Z * (2 * (S.card : ℝ) * (d : ℝ) ^ S.card * E) := by
    calc ∑ ω : hcΩ G S, μ ω * ‖g ω - g ⟨∅, hem⟩‖ ^ 2
        ≤ ∑ ω : hcΩ G S, μ ω * (2 * (S.card : ℝ) * (d : ℝ) ^ S.card * E) :=
          sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hc_path_to_empty G hd g ω) (hμ ω).le
      _ = Z * (2 * (S.card : ℝ) * (d : ℝ) ^ S.card * E) := by rw [← sum_mul]
  have hC_nn : 0 ≤ Z * (2 * (S.card : ℝ) * (d : ℝ) ^ S.card) :=
    mul_nonneg hZpos.le (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (by positivity))
  have hC_ge : 1 ≤ 1 + Z * (2 * (S.card : ℝ) * (d : ℝ) ^ S.card) := by linarith
  have hEnn : 0 ≤ E := sum_nonneg fun v _ => sum_nonneg fun ω _ =>
    mul_nonneg (hμ ω).le (sq_nonneg _)
  have hL2_le_quad : L2 ≤ (1 + Z * (2 * (S.card : ℝ) * (d : ℝ) ^ S.card)) * (E + Z * ‖m‖ ^ 2) := by
    have : E + Z * ‖m‖ ^ 2 ≥ 0 := add_nonneg hEnn (mul_nonneg hZpos.le (sq_nonneg _))
    nlinarith [hL2_var, hvar_le, hpath_sum, mul_nonneg hZpos.le (sq_nonneg ‖m‖)]
  -- Cauchy-Schwarz: `E + Z ‖m‖^2 ≤ √L2 * √Z * ‖h‖`.
  have hquad_cs : E + Z * ‖m‖ ^ 2 ≤ Real.sqrt L2 * (Real.sqrt Z * ‖h‖) := by
    have hnorm : E + Z * ‖m‖ ^ 2 = ‖((E + Z * ‖m‖ ^ 2 : ℝ) : 𝕜)‖ := by
      rw [RCLike.norm_ofReal, abs_of_nonneg (add_nonneg hEnn (mul_nonneg hZpos.le (sq_nonneg _)))]
    rw [hnorm, ← hQuad]
    calc ‖∑ ω : hcΩ G S, (μ ω : 𝕜) * (starRingEnd 𝕜) (g ω) * h ω‖
        ≤ ∑ ω : hcΩ G S, ‖(μ ω : 𝕜) * (starRingEnd 𝕜) (g ω) * h ω‖ := norm_sum_le _ _
      _ ≤ ∑ ω : hcΩ G S, (Real.sqrt (μ ω) * ‖g ω‖) * (Real.sqrt (μ ω) * ‖h‖) := by
          refine sum_le_sum fun ω _ => ?_
          rw [norm_mul, norm_mul, RCLike.norm_ofReal, abs_of_pos (hμ ω), RCLike.norm_conj]
          have hsq : Real.sqrt (μ ω) * Real.sqrt (μ ω) = μ ω := Real.mul_self_sqrt (hμ ω).le
          have hω : ‖h ω‖ ≤ ‖h‖ := norm_le_pi_norm h ω
          calc μ ω * ‖g ω‖ * ‖h ω‖ ≤ μ ω * ‖g ω‖ * ‖h‖ :=
                mul_le_mul_of_nonneg_left hω (mul_nonneg (hμ ω).le (norm_nonneg _))
            _ = (Real.sqrt (μ ω) * ‖g ω‖) * (Real.sqrt (μ ω) * ‖h‖) := by
                linear_combination ‖g ω‖ * ‖h‖ * hsq.symm
      _ ≤ Real.sqrt (∑ ω : hcΩ G S, (Real.sqrt (μ ω) * ‖g ω‖) ^ 2) *
          Real.sqrt (∑ ω : hcΩ G S, (Real.sqrt (μ ω) * ‖h‖) ^ 2) :=
          Real.sum_mul_le_sqrt_mul_sqrt _ _ _
      _ = Real.sqrt L2 * (Real.sqrt Z * ‖h‖) := by
          congr 1
          · congr 1; refine sum_congr rfl fun ω _ => by
              rw [mul_pow, Real.sq_sqrt (hμ ω).le]
          · have : ∑ ω : hcΩ G S, (Real.sqrt (μ ω) * ‖h‖) ^ 2 = Z * ‖h‖ ^ 2 := by
              have h1 : ∑ ω : hcΩ G S, (Real.sqrt (μ ω) * ‖h‖) ^ 2 =
                  ∑ ω : hcΩ G S, μ ω * ‖h‖ ^ 2 :=
                sum_congr rfl fun ω _ => by rw [mul_pow, Real.sq_sqrt (hμ ω).le]
              rw [h1, ← sum_mul]
            rw [this, Real.sqrt_mul hZpos.le, Real.sqrt_sq (norm_nonneg _)]
  have hsqrtL2 : Real.sqrt L2 ≤
      (1 + Z * (2 * (S.card : ℝ) * (d : ℝ) ^ S.card)) * (Real.sqrt Z * ‖h‖) := by
    by_cases h0 : Real.sqrt L2 = 0
    · rw [h0]
      exact mul_nonneg (by linarith) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
    · have hpos_s : 0 < Real.sqrt L2 := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm h0)
      have hsq_eq : Real.sqrt L2 * Real.sqrt L2 = L2 := Real.mul_self_sqrt hL2_nn
      have hmul : Real.sqrt L2 * Real.sqrt L2 ≤
          Real.sqrt L2 * ((1 + Z * (2 * (S.card : ℝ) * (d : ℝ) ^ S.card)) * (Real.sqrt Z * ‖h‖)) := by
        rw [hsq_eq]
        exact hL2_le_quad.trans (by
          have := mul_le_mul_of_nonneg_left hquad_cs (by linarith :
            0 ≤ 1 + Z * (2 * (S.card : ℝ) * (d : ℝ) ^ S.card))
          linarith)
      exact le_of_mul_le_mul_left hmul hpos_s
  -- Convert `√L2` to sup norm `‖g‖`.
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun ω => ?_
  have hω_sq : ((d : ℝ)⁻¹) ^ S.card * ‖g ω‖ ^ 2 ≤ L2 := by
    have h1 := single_le_sum (f := fun x : hcΩ G S => μ x * ‖g x‖ ^ 2)
      (fun x _ => mul_nonneg (hμ x).le (sq_nonneg _)) (mem_univ ω)
    exact (mul_le_mul_of_nonneg_right (hcWt_bounds G hd ω).1 (sq_nonneg _)).trans h1
  have hω_le : ‖g ω‖ ≤ Real.sqrt ((d : ℝ) ^ S.card) * Real.sqrt L2 := by
    have hd_pos : 0 < (d : ℝ) ^ S.card := by positivity
    have h1 : ‖g ω‖ ^ 2 ≤ (d : ℝ) ^ S.card * L2 := by
      have := mul_le_mul_of_nonneg_left hω_sq hd_pos.le
      have hinv : (d : ℝ) ^ S.card * ((d : ℝ)⁻¹) ^ S.card = 1 := by
        rw [← mul_pow, mul_inv_cancel₀ (by positivity), one_pow]
      nlinarith
    calc ‖g ω‖ = Real.sqrt (‖g ω‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt ((d : ℝ) ^ S.card * L2) := Real.sqrt_le_sqrt h1
      _ = Real.sqrt ((d : ℝ) ^ S.card) * Real.sqrt L2 := Real.sqrt_mul hd_pos.le L2
  have hfinal : Real.sqrt ((d : ℝ) ^ S.card) *
      ((1 + Z * (2 * (S.card : ℝ) * (d : ℝ) ^ S.card)) * Real.sqrt Z) ≤
      (1 + 2 * (k : ℝ)) * (5 * (d : ℝ)) ^ (2 * k) := by
    have h5d1 : (1 : ℝ) ≤ 5 * (d : ℝ) := by
      have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith
    have hdk : (d : ℝ) ^ S.card ≤ (d : ℝ) ^ k :=
      pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ d)) hS
    have h5k : (5 : ℝ) ^ S.card ≤ (5 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hS
    have hZk : Z ≤ (5 : ℝ) ^ k := hZ5.trans h5k
    have hsqd : Real.sqrt ((d : ℝ) ^ S.card) ≤ (d : ℝ) ^ k := by
      have h1 : (1 : ℝ) ≤ (d : ℝ) ^ k := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ d))
      exact (Real.sqrt_le_sqrt hdk).trans (Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩)
    have hsqZ : Real.sqrt Z ≤ (5 : ℝ) ^ k := by
      have h1 : (1 : ℝ) ≤ (5 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      exact (Real.sqrt_le_sqrt hZk).trans (Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩)
    have hSc : (S.card : ℝ) ≤ k := by exact_mod_cast hS
    have h1 : 1 + Z * (2 * (S.card : ℝ) * (d : ℝ) ^ S.card) ≤
        (1 + 2 * (k : ℝ)) * (5 * (d : ℝ)) ^ k := by
      have hpow : (5 : ℝ) ^ k * (d : ℝ) ^ k = (5 * (d : ℝ)) ^ k := (mul_pow (5 : ℝ) (d : ℝ) k).symm
      have hge1 : (1 : ℝ) ≤ (5 * (d : ℝ)) ^ k := one_le_pow₀ h5d1
      have hZ_d : Z * (d : ℝ) ^ S.card ≤ (5 * (d : ℝ)) ^ k := by
        rw [← hpow]; exact mul_le_mul hZk hdk (by positivity) (by positivity)
      have h2k : Z * (2 * (S.card : ℝ) * (d : ℝ) ^ S.card) ≤ 2 * (k : ℝ) * (5 * (d : ℝ)) ^ k := by
        calc _ = (2 * (S.card : ℝ)) * (Z * (d : ℝ) ^ S.card) := by ring
          _ ≤ (2 * (k : ℝ)) * (5 * (d : ℝ)) ^ k :=
              mul_le_mul (by linarith) hZ_d (by positivity) (by positivity)
      nlinarith
    have h2 : Real.sqrt ((d : ℝ) ^ S.card) * Real.sqrt Z ≤ (5 * (d : ℝ)) ^ k := by
      rw [mul_pow]; exact mul_le_mul hsqd hsqZ (Real.sqrt_nonneg _) (by positivity) |>.trans
        (le_of_eq (mul_comm _ _))
    calc Real.sqrt ((d : ℝ) ^ S.card) *
            ((1 + Z * (2 * (S.card : ℝ) * (d : ℝ) ^ S.card)) * Real.sqrt Z)
        = (1 + Z * (2 * (S.card : ℝ) * (d : ℝ) ^ S.card)) *
            (Real.sqrt ((d : ℝ) ^ S.card) * Real.sqrt Z) := by ring
      _ ≤ ((1 + 2 * (k : ℝ)) * (5 * (d : ℝ)) ^ k) * (5 * (d : ℝ)) ^ k :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = (1 + 2 * (k : ℝ)) * (5 * (d : ℝ)) ^ (2 * k) := by
          rw [mul_assoc, ← pow_add, ← two_mul]
  calc ‖g ω‖
      ≤ Real.sqrt ((d : ℝ) ^ S.card) *
          ((1 + Z * (2 * (S.card : ℝ) * (d : ℝ) ^ S.card)) * (Real.sqrt Z * ‖h‖)) :=
        hω_le.trans (mul_le_mul_of_nonneg_left hsqrtL2 (Real.sqrt_nonneg _))
    _ = (Real.sqrt ((d : ℝ) ^ S.card) *
          ((1 + Z * (2 * (S.card : ℝ) * (d : ℝ) ^ S.card)) * Real.sqrt Z)) * ‖h‖ := by ring
    _ ≤ (1 + 2 * (k : ℝ)) * (5 * (d : ℝ)) ^ (2 * k) * ‖h‖ :=
        mul_le_mul_of_nonneg_right hfinal (norm_nonneg _)

end ExplicitPoisson

end CritFPTAS.CA1V2J.P25.altAgy.RowsBase
end
