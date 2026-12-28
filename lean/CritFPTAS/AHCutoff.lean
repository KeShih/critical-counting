import CritFPTAS.InterpLog
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Complex.TaylorSeries

/-!
# APPROXHYP FT-9 (nodes K1, K2): holomorphic interpolation and the two cutoffs

Design: `formalization/reports/APPROXHYP-design.md` §1.2 S3, §2.7 K1/K2, §3 FT-9.

Sources:
* `proof/combination.md:120–126` (§4, "The two cutoffs"): "For any fixed `C₁`, the following two
  cutoffs together change this combination in live norm by at most `e^{-C₁ L_s}`, for some
  constants `C₂, C₃` depending only on the fixed parameters. 1. Retain costs (orders in `z`) through
  `C₂ L_s`, evaluating at `z = 1`. 2. Use a common linear combination of Taylor coefficients in `v`
  at zero through `C₃ L_s`, with sum of absolute multipliers at most `e^{O(L_s)}`. Indeed … The tail
  in `z` past order `H` therefore costs at most `e^{O(L_s) − νH}/(1 − e^{−ν})`, uniformly in
  `v ∈ 𝒟`. Choose `H = C₂ L_s`. Apply the map `−h log(1 − (1 − e^{−1/h}) w)` of §3 of the pivots
  note to the resulting vector-valued function of `v`, which still has norm at most `e^{O(L_s)}` on
  the tube."
* `proof/pivots.md:117–121` (the interpolation calculation), formalized for polynomials as
  `InterpLog.log_subst_interpolation` (FORMAL).

`log_subst_interpolation_hol` (K1) extends the interpolation lemma from polynomials to functions
holomorphic on an open neighbourhood of the tube, with the Taylor coefficients
`f^{(j)}(0)/j!` in place of polynomial coefficients (the same constants `K₀` and weight table
`lam`, depending only on the tube radius).  `two_cutoffs` (K2) combines a Cauchy truncation in the
cost variable `z` (a polynomial bounded on `|z| ≤ e^ν`) with K1 in `v`.  In both, constants are
quantified before the inputs (space, function, bound, tolerance).

Main statements (frozen): `log_subst_interpolation_hol`, `two_cutoffs`.
-/

namespace CritFPTAS.AH

open Complex Finset

section K1Helpers

open CritFPTAS.InterpLogAux CritFPTAS.InterpLog

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A function given by a power series `∑ w^n • c n` on a disc of radius `R > 0` has the formal
series `mkPiRing (c n)` at `0`. -/
theorem hasFPowerSeriesAt_of_hasSum {F : ℂ → E} (c : ℕ → E) {R : ℝ} (hR : 0 < R)
    (h : ∀ w : ℂ, ‖w‖ < R → HasSum (fun n => w ^ n • c n) (F w)) :
    HasFPowerSeriesAt F (fun n => ContinuousMultilinearMap.mkPiRing ℂ (Fin n) (c n)) 0 := by
  set p : FormalMultilinearSeries ℂ ℂ E :=
    fun n => ContinuousMultilinearMap.mkPiRing ℂ (Fin n) (c n) with hp
  have hpapp : ∀ (n : ℕ) (y : ℂ), (p n fun _ => y) = y ^ n • c n := by
    intro n y
    simp [hp, ContinuousMultilinearMap.mkPiRing_apply, Finset.prod_const]
  have hR2 : 0 < R / 2 := by positivity
  set t : NNReal := ⟨R / 2, hR2.le⟩ with ht
  have htR : (t : ℝ) = R / 2 := rfl
  refine ⟨t, ⟨?_, ?_, ?_⟩⟩
  · refine p.le_radius_of_tendsto (l := 0) ?_
    have hs := (h ((R / 2 : ℝ) : ℂ) (by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR2]; linarith)).summable
    have hs' := hs.tendsto_atTop_zero
    rw [tendsto_zero_iff_norm_tendsto_zero] at hs'
    convert hs' using 2 with n
    rw [hp, ContinuousMultilinearMap.norm_mkPiRing, norm_smul, norm_pow, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hR2, htR, mul_comm]
  · simp only [ENNReal.coe_pos]
    exact_mod_cast hR2
  · intro y hy
    rw [zero_add]
    simp_rw [hpapp]
    apply h
    rw [Metric.mem_eball, edist_zero_right, enorm_eq_nnnorm, ENNReal.coe_lt_coe] at hy
    have : ‖y‖ < R / 2 := by exact_mod_cast hy
    linarith

/-- The `n`-th coefficient of a composition depends only on the first `n + 1` coefficients of the
outer series. -/
theorem comp_congr_of_le {q q' : FormalMultilinearSeries ℂ ℂ E}
    (p : FormalMultilinearSeries ℂ ℂ ℂ) (n : ℕ) (h : ∀ k ≤ n, q k = q' k) :
    (q.comp p) n = (q'.comp p) n := by
  unfold FormalMultilinearSeries.comp
  refine Finset.sum_congr rfl fun c _ => ?_
  unfold FormalMultilinearSeries.compAlongComposition
  rw [h c.length c.length_le]

theorem phi_zero (h : ℝ) : phi h 0 = 0 := by simp [phi]

theorem phi_differentiableAt {h : ℝ} (hh : 0 < h) {w : ℂ} (hw : alpha h * ‖w‖ < 1) :
    DifferentiableAt ℂ (phi h) w := by
  have hslit : 1 - (alpha h : ℂ) * w ∈ slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    left
    have h1 : ((alpha h : ℂ) * w).re = alpha h * w.re := by simp
    have h2 : w.re ≤ ‖w‖ := Complex.re_le_norm w
    have h3 := (alpha_pos hh).le
    simp only [sub_re, one_re, h1]
    nlinarith
  have hin : DifferentiableAt ℂ (fun w : ℂ => 1 - (alpha h : ℂ) * w) w :=
    (differentiableAt_const _).sub ((differentiableAt_const _).mul differentiableAt_id)
  show DifferentiableAt ℂ (fun w : ℂ => -(h : ℂ) * Complex.log (1 - (alpha h : ℂ) * w)) w
  exact (differentiableAt_const _).mul (hin.clog hslit)

end K1Helpers


section K1Tail

open CritFPTAS.InterpLogAux CritFPTAS.InterpLog

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- **Tail bound for holomorphic functions** (the holomorphic analogue of `InterpLog.tail_bound`):
truncating the expansion of `f ∘ φ` after order `K` and evaluating at one costs at most
`B ρ^{-(K+1)} / (1 - ρ⁻¹)`, and the truncation equals `∑_{j ≤ K} lam K j · f^{(j)}(0)/j!`. -/
theorem tail_bound_hol {h r : ℝ} (hh : 0 < h) (hr : 3 * h ≤ r) (f : ℂ → E) (U : Set ℂ)
    (hU : IsOpen U) (hsub : tube r ⊆ U) (hf : DifferentiableOn ℂ f U) (B : ℝ)
    (hB : ∀ z ∈ tube r, ‖f z‖ ≤ B) (K : ℕ) :
    ‖f 1 - ∑ j ∈ Finset.range (K + 1),
        (lam h K j : ℂ) • (((j.factorial : ℂ))⁻¹ • iteratedDeriv j f 0)‖ ≤
      B / rho h ^ (K + 1) / (1 - (rho h)⁻¹) := by
  have hρ1 := one_lt_rho hh
  have hρ0 := rho_pos hh
  have ha0 := alpha_pos hh
  set a : ℕ → E := fun j => ((j.factorial : ℂ))⁻¹ • iteratedDeriv j f 0 with ha
  -- the Taylor series of `f` at `0`
  have h0U : (0 : ℂ) ∈ U := hsub ⟨0, le_rfl, zero_le_one, by
    simp only [Complex.ofReal_zero, sub_zero, norm_zero]; linarith⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hU 0 h0U
  set pf : FormalMultilinearSeries ℂ ℂ E :=
    fun n => ContinuousMultilinearMap.mkPiRing ℂ (Fin n) (a n) with hpf
  have hfser : HasFPowerSeriesAt f pf 0 := by
    refine hasFPowerSeriesAt_of_hasSum a hδ fun w hw => ?_
    have := Complex.hasSum_taylorSeries_on_ball (hf.mono hball) (z := w)
      (by rw [Metric.mem_ball, dist_zero_right]; exact hw)
    simp only [sub_zero] at this
    convert this using 2 with n
    rw [ha, smul_comm]
  -- the series of `φ` at `0`
  have hinvα : 0 < 1 / alpha h := by positivity
  set pφ : FormalMultilinearSeries ℂ ℂ ℂ :=
    fun n => ContinuousMultilinearMap.mkPiRing ℂ (Fin n) (coef h n : ℂ) with hpφ
  have hφser : HasFPowerSeriesAt (phi h) pφ 0 := by
    refine hasFPowerSeriesAt_of_hasSum _ hinvα fun w hw => ?_
    have hw' : alpha h * ‖w‖ < 1 := by rwa [lt_div_iff₀ ha0, mul_comm] at hw
    have e : (fun n => w ^ n • (coef h n : ℂ)) = fun n => (coef h n : ℂ) * w ^ n := by
      funext n; rw [smul_eq_mul, mul_comm]
    rw [e]; exact hasSum_phi hh hw'
  -- `G = f ∘ φ` is holomorphic on the closed disc of radius `ρ`
  set G : ℂ → E := f ∘ phi h with hG
  have hαρ : alpha h * rho h = (1 + alpha h) / 2 := alpha_mul_rho hh
  have hα1 := alpha_lt_one h
  have hmemt : ∀ w : ℂ, ‖w‖ ≤ rho h → phi h w ∈ tube r := by
    intro w hw
    exact phi_mem_tube hh hr (by
      calc alpha h * ‖w‖ ≤ alpha h * rho h := mul_le_mul_of_nonneg_left hw ha0.le
        _ = (1 + alpha h) / 2 := hαρ)
  set ρn : NNReal := ⟨rho h, hρ0.le⟩ with hρn
  have hGd : DifferentiableOn ℂ G (Metric.closedBall 0 (ρn : ℝ)) := by
    intro w hw
    rw [Metric.mem_closedBall, dist_zero_right] at hw
    have hw' : ‖w‖ ≤ rho h := hw
    have hαw : alpha h * ‖w‖ < 1 := by
      calc alpha h * ‖w‖ ≤ alpha h * rho h := mul_le_mul_of_nonneg_left hw' ha0.le
        _ = (1 + alpha h) / 2 := hαρ
        _ < 1 := by linarith
    have hfd : DifferentiableAt ℂ f (phi h w) :=
      hf.differentiableAt (hU.mem_nhds (hsub (hmemt w hw')))
    exact (hfd.comp w (phi_differentiableAt hh hαw)).differentiableWithinAt
  have hGball := hGd.hasFPowerSeriesOnBall (show (0 : NNReal) < ρn from hρ0)
  set pG := cauchyPowerSeries G 0 (ρn : ℝ) with hpG
  -- `pG = pf.comp pφ`
  have hcomp : HasFPowerSeriesAt G (pf.comp pφ) 0 := by
    have hf0 : HasFPowerSeriesAt f pf (phi h 0) := by rw [phi_zero]; exact hfser
    exact hf0.comp hφser
  have hGeq : pG = pf.comp pφ := hGball.hasFPowerSeriesAt.eq_formalMultilinearSeries hcomp
  -- the coefficients of `pG`
  have hcoef : ∀ m : ℕ, (pG m fun _ => 1) =
      ∑ j ∈ Finset.range (m + 1), (pw h j m : ℂ) • a j := by
    intro m
    set am : ℕ → E := fun n => if n ≤ m then a n else 0 with ham
    set pfm : FormalMultilinearSeries ℂ ℂ E :=
      fun n => ContinuousMultilinearMap.mkPiRing ℂ (Fin n) (am n) with hpfm
    have htr : (pf.comp pφ) m = (pfm.comp pφ) m := by
      refine comp_congr_of_le pφ m fun k hk => ?_
      simp only [hpf, hpfm, ham, if_pos hk]
    set Pm : ℂ → E := fun z => ∑ j ∈ Finset.range (m + 1), z ^ j • a j with hPm
    have hPser : HasFPowerSeriesAt Pm pfm 0 := by
      refine hasFPowerSeriesAt_of_hasSum am one_pos fun w _ => ?_
      have := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ℕ)
        (f := fun n => w ^ n • am n) (s := Finset.range (m + 1)) (fun n hn => by
          rw [Finset.mem_range] at hn
          simp only [ham, if_neg (show ¬ n ≤ m by omega), smul_zero])
      convert this using 1
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [Finset.mem_range] at hn
      simp only [ham, if_pos (show n ≤ m by omega)]
    set cm : ℕ → E := fun n => ∑ j ∈ Finset.range (m + 1), (pw h j n : ℂ) • a j with hcm
    have hPφser : HasFPowerSeriesAt (Pm ∘ phi h) (fun n =>
        ContinuousMultilinearMap.mkPiRing ℂ (Fin n) (cm n)) 0 := by
      refine hasFPowerSeriesAt_of_hasSum cm hinvα fun w hw => ?_
      have hw' : alpha h * ‖w‖ < 1 := by rwa [lt_div_iff₀ ha0, mul_comm] at hw
      have hs : ∀ j ∈ Finset.range (m + 1), HasSum (fun n => ((pw h j n : ℂ) * w ^ n) • a j)
          (phi h w ^ j • a j) := fun j _ => (hasSum_pw hh j hw').smul_const (a j)
      have := hasSum_sum hs
      convert this using 1
      · funext n
        simp only [hcm, Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [smul_smul, mul_comm]
      · rfl
    have hP0 : HasFPowerSeriesAt Pm pfm (phi h 0) := by rw [phi_zero]; exact hPser
    have hPeq := (hP0.comp hφser).eq_formalMultilinearSeries hPφser
    rw [hGeq, htr, hPeq]
    simp [ContinuousMultilinearMap.mkPiRing_apply, hcm]
  -- the series of `G` at `1`
  have h1 : (1 : ℂ) ∈ Metric.eball (0 : ℂ) (ρn : ENNReal) := by
    rw [Metric.mem_eball, edist_zero_right, enorm_eq_nnnorm, ENNReal.coe_lt_coe]
    have : ‖(1 : ℂ)‖ < rho h := by rw [norm_one]; exact hρ1
    exact_mod_cast this
  set b : ℕ → E := fun m => pG m fun _ => 1 with hb
  have hb1 : HasSum b (f 1) := by
    have := hGball.hasSum h1
    rw [zero_add] at this
    have e : G 1 = f 1 := by simp only [hG, Function.comp_apply, phi_one hh]
    rw [← e]; exact this
  -- Cauchy bound on the coefficients
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 ⟨0, le_rfl, zero_le_one, by
    simp only [Complex.ofReal_zero, sub_zero, norm_zero]; linarith⟩)
  have hI : (∫ θ : ℝ in (0 : ℝ)..2 * Real.pi, ‖G (circleMap 0 (ρn : ℝ) θ)‖) ≤
      B * (2 * Real.pi) := by
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := 0) (b := 2 * Real.pi) (C := B) (f := fun θ => ‖G (circleMap 0 (ρn : ℝ) θ)‖)
      (fun θ _ => by
        rw [norm_norm]
        exact hB _ (hmemt _ (by
          rw [norm_circleMap_zero]; exact (abs_of_pos hρ0).le)))
    rw [sub_zero, abs_of_pos Real.two_pi_pos] at h1
    exact (Real.le_norm_self _).trans h1
  have hbound : ∀ m, ‖b m‖ ≤ B / rho h ^ m := by
    intro m
    have hcp := norm_cauchyPowerSeries_le G 0 (ρn : ℝ) m
    have hρn : (ρn : ℝ) = rho h := rfl
    rw [hρn, abs_of_pos hρ0] at hcp
    have hle : ‖b m‖ ≤ ‖pG m‖ := by
      have := (pG m).le_opNorm (fun _ => (1 : ℂ))
      simp only [norm_one, Finset.prod_const_one, mul_one] at this
      exact this
    refine hle.trans (hcp.trans ?_)
    calc ((2 * Real.pi)⁻¹ * ∫ θ : ℝ in (0 : ℝ)..2 * Real.pi, ‖G (circleMap 0 (ρn : ℝ) θ)‖) *
          (rho h)⁻¹ ^ m
        ≤ ((2 * Real.pi)⁻¹ * (B * (2 * Real.pi))) * (rho h)⁻¹ ^ m := by
          gcongr
      _ = B / rho h ^ m := by
          have : (2 * Real.pi) ≠ 0 := Real.two_pi_pos.ne'
          rw [inv_pow, div_eq_mul_inv]
          field_simp
  -- the truncation is the interpolation sum
  have htrunc : ∑ m ∈ Finset.range (K + 1), b m =
      ∑ j ∈ Finset.range (K + 1), (lam h K j : ℂ) • a j := by
    have e1 : ∀ m ∈ Finset.range (K + 1), b m =
        ∑ j ∈ Finset.range (K + 1), (pw h j m : ℂ) • a j := by
      intro m hm
      rw [Finset.mem_range] at hm
      simp only [hb, hcoef m]
      have hsub' : Finset.range (m + 1) ⊆ Finset.range (K + 1) :=
        Finset.range_subset_range.2 (by omega)
      refine Finset.sum_subset hsub' fun j hj hj' => ?_
      rw [Finset.mem_range] at hj'
      rw [pw_eq_zero_of_lt h (by omega), Complex.ofReal_zero, zero_smul]
    rw [Finset.sum_congr rfl e1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_smul]
    congr 1
    simp only [lam]
    push_cast
    rfl
  -- the tail
  have htail : f 1 - ∑ j ∈ Finset.range (K + 1), (lam h K j : ℂ) • a j = ∑' m, b (m + (K + 1)) := by
    rw [← htrunc, ← hb1.tsum_eq, ← hb1.summable.sum_add_tsum_nat_add (K + 1)]; abel
  have hq0 : 0 ≤ (rho h)⁻¹ := inv_nonneg.mpr hρ0.le
  have hq1 : (rho h)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρ1
  have hgeq : ∀ m : ℕ, B / rho h ^ (m + (K + 1)) = B / rho h ^ (K + 1) * ((rho h)⁻¹) ^ m := by
    intro m; rw [pow_add, inv_pow]; field_simp
  have hgeom : Summable (fun m : ℕ => B / rho h ^ (m + (K + 1))) := by
    simp_rw [hgeq]; exact (summable_geometric_of_lt_one hq0 hq1).mul_left _
  have hnorm_sum : Summable (fun m => ‖b (m + (K + 1))‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => hbound _) hgeom
  show ‖f 1 - ∑ j ∈ Finset.range (K + 1), (lam h K j : ℂ) • a j‖ ≤ _
  calc ‖f 1 - ∑ j ∈ Finset.range (K + 1), (lam h K j : ℂ) • a j‖
      = ‖∑' m, b (m + (K + 1))‖ := by rw [htail]
    _ ≤ ∑' m, ‖b (m + (K + 1))‖ := norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' m, B / rho h ^ (m + (K + 1)) := hnorm_sum.tsum_le_tsum (fun m => hbound _) hgeom
    _ = B / rho h ^ (K + 1) / (1 - (rho h)⁻¹) := by
      simp_rw [hgeq]
      rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1, div_eq_mul_inv _ (1 - _)]

end K1Tail

section K2Helpers

/-- **Cauchy's estimate for vector-valued polynomials**: if `‖∑_{k ≤ N} z^k • c k‖ ≤ B` on the
circle `‖z‖ = R`, then `‖c k‖ ≤ B / R^k` (Hahn–Banach, then `norm_coeff_le_of_sphere`). -/
theorem norm_poly_coeff_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (N : ℕ)
    (c : ℕ → E) {R B : ℝ} (hR : 0 < R)
    (hB : ∀ z : ℂ, ‖z‖ = R → ‖∑ k ∈ Finset.range (N + 1), z ^ k • c k‖ ≤ B) (k : ℕ)
    (hk : k ≤ N) : ‖c k‖ ≤ B / R ^ k := by
  obtain ⟨ℓ, hℓ1, hℓv⟩ := exists_dual_vector'' ℂ (c k)
  set b : ℕ → ℂ := fun m => if m ≤ N then ℓ (c m) else 0 with hb
  set G : ℂ → ℂ := fun w => ℓ (∑ k ∈ Finset.range (N + 1), w ^ k • c k) with hG
  have hGs : ∀ w : ℂ, ‖w‖ < R + 1 → HasSum (fun m => b m * w ^ m) (G w) := by
    intro w _
    have := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ℕ)
      (f := fun m => b m * w ^ m) (s := Finset.range (N + 1)) (fun m hm => by
        rw [Finset.mem_range] at hm
        simp only [hb, if_neg (show ¬ m ≤ N by omega), zero_mul])
    convert this using 1
    simp only [hG, map_sum, map_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.mem_range] at hm
    simp only [hb, if_pos (show m ≤ N by omega)]
    ring
  have hBG : ∀ w : ℂ, ‖w‖ = R → ‖G w‖ ≤ B := by
    intro w hw
    calc ‖G w‖ ≤ ‖ℓ‖ * ‖∑ k ∈ Finset.range (N + 1), w ^ k • c k‖ := ℓ.le_opNorm _
      _ ≤ 1 * B := mul_le_mul hℓ1 (hB w hw) (norm_nonneg _) zero_le_one
      _ = B := one_mul B
  have := CritFPTAS.InterpLogAux.norm_coeff_le_of_sphere hR (by linarith : R < R + 1) hGs hBG k
  simp only [hb, if_pos hk, hℓv] at this
  rwa [RCLike.norm_ofReal, abs_norm] at this

/-- A geometric tail: if every `k ∈ s` has `m ≤ k`, then `∑_{k ∈ s} q^k ≤ q^m / (1 - q)`. -/
theorem sum_pow_le_of_ge {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) {s : Finset ℕ} {m : ℕ}
    (hs : ∀ k ∈ s, m ≤ k) : ∑ k ∈ s, q ^ k ≤ q ^ m / (1 - q) := by
  obtain ⟨n, hn⟩ : ∃ n, s ⊆ Finset.range n := ⟨s.sup id + 1, fun k hk =>
    Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk))⟩
  have e : ∑ k ∈ s, q ^ k = q ^ m * ∑ i ∈ s.image (fun k => k - m), q ^ i := by
    rw [Finset.sum_image (fun x hx y hy hxy => by
      have := hs x hx; have := hs y hy; have hxy' : x - m = y - m := hxy; omega), Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [← pow_add, Nat.add_sub_cancel' (hs k hk)]
  rw [e]
  have hsub : s.image (fun k => k - m) ⊆ Finset.range n := by
    intro i hi
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hi
    have := Finset.mem_range.1 (hn hk)
    exact Finset.mem_range.2 (by omega)
  have h1 : ∑ i ∈ s.image (fun k => k - m), q ^ i ≤ ∑ i ∈ Finset.range n, q ^ i :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => pow_nonneg hq0 i
  have h2 : ∑ i ∈ Finset.range n, q ^ i ≤ 1 / (1 - q) := by
    rw [le_div_iff₀ (by linarith)]
    have := geom_sum_mul q n
    nlinarith [pow_nonneg hq0 n]
  calc q ^ m * ∑ i ∈ s.image (fun k => k - m), q ^ i ≤ q ^ m * (1 / (1 - q)) :=
        mul_le_mul_of_nonneg_left (h1.trans h2) (pow_nonneg hq0 m)
    _ = q ^ m / (1 - q) := by ring

end K2Helpers

/-- **K1, interpolation for holomorphic functions** (`proof/pivots.md:117–121`,
`proof/combination.md:126`; design §2.7 K1): for the tube of radius `r > 0` there are `K₀ > 0`
and weights `lam K j ∈ [0, 1]`, vanishing for `j > K`, such that for every complete complex normed
space `E`, every `f` holomorphic on an open `U ⊇ tube r` with `‖f‖ ≤ B` on the tube, every
`ξ > 0` and every `K ≥ K₀ (1 + log⁺(B/ξ))`,
`‖f(1) − ∑_{j ≤ K} lam K j · f^{(j)}(0)/j!‖ ≤ ξ`. -/
theorem log_subst_interpolation_hol (r : ℝ) (hr : 0 < r) :
    ∃ (K₀ : ℝ) (lam : ℕ → ℕ → ℝ), 0 < K₀ ∧ (∀ K j, 0 ≤ lam K j ∧ lam K j ≤ 1) ∧
      (∀ K j, K < j → lam K j = 0) ∧
      ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] (f : ℂ → E)
        (U : Set ℂ), IsOpen U → InterpLog.tube r ⊆ U → DifferentiableOn ℂ f U →
        ∀ (B ξ : ℝ), 0 < ξ → (∀ z ∈ InterpLog.tube r, ‖f z‖ ≤ B) →
        ∀ K : ℕ, K₀ * (1 + Real.log (max 1 (B / ξ))) ≤ K →
          ‖f 1 - ∑ j ∈ Finset.range (K + 1),
              (lam K j : ℂ) • (((j.factorial : ℂ))⁻¹ • iteratedDeriv j f 0)‖ ≤ ξ := by
  open CritFPTAS.InterpLogAux in
  have hh : 0 < r / 3 := by positivity
  have hr3 : 3 * (r / 3) ≤ r := by linarith
  have hρ1 : 1 < rho (r / 3) := one_lt_rho hh
  have hL : 0 < Real.log (rho (r / 3)) := Real.log_pos hρ1
  have hc₁ : 0 ≤ |Real.log (rho (r / 3) - 1)| := abs_nonneg _
  refine ⟨(1 + |Real.log (rho (r / 3) - 1)|) / Real.log (rho (r / 3)), lam (r / 3),
    by positivity, fun K j => ⟨lam_nonneg hh K j, lam_le_one hh K j⟩,
    fun K j hKj => lam_eq_zero _ hKj, ?_⟩
  intro E _ _ _ f U hU hsub hf B ξ hξ hB K hK
  refine (tail_bound_hol hh hr3 f U hU hsub hf B hB K).trans ?_
  set ρ := rho (r / 3) with hρ
  have hB0 : 0 ≤ B :=
    (norm_nonneg _).trans (hB 0 ⟨0, le_rfl, zero_le_one, by simpa using hr.le⟩)
  set M := max 1 (B / ξ) with hMdef
  have hM1 : 1 ≤ M := le_max_left _ _
  have hBM : B / ξ ≤ M := le_max_right _ _
  have hlogM : 0 ≤ Real.log M := Real.log_nonneg hM1
  have hKL : |Real.log (ρ - 1)| + Real.log M ≤ K * Real.log ρ := by
    have h2 : (1 + |Real.log (ρ - 1)|) * (1 + Real.log M) ≤ K * Real.log ρ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hL] at hK; linarith
    nlinarith [mul_nonneg hc₁ hlogM]
  have hρm1 : 0 < ρ - 1 := by linarith
  have hlog : Real.log (M / (ρ - 1)) ≤ Real.log (ρ ^ K) := by
    rw [Real.log_div (by positivity) hρm1.ne', Real.log_pow]
    have := neg_abs_le (Real.log (ρ - 1))
    linarith
  have hMρ : M / (ρ - 1) ≤ ρ ^ K :=
    (Real.log_le_log_iff (by positivity) (by positivity)).mp hlog
  have hMρ' : M ≤ ρ ^ K * (ρ - 1) := by rwa [div_le_iff₀ hρm1] at hMρ
  have hρ0 : 0 < ρ := by linarith
  have e : B / ρ ^ (K + 1) / (1 - ρ⁻¹) = B / (ρ ^ K * (ρ - 1)) := by
    have : ρ - 1 ≠ 0 := hρm1.ne'
    field_simp
    ring
  rw [e, div_le_iff₀ (by positivity)]
  calc B = ξ * (B / ξ) := by field_simp
    _ ≤ ξ * M := by gcongr
    _ ≤ ξ * (ρ ^ K * (ρ - 1)) := by gcongr

/-- **K2, the two cutoffs** (`proof/combination.md:120–126`; design §1.2 S3, §2.7 K2): for fixed
`ν > 0` and tube radius `r > 0` there are `K₀ > 0` and weights `lam` in `[0, 1]` such that for
every complete complex normed space `E` and every family `F₀, …, F_{Kz}` of functions holomorphic on
an open `U ⊇ tube r` whose `z`-polynomial `Φ(z, v) = ∑_{k ≤ Kz} z^k F_k(v)` has norm at most `B` on
`|z| ≤ e^ν`, `v ∈ tube r`, and every `ξ > 0`: truncating in `z` at order `Nz` and interpolating in
`v` at order `Nv`, with `Nz, Nv ≥ K₀ (1 + log⁺(B/ξ))`, approximates `Φ(1, 1)` within `ξ`:
`‖Φ(1,1) − ∑_{k ≤ min Kz Nz} ∑_{β ≤ Nv} lam Nv β · F_k^{(β)}(0)/β!‖ ≤ ξ`. -/
theorem two_cutoffs (ν r : ℝ) (hν : 0 < ν) (hr : 0 < r) :
    ∃ (K₀ : ℝ) (lam : ℕ → ℕ → ℝ), 0 < K₀ ∧ (∀ K j, 0 ≤ lam K j ∧ lam K j ≤ 1) ∧
      ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
        (Kz : ℕ) (F : ℕ → ℂ → E) (U : Set ℂ), IsOpen U → InterpLog.tube r ⊆ U →
        (∀ k, DifferentiableOn ℂ (F k) U) → ∀ (B ξ : ℝ), 0 < ξ →
        (∀ z : ℂ, ‖z‖ ≤ Real.exp ν → ∀ v ∈ InterpLog.tube r,
          ‖∑ k ∈ Finset.range (Kz + 1), z ^ k • F k v‖ ≤ B) →
        ∀ Nz Nv : ℕ, K₀ * (1 + Real.log (max 1 (B / ξ))) ≤ Nz →
          K₀ * (1 + Real.log (max 1 (B / ξ))) ≤ Nv →
          ‖∑ k ∈ Finset.range (Kz + 1), F k 1 -
              ∑ k ∈ Finset.range (min Kz Nz + 1), ∑ β ∈ Finset.range (Nv + 1),
                (lam Nv β : ℂ) • (((β.factorial : ℂ))⁻¹ • iteratedDeriv β (F k) 0)‖ ≤ ξ := by
  obtain ⟨K₁, lam, hK₁, hlam, -, hK1⟩ := log_subst_interpolation_hol r hr
  set q : ℝ := Real.exp (-ν) with hq
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := by
    rw [hq, ← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith)
  have h1q : 0 < 1 - q := by linarith
  set c : ℝ := 2 / (1 - q) with hc
  have hc1 : 1 ≤ c := by rw [hc, le_div_iff₀ h1q]; linarith
  have hc0 : 0 < c := by linarith
  have hcq : c * (1 - q) = 2 := by rw [hc]; field_simp
  have hlc : 0 ≤ Real.log c := Real.log_nonneg hc1
  refine ⟨max (K₁ * (1 + Real.log c)) ((1 + Real.log c) / ν), lam,
    lt_max_of_lt_right (by positivity), hlam, ?_⟩
  intro E _ _ _ Kz F U hU hsub hF B ξ hξ hB Nz Nv hNz hNv
  have h0t : (0 : ℂ) ∈ InterpLog.tube r := ⟨0, le_rfl, zero_le_one, by simpa using hr.le⟩
  have h1t : (1 : ℂ) ∈ InterpLog.tube r := ⟨1, zero_le_one, le_rfl, by simpa using hr.le⟩
  have hB0 : 0 ≤ B :=
    (norm_nonneg _).trans (hB 0 (by rw [norm_zero]; exact (Real.exp_pos ν).le) 0 h0t)
  set M := max 1 (B / ξ) with hMdef
  have hM1 : 1 ≤ M := le_max_left _ _
  have hBM : B / ξ ≤ M := le_max_right _ _
  have hlogM : 0 ≤ Real.log M := Real.log_nonneg hM1
  have hBξM : B ≤ ξ * M := by rw [div_le_iff₀ hξ] at hBM; linarith
  -- Cauchy in `z`: `‖F k v‖ ≤ B e^{-νk}`
  have hFk : ∀ k ≤ Kz, ∀ v ∈ InterpLog.tube r, ‖F k v‖ ≤ B * q ^ k := by
    intro k hk v hv
    have := norm_poly_coeff_le Kz (fun k => F k v) (Real.exp_pos ν)
      (fun z hz => hB z hz.le v hv) k hk
    have e : B / Real.exp ν ^ k = B * q ^ k := by
      rw [hq, Real.exp_neg, inv_pow, div_eq_mul_inv]
    rwa [e] at this
  -- split off the `z`-tail
  set S := min Kz Nz with hS
  have hsubr : Finset.range (S + 1) ⊆ Finset.range (Kz + 1) :=
    Finset.range_subset_range.2 (by omega)
  have hdecomp : ∑ k ∈ Finset.range (Kz + 1), F k 1 -
      ∑ k ∈ Finset.range (S + 1), ∑ β ∈ Finset.range (Nv + 1),
        (lam Nv β : ℂ) • (((β.factorial : ℂ))⁻¹ • iteratedDeriv β (F k) 0) =
      ∑ k ∈ Finset.range (Kz + 1) \ Finset.range (S + 1), F k 1 +
        ∑ k ∈ Finset.range (S + 1), (F k 1 - ∑ β ∈ Finset.range (Nv + 1),
          (lam Nv β : ℂ) • (((β.factorial : ℂ))⁻¹ • iteratedDeriv β (F k) 0)) := by
    rw [← Finset.sum_sdiff hsubr, Finset.sum_sub_distrib]; abel
  rw [hdecomp]
  -- part 1: the `z`-tail
  have hT : ∀ k ∈ Finset.range (Kz + 1) \ Finset.range (S + 1), Nz + 1 ≤ k ∧ k ≤ Kz := by
    intro k hk
    rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hk
    rcases min_choice Kz Nz with h | h <;> rw [← hS] at h <;> omega
  have hNzν : Real.log c + Real.log M ≤ ν * Nz := by
    have h1 : (1 + Real.log c) / ν * (1 + Real.log M) ≤ Nz :=
      le_trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)) hNz
    rw [div_mul_eq_mul_div, div_le_iff₀ hν] at h1
    nlinarith [mul_nonneg hlc hlogM]
  have hcM : c * M ≤ Real.exp (ν * Nz) := by
    rw [← Real.exp_log (by positivity : 0 < c * M), Real.log_mul hc0.ne' (by positivity)]
    exact Real.exp_le_exp.2 hNzν
  have hqN : q ^ Nz = (Real.exp (ν * Nz))⁻¹ := by
    rw [hq, ← Real.exp_nat_mul, ← Real.exp_neg]; ring_nf
  have hBq : B * q ^ Nz ≤ ξ / c := by
    rw [hqN, le_div_iff₀ hc0]
    have hE : 0 < Real.exp (ν * Nz) := Real.exp_pos _
    calc B * (Real.exp (ν * Nz))⁻¹ * c = B * c / Real.exp (ν * Nz) := by ring
      _ ≤ ξ := by
        rw [div_le_iff₀ hE]
        calc B * c ≤ ξ * M * c := mul_le_mul_of_nonneg_right hBξM hc0.le
          _ = ξ * (c * M) := by ring
          _ ≤ ξ * Real.exp (ν * Nz) := mul_le_mul_of_nonneg_left hcM hξ.le
  have hpart1 : ‖∑ k ∈ Finset.range (Kz + 1) \ Finset.range (S + 1), F k 1‖ ≤ ξ / 2 := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ k ∈ Finset.range (Kz + 1) \ Finset.range (S + 1), ‖F k 1‖
        ≤ ∑ k ∈ Finset.range (Kz + 1) \ Finset.range (S + 1), B * q ^ k :=
          Finset.sum_le_sum fun k hk => hFk k (hT k hk).2 1 h1t
      _ = B * ∑ k ∈ Finset.range (Kz + 1) \ Finset.range (S + 1), q ^ k := by
          rw [Finset.mul_sum]
      _ ≤ B * (q ^ (Nz + 1) / (1 - q)) :=
          mul_le_mul_of_nonneg_left (sum_pow_le_of_ge hq0.le hq1 fun k hk => (hT k hk).1) hB0
      _ ≤ B * (q ^ Nz / (1 - q)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
            (pow_le_pow_of_le_one hq0.le hq1.le (show Nz ≤ Nz + 1 by omega)) h1q.le) hB0
      _ = B * q ^ Nz / (1 - q) := by ring
      _ ≤ ξ / c / (1 - q) := by gcongr
      _ = ξ / 2 := by rw [div_div, hcq]
  -- part 2: interpolation in `v` for each retained order `k`
  set ε : ℝ := ξ * (1 - q) / 2 with hε
  have hε0 : 0 < ε := by positivity
  have hpart2 : ∀ k ∈ Finset.range (S + 1), ‖F k 1 - ∑ β ∈ Finset.range (Nv + 1),
      (lam Nv β : ℂ) • (((β.factorial : ℂ))⁻¹ • iteratedDeriv β (F k) 0)‖ ≤ ε * q ^ k := by
    intro k hk
    have hkKz : k ≤ Kz := by rw [Finset.mem_range] at hk; omega
    have hqk : 0 < q ^ k := pow_pos hq0 k
    refine hK1 (F k) U hU hsub (hF k) (B * q ^ k) (ε * q ^ k) (by positivity)
      (fun z hz => hFk k hkKz z hz) Nv ?_
    have hratio : B * q ^ k / (ε * q ^ k) = c * (B / ξ) := by
      rw [hε, hc]; field_simp
    rw [hratio]
    have hmax : max 1 (c * (B / ξ)) ≤ c * M :=
      max_le (by nlinarith) (mul_le_mul_of_nonneg_left hBM hc0.le)
    have hlog : Real.log (max 1 (c * (B / ξ))) ≤ Real.log c + Real.log M := by
      rw [← Real.log_mul hc0.ne' (by positivity)]
      exact Real.log_le_log (by positivity) hmax
    calc K₁ * (1 + Real.log (max 1 (c * (B / ξ)))) ≤ K₁ * (1 + (Real.log c + Real.log M)) :=
          mul_le_mul_of_nonneg_left (by linarith) hK₁.le
      _ ≤ K₁ * (1 + Real.log c) * (1 + Real.log M) := by nlinarith [mul_nonneg hlc hlogM]
      _ ≤ max (K₁ * (1 + Real.log c)) ((1 + Real.log c) / ν) * (1 + Real.log M) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
      _ ≤ Nv := hNv
  have hpart2' : ‖∑ k ∈ Finset.range (S + 1), (F k 1 - ∑ β ∈ Finset.range (Nv + 1),
      (lam Nv β : ℂ) • (((β.factorial : ℂ))⁻¹ • iteratedDeriv β (F k) 0))‖ ≤ ξ / 2 := by
    refine (norm_sum_le _ _).trans ?_
    calc _ ≤ ∑ k ∈ Finset.range (S + 1), ε * q ^ k := Finset.sum_le_sum hpart2
      _ = ε * ∑ k ∈ Finset.range (S + 1), q ^ k := by rw [Finset.mul_sum]
      _ ≤ ε * (q ^ 0 / (1 - q)) :=
          mul_le_mul_of_nonneg_left (sum_pow_le_of_ge hq0.le hq1 fun k _ => Nat.zero_le k) hε0.le
      _ = ξ / 2 := by rw [hε, pow_zero]; field_simp
  calc _ ≤ _ := norm_add_le _ _
    _ ≤ ξ / 2 + ξ / 2 := add_le_add hpart1 hpart2'
    _ = ξ := by ring

end CritFPTAS.AH
