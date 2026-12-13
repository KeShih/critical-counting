import CriticalCounting.HardCore.Forecast.SecantTuple
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# A regular scalar extension of the physical secant

Write A = outer(s), B = outer(t), h = (t-s)/4 and sincH(x) = sinh(x)/x,
with value 1 at zero. Then the divided difference, including the
diagonal, is

  sinh(A) exp(h) sincH(h) / (2 cosh((A+B)/2) sincH((B-A)/2)).

The two denominator factors never vanish for real A,B. This gives
a holomorphic germ about each point of the entire real box, not
just around the neutral angular tuple. A compactness argument selects
one contour and one uniform scalar constant for all derivative grades.

Integration notes (review). Status: correct and faithful. It is an unconditional (2 ≤ d only) discharge of SecantTuple's hsec. Regular.member gives, for every d ≥ 2, some N ≥ 2 and M ≥ 0 with Contour.family N (2d+1) M true R (secantRead d) for every R. The function (secantRead d), domain (Cube (2d+1) = [0,2]^{2d+1}), projection (b = true) and family are the same as in SecantTuple.columns_of_log (use R = 0) and factor_mult (use R = q). Method: `formula` rewrites sec, including the diagonal t = s where sec = tanh(outer s)/2, as sinh(A)e^h sincH(h)/(2cosh((A+B)/2) sincH((B−A)/2)). Its complex extension uses sincC = dslope sinh 0 (entire, by removable singularity), angFc on the strip and the principal log of cosh near the reals. It is holomorphic in a germ about every real point of the box because the denominator does not vanish there. Compactness then gives one open U, one bound M and one rectangle index N (Contour.exists_inside, Contour.analytic_member). N and M are not explicit. They depend only on d, and magnitude(N,2d+1,M) is exponential in d. 'Regular' refers to the removable singularity, not to regular graphs; nothing here depends on the graph. This closes SecantTuple open item (i) (hsec) and the README row-280 requirement 'a stable family for g·sec(Σℓ,Σℓ′) with M independent of m'. No hsec-free wrapper is stated. To use it, obtain ⟨N,M,hN,hM,h⟩ := Regular.member hd and pass (h 0) to columns_of_log. ColumnStep then remains conditional on hlog (the whole D.3 transport), hpert and habs (both at member's non-explicit N, M; their compatibility with hlog's W is still open), and hX, hclock, hint, hsmall, htax and hδ. There is no progress on (U14), no graph estimate, no ForecastTheorem and no cost model. Minor duplication: the bounded-open-neighbourhood construction repeats the exists_inside/analytic_member pattern of Contour.common_family, which could have been used through AnalyticReadout.

Contributed through the Dot helper handoff resumed-forecast-20261213/hc-regular-secant (sha256 880872bf...); rechecked here.
-/

noncomputable section

namespace CriticalCounting.ForecastLayers.Dyadic.Branch.Physical.Scored.AllStart

open Finset ForecastSwap.LiftedPulse Nonlinear Filter Topology

namespace Regular

def sincH (r : ℝ) := if r = 0 then (1 : ℝ) else Real.sinh r / r

theorem sincH_ne (r : ℝ) : sincH r ≠ 0 := by
  unfold sincH
  split
  · exact one_ne_zero
  · rename_i h; exact div_ne_zero (Real.sinh_ne_zero.mpr h) h

theorem mul_sincH (r : ℝ) : r * sincH r = Real.sinh r := by
  by_cases h : r = 0
  · simp [h]
  rw [sincH, if_neg h, mul_div_cancel₀ _ h]

theorem sinh_mid (a b : ℝ) :
    Real.cosh ((a+b)/2) * Real.sinh ((b-a)/2) =
      (Real.sinh b - Real.sinh a) / 2 := by
  have ha := Real.sinh_add ((a+b)/2) ((b-a)/2)
  have hs := Real.sinh_sub ((a+b)/2) ((b-a)/2)
  rw [show (a+b)/2 + (b-a)/2 = b by ring] at ha
  rw [show (a+b)/2 - (b-a)/2 = a by ring] at hs
  linarith only [ha, hs]

theorem diff_sinh (lam s t : ℝ) :
    Real.sinh (outer lam t) - Real.sinh (outer lam s) =
      2 * Real.sinh (outer lam s) * Real.exp ((t-s)/4) * Real.sinh ((t-s)/4) := by
  let h := (t-s)/4
  have he : Real.exp (2*h) - 1 = 2 * Real.exp h * Real.sinh h := by
    rw [Real.sinh_eq, two_mul, Real.exp_add, Real.exp_neg]
    field_simp
  have hb : Real.sinh (outer lam t) = Real.sinh (outer lam s) * Real.exp (2*h) := by
    unfold outer
    rw [Real.sinh_arsinh, Real.sinh_arsinh, mul_assoc, ← Real.exp_add]
    rw [show s / 2 + 2 * h = t / 2 by dsimp [h]; ring]
  rw [hb, ← mul_sub_one, he]
  unfold h
  ring

theorem formula (lam s t : ℝ) :
    sec lam s t =
      Real.sinh (outer lam s) * Real.exp ((t-s)/4) * sincH ((t-s)/4) /
        (2 * Real.cosh ((outer lam s + outer lam t)/2) *
          sincH ((outer lam t - outer lam s)/2)) := by
  by_cases ht : t = s
  · subst t
    have ha : (outer lam s + outer lam s)/2 = outer lam s := by ring
    rw [sec, if_pos rfl, Real.tanh_eq_sinh_div_cosh]
    have h0 : sincH 0 = 1 := by simp [sincH]
    simp only [sub_self, zero_div, h0, Real.exp_zero, mul_one, ha]
    rw [div_mul_eq_div_div_swap]
  let a := outer lam s
  let b := outer lam t
  have hd : 2 * Real.cosh ((a+b)/2) * sincH ((b-a)/2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Real.cosh_pos _).ne') (sincH_ne _)
  rw [sec, if_neg ht, div_eq_div_iff (sub_ne_zero.mpr ht) hd]
  calc
    _ = 4 * (Real.cosh ((a+b)/2) * (((b-a)/2) * sincH ((b-a)/2))) := by
      dsimp [a,b]; ring
    _ = 4 * ((Real.sinh b - Real.sinh a)/2) := by rw [mul_sincH, sinh_mid]
    _ = 4 * Real.sinh a * Real.exp ((t-s)/4) * (((t-s)/4) * sincH ((t-s)/4)) := by
      rw [mul_sincH]
      dsimp [a,b]
      rw [diff_sinh]
      ring
    _ = _ := by dsimp [a]; ring

def sincC (z : ℂ) := dslope Complex.sinh 0 z

theorem diff_sincC : Differentiable ℂ sincC :=
  differentiableOn_univ.mp ((Complex.differentiableOn_dslope (Filter.univ_mem : Set.univ ∈ 𝓝 (0 : ℂ))).mpr
    Complex.differentiable_sinh.differentiableOn)

theorem sincC_real (x : ℝ) : sincC (x : ℂ) = (sincH x : ℂ) := by
  by_cases h : x = 0
  · subst x
    simp [sincC, dslope_same, Complex.deriv_sinh, sincH]
  have hx : (x : ℂ) ≠ 0 := by exact_mod_cast h
  rw [sincC, dslope_of_ne _ hx, slope_def_field, Complex.sinh_zero, sub_zero,
    sub_zero, sincH, if_neg h, Complex.ofReal_div, Complex.ofReal_sinh]


variable {d : ℕ}

abbrev Ind (d : ℕ) := Fin (d+d+1)

def leftIx (i : Fin d) : Ind d := (Fin.castAdd d i).succ

def rightIx (i : Fin d) : Ind d := (Fin.natAdd d i).succ

def realInput (ι : Fin d → Ind d) (y : Ind d → ℝ) : ℝ :=
  ∑ i, ell (y (ι i))

def embed (y : Ind d → ℝ) : Ind d → ℂ := fun i => y i

def angle (ι : Fin d → Ind d) (z : Ind d → ℂ) : ℂ :=
  angFc (lamC d) (fun i => z (ι i))

def logInput (ι : Fin d → Ind d) (z : Ind d → ℂ) : ℂ :=
  ∑ i, (-2 : ℂ) * Complex.log (Complex.cosh (z (ι i)))

theorem logInput_real (ι : Fin d → Ind d) (y : Ind d → ℝ) :
    logInput ι (embed y) = (realInput ι y : ℂ) := by
  unfold logInput realInput
  rw [Complex.ofReal_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [embed, ell, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat,
    Complex.ofReal_log (Real.cosh_pos _).le, Complex.ofReal_cosh]

theorem angle_real (ι : Fin d → Ind d) (y : Ind d → ℝ) :
    angle ι (embed y) = (outer (lamC d) (realInput ι y) : ℂ) := by
  unfold angle embed realInput
  rw [angFc_ofReal (lamC d) (fun i => y (ι i)), outer_sum]

def increment (z : Ind d → ℂ) := (logInput rightIx z - logInput leftIx z)/4

def denom (z : Ind d → ℂ) :=
  2 * Complex.cosh ((angle leftIx z + angle rightIx z)/2) *
    sincC ((angle rightIx z - angle leftIx z)/2)

def extend (z : Ind d → ℂ) :=
  z 0 * (Complex.sinh (angle leftIx z) * Complex.exp (increment z) *
    sincC (increment z) / denom z)

theorem increment_real (y : Ind d → ℝ) :
    increment (embed y) = (((realInput rightIx y - realInput leftIx y)/4 : ℝ) : ℂ) := by
  simp only [increment, logInput_real, Complex.ofReal_div, Complex.ofReal_sub,
    Complex.ofReal_ofNat]

theorem denom_real (y : Ind d → ℝ) :
    denom (embed y) =
      ((2 * Real.cosh ((outer (lamC d) (realInput leftIx y) +
                         outer (lamC d) (realInput rightIx y))/2) *
        sincH ((outer (lamC d) (realInput rightIx y) - outer (lamC d) (realInput leftIx y))/2)
        : ℝ) : ℂ) := by
  simp only [denom, angle_real, ← Complex.ofReal_add, ← Complex.ofReal_sub,
    ← Complex.ofReal_ofNat (n := 2), ← Complex.ofReal_div, sincC_real,
    ← Complex.ofReal_cosh, ← Complex.ofReal_mul]

theorem denom_ne (y : Ind d → ℝ) : denom (embed y) ≠ 0 := by
  rw [denom_real, Complex.ofReal_ne_zero]
  exact mul_ne_zero (mul_ne_zero two_ne_zero (Real.cosh_pos _).ne') (sincH_ne _)

theorem extend_real (x : Contour.Cube (d+d+1)) :
    extend (embed x.val) = (secantRead d x : ℂ) := by
  rw [extend, angle_real, increment_real, sincC_real, denom_real]
  change (x.val 0 : ℂ) * _ =
    ((x.val 0 * sec (lamC d) (realInput leftIx x.val) (realInput rightIx x.val) : ℝ) : ℂ)
  rw [formula]
  simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_exp, Complex.ofReal_sinh,
    Complex.ofReal_cosh, Complex.ofReal_ofNat, Complex.ofReal_add, Complex.ofReal_sub]

theorem angle_germ (hd : 2 ≤ d) (ι : Fin d → Ind d) (y : Ind d → ℝ) :
    ∀ᶠ z in 𝓝 (embed y), DifferentiableAt ℂ (angle ι) z := by
  let p : (Ind d → ℂ) → Fin d → ℂ := fun z i => z (ι i)
  have h : Differentiable ℂ p := fun z =>
    differentiableAt_pi.mpr fun i => differentiableAt_apply (ι i) z
  have hU := isOpen_stripPi d (etaD d)
  have hmem : p (embed y) ∈ stripPi d (etaD d) :=
    ofReal_mem_stripPi (etaD_pos hd) (fun i => y (ι i))
  filter_upwards [(hU.preimage h.continuous).mem_nhds hmem] with z hz
  exact ((differentiableOn_angFc hd).differentiableAt (hU.mem_nhds hz)).comp z (h z)

theorem logInput_germ (ι : Fin d → Ind d) (y : Ind d → ℝ) :
    ∀ᶠ z in 𝓝 (embed y), DifferentiableAt ℂ (logInput ι) z := by
  have he : ∀ᶠ z in 𝓝 (embed y), ∀ i : Fin d,
      Complex.cosh (z (ι i)) ∈ Complex.slitPlane := by
    refine Filter.eventually_all.mpr fun i => ?_
    have h : Continuous (fun z : Ind d → ℂ => Complex.cosh (z (ι i))) :=
      Complex.continuous_cosh.comp (continuous_apply _)
    refine (Complex.isOpen_slitPlane.preimage h).mem_nhds ?_
    change Complex.cosh (y (ι i) : ℂ) ∈ Complex.slitPlane
    rw [← Complex.ofReal_cosh]
    exact Or.inl (Real.cosh_pos _)
  filter_upwards [he] with z hz
  unfold logInput
  exact DifferentiableAt.fun_sum fun i _ =>
    (((differentiableAt_apply (ι i) z).ccosh).clog (hz i)).const_mul _

theorem denom_diff {z : Ind d → ℂ}
    (ha : DifferentiableAt ℂ (angle leftIx) z)
    (hb : DifferentiableAt ℂ (angle rightIx) z) :
    DifferentiableAt ℂ denom z := by
  have hp : DifferentiableAt ℂ
      (fun w : Ind d → ℂ => (angle leftIx w + angle rightIx w) / 2) z := by
    simp only [div_eq_mul_inv]
    exact (ha.add hb).mul_const ((2 : ℂ)⁻¹)
  have hm : DifferentiableAt ℂ
      (fun w : Ind d → ℂ => (angle rightIx w - angle leftIx w) / 2) z := by
    simp only [div_eq_mul_inv]
    exact (hb.sub ha).mul_const ((2 : ℂ)⁻¹)
  exact (hp.ccosh.const_mul (2 : ℂ)).mul ((diff_sincC _).comp z hm)

theorem extend_germ (hd : 2 ≤ d) (y : Ind d → ℝ) :
    ∀ᶠ z in 𝓝 (embed y), DifferentiableAt ℂ extend z := by
  have ha := angle_germ hd leftIx y
  have hb := angle_germ hd rightIx y
  have hn := (denom_diff ha.self_of_nhds hb.self_of_nhds).continuousAt.eventually_ne
    (denom_ne y)
  filter_upwards [ha,hb,logInput_germ leftIx y,logInput_germ rightIx y,hn]
    with z hA hB hl hr hne
  have h : DifferentiableAt ℂ increment z := by
    unfold increment
    simp only [div_eq_mul_inv]
    exact (hr.sub hl).mul_const ((4 : ℂ)⁻¹)
  have hu : DifferentiableAt ℂ (fun z : Ind d → ℂ =>
      Complex.sinh (angle leftIx z) * Complex.exp (increment z) * sincC (increment z)) z :=
    (hA.csinh.mul h.cexp).mul ((diff_sincC _).comp z h)
  have hv := (denom_diff hA hB).inv hne
  unfold extend
  simp only [div_eq_mul_inv]
  exact (differentiableAt_apply 0 z).mul (hu.mul hv)

/-- For each fixed degree, one contour suffices for the whole angular
box, both orderings and all truncation indices. -/
theorem member (hd : 2 ≤ d) :
    ∃ (N : ℕ) (M : ℝ), 2 ≤ N ∧ 0 ≤ M ∧
      ∀ R, Contour.family N (d+d+1) M true R (secantRead d) := by
  let J : Set ℂ := Complex.ofReal '' Set.Icc (0 : ℝ) 2
  let Q : Set (Ind d → ℂ) := Set.univ.pi fun _ => J
  have hc : IsCompact Q := isCompact_univ_pi fun _ =>
    isCompact_Icc.image Complex.continuous_ofReal
  have he : ∀ ζ ∈ Q, ∀ᶠ z in 𝓝 ζ, DifferentiableAt ℂ extend z := by
    intro ζ hζ
    have h : ∀ i, ∃ y ∈ Set.Icc (0 : ℝ) 2, (y : ℂ) = ζ i := fun i => hζ i (Set.mem_univ _)
    choose y _hy hval using h
    rw [show ζ = embed y from (funext hval).symm]
    exact extend_germ hd y
  have hcont : ContinuousOn extend Q := fun ζ hζ =>
    (he ζ hζ).self_of_nhds.continuousAt.continuousWithinAt
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuousOn hcont
  let M := max 0 B + 1
  let U := _root_.interior {ζ : Ind d → ℂ | DifferentiableAt ℂ extend ζ ∧ ‖extend ζ‖ ≤ M}
  have hU : Q ⊆ U := by
    intro ζ hζ
    apply mem_interior_iff_mem_nhds.mpr
    have hlt : ‖extend ζ‖ < M :=
      (hB ζ hζ).trans_lt (lt_add_of_le_of_pos (le_max_right _ _) one_pos)
    have hsmall := (he ζ hζ).self_of_nhds.continuousAt.norm.tendsto.eventually_lt_const hlt
    exact (he ζ hζ).and (hsmall.mono fun _ h => le_of_lt h)
  obtain ⟨N,hN,hI⟩ := Contour.exists_inside (d := d+d+1) (U := U) isOpen_interior
    (fun y hy => hU (fun i _ => ⟨y i, hy i,rfl⟩))
  have hf : DifferentiableOn ℂ extend U :=
    fun _ hz => (interior_subset hz).1.differentiableWithinAt
  have hb : ∀ ζ ∈ U, ‖extend ζ‖ ≤ M := fun _ hz => (interior_subset hz).2
  refine ⟨N,M,hN,add_nonneg (le_max_left _ _) zero_le_one,fun R => ?_⟩
  have h := Contour.analytic_member hN hI hf hb true R
  have hfun : (fun x : Contour.Cube (d+d+1) =>
      part true (extend (fun i => (x.val i : ℂ)))) = secantRead d := by
    funext x
    change part true (extend (embed x.val)) = _
    rw [extend_real]
    rfl
  rw [hfun] at h
  exact h

end Regular

end CriticalCounting.ForecastLayers.Dyadic.Branch.Physical.Scored.AllStart
