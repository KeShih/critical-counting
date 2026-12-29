import CriticalCounting.Walks.Prop31.Sec8.HoloAnalytic
import CriticalCounting.Walks.Prop31.Sec8.HoloTube
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# SCAn / MVHOL: several-variable holomorphy and Cauchy estimates on polydiscs

Obligation `snan` (spin-core shared analysis nodes), node **MVHOL**
(`SPINCORE-SIMPLIFIED.md` §3.3: "Several-variable holomorphy and Cauchy estimates on polydiscs";
consumers (K1), (Z4)–(Z7), shortening §4).
Design log: `formalization/reports/SCAN-design.md` §MVHOL.

## Source

* `proof/projection.md` §1.1, (K1): "On a fixed complex neighborhood of the neutral vector of shell
  probabilities, all coefficients are holomorphic with bounded derivatives through order two …
  Real shell probabilities lie in a smaller such neighborhood".
* `proof/shortening.md` §2 after (Z4): "The transfers, interior coefficients and updates have bounded
  first and second derivatives there."; (Z5): "There is a fixed `τ>0` so the recursion is
  holomorphic and remains in the indicated complex neighborhood"; (Z7): "Interpolate between the two
  statuses on straight segments".
* `proof/shortening.md` §4: "Coefficients of total order `l` on a regular block cost at most
  `C^{1+l}` by Cauchy's estimate in the fixed polydisc, since constant inputs stay in the smaller
  polydisc. … This uses the power series with a fixed child order."

## Statements

`ℂ^N = Fin N → ℂ` carries the sup norm, so `Metric.ball c R` **is** the open polydisc of polyradius
`(R,…,R)`.  `N` is a fixed block arity (the constants depend on the fixed block functions).

* MV-A `mvhol_analyticOnNhd` (proved, reuse): complex differentiable on an open set of `ℂ^N` ⇒
  analytic (the previous project's `Sec8.Holo.analyticOnNhd_of_differentiableOn`).
* MV-B `mvhol_c2_bounds` (proved, reuse): a function holomorphic near a real box has a fixed
  polyrectangle `polyRect lo hi ρ` on which it is bounded and on whose half (`ρ/2`) its first and
  second derivatives are bounded (`FC.norm_D1_le`, `FC.norm_D2_le`, `Holo.exists_polyRect_subset`).
* MV-C `mvhol_taylor` (frozen target, proved): the Taylor series
  `mvTaylor f c n = (n!)⁻¹ D^n f(c)` (a fixed definition) of a function holomorphic and bounded by
  `K` on the polydisc `ball c R` has `‖mvTaylor f c n‖ ≤ K (3/R)^n` (Cauchy's estimate; multilinear
  operator norm, so "coefficients of total order `n`" applied to any `n` increments of sup norm `≤ 1`
  are `≤ K(3/R)^n`) and sums to `f (c + y)` for every `‖y‖ < R` (the whole polydisc).
* MV-D `mvhol_block_coeffs` (frozen target, proved from MV-B and MV-C): the consumer form of
  shortening §4 — for `f` holomorphic near a real box there are `ρ > 0` and `C ≥ 1` such that at
  every base point `c` of the smaller polyrectangle `polyRect lo hi (ρ/2)` the Taylor coefficients of
  total order `n` are `≤ C^{1+n}` and the Taylor series converges on `ball c (ρ/2)`.

## Status

**All proved** (no `sorry`; axioms `propext, Classical.choice, Quot.sound`). Statements identical to
the frozen copy (`frozen-snapshots/snan/SCAnMVHol.lean`).

## Proof DAG for MV-C

* MV-C1a `norm_fderiv_le_of_closedBall` (proved): one-step Cauchy estimate along complex lines, for
  vector-valued `G` (`Complex.norm_deriv_le_of_forall_mem_sphere_norm_le` on `t ↦ G(z + t v)`);
* MV-C1 `norm_iteratedFDeriv_le` (proved): `‖D^n f(c)‖ ≤ K ((n+1)/R)^n` (MV-C1a iterated on the nested
  polydiscs `ball c (R − kR/(n+1))`, `norm_fderiv_iteratedFDeriv`);
* MV-C2 `succ_pow_le_three_pow_mul_factorial` (proved, elementary): `(n+1)^n ≤ 3^n n!`;
* MV-C3 `hasSum_taylor_line` (proved): the line `t ↦ f(c + t y)` and Mathlib's one-variable
  `Complex.hasSum_taylorSeries_on_ball`, with `iteratedDeriv n (f(c + · y)) 0 = D^n f(c)(y,…,y)`.

Reused: `CriticalCounting.Walks.Prop31.Sec8.Holo.analyticOnNhd_of_differentiableOn`,
`Sec8.Holo.exists_polyRect_subset`, `Sec8.Holo.isCompact_polyRect`, `FC.polyRect`, `FC.l1n`,
`FC.polyRect_mono`, `FC.norm_D1_le`, `FC.norm_D2_le`; Mathlib `Complex.hasSum_taylorSeries_on_ball`,
`Complex.norm_deriv_le_of_forall_mem_sphere_norm_le`, `norm_fderiv_iteratedFDeriv`,
`AnalyticOnNhd.iteratedFDeriv`.
Negative search: Mathlib at the pin has no several-variable Cauchy formula or Taylor-coefficient
estimate (`TorusIntegral.lean` has no Cauchy formula; grep `Osgood`, `Hartogs`, `iteratedFDeriv`
Cauchy bounds); the previous project's `FC.iterRectV_cauchy`/`FC.polyInt_cauchy` represent values
on rectangle contours, not Taylor coefficients.
-/

namespace CritFPTAS.SCAn.MVHol

open Complex Set Metric Nat
open CriticalCounting.Walks.Prop31

variable {N : ℕ}

/-! ### MV-A (proved, reuse) -/

/-- **MV-A**: holomorphic ⇒ analytic in several variables (reuse of the previous project's
`Sec8.Holo.analyticOnNhd_of_differentiableOn`; Mathlib at the pin has only the one-variable
version). -/
theorem mvhol_analyticOnNhd {F : (Fin N → ℂ) → ℂ} {U : Set (Fin N → ℂ)} (hU : IsOpen U)
    (hF : DifferentiableOn ℂ F U) : AnalyticOnNhd ℂ F U :=
  Sec8.Holo.analyticOnNhd_of_differentiableOn hU hF

/-! ### MV-B (proved, reuse) -/

/-- **MV-B** ("On a fixed complex neighborhood … all coefficients are holomorphic with bounded
derivatives through order two … Real shell probabilities lie in a smaller such neighborhood",
`projection.md` §1.1; "The transfers, interior coefficients and updates have bounded first and
second derivatives there", `shortening.md` §2). -/
theorem mvhol_c2_bounds {lo hi : Fin N → ℝ} (hlh : ∀ l, lo l ≤ hi l) {f : (Fin N → ℂ) → ℂ}
    {U : Set (Fin N → ℂ)} (hU : IsOpen U) (hf : DifferentiableOn ℂ f U)
    (hbox : FC.polyRect lo hi 0 ⊆ U) :
    ∃ ρ > 0, ∃ K : ℝ, 0 ≤ K ∧ FC.polyRect lo hi ρ ⊆ U ∧
      (∀ y ∈ FC.polyRect lo hi ρ, ‖f y‖ ≤ K) ∧
      ∀ y ∈ FC.polyRect lo hi (ρ / 2),
        (∀ v, ‖fderiv ℂ f y v‖ ≤ FC.l1n v * K) ∧
        ∀ a b, ‖fderiv ℂ (fun z => fderiv ℂ f z b) y a‖ ≤ FC.l1n a * FC.l1n b * K := by
  obtain ⟨r, hr, hrU⟩ := Sec8.Holo.exists_polyRect_subset hlh hU hbox
  obtain ⟨M, hM⟩ := (Sec8.Holo.isCompact_polyRect lo hi r).exists_bound_of_continuousOn
    (hf.continuousOn.mono hrU)
  set M' := max M 0 with hM'
  have hM'0 : 0 ≤ M' := le_max_right _ _
  have hMb : ∀ y ∈ FC.polyRect lo hi r, ‖f y‖ ≤ M' := fun y hy => (hM y hy).trans (le_max_left _ _)
  set K := M' + 2 * M' / r + 16 * M' / r ^ 2 with hK
  have hK1 : M' ≤ K := by
    rw [hK]
    have : 0 ≤ 2 * M' / r := by positivity
    have : 0 ≤ 16 * M' / r ^ 2 := by positivity
    linarith
  have hK2 : M' / (r / 2) ≤ K := by
    rw [hK]
    have e : M' / (r / 2) = 2 * M' / r := by field_simp
    rw [e]; have : 0 ≤ 16 * M' / r ^ 2 := by positivity
    linarith
  have hK3 : 16 * M' / r ^ 2 ≤ K := by
    rw [hK]; have : 0 ≤ 2 * M' / r := by positivity
    linarith
  refine ⟨r, hr, K, hM'0.trans hK1, hrU, fun y hy => (hMb y hy).trans hK1, fun y hy => ⟨?_, ?_⟩⟩
  · intro v
    have h := FC.norm_D1_le hU hf (a := r / 2) (b := r) (δ := r / 2) (by positivity) (by linarith)
      hrU hMb hy v
    exact h.trans (mul_le_mul_of_nonneg_left hK2 (FC.l1n_nonneg v))
  · intro a b
    have h := FC.norm_D2_le hU (mvhol_analyticOnNhd hU hf) hr hrU hMb hy a b
    exact h.trans (mul_le_mul_of_nonneg_left hK3
      (mul_nonneg (FC.l1n_nonneg a) (FC.l1n_nonneg b)))

/-! ### MV-C: Taylor series on a polydisc -/

/-- **The several-variable Taylor series** at `c` (a fixed definition):
`mvTaylor f c n = (n!)⁻¹ • D^n f(c)`. -/
noncomputable def mvTaylor (f : (Fin N → ℂ) → ℂ) (c : Fin N → ℂ) :
    FormalMultilinearSeries ℂ (Fin N → ℂ) ℂ :=
  fun n => ((n ! : ℂ)⁻¹) • iteratedFDeriv ℂ n f c

/-- **MV-C1a** (proved). One-step Cauchy estimate along complex lines (source: "by Cauchy's estimate in
the fixed polydisc", `shortening.md` §4): if `G` is holomorphic near the closed polydisc
`closedBall z δ` and bounded by `B` there, then `‖DG(z)‖ ≤ B/δ`. -/
theorem norm_fderiv_le_of_closedBall {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {G : (Fin N → ℂ) → F} {U : Set (Fin N → ℂ)} (hU : IsOpen U) (hG : DifferentiableOn ℂ G U)
    {z : Fin N → ℂ} {δ B : ℝ} (hδ : 0 < δ) (hzU : closedBall z δ ⊆ U)
    (hB : ∀ y ∈ closedBall z δ, ‖G y‖ ≤ B) : ‖fderiv ℂ G z‖ ≤ B / δ := by
  have hz : z ∈ U := hzU (mem_closedBall_self hδ.le)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB z (mem_closedBall_self hδ.le))
  have hGz : HasFDerivAt G (fderiv ℂ G z) z := (hG.differentiableAt (hU.mem_nhds hz)).hasFDerivAt
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hvpos : 0 < ‖v‖ := norm_pos_iff.2 hv
  set r := δ / ‖v‖ with hr
  have hr0 : 0 < r := by positivity
  set phi : ℂ → F := fun t => G (z + t • v) with hphi
  set Uφ : Set ℂ := {t | z + t • v ∈ U}
  have hUφ : IsOpen Uφ := hU.preimage (by fun_prop)
  have hφd : DifferentiableOn ℂ phi Uφ := fun t ht =>
    ((hG.differentiableAt (hU.mem_nhds ht)).comp t
      (by fun_prop : DifferentiableAt ℂ (fun t : ℂ => z + t • v) t)).differentiableWithinAt
  have hmem : ∀ t : ℂ, ‖t‖ ≤ r → z + t • v ∈ closedBall z δ := by
    intro t ht
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul]
    calc ‖t‖ * ‖v‖ ≤ r * ‖v‖ := by gcongr
      _ = δ := by rw [hr]; field_simp
  have hball : closedBall (0 : ℂ) r ⊆ Uφ := fun t ht =>
    hzU (hmem t (by simpa using ht))
  have hderiv : deriv phi 0 = fderiv ℂ G z v := by
    have h2 : HasDerivAt (fun t : ℂ => z + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add z
    have h1 : HasFDerivAt G (fderiv ℂ G z) (z + (0 : ℂ) • v) := by simpa using hGz
    exact (h1.comp_hasDerivAt 0 h2).deriv
  have hC := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr0
    (hφd.diffContOnCl_ball hball)
    (fun t ht => hB _ (hmem t (by rw [mem_sphere_zero_iff_norm] at ht; exact ht.le)))
  rw [hderiv] at hC
  calc ‖fderiv ℂ G z v‖ ≤ B / r := hC
    _ = B / δ * ‖v‖ := by rw [hr]; field_simp

/-- **MV-C1** (proved). Iterated Cauchy estimate at the centre: `‖D^n f(c)‖ ≤ K ((n+1)/R)^n` for `f`
holomorphic and bounded by `K` on the polydisc `ball c R`. -/
theorem norm_iteratedFDeriv_le {f : (Fin N → ℂ) → ℂ} {c : Fin N → ℂ} {R K : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (ball c R)) (hK : ∀ z ∈ ball c R, ‖f z‖ ≤ K) (n : ℕ) :
    ‖iteratedFDeriv ℂ n f c‖ ≤ K * (((n : ℝ) + 1) / R) ^ n := by
  have hU : IsOpen (ball c R) := isOpen_ball
  have han : AnalyticOnNhd ℂ f (ball c R) := mvhol_analyticOnNhd hU hf
  set δ : ℝ := R / (n + 1) with hδ
  have hδ0 : 0 < δ := by positivity
  have key : ∀ k : ℕ, k ≤ n → ∀ z ∈ ball c (R - k * δ),
      ‖iteratedFDeriv ℂ k f z‖ ≤ K / δ ^ k := by
    intro k
    induction k with
    | zero =>
      intro _ z hz
      rw [norm_iteratedFDeriv_zero, pow_zero, div_one]
      exact hK z (by simpa using hz)
    | succ k ih =>
      intro hk z hz
      have hzk : closedBall z δ ⊆ ball c (R - k * δ) := by
        intro y hy
        rw [mem_ball] at hz ⊢
        rw [mem_closedBall] at hy
        have := dist_triangle y z c
        push_cast at hz
        linarith
      have hsub : ball c (R - k * δ) ⊆ ball c R :=
        ball_subset_ball (by have : 0 ≤ (k : ℝ) * δ := by positivity
                             linarith)
      have hGd : DifferentiableOn ℂ (iteratedFDeriv ℂ k f) (ball c R) :=
        (han.iteratedFDeriv k).differentiableOn
      have h := norm_fderiv_le_of_closedBall hU hGd hδ0 (hzk.trans hsub)
        (fun y hy => ih (by omega) y (hzk hy))
      rw [← norm_fderiv_iteratedFDeriv]
      calc ‖fderiv ℂ (iteratedFDeriv ℂ k f) z‖ ≤ K / δ ^ k / δ := h
        _ = K / δ ^ (k + 1) := by rw [pow_succ, div_div]
  have hc : c ∈ ball c (R - n * δ) := by
    rw [mem_ball, dist_self]
    have : R - n * δ = δ := by rw [hδ]; field_simp; ring
    rw [this]; exact hδ0
  calc ‖iteratedFDeriv ℂ n f c‖ ≤ K / δ ^ n := key n le_rfl c hc
    _ = K * (((n : ℝ) + 1) / R) ^ n := by
      rw [hδ, div_pow, div_pow]; field_simp

/-- **MV-C2** (proved, elementary): `(n+1)^n ≤ 3^n n!` (from `(1 + 1/(n+1))^{n+1} ≤ e < 3`). -/
theorem succ_pow_le_three_pow_mul_factorial (n : ℕ) :
    ((n : ℝ) + 1) ^ n ≤ 3 ^ n * (n ! : ℝ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hk : (0 : ℝ) < k + 1 := by positivity
    have he : ((k : ℝ) + 2) ^ (k + 1) ≤ 3 * ((k : ℝ) + 1) ^ (k + 1) := by
      have h1 : (1 + 1 / ((k : ℝ) + 1)) ^ (k + 1) ≤ Real.exp 1 := by
        calc (1 + 1 / ((k : ℝ) + 1)) ^ (k + 1)
            ≤ (Real.exp (1 / ((k : ℝ) + 1))) ^ (k + 1) :=
              pow_le_pow_left₀ (by positivity)
                (by linarith [Real.add_one_le_exp (1 / ((k : ℝ) + 1))]) _
          _ = Real.exp 1 := by
              rw [← Real.exp_nat_mul]; congr 1; push_cast; field_simp
      have h2 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have h3 : ((k : ℝ) + 2) = ((k : ℝ) + 1) * (1 + 1 / ((k : ℝ) + 1)) := by
        field_simp; ring
      rw [h3, mul_pow]
      have hp : 0 < ((k : ℝ) + 1) ^ (k + 1) := pow_pos hk _
      nlinarith
    rw [Nat.factorial_succ]
    push_cast
    calc ((k : ℝ) + 1 + 1) ^ (k + 1) = ((k : ℝ) + 2) ^ (k + 1) := by ring
      _ ≤ 3 * ((k : ℝ) + 1) ^ (k + 1) := he
      _ = 3 * (((k : ℝ) + 1) * ((k : ℝ) + 1) ^ k) := by ring
      _ ≤ 3 * (((k : ℝ) + 1) * (3 ^ k * (k ! : ℝ))) := by gcongr
      _ = 3 ^ (k + 1) * (((k : ℝ) + 1) * (k ! : ℝ)) := by ring

/-- **MV-C3** (proved). The Taylor series sums to `f` on the whole polydisc (one-variable Taylor along
the complex line through `c` and `c + y`). -/
theorem hasSum_taylor_line {f : (Fin N → ℂ) → ℂ} {c : Fin N → ℂ} {R : ℝ}
    (hf : DifferentiableOn ℂ f (ball c R)) {y : Fin N → ℂ} (hy : ‖y‖ < R) :
    HasSum (fun n => mvTaylor f c n (fun _ => y)) (f (c + y)) := by
  rcases eq_or_ne y 0 with rfl | hy0
  · have e : (fun n => mvTaylor f c n (fun _ => (0 : Fin N → ℂ))) =
        fun n => if n = 0 then f c else 0 := by
      funext n
      rcases n with _ | n
      · simp [mvTaylor]
      · rw [if_neg (Nat.succ_ne_zero n)]
        simp only [mvTaylor]
        rw [smul_apply]
        rw [show (fun _ : Fin (n + 1) => (0 : Fin N → ℂ)) = 0 from rfl,
          ContinuousMultilinearMap.map_zero, smul_zero]
    rw [e, add_zero]
    exact hasSum_ite_eq 0 (f c)
  have hR : 0 < R := lt_of_le_of_lt (norm_nonneg _) hy
  have hU : IsOpen (ball c R) := isOpen_ball
  have han := mvhol_analyticOnNhd hU hf
  have hypos : 0 < ‖y‖ := norm_pos_iff.2 hy0
  set r := R / ‖y‖ with hr
  set phi : ℂ → ℂ := fun t => f (c + t • y) with hphi
  have hline : ∀ t : ℂ, t ∈ ball (0 : ℂ) r → c + t • y ∈ ball c R := by
    intro t ht
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul]
    rw [mem_ball, dist_zero_right] at ht
    calc ‖t‖ * ‖y‖ < r * ‖y‖ := by gcongr
      _ = R := by rw [hr]; field_simp
  have hφd : DifferentiableOn ℂ phi (ball 0 r) := fun t ht =>
    ((hf.differentiableAt (isOpen_ball.mem_nhds (hline t ht))).comp t
      (by fun_prop : DifferentiableAt ℂ (fun t : ℂ => c + t • y) t)).differentiableWithinAt
  have h1 : (1 : ℂ) ∈ ball (0 : ℂ) r := by
    rw [mem_ball, dist_zero_right, norm_one, hr, lt_div_iff₀ hypos, one_mul]; exact hy
  have hT := Complex.hasSum_taylorSeries_on_ball hφd h1
  have hid : ∀ n : ℕ, ∀ t ∈ ball (0 : ℂ) r,
      iteratedDeriv n phi t = iteratedFDeriv ℂ n f (c + t • y) (fun _ => y) := by
    intro n
    induction n with
    | zero => intro t _; simp [phi]
    | succ n ih =>
      intro t ht
      rw [iteratedDeriv_succ]
      have heq : iteratedDeriv n phi =ᶠ[nhds t]
          fun s => iteratedFDeriv ℂ n f (c + s • y) (fun _ => y) := by
        filter_upwards [isOpen_ball.mem_nhds ht] with s hs using ih s hs
      rw [heq.deriv_eq]
      have hD : HasFDerivAt (iteratedFDeriv ℂ n f)
          (fderiv ℂ (iteratedFDeriv ℂ n f) (c + t • y)) (c + t • y) :=
        ((han.iteratedFDeriv n) _ (hline t ht)).differentiableAt.hasFDerivAt
      have h2 : HasDerivAt (fun s : ℂ => c + s • y) y t := by
        simpa using ((hasDerivAt_id t).smul_const y).const_add c
      have h3 := hD.comp_hasDerivAt t h2
      have h4 : HasDerivAt (fun s : ℂ => iteratedFDeriv ℂ n f (c + s • y) (fun _ => y))
          (fderiv ℂ (iteratedFDeriv ℂ n f) (c + t • y) y (fun _ => y)) t :=
        (ContinuousMultilinearMap.apply ℂ (fun _ : Fin n => Fin N → ℂ) ℂ
          (fun _ => y)).hasFDerivAt.comp_hasDerivAt t h3
      rw [h4.deriv, iteratedFDeriv_succ_apply_left]
      rfl
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) r := mem_ball_self (by positivity)
  have hfun : (fun n => mvTaylor f c n (fun _ => y)) =
      fun n : ℕ => (n ! : ℂ)⁻¹ • ((1 : ℂ) - 0) ^ n • iteratedDeriv n phi 0 := by
    funext n
    rw [hid n 0 h0]
    simp [mvTaylor]
  have hval : f (c + y) = phi 1 := by simp [phi]
  rw [hfun, hval]
  exact hT

/-- **MV-C** (frozen target). Source, `shortening.md` §4: "Coefficients of total order `l` on a
regular block cost at most `C^{1+l}` by Cauchy's estimate in the fixed polydisc … This uses the
power series with a fixed child order."

For `f` holomorphic on the polydisc `ball c R` (sup norm on `ℂ^N`) and bounded by `K` there, the
Taylor series `mvTaylor f c` satisfies `‖mvTaylor f c n‖ ≤ K (3/R)^n` for every `n`, and
`Σ_n mvTaylor f c n (y,…,y) = f(c+y)` for every `‖y‖ < R`. -/
theorem mvhol_taylor {f : (Fin N → ℂ) → ℂ} {c : Fin N → ℂ} {R K : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (ball c R)) (hK : ∀ z ∈ ball c R, ‖f z‖ ≤ K) :
    (∀ n : ℕ, ‖mvTaylor f c n‖ ≤ K * (3 / R) ^ n) ∧
      ∀ y : Fin N → ℂ, ‖y‖ < R → HasSum (fun n => mvTaylor f c n (fun _ => y)) (f (c + y)) := by
  refine ⟨fun n => ?_, fun y hy => hasSum_taylor_line hf hy⟩
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK c (mem_ball_self hR))
  have h1 := norm_iteratedFDeriv_le hR hf hK n
  have h2 := succ_pow_le_three_pow_mul_factorial n
  have hfac : (0 : ℝ) < n ! := by exact_mod_cast Nat.factorial_pos n
  rw [mvTaylor, norm_smul, norm_inv, Complex.norm_natCast]
  calc ((n ! : ℝ))⁻¹ * ‖iteratedFDeriv ℂ n f c‖
      ≤ ((n ! : ℝ))⁻¹ * (K * (((n : ℝ) + 1) / R) ^ n) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = K * ((((n : ℝ) + 1) ^ n / (n ! : ℝ)) / R ^ n) := by rw [div_pow]; field_simp
    _ ≤ K * ((3 : ℝ) ^ n / R ^ n) := by
        refine mul_le_mul_of_nonneg_left ?_ hK0
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        rw [div_le_iff₀ hfac]; exact h2
    _ = K * (3 / R) ^ n := by rw [div_pow]

/-! ### MV-D: the consumer form (shortening §4), proved from MV-B and MV-C -/

theorem ball_subset_polyRect {lo hi : Fin N → ℝ} {ρ : ℝ} {c : Fin N → ℂ}
    (hc : c ∈ FC.polyRect lo hi (ρ / 2)) : ball c (ρ / 2) ⊆ FC.polyRect lo hi ρ := by
  intro z hz l
  have hzl : ‖z l - c l‖ < ρ / 2 := by
    have := (dist_le_pi_dist z c l).trans_lt (mem_ball.mp hz)
    rwa [dist_eq_norm] at this
  have hre : |(z l).re - (c l).re| < ρ / 2 :=
    lt_of_le_of_lt (by rw [← Complex.sub_re]; exact Complex.abs_re_le_norm _) hzl
  have him : |(z l).im - (c l).im| < ρ / 2 :=
    lt_of_le_of_lt (by rw [← Complex.sub_im]; exact Complex.abs_im_le_norm _) hzl
  obtain ⟨⟨c1, c2⟩, ⟨c3, c4⟩⟩ := hc l
  rw [abs_lt] at hre him
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- **MV-D** (frozen target; the consumer form of `shortening.md` §4: "Coefficients of total order `l`
on a regular block cost at most `C^{1+l}` by Cauchy's estimate in the fixed polydisc, since constant
inputs stay in the smaller polydisc"). For `f` holomorphic near the real box `[lo,hi]`, there are a
width `ρ > 0` and a constant `C ≥ 1` such that at every base point `c` of the smaller
polyrectangle `polyRect lo hi (ρ/2)`, `‖mvTaylor f c n‖ ≤ C^{1+n}` and the Taylor series converges
to `f` on the polydisc `ball c (ρ/2)`. -/
theorem mvhol_block_coeffs {lo hi : Fin N → ℝ} (hlh : ∀ l, lo l ≤ hi l)
    {f : (Fin N → ℂ) → ℂ} {U : Set (Fin N → ℂ)} (hU : IsOpen U) (hf : DifferentiableOn ℂ f U)
    (hbox : FC.polyRect lo hi 0 ⊆ U) :
    ∃ ρ > 0, ∃ C : ℝ, 1 ≤ C ∧ ∀ c ∈ FC.polyRect lo hi (ρ / 2),
      (∀ n : ℕ, ‖mvTaylor f c n‖ ≤ C ^ (1 + n)) ∧
      ∀ y : Fin N → ℂ, ‖y‖ < ρ / 2 → HasSum (fun n => mvTaylor f c n (fun _ => y)) (f (c + y)) := by
  obtain ⟨ρ, hρ, K, hK0, hρU, hKb, -⟩ := mvhol_c2_bounds hlh hU hf hbox
  set C := max 1 (max K (6 / ρ)) with hC
  have hC1 : 1 ≤ C := le_max_left _ _
  have hCK : K ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hC6 : 6 / ρ ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨ρ, hρ, C, hC1, fun c hc => ?_⟩
  have hsub := ball_subset_polyRect hc
  have hfb : DifferentiableOn ℂ f (ball c (ρ / 2)) := hf.mono (hsub.trans hρU)
  obtain ⟨hcoef, hsum⟩ := mvhol_taylor (by positivity) hfb fun z hz => hKb z (hsub hz)
  refine ⟨fun n => (hcoef n).trans ?_, hsum⟩
  have e : 3 / (ρ / 2) = 6 / ρ := by field_simp; norm_num
  rw [e, pow_add, pow_one]
  exact mul_le_mul hCK (pow_le_pow_left₀ (by positivity) hC6 n) (by positivity)
    (hK0.trans hCK)

end CritFPTAS.SCAn.MVHol
