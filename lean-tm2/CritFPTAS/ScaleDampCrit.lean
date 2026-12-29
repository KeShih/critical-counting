import CritFPTAS.Basic
import Mathlib.Analysis.Calculus.MeanValue

/-!
# The critical tree recursion: `∏ d(1 - z)` along the complete `d`-ary tree tends to `0`

On the complete `d`-ary tree the vacancies of the roots of the subtrees of height `k` are
`vs 0 = F(1)`, `vs (k+1) = F(vs k)` with `F(y) = 1/(1 + (dq)⁻¹ (y/q)^d)` (the recursion (A1) with
all children present). At criticality the fixed point `q` is neutral (`F'(q) = -1`), and

  `∏_{k=1}^{h} d (1 - vs k) → 0`   (`crit_prod_small`).

Proof. In log-ratio coordinates `ℓ = log((1-z)/z)` the recursion is
`g(ℓ) = log c - d log(1 + e^ℓ)` with `|g'(ℓ)| = d σ(ℓ) = d(1 - z)`, so the product is a product of
`|g'|` along an orbit. Pair the factors: `G = g ∘ g` has `G'(ℓ) = d²σ(g ℓ)σ(ℓ) = H(e^ℓ)`, where
`H(x) = d² c x/(((1+x)^d + c)(1+x))` is strictly increasing on `(0, x*]`, `x* = 1/(d-1)`, with
`H(x*) = 1`. The odd orbit `a_j = ℓ_{2j+1}` lies below the fixed point `ℓ* = log x*`; by the mean
value theorem and monotonicity of `G'`, `G'(a) (ℓ* - a) ≤ ℓ* - G(a)` and `a < G(a) < ℓ*`, so the
paired product telescopes: `∏_{j<m} G'(a_j) ≤ (ℓ* - a_m)/(ℓ* - a_0)`, and `a_m → ℓ*` (the only fixed
point of `G` below `ℓ*` is `ℓ*`).

Used by `ScaleDampNeg` to show that `MomentMax` fails for every negative exponent.
-/

namespace CritFPTAS

open Finset Filter Topology

namespace CritRec

/-- One step of the vacancy recursion with all `d` children present and of vacancy `y`. -/
noncomputable def vstep (d : ℕ) (y : ℝ) : ℝ := 1 / (1 + 1 / ((d : ℝ) * qd d) * (y / qd d) ^ d)

/-- Vacancy of the root of the complete `d`-ary tree of height `k`. -/
noncomputable def vs (d : ℕ) : ℕ → ℝ
  | 0 => vstep d 1
  | k + 1 => vstep d (vs d k)

/-- The leaf ratio `c = (dq)⁻¹ q^{-d}`. -/
noncomputable def cc (d : ℕ) : ℝ := 1 / ((d : ℝ) * qd d) * (1 / qd d) ^ d

/-- The fixed-point ratio `x* = 1/(d-1)`. -/
noncomputable def xs (d : ℕ) : ℝ := 1 / ((d : ℝ) - 1)

/-- The logistic function. -/
noncomputable def sig (ℓ : ℝ) : ℝ := Real.exp ℓ / (1 + Real.exp ℓ)

/-- The recursion in log-ratio coordinates. -/
noncomputable def gl (d : ℕ) (ℓ : ℝ) : ℝ := Real.log (cc d) - d * Real.log (1 + Real.exp ℓ)

/-- Two steps. -/
noncomputable def Gl (d : ℕ) (ℓ : ℝ) : ℝ := gl d (gl d ℓ)

/-- The derivative of `Gl`. -/
noncomputable def Gd (d : ℕ) (ℓ : ℝ) : ℝ := ((d : ℝ) * sig (gl d ℓ)) * ((d : ℝ) * sig ℓ)

/-- Log-ratios of the vacancies `vs`. -/
noncomputable def Ls (d : ℕ) : ℕ → ℝ
  | 0 => Real.log (cc d)
  | k + 1 => gl d (Ls d k)

/-- `G'` in the ratio coordinate `x = e^ℓ`. -/
noncomputable def Hf (d : ℕ) (x : ℝ) : ℝ :=
  (d : ℝ) ^ 2 * cc d * x / (((1 + x) ^ d + cc d) * (1 + x))

/-- `d² c / H`. -/
noncomputable def Kf (d : ℕ) (x : ℝ) : ℝ := ((1 + x) ^ (d + 1) + cc d * (1 + x)) / x

variable {d : ℕ}

theorem cr_d1 (hd : 2 ≤ d) : 0 < (d : ℝ) - 1 := by
  have : (2 : ℝ) ≤ d := by exact_mod_cast hd
  linarith

theorem cr_d_pos (hd : 2 ≤ d) : (0 : ℝ) < d := by
  have : (2 : ℝ) ≤ d := by exact_mod_cast hd
  linarith

theorem cr_xs_pos (hd : 2 ≤ d) : 0 < xs d := by
  have := cr_d1 hd; unfold xs; positivity

theorem cr_dxs (hd : 2 ≤ d) : (d : ℝ) * xs d = 1 + xs d := by
  have := cr_d1 hd; unfold xs; field_simp; ring

theorem cr_cc_eq (hd : 2 ≤ d) : cc d = xs d * (1 + xs d) ^ d := by
  have h1 := cr_d1 hd
  have hd0 : (d : ℝ) ≠ 0 := (cr_d_pos hd).ne'
  have e1 : 1 / ((d : ℝ) * qd d) = xs d := by
    unfold qd xs; field_simp
  have e2 : 1 / qd d = 1 + xs d := by
    unfold qd xs; field_simp; ring
  unfold cc; rw [e1, e2]

theorem cr_cc_pos (hd : 2 ≤ d) : 0 < cc d := by
  rw [cr_cc_eq hd]; have := cr_xs_pos hd; positivity

theorem cr_xs_lt_cc (hd : 2 ≤ d) : xs d < cc d := by
  rw [cr_cc_eq hd]
  have hx := cr_xs_pos hd
  have : 1 < (1 + xs d) ^ d := one_lt_pow₀ (by linarith) (by omega)
  nlinarith

theorem cr_vstep_eq (y : ℝ) : vstep d y = 1 / (1 + cc d * y ^ d) := by
  unfold vstep cc; congr 2; rw [div_pow, one_div_pow]; ring

theorem cr_exp_gl (hd : 2 ≤ d) (ℓ : ℝ) :
    Real.exp (gl d ℓ) = cc d / (1 + Real.exp ℓ) ^ d := by
  have hc := cr_cc_pos hd
  have hp : 0 < 1 + Real.exp ℓ := by positivity
  unfold gl
  rw [Real.exp_sub, Real.exp_log hc, Real.exp_nat_mul, Real.exp_log hp]

theorem cr_vs_eq (hd : 2 ≤ d) : ∀ k, vs d k = 1 / (1 + Real.exp (Ls d k))
  | 0 => by
    show vstep d 1 = 1 / (1 + Real.exp (Real.log (cc d)))
    rw [cr_vstep_eq, Real.exp_log (cr_cc_pos hd), one_pow, mul_one]
  | k + 1 => by
    show vstep d (vs d k) = 1 / (1 + Real.exp (gl d (Ls d k)))
    rw [cr_vstep_eq, cr_vs_eq hd k, cr_exp_gl hd, one_div_pow, mul_one_div]

theorem cr_one_sub_vs (hd : 2 ≤ d) (k : ℕ) : 1 - vs d k = sig (Ls d k) := by
  rw [cr_vs_eq hd]; unfold sig
  have : 0 < 1 + Real.exp (Ls d k) := by positivity
  field_simp; ring

theorem cr_vs_pos (hd : 2 ≤ d) (k : ℕ) : 0 < vs d k := by
  rw [cr_vs_eq hd]; positivity

theorem cr_vs_lt_one (hd : 2 ≤ d) (k : ℕ) : vs d k < 1 := by
  have h := cr_one_sub_vs hd k
  have : 0 < sig (Ls d k) := by unfold sig; positivity
  linarith

theorem cr_gl_fix (hd : 2 ≤ d) : gl d (Real.log (xs d)) = Real.log (xs d) := by
  have hx := cr_xs_pos hd
  unfold gl
  rw [Real.exp_log hx, cr_cc_eq hd, Real.log_mul hx.ne' (by positivity), Real.log_pow]
  ring

theorem cr_Gl_fix (hd : 2 ≤ d) : Gl d (Real.log (xs d)) = Real.log (xs d) := by
  unfold Gl; rw [cr_gl_fix hd, cr_gl_fix hd]

theorem cr_gl_strictAnti (hd : 2 ≤ d) : StrictAnti (gl d) := by
  intro a b hab
  have hd0 : (0 : ℝ) < d := cr_d_pos hd
  have h1 : Real.exp a < Real.exp b := Real.exp_lt_exp.2 hab
  have h2 : Real.log (1 + Real.exp a) < Real.log (1 + Real.exp b) :=
    Real.log_lt_log (by positivity) (by linarith)
  unfold gl
  nlinarith

theorem cr_hgl (ℓ : ℝ) : HasDerivAt (gl d) (-((d : ℝ) * sig ℓ)) ℓ := by
  have h1 : HasDerivAt (fun x => 1 + Real.exp x) (Real.exp ℓ) ℓ := (Real.hasDerivAt_exp ℓ).const_add 1
  have h2 := h1.log (by positivity)
  have h3 := (h2.const_mul (d : ℝ)).const_sub (Real.log (cc d))
  exact h3

theorem cr_hGl (ℓ : ℝ) : HasDerivAt (Gl d) (Gd d ℓ) ℓ := by
  have h := (cr_hgl (d := d) (gl d ℓ)).comp ℓ (cr_hgl ℓ)
  have e : Gd d ℓ = -((d : ℝ) * sig (gl d ℓ)) * -((d : ℝ) * sig ℓ) := by unfold Gd; ring
  rw [e]; exact h

theorem cr_Gl_cont : Continuous (Gl d) :=
  continuous_iff_continuousAt.2 fun ℓ => (cr_hGl ℓ).continuousAt

theorem cr_Gd_eq (hd : 2 ≤ d) (ℓ : ℝ) : Gd d ℓ = Hf d (Real.exp ℓ) := by
  have hc := cr_cc_pos hd
  unfold Gd Hf sig
  rw [cr_exp_gl hd]
  have h1 : 0 < 1 + Real.exp ℓ := by positivity
  have h2 : 0 < (1 + Real.exp ℓ) ^ d := by positivity
  field_simp

theorem cr_Gd_nonneg (ℓ : ℝ) : 0 ≤ Gd d ℓ := by
  unfold Gd sig; positivity

theorem cr_Gd_pos (hd : 2 ≤ d) (ℓ : ℝ) : 0 < Gd d ℓ := by
  have hd0 : (0 : ℝ) < d := cr_d_pos hd
  unfold Gd sig; positivity

theorem cr_hKf {x : ℝ} (hx : 0 < x) :
    HasDerivAt (Kf d) (((1 + x) ^ d * ((d : ℝ) * x - 1) - cc d) / x ^ 2) x := by
  have hb : HasDerivAt (fun y : ℝ => 1 + y) 1 x := (hasDerivAt_id x).const_add 1
  have hN : HasDerivAt (fun y : ℝ => (1 + y) ^ (d + 1) + cc d * (1 + y))
      (((d + 1 : ℕ) : ℝ) * (1 + x) ^ (d + 1 - 1) * 1 + cc d * 1) x :=
    (hb.pow (d + 1)).add (hb.const_mul (cc d))
  have h := hN.div (hasDerivAt_id x) hx.ne'
  have e : (((d + 1 : ℕ) : ℝ) * (1 + x) ^ (d + 1 - 1) * 1 + cc d * 1) * id x -
      ((1 + x) ^ (d + 1) + cc d * (1 + x)) * 1 = (1 + x) ^ d * ((d : ℝ) * x - 1) - cc d := by
    simp only [Nat.add_sub_cancel, id, pow_succ]; push_cast; ring
  rw [e] at h
  have hK : Kf d = (fun y : ℝ => (1 + y) ^ (d + 1) + cc d * (1 + y)) / id := by
    funext y; rfl
  rw [hK]; exact h

theorem cr_Kf_strictAnti (hd : 2 ≤ d) : StrictAntiOn (Kf d) (Set.Ioc 0 (xs d)) := by
  have hx0 := cr_xs_pos hd
  apply strictAntiOn_of_deriv_neg (convex_Ioc 0 (xs d))
  · intro x hx
    exact (cr_hKf hx.1).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioc] at hx
    rw [(cr_hKf hx.1).deriv]
    apply div_neg_of_neg_of_pos _ (by have := hx.1; positivity)
    have hc := cr_cc_eq hd
    have hp : 0 < (1 + x) ^ d := by have := hx.1; positivity
    rcases le_or_gt ((d : ℝ) * x - 1) 0 with h | h
    · have : (1 + x) ^ d * ((d : ℝ) * x - 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hp.le h
      linarith [cr_cc_pos hd]
    · have hdx : (d : ℝ) * x - 1 < xs d := by
        have := cr_dxs hd
        have hd0 : (0 : ℝ) < d := cr_d_pos hd
        nlinarith [hx.2]
      have hpow : (1 + x) ^ d ≤ (1 + xs d) ^ d :=
        pow_le_pow_left₀ (by linarith [hx.1]) (by linarith [hx.2]) d
      have : (1 + x) ^ d * ((d : ℝ) * x - 1) < cc d :=
        calc (1 + x) ^ d * ((d : ℝ) * x - 1) < (1 + x) ^ d * xs d := mul_lt_mul_of_pos_left hdx hp
          _ ≤ (1 + xs d) ^ d * xs d := mul_le_mul_of_nonneg_right hpow hx0.le
          _ = cc d := by rw [hc]; ring
      linarith

theorem cr_Hf_eq (hd : 2 ≤ d) {x : ℝ} (hx : 0 < x) : Hf d x = (d : ℝ) ^ 2 * cc d / Kf d x := by
  have hc := cr_cc_pos hd
  unfold Hf Kf
  have : 0 < (1 + x) ^ d := by positivity
  field_simp
  ring

theorem cr_Kf_pos (hd : 2 ≤ d) {x : ℝ} (hx : 0 < x) : 0 < Kf d x := by
  have hc := cr_cc_pos hd
  unfold Kf; positivity

theorem cr_Hf_strictMono (hd : 2 ≤ d) {x y : ℝ} (hx : 0 < x) (hxy : x < y) (hy : y ≤ xs d) :
    Hf d x < Hf d y := by
  have hK := cr_Kf_strictAnti hd ⟨hx, hxy.le.trans hy⟩ ⟨hx.trans hxy, hy⟩ hxy
  rw [cr_Hf_eq hd hx, cr_Hf_eq hd (hx.trans hxy)]
  have hc := cr_cc_pos hd
  have hd0 : (0 : ℝ) < d := cr_d_pos hd
  exact div_lt_div_of_pos_left (by positivity) (cr_Kf_pos hd (hx.trans hxy)) hK

theorem cr_Hf_xs (hd : 2 ≤ d) : Hf d (xs d) = 1 := by
  have hx := cr_xs_pos hd
  have hdx := cr_dxs hd
  have e : (d : ℝ) ^ 2 * xs d ^ 2 = (1 + xs d) ^ 2 := by rw [← hdx]; ring
  unfold Hf
  rw [cr_cc_eq hd, div_eq_one_iff_eq (by positivity)]
  linear_combination (1 + xs d) ^ d * e

/-- `G'` is strictly increasing on `(-∞, ℓ*]`. -/
theorem cr_Gd_lt (hd : 2 ≤ d) {a b : ℝ} (hab : a < b) (hb : b ≤ Real.log (xs d)) :
    Gd d a < Gd d b := by
  rw [cr_Gd_eq hd, cr_Gd_eq hd]
  have hx := cr_xs_pos hd
  refine cr_Hf_strictMono hd (Real.exp_pos a) (Real.exp_lt_exp.2 hab) ?_
  calc Real.exp b ≤ Real.exp (Real.log (xs d)) := Real.exp_le_exp.2 hb
    _ = xs d := Real.exp_log hx

theorem cr_Gd_ls (hd : 2 ≤ d) : Gd d (Real.log (xs d)) = 1 := by
  rw [cr_Gd_eq hd, Real.exp_log (cr_xs_pos hd), cr_Hf_xs hd]

/-- Mean value step below the fixed point. -/
theorem cr_mvt (hd : 2 ≤ d) {a : ℝ} (ha : a < Real.log (xs d)) :
    Gd d a * (Real.log (xs d) - a) ≤ Real.log (xs d) - Gl d a ∧ a < Gl d a ∧
      Gl d a < Real.log (xs d) := by
  obtain ⟨ξ, ⟨hξ1, hξ2⟩, hξ⟩ := exists_hasDerivAt_eq_slope (Gl d) (Gd d) ha
    cr_Gl_cont.continuousOn (fun x _ => cr_hGl x)
  rw [cr_Gl_fix hd] at hξ
  have hpos : 0 < Real.log (xs d) - a := by linarith
  have hk : Real.log (xs d) - Gl d a = Gd d ξ * (Real.log (xs d) - a) := by
    rw [hξ]; field_simp
  have h1 : Gd d a < Gd d ξ := cr_Gd_lt hd hξ1 hξ2.le
  have h2 : Gd d ξ < 1 := by rw [← cr_Gd_ls hd]; exact cr_Gd_lt hd hξ2 le_rfl
  have h3 : 0 < Gd d ξ := cr_Gd_pos hd ξ
  refine ⟨?_, ?_, ?_⟩
  · rw [hk]; exact mul_le_mul_of_nonneg_right h1.le hpos.le
  · nlinarith
  · nlinarith

/-- The odd orbit. -/
noncomputable def av (d : ℕ) (j : ℕ) : ℝ := Ls d (2 * j + 1)

theorem cr_av_succ (j : ℕ) : av d (j + 1) = Gl d (av d j) := by
  unfold av Gl
  have : 2 * (j + 1) + 1 = (2 * j + 1) + 1 + 1 := by ring
  rw [this]; rfl

theorem cr_av_zero_lt (hd : 2 ≤ d) : av d 0 < Real.log (xs d) := by
  have hlt : Real.log (xs d) < Real.log (cc d) :=
    Real.log_lt_log (cr_xs_pos hd) (cr_xs_lt_cc hd)
  have := cr_gl_strictAnti hd hlt
  rw [cr_gl_fix hd] at this
  exact this

theorem cr_av_lt (hd : 2 ≤ d) : ∀ j, av d j < Real.log (xs d)
  | 0 => cr_av_zero_lt hd
  | j + 1 => by rw [cr_av_succ]; exact (cr_mvt hd (cr_av_lt hd j)).2.2

theorem cr_av_mono (hd : 2 ≤ d) : Monotone (av d) :=
  monotone_nat_of_le_succ fun j => by
    rw [cr_av_succ]; exact (cr_mvt hd (cr_av_lt hd j)).2.1.le

theorem cr_av_close (hd : 2 ≤ d) {δ : ℝ} (hδ : 0 < δ) : ∃ m, Real.log (xs d) - av d m < δ := by
  by_contra hcon
  push Not at hcon
  set ls := Real.log (xs d)
  have hbdd : BddAbove (Set.range (av d)) := ⟨ls, by rintro _ ⟨j, rfl⟩; exact (cr_av_lt hd j).le⟩
  have hlim := tendsto_atTop_ciSup (cr_av_mono hd) hbdd
  set S := ⨆ j, av d j
  have hS : S ≤ ls - δ := ciSup_le fun j => by linarith [hcon j]
  have h1 : Tendsto (fun j => av d (j + 1)) atTop (𝓝 S) := hlim.comp (tendsto_add_atTop_nat 1)
  have h2 : Tendsto (fun j => av d (j + 1)) atTop (𝓝 (Gl d S)) := by
    have : (fun j => av d (j + 1)) = Gl d ∘ av d := funext fun j => cr_av_succ j
    rw [this]
    exact (cr_Gl_cont.tendsto S).comp hlim
  have hfix : Gl d S = S := tendsto_nhds_unique h2 h1
  have := (cr_mvt hd (show S < ls by linarith)).2.1
  linarith

/-- The paired product telescopes. -/
theorem cr_prod_tele (hd : 2 ≤ d) : ∀ m : ℕ,
    (∏ k ∈ range (2 * m), (d : ℝ) * (1 - vs d (k + 1))) * (Real.log (xs d) - av d 0) ≤
      Real.log (xs d) - av d m
  | 0 => by simp
  | m + 1 => by
    have e : 2 * (m + 1) = 2 * m + 1 + 1 := by ring
    rw [e, prod_range_succ, prod_range_succ]
    have hpair : (d : ℝ) * (1 - vs d (2 * m + 1)) * ((d : ℝ) * (1 - vs d (2 * m + 1 + 1))) =
        Gd d (av d m) := by
      rw [cr_one_sub_vs hd, cr_one_sub_vs hd]
      unfold Gd av
      show (d : ℝ) * sig (Ls d (2 * m + 1)) * ((d : ℝ) * sig (gl d (Ls d (2 * m + 1)))) = _
      ring
    have ih := cr_prod_tele hd m
    have hG := (cr_mvt hd (cr_av_lt hd m)).1
    rw [cr_av_succ]
    calc (∏ k ∈ range (2 * m), (d : ℝ) * (1 - vs d (k + 1))) *
          ((d : ℝ) * (1 - vs d (2 * m + 1))) * ((d : ℝ) * (1 - vs d (2 * m + 1 + 1))) *
          (Real.log (xs d) - av d 0)
        = Gd d (av d m) * ((∏ k ∈ range (2 * m), (d : ℝ) * (1 - vs d (k + 1))) *
          (Real.log (xs d) - av d 0)) := by rw [← hpair]; ring
      _ ≤ Gd d (av d m) * (Real.log (xs d) - av d m) :=
          mul_le_mul_of_nonneg_left ih (cr_Gd_nonneg _)
      _ ≤ Real.log (xs d) - Gl d (av d m) := hG

theorem cr_prod_pos (hd : 2 ≤ d) (h : ℕ) : 0 < ∏ k ∈ range h, (d : ℝ) * (1 - vs d (k + 1)) := by
  apply prod_pos
  intro k _
  have hd0 : (0 : ℝ) < d := cr_d_pos hd
  have := cr_vs_lt_one hd (k + 1)
  exact mul_pos hd0 (by linarith)

/-- **The critical product tends to zero**: `inf_h ∏_{k=1}^{h} d (1 - vs k) = 0`. -/
theorem crit_prod_small (hd : 2 ≤ d) {ε : ℝ} (hε : 0 < ε) :
    ∃ h : ℕ, ∏ k ∈ range h, (d : ℝ) * (1 - vs d (k + 1)) ≤ ε := by
  have h0 : 0 < Real.log (xs d) - av d 0 := by linarith [cr_av_zero_lt hd]
  obtain ⟨m, hm⟩ := cr_av_close hd (mul_pos hε h0)
  refine ⟨2 * m, ?_⟩
  have := cr_prod_tele hd m
  have h2 : (∏ k ∈ range (2 * m), (d : ℝ) * (1 - vs d (k + 1))) * (Real.log (xs d) - av d 0) <
      ε * (Real.log (xs d) - av d 0) := lt_of_le_of_lt this hm
  exact (lt_of_mul_lt_mul_right h2 h0.le).le

end CritRec

end CritFPTAS
