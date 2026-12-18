import CriticalCounting.Walks.Prop31.Sec8.Scalar
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Sec8/Power: the power inequalities of the tilting (B3 S8.15)

Lane L8. Paper (§8, proof of Lemma 8.1, "Two factors", tex 666–668):

> For small `θ` use `h^{2θ} ≤ 1 + 2θ(h-1) - c_d θ(h-1)²  (0 ≤ h ≤ d)`. …
> Concavity gives `E_i h_i^{2σ_1} ≤ 1 - (c_d/P_1) Var h`. In both cases the remaining bound in
> (eq:row) follows by Taylor expansion at `h = 𝟏` and boundedness away from it.

Main statements (`D ≥ 1` plays the role of `d`):
* `rpow_upper` (S8.15(a)): `0 < q < 1`, `0 ≤ h ≤ D`, `1 < D`:
  `h^q ≤ 1 + q(h-1) - q(1-q)/(2D²) (h-1)²`  (concavity of `h^q + c(h-1)²`, tangent at `1`);
* `rpow_lower` (S8.15(b)): `0 < q ≤ 1`, `0 ≤ h`: `1 + q(h-1) - 4(h-1)² ≤ h^q`
  (convexity of `h^q + (h-1)²` on `[1/2,∞)`, trivial below `1/2`);
* `abs_rpow_sub_one_le`: `|h^q - 1| ≤ |h - 1|` for `0 ≤ q ≤ 1`, `h ≥ 0`;
* `mean_rpow_upper`, `mean_rpow_lower`: the averaged forms for `E_i h_i = 1`.

No deviation from B3.
-/

noncomputable section

open Real Set
open CriticalCounting.AngularLoss

namespace CriticalCounting.Walks.Prop31.Sec8

/-- S8.15(a). -/
theorem rpow_upper {q h D : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hD : 1 < D) (h0 : 0 ≤ h)
    (hhD : h ≤ D) :
    h ^ q ≤ 1 + q * (h - 1) - q * (1 - q) / (2 * D ^ 2) * (h - 1) ^ 2 := by
  set c := q * (1 - q) / (2 * D ^ 2) with hc
  have hD0 : 0 < D := by linarith
  let ψ : ℝ → ℝ := fun x => x ^ q + c * (x - 1) ^ 2
  let ψ' : ℝ → ℝ := fun x => q * x ^ (q - 1) + c * (2 * (x - 1))
  let ψ'' : ℝ → ℝ := fun x => q * ((q - 1) * x ^ (q - 1 - 1)) + c * 2
  have hder : ∀ x, 0 < x → HasDerivAt ψ (ψ' x) x := by
    intro x hx
    have h1 := Real.hasDerivAt_rpow_const (p := q) (Or.inl hx.ne')
    have h2 : HasDerivAt (fun x : ℝ => c * (x - 1) ^ 2) (c * (2 * (x - 1))) x := by
      have h3 : HasDerivAt (fun x : ℝ => (x - 1) ^ 2) (2 * (x - 1)) x := by
        simpa using ((hasDerivAt_id' x).sub_const 1).fun_pow 2
      exact h3.const_mul c
    exact h1.add h2
  have hder2 : ∀ x, 0 < x → HasDerivAt ψ' (ψ'' x) x := by
    intro x hx
    have h1 := (Real.hasDerivAt_rpow_const (p := q - 1) (Or.inl hx.ne')).const_mul q
    have h2 : HasDerivAt (fun x : ℝ => c * (2 * (x - 1))) (c * 2) x := by
      have h3 : HasDerivAt (fun x : ℝ => 2 * (x - 1)) 2 x := by
        simpa using ((hasDerivAt_id' x).sub_const 1).const_mul 2
      exact h3.const_mul c
    exact h1.add h2
  have hint : interior (Icc (0 : ℝ) D) = Ioo 0 D := interior_Icc
  have hconc : ConcaveOn ℝ (Icc 0 D) ψ := by
    apply concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc 0 D)
    · exact ((Real.continuous_rpow_const hq0.le).add
        (continuous_const.mul ((continuous_id.sub continuous_const).pow 2))).continuousOn
    · intro x hx; rw [hint] at hx ⊢; exact (hder x hx.1).hasDerivWithinAt
    · intro x hx; rw [hint] at hx ⊢; exact (hder2 x hx.1).hasDerivWithinAt
    · intro x hx
      rw [hint] at hx
      have hx0 := hx.1
      have e1 : D ^ (q - 1 - 1) ≤ x ^ (q - 1 - 1) :=
        Real.rpow_le_rpow_of_nonpos hx0 hx.2.le (by linarith)
      have e2 : D ^ (-2 : ℝ) ≤ D ^ (q - 1 - 1) :=
        Real.rpow_le_rpow_of_exponent_le hD.le (by linarith)
      have e3 : D ^ (-2 : ℝ) = 1 / D ^ 2 := by
        rw [Real.rpow_neg hD0.le, one_div]; norm_cast
      have e4 : 1 / D ^ 2 ≤ x ^ (q - 1 - 1) := by rw [← e3]; exact e2.trans e1
      have hqq : 0 ≤ q * (1 - q) := mul_nonneg hq0.le (by linarith)
      have : q * (1 - q) * (1 / D ^ 2) ≤ q * (1 - q) * x ^ (q - 1 - 1) :=
        mul_le_mul_of_nonneg_left e4 hqq
      simp only [ψ'', hc]
      have hD2 : 0 < D ^ 2 := by positivity
      have e5 : q * (1 - q) / (2 * D ^ 2) * 2 = q * (1 - q) * (1 / D ^ 2) := by
        field_simp
      nlinarith [e5, this]
  have hψ1 : ψ 1 = 1 := by simp [ψ]
  have hψ'1 : ψ' 1 = q := by simp [ψ']
  have h1D : (1 : ℝ) ∈ Icc 0 D := ⟨by norm_num, hD.le⟩
  have hhm : h ∈ Icc 0 D := ⟨h0, hhD⟩
  have key : ψ h ≤ 1 + q * (h - 1) := by
    rcases lt_trichotomy h 1 with hlt | heq | hgt
    · have := hconc.le_slope_of_hasDerivAt hhm h1D hlt (hder 1 one_pos)
      rw [hψ'1, slope_def_field, hψ1] at this
      rw [le_div_iff₀ (by linarith)] at this
      linarith
    · subst heq; rw [hψ1]; simp
    · have := hconc.slope_le_of_hasDerivAt h1D hhm hgt (hder 1 one_pos)
      rw [hψ'1, slope_def_field, hψ1] at this
      rw [div_le_iff₀ (by linarith)] at this
      linarith
  simp only [ψ] at key
  linarith

/-- S8.15(b). -/
theorem rpow_lower {q h : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) (h0 : 0 ≤ h) :
    1 + q * (h - 1) - 4 * (h - 1) ^ 2 ≤ h ^ q := by
  rcases lt_or_ge h (1 / 2) with hsmall | hbig
  · have h1 : 1 / 4 < (h - 1) ^ 2 := by nlinarith
    have h2 : q * (h - 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hq0.le (by linarith)
    have h3 : 0 ≤ h ^ q := Real.rpow_nonneg h0 q
    linarith
  · let χ : ℝ → ℝ := fun x => x ^ q + (x - 1) ^ 2
    let χ' : ℝ → ℝ := fun x => q * x ^ (q - 1) + 2 * (x - 1)
    let χ'' : ℝ → ℝ := fun x => q * ((q - 1) * x ^ (q - 1 - 1)) + 2
    have hder : ∀ x, 0 < x → HasDerivAt χ (χ' x) x := by
      intro x hx
      have h1 := Real.hasDerivAt_rpow_const (p := q) (Or.inl hx.ne')
      have h2 : HasDerivAt (fun x : ℝ => (x - 1) ^ 2) (2 * (x - 1)) x := by
        simpa using ((hasDerivAt_id' x).sub_const 1).fun_pow 2
      exact h1.add h2
    have hder2 : ∀ x, 0 < x → HasDerivAt χ' (χ'' x) x := by
      intro x hx
      have h1 := (Real.hasDerivAt_rpow_const (p := q - 1) (Or.inl hx.ne')).const_mul q
      have h2 : HasDerivAt (fun x : ℝ => 2 * (x - 1)) 2 x := by
        simpa using ((hasDerivAt_id' x).sub_const 1).const_mul 2
      exact h1.add h2
    have hint : interior (Ici (1 / 2 : ℝ)) = Ioi (1 / 2) := interior_Ici
    have hconv : ConvexOn ℝ (Ici (1 / 2)) χ := by
      apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Ici _)
      · exact ((Real.continuous_rpow_const hq0.le).add
          ((continuous_id.sub continuous_const).pow 2)).continuousOn
      · intro x hx; rw [hint] at hx ⊢
        exact (hder x (lt_trans (by norm_num) hx)).hasDerivWithinAt
      · intro x hx; rw [hint] at hx ⊢
        exact (hder2 x (lt_trans (by norm_num) hx)).hasDerivWithinAt
      · intro x hx
        rw [hint] at hx
        have hx' : (1 / 2 : ℝ) < x := hx
        have e1 : x ^ (q - 1 - 1) ≤ (1 / 2 : ℝ) ^ (q - 1 - 1) :=
          Real.rpow_le_rpow_of_nonpos (by norm_num) hx'.le (by linarith)
        have e2 : (1 / 2 : ℝ) ^ (q - 1 - 1) ≤ (1 / 2 : ℝ) ^ (-2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
        have e3 : (1 / 2 : ℝ) ^ (-2 : ℝ) = 4 := by
          rw [Real.rpow_neg (by norm_num)]; norm_num
        have hqq : 0 ≤ q * (1 - q) := mul_nonneg hq0.le (by linarith)
        have hqq' : q * (1 - q) ≤ 1 / 4 := by nlinarith [sq_nonneg (q - 1 / 2)]
        have hxp : 0 ≤ x ^ (q - 1 - 1) := Real.rpow_nonneg (by linarith) _
        have : q * (1 - q) * x ^ (q - 1 - 1) ≤ 1 / 4 * 4 := by
          apply mul_le_mul hqq' (by rw [← e3]; exact e1.trans e2) hxp (by norm_num)
        simp only [χ'']
        nlinarith [this]
    have hχ1 : χ 1 = 1 := by simp [χ]
    have hχ'1 : χ' 1 = q := by simp [χ']
    have h1m : (1 : ℝ) ∈ Ici (1 / 2) := by norm_num
    have hhm : h ∈ Ici (1 / 2) := hbig
    have key : 1 + q * (h - 1) ≤ χ h := by
      rcases lt_trichotomy h 1 with hlt | heq | hgt
      · have := hconv.slope_le_of_hasDerivAt hhm h1m hlt (hder 1 one_pos)
        rw [hχ'1, slope_def_field, hχ1] at this
        rw [div_le_iff₀ (by linarith)] at this
        linarith
      · subst heq; rw [hχ1]; simp
      · have := hconv.le_slope_of_hasDerivAt h1m hhm hgt (hder 1 one_pos)
        rw [hχ'1, slope_def_field, hχ1] at this
        rw [le_div_iff₀ (by linarith)] at this
        linarith
    simp only [χ] at key
    nlinarith [sq_nonneg (h - 1)]

/-- `|h^q - 1| ≤ |h - 1|` for `0 ≤ q ≤ 1`, `h ≥ 0`. -/
theorem abs_rpow_sub_one_le {q h : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (h0 : 0 ≤ h) :
    |h ^ q - 1| ≤ |h - 1| := by
  rcases le_total 1 h with h1 | h1
  · have a := Real.one_le_rpow h1 hq0
    have b := Real.rpow_le_self_of_one_le h1 hq1
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
  · have a := Real.rpow_le_one h0 h1 hq0
    have b := Real.self_le_rpow_of_le_one h0 h1 hq1
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith

variable {d : ℕ}

lemma var_of_mean_one (hd : 2 ≤ d) {h : Fin d → ℝ} (hm : slotAvg h = 1) :
    var h = slotAvg (fun i => (h i - 1) ^ 2) := by
  unfold var; rw [hm]

/-- S8.15, averaged upper form: `E h^q ≤ 1 - q(1-q)/(2d²) Var h` when `E h = 1`, `0 ≤ h ≤ d`. -/
theorem mean_rpow_upper (hd : 2 ≤ d) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {h : Fin d → ℝ}
    (hm : slotAvg h = 1) (h0 : ∀ i, 0 ≤ h i) (hD : ∀ i, h i ≤ d) :
    slotAvg (fun i => h i ^ q) ≤ 1 - q * (1 - q) / (2 * (d : ℝ) ^ 2) * var h := by
  have hD1 : (1 : ℝ) < d := by have := two_le_d hd; linarith
  have hpt := fun i => rpow_upper hq0 hq1 hD1 (h0 i) (hD i)
  have := slotAvg_mono hpt
  rw [var_of_mean_one hd hm]
  have e : slotAvg (fun i => 1 + q * (h i - 1) - q * (1 - q) / (2 * (d : ℝ) ^ 2) * (h i - 1) ^ 2)
      = 1 + q * (slotAvg h - 1) - q * (1 - q) / (2 * (d : ℝ) ^ 2) *
          slotAvg (fun i => (h i - 1) ^ 2) := by
    rw [slotAvg_sub, slotAvg_add, slotAvg_const hd, slotAvg_mul, slotAvg_mul, slotAvg_sub,
      slotAvg_const hd]
  rw [e, hm] at this
  linarith

/-- S8.15, averaged lower form: `E h^q ≥ 1 - 4 Var h` when `E h = 1`, `h ≥ 0`. -/
theorem mean_rpow_lower (hd : 2 ≤ d) {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) {h : Fin d → ℝ}
    (hm : slotAvg h = 1) (h0 : ∀ i, 0 ≤ h i) :
    1 - 4 * var h ≤ slotAvg (fun i => h i ^ q) := by
  have hpt := fun i => rpow_lower hq0 hq1 (h0 i)
  have := slotAvg_mono hpt
  rw [var_of_mean_one hd hm]
  have e : slotAvg (fun i => 1 + q * (h i - 1) - 4 * (h i - 1) ^ 2)
      = 1 + q * (slotAvg h - 1) - 4 * slotAvg (fun i => (h i - 1) ^ 2) := by
    rw [slotAvg_sub, slotAvg_add, slotAvg_const hd, slotAvg_mul, slotAvg_mul, slotAvg_sub,
      slotAvg_const hd]
  rw [e, hm] at this
  linarith

end CriticalCounting.Walks.Prop31.Sec8
