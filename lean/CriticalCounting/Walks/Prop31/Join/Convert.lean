import CriticalCounting.Walks.Prop31.Join.Exchange
import CriticalCounting.Walks.Prop31.Sec8.Ops
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Join/Convert: conversion factors between angle and log-vacancy differences (B3 S8.33)

Paper (`critical-counting-walks.tex`, §8, end):

> The divided difference of `ℓ` converts angular changes to log changes. Live angles are uniformly
> separated from zero by (eq:map). On each product of the separated live and zero ranges with a
> live argument, this divided difference is bounded away from zero. Use its reciprocal there and
> zero at the zero pair. Disjoint contours and (eq:trial) bound the lifted conversion factors.
> Same-sign commutation places them outside the tested difference.

Blueprint B3 **S8.33**: `m(Y,Y') = ∫₀¹ ℓ'((1−s)Y + sY') ds`, so `ℓ(Y') − ℓ(Y) = m(Y,Y')(Y' − Y)`;
on `R = ({0} ∪ [Y_min, A₀])²`: (a) `m ≤ −m₀ < 0` on the three pieces other than `(0,0)`;
(b) a fixed tube on which `|m| ≥ m₀/2`; `r := 1/m` there and `0` near `(0,0)`, so
`Y' − Y = r(Y,Y')(ℓ(Y') − ℓ(Y))` on `R`; (c) lifted: `Ỹ² − Ỹ¹ = r̃ (ℓ(Ỹ²) − ℓ(Ỹ¹))`,
`ℓ(Ỹ²) − ℓ(Ỹ¹) = m̃ (Ỹ² − Ỹ¹)`, `‖r̃‖ ≤ C_r`, `‖m̃‖ ≤ C_m` (fixed), hence for every same-sign lift
`M`: `‖M(Ỹ² − Ỹ¹)u‖ ≤ C_r ‖M(ℓ(Ỹ²) − ℓ(Ỹ¹))u‖` and conversely with `C_m`.

## Lean

Scalar part (fully proved):
* `mDiv Y Y'` = the divided difference of `ell` (`−2 tanh Y` on the diagonal), `ell_sub_eq`
  (`ℓ(Y') − ℓ(Y) = m(Y'−Y)`), `mDiv_symm`, `abs_mDiv_le` (`|m| ≤ 2`).
* **`mDiv_le`** (S8.33(a)): for `Y, Y' ≥ 0` with `max Y Y' ≥ y₀ > 0`, `m(Y,Y') ≤ −tanh(y₀/2)`
  (so `m₀ = tanh(y₀/2)`; B3's `m₀ = 2 log cosh(Y_min)/Y_min` is not needed). Only the pair `(0,0)`
  is excluded; the gap `(0, y₀)` of the range is what makes this a statement about `R`.
* `rConv Y Y' = 1/m` off `(0,0)`, `0` at `(0,0)`; **`sub_eq_rConv`**: `Y' − Y = r(ℓ(Y') − ℓ(Y))` on
  `R` (`InK y₀`: `Y = 0 ∨ y₀ ≤ Y`); `abs_rConv_le`: `|r| ≤ 1/tanh(y₀/2)` on `R`.

Lifted part, with L8's abstract same-sign lifts `Sec8.LiftSys` (one sign `s`, multiplicative,
additive, unital; `T(Ỹ¹, Ỹ²)` is by definition the lift of the symbol `T ∘ (Y¹, Y²)`):
* `lift_sub_eq_r`, `lift_ell_sub_eq_m` (S8.33(c), identities; exact).
* **`convert_le`, `convert_le'`** ("same-sign commutation places them outside the tested
  difference"): for every symbol `g`,
  `‖g̃ (Ỹ² − Ỹ¹) u‖ ≤ C_r ‖g̃ (ℓ(Ỹ²) − ℓ(Ỹ¹)) u‖` and `‖g̃ (ℓ(Ỹ²) − ℓ(Ỹ¹)) u‖ ≤ C_m ‖g̃ (Ỹ² − Ỹ¹) u‖`,
  **given the explicit hypothesis `ConvBound`**: `‖r̃‖ ≤ C_r`, `‖m̃‖ ≤ C_m` (operator norms of the
  lifted conversion factors).

## Cross-lane hypothesis

`ConvBound Λ s Y¹ Y² C_r C_m` (lifted boundedness of the conversion factors, for L8's abstract
`LiftSys`). For lane L7's concrete lifts `liftCLM Ψ` it is **proved** in `ConvLift.lean`
(`conv_lift_bounds`: fixed `γ₀, C_r, C_m` from the closeness `‖Ỹ^i − Y^i‖ ≤ γ ≤ γ₀`, i.e. (eq:trial)
in operator norm, B3 S8.6), using L7's FC.8 and the multi-rectangle FC.8′; `convert_le_clm`,
`convert_le_clm'` are the conversion inequalities there. Identifying a `LiftSys` with `liftCLM Ψ`
is assembly work.

## Deviations

* `m₀ = tanh(y₀/2)` instead of `2 log cosh(Y_min)/Y_min`; the lower range bound `y₀` is a parameter
  (the assembler takes `y₀ = Y_min`, L8's `Sec8.Ymin`, with `angF_ge_Ymin`).
* (b) (holomorphic extension of `1/m` to tubes) is not used: `ConvLift.lean` bounds the lifted
  factors through one-variable functional calculus (`tanh` averaged along the segment, and the
  zero/live indicator on disjoint contours) and a Neumann-type inversion.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CriticalCounting.Walks.Prop31.Join

open Real Finset

/-! ### Scalar facts -/

lemma tanh_nonneg_of {x : ℝ} (hx : 0 ≤ x) : 0 ≤ tanh x := by
  rw [tanh_eq_sinh_div_cosh]
  exact div_nonneg (sinh_nonneg_iff.mpr hx) (cosh_pos _).le

lemma tanh_le_tanh_of {x y : ℝ} (h : x ≤ y) : tanh x ≤ tanh y := by
  have hc1 := cosh_pos x
  have hc2 := cosh_pos y
  have he : sinh (y - x) = cosh x * cosh y * (tanh y - tanh x) := by
    rw [sinh_sub, tanh_eq_sinh_div_cosh, tanh_eq_sinh_div_cosh]
    field_simp
  have hs : 0 ≤ sinh (y - x) := sinh_nonneg_iff.mpr (by linarith)
  rw [he] at hs
  have := nonneg_of_mul_nonneg_right hs (mul_pos hc1 hc2)
  linarith

lemma hasDerivAt_logcosh (x : ℝ) : HasDerivAt (fun t => Real.log (cosh t)) (tanh x) x := by
  rw [tanh_eq_sinh_div_cosh]
  exact (hasDerivAt_cosh x).log (cosh_pos x).ne'

/-- Mean value theorem for `log cosh`. -/
lemma logcosh_mvt {a b : ℝ} (hab : a < b) :
    ∃ c ∈ Set.Ioo a b, tanh c = (Real.log (cosh b) - Real.log (cosh a)) / (b - a) :=
  exists_hasDerivAt_eq_slope (fun t => Real.log (cosh t)) tanh hab
    (fun x _ => (hasDerivAt_logcosh x).continuousAt.continuousWithinAt)
    (fun x _ => hasDerivAt_logcosh x)

lemma logcosh_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    Real.log (cosh a) ≤ Real.log (cosh b) := by
  have h : |a| ≤ |b| := by rw [abs_of_nonneg ha, abs_of_nonneg (ha.trans hab)]; exact hab
  exact Real.log_le_log (cosh_pos a) (cosh_le_cosh.mpr h)

/-- The divided difference of `ℓ = −2 log cosh` (`ℓ'(Y) = −2 tanh Y` on the diagonal). -/
def mDiv (Y Y' : ℝ) : ℝ := if Y = Y' then -2 * tanh Y else (ell Y' - ell Y) / (Y' - Y)

lemma ell_sub_eq (Y Y' : ℝ) : ell Y' - ell Y = mDiv Y Y' * (Y' - Y) := by
  unfold mDiv
  split_ifs with h
  · subst h; ring
  · rw [div_mul_cancel₀ _ (sub_ne_zero.mpr (Ne.symm h))]

lemma mDiv_symm (Y Y' : ℝ) : mDiv Y Y' = mDiv Y' Y := by
  by_cases h : Y = Y'
  · subst h; rfl
  · rw [mDiv, mDiv, if_neg h, if_neg (Ne.symm h), ← neg_div_neg_eq]
    congr 1 <;> ring

/-- Off the diagonal, `m = −2 tanh ξ` for some `ξ` strictly between. -/
lemma mDiv_eq_tanh {Y Y' : ℝ} (h : Y < Y') :
    ∃ c ∈ Set.Ioo Y Y', mDiv Y Y' = -2 * tanh c := by
  obtain ⟨c, hc, he⟩ := logcosh_mvt h
  refine ⟨c, hc, ?_⟩
  rw [mDiv, if_neg h.ne, he, ell, ell]
  field_simp [(sub_pos.mpr h).ne']
  ring

/-- `|m| ≤ 2`. -/
theorem abs_mDiv_le (Y Y' : ℝ) : |mDiv Y Y'| ≤ 2 := by
  have key : ∀ c : ℝ, |-2 * tanh c| ≤ 2 := fun c => by
    rw [abs_mul, abs_neg, abs_two]
    have := (abs_tanh_lt_one c).le
    linarith
  rcases lt_trichotomy Y Y' with h | h | h
  · obtain ⟨c, -, he⟩ := mDiv_eq_tanh h; rw [he]; exact key c
  · rw [mDiv, if_pos h]; exact key Y
  · obtain ⟨c, -, he⟩ := mDiv_eq_tanh h; rw [mDiv_symm, he]; exact key c

/-- The ordered case of (a). -/
lemma mDiv_le_of_lt {y₀ Y Y' : ℝ} (hy₀ : 0 < y₀) (hY : 0 ≤ Y) (hlt : Y < Y') (hY' : y₀ ≤ Y') :
    mDiv Y Y' ≤ -tanh (y₀ / 2) := by
  have ht0 : 0 ≤ tanh (y₀ / 2) := tanh_nonneg_of (by linarith)
  rcases le_or_gt (Y' / 2) Y with hh | hh
  · obtain ⟨c, hc, he⟩ := mDiv_eq_tanh hlt
    rw [he]
    have : tanh (y₀ / 2) ≤ tanh c := tanh_le_tanh_of (by linarith [hc.1])
    linarith
  · -- slope ≥ tanh(Y'/2)/2 via the second half of the interval
    have hY'pos : 0 < Y' := by linarith
    obtain ⟨c, hc, he⟩ := logcosh_mvt (show Y' / 2 < Y' by linarith)
    have h1 : Real.log (cosh Y') - Real.log (cosh (Y' / 2)) = Y' / 2 * tanh c := by
      rw [he]; field_simp; ring
    have h2 : Real.log (cosh Y) ≤ Real.log (cosh (Y' / 2)) := logcosh_mono hY hh.le
    have h3 : tanh (y₀ / 2) ≤ tanh c := tanh_le_tanh_of (by linarith [hc.1])
    have hnum : Y' / 2 * tanh (y₀ / 2) ≤ Real.log (cosh Y') - Real.log (cosh Y) := by
      nlinarith
    have hden : 0 < Y' - Y := by linarith
    rw [mDiv, if_neg hlt.ne, ell, ell, div_le_iff₀ hden]
    nlinarith

/-- **S8.33(a)**: for `Y, Y' ≥ 0` with `max Y Y' ≥ y₀ > 0`, `m(Y,Y') ≤ −tanh(y₀/2) < 0`. -/
theorem mDiv_le {y₀ Y Y' : ℝ} (hy₀ : 0 < y₀) (hY : 0 ≤ Y) (hY' : 0 ≤ Y')
    (hmax : y₀ ≤ max Y Y') : mDiv Y Y' ≤ -tanh (y₀ / 2) := by
  have ht0 : 0 ≤ tanh (y₀ / 2) := tanh_nonneg_of (by linarith)
  rcases lt_trichotomy Y Y' with h | h | h
  · exact mDiv_le_of_lt hy₀ hY h (by rw [max_eq_right h.le] at hmax; exact hmax)
  · subst h
    rw [max_self] at hmax
    rw [mDiv, if_pos rfl]
    have : tanh (y₀ / 2) ≤ tanh Y := tanh_le_tanh_of (by linarith)
    linarith
  · rw [mDiv_symm]
    exact mDiv_le_of_lt hy₀ hY' h (by rw [max_eq_left h.le] at hmax; exact hmax)

lemma tanh_half_pos {y₀ : ℝ} (hy₀ : 0 < y₀) : 0 < tanh (y₀ / 2) := by
  rw [tanh_eq_sinh_div_cosh]
  exact div_pos (sinh_pos_iff.mpr (by linarith)) (cosh_pos _)

/-- The range `{0} ∪ [y₀, ∞)` of live and zero angles. -/
def InK (y₀ Y : ℝ) : Prop := Y = 0 ∨ y₀ ≤ Y

/-- The conversion factor `r = 1/m` off the zero pair, `0` at `(0,0)`. -/
def rConv (Y Y' : ℝ) : ℝ := if Y = 0 ∧ Y' = 0 then 0 else (mDiv Y Y')⁻¹

lemma mDiv_ne_zero_of_InK {y₀ Y Y' : ℝ} (hy₀ : 0 < y₀) (hY : InK y₀ Y) (hY' : InK y₀ Y')
    (h0 : ¬ (Y = 0 ∧ Y' = 0)) : mDiv Y Y' ≤ -tanh (y₀ / 2) := by
  have hY0 : 0 ≤ Y := by rcases hY with h | h <;> linarith
  have hY'0 : 0 ≤ Y' := by rcases hY' with h | h <;> linarith
  refine mDiv_le hy₀ hY0 hY'0 ?_
  rcases hY with h | h
  · rcases hY' with h' | h'
    · exact absurd ⟨h, h'⟩ h0
    · exact h'.trans (le_max_right _ _)
  · exact h.trans (le_max_left _ _)

/-- **S8.33(b), pointwise**: `Y' − Y = r(Y,Y') (ℓ(Y') − ℓ(Y))` on `R`. -/
theorem sub_eq_rConv {y₀ Y Y' : ℝ} (hy₀ : 0 < y₀) (hY : InK y₀ Y) (hY' : InK y₀ Y') :
    Y' - Y = rConv Y Y' * (ell Y' - ell Y) := by
  unfold rConv
  split_ifs with h0
  · rw [h0.1, h0.2]; ring
  · have hm := mDiv_ne_zero_of_InK hy₀ hY hY' h0
    have hne : mDiv Y Y' ≠ 0 := by linarith [tanh_half_pos hy₀]
    rw [ell_sub_eq, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]

/-- `|r| ≤ 1/tanh(y₀/2)` on `R`. -/
theorem abs_rConv_le {y₀ Y Y' : ℝ} (hy₀ : 0 < y₀) (hY : InK y₀ Y) (hY' : InK y₀ Y') :
    |rConv Y Y'| ≤ 1 / tanh (y₀ / 2) := by
  have ht := tanh_half_pos hy₀
  unfold rConv
  split_ifs with h0
  · rw [abs_zero]; positivity
  · have hm := mDiv_ne_zero_of_InK hy₀ hY hY' h0
    rw [abs_inv, abs_of_neg (by linarith), one_div]
    exact inv_anti₀ ht (by linarith)

/-! ### Lifted conversion (same-sign lifts) -/

open Transport Sec8

variable {ι : Type*} [Fintype ι] {w : ι → ℝ}

/-- The symbol `a ↦ r(Y¹ a, Y² a)`. -/
def symR (Y₁ Y₂ : ι → ℝ) : ι → ℝ := fun a => rConv (Y₁ a) (Y₂ a)

/-- The symbol `a ↦ m(Y¹ a, Y² a)`. -/
def symM (Y₁ Y₂ : ι → ℝ) : ι → ℝ := fun a => mDiv (Y₁ a) (Y₂ a)

/-- The symbol `a ↦ ℓ(Y a)`. -/
def ellS (Y : ι → ℝ) : ι → ℝ := fun a => ell (Y a)

/-- **Explicit cross-lane hypothesis** (FC.8′ of lane L7 + (eq:trial)): the lifted conversion
factors have operator norms at most `Cr`, `Cm`. -/
def ConvBound (Λ : LiftSys ι w) (s : Bool) (Y₁ Y₂ : ι → ℝ) (Cr Cm : ℝ) : Prop :=
  OpLe w (Λ.Lr s (symR Y₁ Y₂)) Cr ∧ OpLe w (Λ.Lr s (symM Y₁ Y₂)) Cm

lemma cx_sub (f g : ι → ℝ) : cx (fun a => f a - g a) = cx f - cx g := by
  funext a; simp [cx]

lemma Lr_sub (Λ : LiftSys ι w) (s : Bool) (f g : ι → ℝ) :
    Λ.Lr s (fun a => f a - g a) = Λ.Lr s f - Λ.Lr s g := by
  unfold LiftSys.Lr; rw [cx_sub, Λ.map_sub]

lemma Lr_mul (Λ : LiftSys ι w) (s : Bool) (f g : ι → ℝ) :
    Λ.Lr s (fun a => f a * g a) = Λ.Lr s f ∘ₗ Λ.Lr s g := by
  unfold LiftSys.Lr
  rw [← Λ.map_mul]
  congr 1; funext a; simp [cx]

/-- **S8.33(c), identity**: `Ỹ² − Ỹ¹ = r̃ (ℓ(Ỹ²) − ℓ(Ỹ¹))` (same sign). -/
theorem lift_sub_eq_r (Λ : LiftSys ι w) (s : Bool) {y₀ : ℝ} (hy₀ : 0 < y₀) {Y₁ Y₂ : ι → ℝ}
    (h₁ : ∀ a, InK y₀ (Y₁ a)) (h₂ : ∀ a, InK y₀ (Y₂ a)) :
    Λ.Lr s Y₂ - Λ.Lr s Y₁ = Λ.Lr s (symR Y₁ Y₂) ∘ₗ (Λ.Lr s (ellS Y₂) - Λ.Lr s (ellS Y₁)) := by
  rw [← Lr_sub, ← Lr_sub, ← Lr_mul]
  congr 1
  funext a
  exact sub_eq_rConv hy₀ (h₁ a) (h₂ a)

/-- **S8.33(c), identity**: `ℓ(Ỹ²) − ℓ(Ỹ¹) = m̃ (Ỹ² − Ỹ¹)` (same sign; no range condition). -/
theorem lift_ell_sub_eq_m (Λ : LiftSys ι w) (s : Bool) (Y₁ Y₂ : ι → ℝ) :
    Λ.Lr s (ellS Y₂) - Λ.Lr s (ellS Y₁) = Λ.Lr s (symM Y₁ Y₂) ∘ₗ (Λ.Lr s Y₂ - Λ.Lr s Y₁) := by
  rw [← Lr_sub, ← Lr_sub, ← Lr_mul]
  congr 1
  funext a
  exact ell_sub_eq (Y₁ a) (Y₂ a)

/-- **S8.33(c), conversion** ("same-sign commutation places them outside the tested difference"):
for every same-sign lift `g̃`, `‖g̃ (Ỹ² − Ỹ¹) u‖ ≤ C_r ‖g̃ (ℓ(Ỹ²) − ℓ(Ỹ¹)) u‖`. -/
theorem convert_le (Λ : LiftSys ι w) (s : Bool) {y₀ : ℝ} (hy₀ : 0 < y₀) {Y₁ Y₂ : ι → ℝ}
    (h₁ : ∀ a, InK y₀ (Y₁ a)) (h₂ : ∀ a, InK y₀ (Y₂ a)) {Cr Cm : ℝ}
    (hB : ConvBound Λ s Y₁ Y₂ Cr Cm) (g : ι → ℂ) (u : ι → ℂ) :
    nrm w (Λ.L s g ((Λ.Lr s Y₂ - Λ.Lr s Y₁) u))
      ≤ Cr * nrm w (Λ.L s g ((Λ.Lr s (ellS Y₂) - Λ.Lr s (ellS Y₁)) u)) := by
  rw [lift_sub_eq_r Λ s hy₀ h₁ h₂, LinearMap.comp_apply]
  unfold LiftSys.Lr
  rw [Λ.comm_apply s g (cx (symR Y₁ Y₂))]
  exact hB.1 _

/-- **S8.33(c), converse conversion**: `‖g̃ (ℓ(Ỹ²) − ℓ(Ỹ¹)) u‖ ≤ C_m ‖g̃ (Ỹ² − Ỹ¹) u‖`. -/
theorem convert_le' (Λ : LiftSys ι w) (s : Bool) {Y₁ Y₂ : ι → ℝ} {Cr Cm : ℝ}
    (hB : ConvBound Λ s Y₁ Y₂ Cr Cm) (g : ι → ℂ) (u : ι → ℂ) :
    nrm w (Λ.L s g ((Λ.Lr s (ellS Y₂) - Λ.Lr s (ellS Y₁)) u))
      ≤ Cm * nrm w (Λ.L s g ((Λ.Lr s Y₂ - Λ.Lr s Y₁) u)) := by
  rw [lift_ell_sub_eq_m Λ s Y₁ Y₂, LinearMap.comp_apply]
  unfold LiftSys.Lr
  rw [Λ.comm_apply s g (cx (symM Y₁ Y₂))]
  exact hB.2 _

/-- The symbol bounds used by FC.8′(iv): `|r| ≤ 1/tanh(y₀/2)`, `|m| ≤ 2` on `R`. -/
theorem symbol_bounds {y₀ : ℝ} (hy₀ : 0 < y₀) {Y₁ Y₂ : ι → ℝ}
    (h₁ : ∀ a, InK y₀ (Y₁ a)) (h₂ : ∀ a, InK y₀ (Y₂ a)) (a : ι) :
    |symR Y₁ Y₂ a| ≤ 1 / tanh (y₀ / 2) ∧ |symM Y₁ Y₂ a| ≤ 2 :=
  ⟨abs_rConv_le hy₀ (h₁ a) (h₂ a), abs_mDiv_le _ _⟩

end CriticalCounting.Walks.Prop31.Join
