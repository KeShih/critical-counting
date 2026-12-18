import CriticalCounting.Walks.Prop31.Moment.PowerGap
import CriticalCounting.Walks.Prop31.Transport.Local
import Mathlib.Data.Real.ConjExponents

/-!
# Moment/HolderRow: the Hölder–Minkowski row bound (B4.1.9)

Lane L10 of the Prop 3.1 campaign. Paper (`critical-counting-walks.tex`, §9.1, tex 738):

> Otherwise (eq:highmoment), pointwise Hölder and Minkowski give `‖(1−Π) Z'‖ ≤ N_{q_1}` for
> `Z' = E_i K_i Z_i`.

Here `Π` is the diagonal indicator (`Π(ω) ∈ {0,1}`) of the rows outside the small box, and
(eq:highmoment) is used only in the form `E_i K_i(ω)^{P_1} ≤ 1` wherever `Π(ω) = 0` (this covers
the blocked rows `J = 1`, where `K = 0`; review R-B4a item 6).
The Hilbert space is L4's weighted `ℓ²` on `ι → ℂ` (`nsq`, `nrm`, diagonal `dg`, slot average
`vavg`), which covers `ℋ_s`.

Main statements:
* `holder_pt` (pointwise Hölder): `E_i k_i a_i ≤ (E_i a_i^{q_1})^{1/q_1}` if `E_i k_i^{P_1} ≤ 1`;
* `mink_weighted` (Minkowski in `L^{2/q}(w)`):
  `Σ_ω w_ω (E_i a_i(ω)^q)^{2/q} ≤ (E_i (Σ_ω w_ω a_i(ω)²)^{q/2})^{2/q}` for `0 < q ≤ 2`;
* **`holder_row`** (B4.1.9): `‖(1 − Π) E_i K_i Z_i‖² ≤ N_{q_1}(‖Z_·‖)²`.

No deviation from the blueprint.
-/

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Finset Real
open CriticalCounting.Walks.Prop31.Transport

namespace CriticalCounting.Walks.Prop31.Moment

variable {d : ℕ} [NeZero d]

lemma q1P_holder {P1 : ℕ} (hP : 2 ≤ P1) : (P1 : ℝ).HolderConjugate (q1P P1) :=
  Real.HolderConjugate.conjExponent (by exact_mod_cast (by omega : 1 < P1))

lemma q1P_pos {P1 : ℕ} (hP : 2 ≤ P1) : 0 < q1P P1 := (q1P_holder hP).symm.pos

lemma q1P_le_two {P1 : ℕ} (hP : 2 ≤ P1) : q1P P1 ≤ 2 := by
  have h2 : (2 : ℝ) ≤ P1 := by exact_mod_cast hP
  unfold q1P
  rw [div_le_iff₀ (by linarith)]; linarith

/-- Pointwise Hölder: `E_i k_i a_i ≤ (E_i a_i^{q_1})^{1/q_1}` when `E_i k_i^{P_1} ≤ 1`. -/
lemma holder_pt {P1 : ℕ} (hP : 2 ≤ P1) (k a : Fin d → ℝ) (hk : ∀ i, 0 ≤ k i)
    (ha : ∀ i, 0 ≤ a i) (hm : (∑ i, k i ^ P1) / d ≤ 1) :
    (∑ i, k i * a i) / d ≤ ((∑ i, a i ^ q1P P1) / d) ^ (1 / q1P P1) := by
  have hd := d_pos (d := d)
  have hpq := q1P_holder hP
  set q := q1P P1
  have hH := Real.inner_le_Lp_mul_Lq_of_nonneg univ hpq (fun i _ => hk i) (fun i _ => ha i)
  have e1 : ∑ i, k i ^ (P1 : ℝ) = ∑ i, k i ^ P1 := sum_congr rfl fun i _ => rpow_natCast _ _
  rw [e1] at hH
  have hK : (∑ i, k i ^ P1) ^ (1 / (P1 : ℝ)) ≤ (d : ℝ) ^ (1 / (P1 : ℝ)) :=
    rpow_le_rpow (sum_nonneg fun i _ => pow_nonneg (hk i) _) (by rwa [div_le_one hd] at hm)
      (by positivity)
  have hA0 : 0 ≤ (∑ i, a i ^ q) / d := div_nonneg (sum_nonneg fun i _ => rpow_nonneg (ha i) q) hd.le
  have eA : (∑ i, a i ^ q) ^ (1 / q) = (d : ℝ) ^ (1 / q) * ((∑ i, a i ^ q) / d) ^ (1 / q) := by
    rw [← mul_rpow hd.le hA0]; congr 1; field_simp
  have ed : (d : ℝ) ^ (1 / (P1 : ℝ)) * (d : ℝ) ^ (1 / q) = d := by
    rw [← rpow_add hd, one_div, one_div, hpq.inv_add_inv_eq_one, rpow_one]
  have hB0 : 0 ≤ (∑ i, a i ^ q) ^ (1 / q) :=
    rpow_nonneg (sum_nonneg fun i _ => rpow_nonneg (ha i) q) _
  have h2 : ∑ i, k i * a i ≤ (d : ℝ) ^ (1 / (P1 : ℝ)) * (∑ i, a i ^ q) ^ (1 / q) :=
    hH.trans (mul_le_mul_of_nonneg_right hK hB0)
  rw [eA, ← mul_assoc, ed] at h2
  rw [div_le_iff₀ hd]; linarith

/-- Minkowski in `L^{2/q}(w)`: `Σ_ω w_ω (E_i a_i(ω)^q)^{2/q} ≤ (E_i ‖a_i‖_{L²(w)}^q)^{2/q}`. -/
theorem mink_weighted {ι : Type*} [Fintype ι] (w : ι → ℝ) (hw : ∀ x, 0 ≤ w x)
    (a : Fin d → ι → ℝ) (ha : ∀ i x, 0 ≤ a i x) {q : ℝ} (hq0 : 0 < q) (hq2 : q ≤ 2) :
    ∑ x, w x * (((∑ i, a i x ^ q) / d) ^ (1 / q)) ^ 2 ≤
      (((∑ i, (∑ x, w x * a i x ^ 2) ^ (q / 2)) / d) ^ (1 / q)) ^ 2 := by
  have hd := d_pos (d := d)
  set p := 2 / q with hp
  have hp1 : 1 ≤ p := by rw [hp, le_div_iff₀ hq0]; linarith
  have hp0 : 0 < p := by linarith
  set f : Fin d → ι → ℝ := fun i x => w x ^ (1 / p) * (a i x ^ q / d) with hf
  have hf0 : ∀ i x, 0 ≤ f i x := fun i x =>
    mul_nonneg (rpow_nonneg (hw x) _) (div_nonneg (rpow_nonneg (ha i x) q) hd.le)
  have hM := mink_sum univ univ f hf0 hp1
  have hL : ∀ x, w x * (((∑ i, a i x ^ q) / d) ^ (1 / q)) ^ 2 = (∑ i, f i x) ^ p := by
    intro x
    have hS : 0 ≤ (∑ i, a i x ^ q) / d :=
      div_nonneg (sum_nonneg fun i _ => rpow_nonneg (ha i x) q) hd.le
    have e1 : ∑ i, f i x = w x ^ (1 / p) * ((∑ i, a i x ^ q) / d) := by
      simp only [hf]; rw [← mul_sum, sum_div]
    rw [e1, mul_rpow (rpow_nonneg (hw x) _) hS, ← rpow_mul (hw x), one_div_mul_cancel hp0.ne',
      rpow_one]
    congr 1
    rw [← rpow_natCast, ← rpow_mul hS]; congr 1; rw [hp]; push_cast; ring
  have hN0 : ∀ i, 0 ≤ ∑ x, w x * a i x ^ 2 := fun i =>
    sum_nonneg fun x _ => mul_nonneg (hw x) (sq_nonneg _)
  have hR : ∀ i, (∑ x, f i x ^ p) ^ (1 / p) = (∑ x, w x * a i x ^ 2) ^ (q / 2) / d := by
    intro i
    have e2 : ∀ x, f i x ^ p = w x * a i x ^ 2 / d ^ p := by
      intro x
      simp only [hf]
      rw [mul_rpow (rpow_nonneg (hw x) _) (div_nonneg (rpow_nonneg (ha i x) q) hd.le),
        ← rpow_mul (hw x), one_div_mul_cancel hp0.ne', rpow_one,
        div_rpow (rpow_nonneg (ha i x) q) hd.le, ← rpow_mul (ha i x)]
      have : q * p = 2 := by rw [hp]; field_simp
      rw [this, rpow_two]; ring
    simp_rw [e2]
    rw [← sum_div, div_rpow (hN0 i) (rpow_nonneg hd.le p), ← rpow_mul hd.le,
      mul_one_div_cancel hp0.ne', rpow_one]
    congr 2; rw [hp]; field_simp
  simp_rw [hR] at hM
  rw [← sum_div] at hM
  set B := (∑ i, (∑ x, w x * a i x ^ 2) ^ (q / 2)) / d with hB
  have hB0 : 0 ≤ B := div_nonneg (sum_nonneg fun i _ => rpow_nonneg (hN0 i) _) hd.le
  set X := ∑ x, (∑ i, f i x) ^ p with hX
  have hX0 : 0 ≤ X := sum_nonneg fun x _ => rpow_nonneg (sum_nonneg fun i _ => hf0 i x) p
  have hXB : X ≤ B ^ p := by
    calc X = (X ^ (1 / p)) ^ p := by rw [← rpow_mul hX0, one_div_mul_cancel hp0.ne', rpow_one]
      _ ≤ B ^ p := rpow_le_rpow (rpow_nonneg hX0 _) hM hp0.le
  have eR : (B ^ (1 / q)) ^ 2 = B ^ p := by
    rw [← rpow_natCast, ← rpow_mul hB0]; congr 1; rw [hp]; push_cast; ring
  rw [eR]
  calc ∑ x, w x * (((∑ i, a i x ^ q) / d) ^ (1 / q)) ^ 2 = X := by
        rw [hX]; exact sum_congr rfl fun x _ => hL x
    _ ≤ B ^ p := hXB

lemma vavg_apply {ι : Type*} [Fintype ι] (u : Fin d → ι → ℂ) (x : ι) :
    vavg u x = (d : ℂ)⁻¹ * ∑ i, u i x := by
  simp [vavg, Finset.sum_apply]

lemma norm_vavg_dg_le {ι : Type*} [Fintype ι] (K : Fin d → ι → ℝ) (hK : ∀ i x, 0 ≤ K i x)
    (zc : Fin d → ι → ℂ) (x : ι) :
    ‖vavg (fun i => dg (K i) (zc i)) x‖ ≤ (∑ i, K i x * ‖zc i x‖) / d := by
  have hd := d_pos (d := d)
  rw [vavg_apply, norm_mul, norm_inv, Complex.norm_natCast, inv_mul_eq_div]
  refine div_le_div_of_nonneg_right ((norm_sum_le _ _).trans (le_of_eq ?_)) hd.le
  refine sum_congr rfl fun i _ => ?_
  rw [dg_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hK i x)]

/-- **(B4.1.9)** `‖(1 − Π) Z'‖² ≤ N_{q_1}²`, `Z' = E_i K_i Z_i`, `N_{q_1} = (E_i ‖Z_i‖^{q_1})^{1/q_1}`,
given `E_i K_i^{P_1} ≤ 1` wherever `Π = 0` (and `Π ∈ {0,1}`). -/
theorem holder_row {ι : Type*} [Fintype ι] {w : ι → ℝ} (hw : ∀ x, 0 ≤ w x) {P1 : ℕ}
    (hP : 2 ≤ P1) (K : Fin d → ι → ℝ) (hK : ∀ i x, 0 ≤ K i x) (Pi : ι → ℝ)
    (hPi : ∀ x, Pi x = 0 ∨ Pi x = 1) (hm : ∀ x, Pi x = 0 → (∑ i, K i x ^ P1) / d ≤ 1)
    (zc : Fin d → ι → ℂ) :
    nsq w (dg (fun x => 1 - Pi x) (vavg fun i => dg (K i) (zc i))) ≤
      pm (q1P P1) (fun i => nrm w (zc i)) ^ 2 := by
  set q := q1P P1
  have hq0 : 0 < q := q1P_pos hP
  have hq2 : q ≤ 2 := q1P_le_two hP
  set g : ι → ℝ := fun x => ((∑ i, ‖zc i x‖ ^ q) / d) ^ (1 / q) with hg
  have hpt : ∀ x, w x * ‖dg (fun x => 1 - Pi x) (vavg fun i => dg (K i) (zc i)) x‖ ^ 2 ≤
      w x * g x ^ 2 := by
    intro x
    refine mul_le_mul_of_nonneg_left ?_ (hw x)
    rw [dg_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    rcases hPi x with h0 | h1
    · rw [h0, sub_zero, abs_one, one_mul]
      have h1 := norm_vavg_dg_le K hK zc x
      have h2 := holder_pt hP (fun i => K i x) (fun i => ‖zc i x‖) (fun i => hK i x)
        (fun i => norm_nonneg _) (hm x h0)
      exact pow_le_pow_left₀ (norm_nonneg _) (h1.trans h2) 2
    · rw [h1, sub_self, abs_zero, zero_mul]; exact le_trans (by norm_num) (sq_nonneg (g x))
  have hsum : nsq w (dg (fun x => 1 - Pi x) (vavg fun i => dg (K i) (zc i))) ≤
      ∑ x, w x * g x ^ 2 := sum_le_sum fun x _ => hpt x
  refine hsum.trans ?_
  have hMk := mink_weighted w hw (fun i x => ‖zc i x‖) (fun i x => norm_nonneg _) hq0 hq2
  have e : ∀ i, (∑ x, w x * ‖zc i x‖ ^ 2) ^ (q / 2) = nrm w (zc i) ^ q := by
    intro i
    have hn : ∑ x, w x * ‖zc i x‖ ^ 2 = nrm w (zc i) ^ 2 := (nrm_sq hw _).symm
    rw [hn, ← rpow_natCast, ← rpow_mul (nrm_nonneg _)]; congr 1; push_cast; ring
  simp_rw [e] at hMk
  exact hMk

end CriticalCounting.Walks.Prop31.Moment
