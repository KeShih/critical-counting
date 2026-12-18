import CriticalCounting.Walks.Prop31.Transport.Back
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Transport/WeightedPrep: preparations for (eq:weighted)

Lane L4 of the Prop 3.1 campaign (paper `critical-counting-walks.tex`, §7, Lemma 7.1):

> For `1 ≤ r ≤ 2`, `a > 0`, put `l_j = a + ‖Z_j‖` and `m_j = max(l_j, max_i l_{ji})`. …
> *Varying the weight.* Start at `s` and stop when `l_t` leaves `[l_s/2, 2l_s]`, or just before a
> step with `m_j > 4l_s`. On ordinary steps `m_j ≍ l_s`. … At a scale exit the new starting cost
> `l_t^{r−2}‖Z_t‖²` is at most `C l_s^{r−2}‖Z_t − Z_s‖²`. On an exceptional large step charge
> separately `m_j² ≲ e_j²` by bounded arity. This covers the next starting cost after weighting,
> and `D_j(Z_j)² ≲ γ² e_j²`.

Definitions: `lW` (`l`), `mW` (`m`), the segment stop predicate `stopV` (stop, scale exit, or
exceptional step relative to the segment start `v`).  Facts: real-power comparisons on ordinary
steps (`m^{r−2} ≤ 2 l_v^{r−2}`, `l_v^{r−2} ≤ 4 m^{r−2}`), the exit cost bound
`l_y^{r−2}‖Z_y‖² ≤ 4 l_v^{r−2}‖Z_y − Z_v‖²` (`exit_cost`), the exceptional-step bound
`m_y² ≤ 4d e_y²` (`exc_m_sq`), terminal-node monotonicity of `tEk`, and
`E‖Z_σ − Z_v‖² ≤ 𝒱(Z)` (`tE_incr_le_Vsup`).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option autoImplicit false

open Finset

namespace CriticalCounting.Walks.Prop31.Transport

variable {ι : Type*} [Fintype ι] {d : ℕ} [NeZero d]

lemma univ_fin_nonempty : (univ : Finset (Fin d)).Nonempty :=
  ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩, mem_univ _⟩

/-- `l(y) = a + ‖Z(y)‖`. -/
def lW (w : ι → ℝ) (Z : Word d → ι → ℂ) (a : ℝ) (y : Word d) : ℝ := a + nrm w (Z y)

/-- `m(y) = max(l(y), max_i l(y·i))`. -/
def mW (w : ι → ℝ) (Z : Word d → ι → ℂ) (a : ℝ) (y : Word d) : ℝ :=
  max (lW w Z a y) (univ.sup' univ_fin_nonempty fun i : Fin d => lW w Z a (y ++ [i]))

open Classical in
/-- The segment stop predicate started at `v`: a stop, a scale exit
(`l(y) ∉ [l(v)/2, 2l(v)]`), or an exceptional step (`m(y) > 4 l(v)`). -/
def stopV (stop : Word d → Bool) (w : ι → ℝ) (Z : Word d → ι → ℂ) (a : ℝ) (v y : Word d) :
    Bool :=
  stop y || decide (lW w Z a y < lW w Z a v / 2 ∨ 2 * lW w Z a v < lW w Z a y) ||
    decide (4 * lW w Z a v < mW w Z a y)

variable {w : ι → ℝ} {C c γ : ℝ} {stop : Word d → Bool} {R : Word d → Row d ι}
  {Z : Word d → ι → ℂ} {v : Word d} {n : ℕ} {a : ℝ}

lemma lW_pos (ha : 0 < a) (y : Word d) : 0 < lW w Z a y :=
  add_pos_of_pos_of_nonneg ha (nrm_nonneg _)

lemma nrm_le_lW (ha : 0 ≤ a) (y : Word d) : nrm w (Z y) ≤ lW w Z a y := by
  unfold lW; linarith

lemma lW_le_mW (y : Word d) : lW w Z a y ≤ mW w Z a y := le_max_left _ _

lemma lW_child_le_mW (y : Word d) (i : Fin d) : lW w Z a (y ++ [i]) ≤ mW w Z a y :=
  (le_sup' (fun i : Fin d => lW w Z a (y ++ [i])) (mem_univ i)).trans (le_max_right _ _)

lemma mW_cases (y : Word d) :
    mW w Z a y = lW w Z a y ∨ ∃ i : Fin d, mW w Z a y = lW w Z a (y ++ [i]) := by
  unfold mW
  rcases le_total (lW w Z a y) (univ.sup' univ_fin_nonempty fun i : Fin d => lW w Z a (y ++ [i]))
    with hle | hle
  · right
    obtain ⟨i, _, hi⟩ := exists_mem_eq_sup' univ_fin_nonempty fun i : Fin d => lW w Z a (y ++ [i])
    exact ⟨i, by rw [max_eq_right hle, hi]⟩
  · left; exact max_eq_left hle

lemma stop_le_stopV (y : Word d) (hs : stop y = true) : stopV stop w Z a v y = true := by
  simp [stopV, hs]

lemma stopV_false {y : Word d} (h : stopV stop w Z a v y = false) :
    stop y = false ∧ lW w Z a v / 2 ≤ lW w Z a y ∧ lW w Z a y ≤ 2 * lW w Z a v ∧
      mW w Z a y ≤ 4 * lW w Z a v := by
  simp only [stopV, Bool.or_eq_false_iff, decide_eq_false_iff_not, not_or, not_lt] at h
  exact ⟨h.1.1, h.1.2.1, h.1.2.2, h.2⟩

lemma stopV_self_ok (ha : 0 < a) :
    ¬(lW w Z a v < lW w Z a v / 2 ∨ 2 * lW w Z a v < lW w Z a v) := by
  have := lW_pos (w := w) (Z := Z) ha v
  intro h; rcases h with h | h <;> linarith

/-! ### Real powers -/

section rpow
variable {r : ℝ}

lemma rpow_half_le {l : ℝ} (hl : 0 < l) (hr1 : 1 ≤ r) :
    (l / 2) ^ (r - 2) ≤ 2 * l ^ (r - 2) := by
  rw [div_eq_mul_inv, Real.mul_rpow hl.le (by norm_num)]
  have : (2 : ℝ)⁻¹ ^ (r - 2) ≤ (2 : ℝ)⁻¹ ^ (-1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
  rw [Real.rpow_neg_one, inv_inv] at this
  have hp := Real.rpow_pos_of_pos hl (r - 2)
  nlinarith

lemma rpow_four_ge {l : ℝ} (hl : 0 < l) (hr1 : 1 ≤ r) :
    l ^ (r - 2) ≤ 4 * (4 * l) ^ (r - 2) := by
  rw [Real.mul_rpow (by norm_num) hl.le]
  have : (4 : ℝ) ^ (-1 : ℝ) ≤ (4 : ℝ) ^ (r - 2) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  rw [Real.rpow_neg_one] at this
  have hp := Real.rpow_pos_of_pos hl (r - 2)
  nlinarith

lemma rpow_anti {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hr2 : r ≤ 2) :
    y ^ (r - 2) ≤ x ^ (r - 2) :=
  Real.rpow_le_rpow_of_nonpos hx hxy (by linarith)

lemma rpow_mul_sq {l : ℝ} (hl : 0 < l) : l ^ (r - 2) * l ^ 2 = l ^ r := by
  rw [← Real.rpow_natCast, ← Real.rpow_add hl]; norm_num

/-- `l^{r−2} x² ≤ x^r` for `0 ≤ x ≤ l`. -/
lemma rpow_cost_le {l x : ℝ} (hl : 0 < l) (hx : 0 ≤ x) (hxl : x ≤ l) (hr1 : 1 ≤ r)
    (hr2 : r ≤ 2) : l ^ (r - 2) * x ^ 2 ≤ x ^ r := by
  rcases hx.lt_or_eq with hx | hx
  · calc l ^ (r - 2) * x ^ 2 ≤ x ^ (r - 2) * x ^ 2 :=
          mul_le_mul_of_nonneg_right (rpow_anti hx hxl hr2) (sq_nonneg _)
      _ = x ^ r := rpow_mul_sq hx
  · subst hx; rw [Real.zero_rpow (by linarith)]; simp

/-- `l^{r−2} x² ≤ l^r` for `0 ≤ x ≤ l`. -/
lemma rpow_cost_le' {l x : ℝ} (hl : 0 < l) (hx : 0 ≤ x) (hxl : x ≤ l) :
    l ^ (r - 2) * x ^ 2 ≤ l ^ r := by
  calc l ^ (r - 2) * x ^ 2 ≤ l ^ (r - 2) * l ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxl 2) (Real.rpow_nonneg hl.le _)
    _ = l ^ r := rpow_mul_sq hl

end rpow

/-! ### Exits and exceptional steps -/

lemma nrm_sub_ge (hw : ∀ x, 0 ≤ w x) (p q : ι → ℂ) : nrm w p - nrm w q ≤ nrm w (p - q) := by
  have := nrm_add_le hw (p - q) q
  rw [sub_add_cancel] at this; linarith

/-- The starting cost at a scale exit. -/
lemma exit_cost (hw : ∀ x, 0 ≤ w x) (ha : 0 < a) {r : ℝ} (hr1 : 1 ≤ r) (hr2 : r ≤ 2)
    {y : Word d} (hexit : lW w Z a y < lW w Z a v / 2 ∨ 2 * lW w Z a v < lW w Z a y) :
    lW w Z a y ^ (r - 2) * nsq w (Z y) ≤ 4 * lW w Z a v ^ (r - 2) * nsq w (Z y - Z v) := by
  have hly := lW_pos (w := w) (Z := Z) ha y
  have hlv := lW_pos (w := w) (Z := Z) ha v
  have hsub1 := nrm_sub_ge hw (Z y) (Z v)
  have hsub2 := nrm_sub_ge hw (Z v) (Z y)
  have hsym : nrm w (Z v - Z y) = nrm w (Z y - Z v) := by
    unfold nrm; rw [← neg_sub, nsq_neg]
  rw [hsym] at hsub2
  have hn0 := nrm_nonneg (w := w) (Z y - Z v)
  have hy0 := nrm_nonneg (w := w) (Z y)
  have hv0 := nrm_nonneg (w := w) (Z v)
  rw [← nrm_sq hw (Z y), ← nrm_sq hw (Z y - Z v)]
  have hpv := Real.rpow_pos_of_pos hlv (r - 2)
  rcases hexit with hlt | hgt
  · -- `l_y < l_v / 2`: `l_y^{r−2}‖Z_y‖² ≤ ‖Z_y‖^r ≤ l_v^r ≤ 4 l_v^{r−2}‖Z_y − Z_v‖²`
    have h1 : lW w Z a y ^ (r - 2) * nrm w (Z y) ^ 2 ≤ nrm w (Z y) ^ r :=
      rpow_cost_le hly hy0 (nrm_le_lW ha.le y) hr1 hr2
    have h2 : nrm w (Z y) ^ r ≤ lW w Z a v ^ r :=
      Real.rpow_le_rpow hy0 (by unfold lW at hlt ⊢; linarith) (by linarith)
    have h3 : lW w Z a v ≤ 2 * nrm w (Z y - Z v) := by unfold lW at hlt ⊢; linarith
    have h4 : lW w Z a v ^ 2 ≤ 4 * nrm w (Z y - Z v) ^ 2 := by nlinarith
    rw [← rpow_mul_sq hlv] at h2
    nlinarith [mul_le_mul_of_nonneg_left h4 hpv.le]
  · -- `l_y > 2 l_v`
    have h1 : lW w Z a y ^ (r - 2) ≤ lW w Z a v ^ (r - 2) := rpow_anti hlv (by linarith) hr2
    have h2 : nrm w (Z y) ≤ 2 * nrm w (Z y - Z v) := by unfold lW at hgt; linarith
    have h3 : nrm w (Z y) ^ 2 ≤ 4 * nrm w (Z y - Z v) ^ 2 := by nlinarith
    have hpy := Real.rpow_pos_of_pos hly (r - 2)
    calc lW w Z a y ^ (r - 2) * nrm w (Z y) ^ 2 ≤ lW w Z a v ^ (r - 2) * nrm w (Z y) ^ 2 :=
          mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
      _ ≤ lW w Z a v ^ (r - 2) * (4 * nrm w (Z y - Z v) ^ 2) :=
          mul_le_mul_of_nonneg_left h3 hpv.le
      _ = _ := by ring

/-- At an exceptional step, `m² ≤ 4d e²`. -/
lemma exc_m_sq (hw : ∀ x, 0 ≤ w x) (ha : 0 < a) {y : Word d}
    (hly : lW w Z a y ≤ 2 * lW w Z a v) (hm : 4 * lW w Z a v < mW w Z a y) :
    mW w Z a y ^ 2 ≤ 4 * d * eSqN w R Z y := by
  have hlv := lW_pos (w := w) (Z := Z) ha v
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  rcases mW_cases (w := w) (Z := Z) (a := a) y with he | ⟨i, hi⟩
  · linarith
  · have hsub := nrm_sub_ge hw (Z (y ++ [i])) (Z y)
    have h0 : mW w Z a y - lW w Z a y ≤ nrm w (Z (y ++ [i]) - Z y) := by
      unfold lW at hi ⊢; linarith
    have h1 : mW w Z a y ≤ 2 * nrm w (Z (y ++ [i]) - Z y) := by linarith
    have hm0 : 0 ≤ mW w Z a y := by linarith
    have h2 : mW w Z a y ^ 2 ≤ 4 * nsq w (Z (y ++ [i]) - Z y) := by
      rw [← nrm_sq hw]; nlinarith
    have h3 : nsq w (Z (y ++ [i]) - Z y) ≤ ∑ j, nsq w (Z (y ++ [j]) - Z y) :=
      single_le_sum (f := fun j => nsq w (Z (y ++ [j]) - Z y)) (fun j _ => nsq_nonneg hw _)
        (mem_univ i)
    have h4 : (∑ j, nsq w (Z (y ++ [j]) - Z y)) ≤ d * eSqN w R Z y := by
      unfold eSqN eSq
      have := nsq_nonneg hw (dg (R y).B (Z y))
      rw [mul_add, mul_div_cancel₀ _ hd.ne']
      nlinarith
    nlinarith

/-! ### Terminal expectations with fuel -/

lemma tEk_mono_term (s : Word d → Bool) {g g' : Word d → ℕ → ℝ} {v : Word d} {n : ℕ}
    (h : ∀ x : Word d, x.length ≤ n → (x.length = n ∨ s (v ++ x) = true) →
      g (v ++ x) (n - x.length) ≤ g' (v ++ x) (n - x.length)) :
    tEk s g v n ≤ tEk s g' v n := by
  induction n generalizing v with
  | zero => simp only [tEk]; simpa using h [] le_rfl (Or.inl rfl)
  | succ n ih =>
    simp only [tEk]; split_ifs with hs
    · simpa using h [] (Nat.zero_le _) (Or.inr (by simpa using hs))
    · gcongr with i
      refine ih fun x hx ht => ?_
      have := h ([i] ++ x) (by simp; omega) (by
        rcases ht with ht | ht
        · left; simp; omega
        · right; simpa using ht)
      simpa using this

lemma tEk_mul_left (s : Word d → Bool) (b : ℝ) (g : Word d → ℕ → ℝ) (v : Word d) (n : ℕ) :
    tEk s (fun y k => b * g y k) v n = b * tEk s g v n := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    simp only [tEk]; split_ifs
    · rfl
    · simp only [ih, ← mul_sum, mul_div_assoc]

lemma tEk_eq_tE (s : Word d → Bool) (g : Word d → ℝ) (v : Word d) (n : ℕ) :
    tEk s (fun y _ => g y) v n = tE s g v n := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    simp only [tEk, tE]; split_ifs
    · rfl
    · simp only [ih]

/-! ### The increment over the whole tree -/

/-- The trivial partition `(0, n, n, …)`. -/
def trivPart (n : ℕ) : Part n :=
  ⟨fun l => if l = 0 then 0 else n, fun a b hab => by
    simp only; split_ifs <;> omega, by simp, by simp only; split_ifs <;> omega⟩

lemma tE_incr_le_Vsup (hw : ∀ x, 0 ≤ w x) :
    tE stop (fun y => nsq w (Z y - Z v)) v n ≤ Vsup w stop v n (Zp Z) := by
  refine le_trans (le_of_eq ?_) (le_Vsup hw (Zp Z) (trivPart n))
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; simp [Vsum, tE, nsq_zero]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [Vsum, trivPart]
    rw [Finset.sum_range_succ']
    have hz : ∀ l ∈ range m, tE stop (fun ω => nsq w
        (pv v (Zp Z) (if l + 1 + 1 = 0 then 0 else m + 1) ω -
          pv v (Zp Z) (if l + 1 = 0 then 0 else m + 1) ω)) v (m + 1) = 0 := by
      intro l _
      simp only [Nat.add_one_ne_zero, if_false, sub_self, nsq_zero]
      have := tE_mul_left stop 0 (fun _ => (0 : ℝ)) v (m + 1); simpa using this
    rw [sum_eq_zero hz, zero_add]
    refine tE_congr stop fun x hx _ => ?_
    simp only [pv, Zp, cut, Nat.add_one_ne_zero, if_false, if_true, add_zero]
    rw [List.take_of_length_le (by simp; omega), List.take_left' rfl]

end CriticalCounting.Walks.Prop31.Transport
