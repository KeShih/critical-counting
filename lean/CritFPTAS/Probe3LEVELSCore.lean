import CritFPTAS.snprobN_n9p_check
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Probe round 3, track LEVELS: the abstract per-level bookkeeping of `levels.md` §§2.1, 3.1, 5

Written 2026-12-23 by the probe-3 LEVELS Lean formalizer (AI work, not a human check).
Outside the root: imported by nothing in `CritFPTAS.lean`.

Sources: `proof/levels.md` (sha256 prefix dc57d575), derivations
`reports/simplify/probe3/LEVELS-derivation-A.md` and `-B.md`.

## Contents (all proved; the hypotheses of each theorem are the named informal steps cited in its
docstring)

* `ind` (a real indicator), `capH` (the cap `C(1 + a)` of (N4) in `ℕ∞`).
* (N5) counts: `n5_exp_of_poly` (the source form `C(1+h)^k d^{2h+1} Z` implies the exponential
  form `C' e^{(2 log d + ε)h} Z` used below), `cap_count` (pivot counts of `{C(1+a) ≤ r}` at rate
  `b/C`), `cap_count_scaled` (the same for `{M₀ C(1+a) < r}` at rate `b/(M₀C)`), `rows_le_mult`
  (row sums from pivot sums with bounded multiplicity per pivot).
* (N9) inputs: `hnorm_mono` (the bilinear norm bound passes to subsets), `hnorm_weight` (weights
  `w_i ≤ W u_i` cost `W²`), `n9w` (the weighted (N9w)/(N9′) lemma from `SCProb.tilt_core`, with
  row-dependent errors), `n9w_rec` (its record version from `SCProb.tilt_core_rec`), and the three
  weight instances `wt_n9`, `wt_n9p`, `wt_u5`.
* `absorb_g` (the `e^{Cg}` factor is absorbed by `r ≥ M(1+g)` once `M κ₀ ≥ 2C`).
* `bk_level_sum` (Lemma BK: a per-level bound summed over rows, for every law, gives the
  exponential moment of the per-row level-weighted score).
* `n16_telescope` ((N16)), `n17_row_cs` (the weighted Cauchy–Schwarz in `r` of (N17)'s proof).
* `window_weight_sum` (U-m: per-window bounds that are uniform in `m` sum against `e^{-b₀m}` with
  `m + c` offsets to a bound free of the number of windows).
* `schur_bilinear` (the Schur test: row and column sums bound the bilinear form), helpers
  `geom_partial_le`, `triple_swap`, `exp_level`, `tele_from`, `rhoCap`, `rhoCap_le`, `rhoCap_le_iff`.

Reused (exact names): `CritFPTAS.SCProb.tilt_core`, `tilt_core_rec`, `hbRes`, `flipAt`, `sqSum`
(`SCProbTilt`); `CritFPTAS.SCProb.kl`, `entR`, `tilt`, `kl_tilt_eq`, `kl_nonneg_of_le`, `dv_gibbs`
(`SCProbDV`); Mathlib `Real.pow_div_factorial_le_exp`, `geom_sum_eq`,
`hasSum_coe_mul_geometric_of_norm_lt_one`, `sum_le_hasSum`, `Finset.sum_mul_sq_le_sq_mul_sq`,
`Real.exp_nat_mul`, `ENat.recTopCoe`.  Negative search: no per-level/BK bookkeeping lemma exists in
`CritFPTAS` (grep of `levels`, `N15`, `kappa`, `bk_` over the root and the round-1/2 probe cores).

No `sorry`, `admit`, `native_decide`, `axiom`, `opaque`, `implemented_by`, `extern`, `unsafe`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset Real
open Classical

namespace CritFPTAS.Probe3LEVELS

/-! ## Indicators and caps -/

/-- Real indicator of a proposition. -/
def ind (p : Prop) : ℝ := if p then 1 else 0

theorem ind_nonneg (p : Prop) : 0 ≤ ind p := by unfold ind; split_ifs <;> norm_num

theorem ind_le_one (p : Prop) : ind p ≤ 1 := by unfold ind; split_ifs <;> norm_num

theorem ind_sq (p : Prop) : ind p ^ 2 = ind p := by unfold ind; split_ifs <;> norm_num

theorem ind_mono {p q : Prop} (h : p → q) : ind p ≤ ind q := by
  by_cases hp : p
  · simp [ind, hp, h hp]
  · simp only [ind, hp, if_false]; split_ifs <;> norm_num

theorem ind_and (p q : Prop) : ind (p ∧ q) = ind p * ind q := by
  unfold ind; by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

theorem ind_true {p : Prop} (h : p) : ind p = 1 := by simp [ind, h]

theorem ind_false {p : Prop} (h : ¬ p) : ind p = 0 := by simp [ind, h]

/-- The cap `C(1 + a)` of (N4) (`levels.md:50`): `H_i = C₋(1 + a⁻_i)`, `F_i = C₊(1 + a⁺_i)`, with
`a = ∞` (the source's default) giving `∞`. -/
def capH (C : ℕ) (a : ℕ∞) : ℕ∞ := (C : ℕ∞) * (1 + a)

/-- `C(1 + a) ≤ r` forces `a ≤ ⌊r/C⌋` (for `C ≥ 1`). -/
theorem cap_le_imp {C : ℕ} (hC : 0 < C) {a : ℕ∞} {r : ℕ} (h : capH C a ≤ (r : ℕ∞)) :
    a ≤ ((r / C : ℕ) : ℕ∞) := by
  unfold capH at h
  induction a using ENat.recTopCoe with
  | top =>
    exfalso
    have hC' : (C : ℕ∞) ≠ 0 := by exact_mod_cast hC.ne'
    rw [add_top, ENat.mul_top hC'] at h
    exact absurd h (by simp)
  | coe n =>
    have h' : C * (1 + n) ≤ r := by exact_mod_cast h
    have : n ≤ r / C := (Nat.le_div_iff_mul_le hC).2 (by nlinarith)
    exact_mod_cast this

/-- `M₀ · C(1 + a) < r` forces `a ≤ ⌊r/(M₀C)⌋` (for `M₀, C ≥ 1`). -/
theorem cap_lt_scaled_imp {C M : ℕ} (hC : 0 < C) (hM : 0 < M) {a : ℕ∞} {r : ℕ}
    (h : (M : ℕ∞) * capH C a < (r : ℕ∞)) : a ≤ ((r / (M * C) : ℕ) : ℕ∞) := by
  unfold capH at h
  induction a using ENat.recTopCoe with
  | top =>
    exfalso
    have hC' : (C : ℕ∞) ≠ 0 := by exact_mod_cast hC.ne'
    have hM' : (M : ℕ∞) ≠ 0 := by exact_mod_cast hM.ne'
    rw [add_top, ENat.mul_top hC', ENat.mul_top hM'] at h
    exact absurd h (by simp)
  | coe n =>
    have h' : M * (C * (1 + n)) < r := by exact_mod_cast h
    have : n ≤ r / (M * C) := (Nat.le_div_iff_mul_le (Nat.mul_pos hM hC)).2 (by nlinarith)
    exact_mod_cast this

/-! ## (N5): from the source form to the exponential form, and pivot counts of caps -/

/-- **(N5), exponential form.** The source count (`levels.md:55`, sharpened by both derivations to
`#{i : a_i^± ≤ h} ≤ C(1+h)^k d^{2h+1} Z`) implies `≤ C' e^{(2 log d + ε)h} Z` for every `ε > 0`,
with `C' = C d k! e^ε / ε^k`. With `ε = log d` this is the rate `3 log d` behind
`b_± = 3 log d / C_±` (`levels.md:235`). -/
theorem n5_exp_of_poly {N : ℕ → ℝ} {C d Zc ε : ℝ} {k : ℕ} (hC : 0 ≤ C) (hd : 1 ≤ d)
    (hZ : 0 ≤ Zc) (hε : 0 < ε)
    (hN5 : ∀ h : ℕ, N h ≤ C * (1 + (h : ℝ)) ^ k * d ^ (2 * h + 1) * Zc) :
    ∀ h : ℕ, N h ≤ (C * d * k.factorial * Real.exp ε / ε ^ k) *
      Real.exp ((2 * Real.log d + ε) * h) * Zc := by
  intro h
  have hd0 : 0 < d := by linarith
  have hpoly : (1 + (h : ℝ)) ^ k ≤ k.factorial * Real.exp ε / ε ^ k * Real.exp (ε * h) := by
    have hx : 0 ≤ ε * (1 + (h : ℝ)) := by positivity
    have h1 := Real.pow_div_factorial_le_exp (ε * (1 + (h : ℝ))) hx k
    have hf : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
    rw [div_le_iff₀ hf, mul_pow] at h1
    have he : Real.exp (ε * (1 + (h : ℝ))) = Real.exp ε * Real.exp (ε * h) := by
      rw [← Real.exp_add]; ring_nf
    rw [he] at h1
    have hεk : 0 < ε ^ k := pow_pos hε k
    rw [div_mul_eq_mul_div, le_div_iff₀ hεk]
    nlinarith [Real.exp_pos ε, Real.exp_pos (ε * h)]
  have hdpow : d ^ (2 * h + 1) = d * Real.exp ((2 * Real.log d) * h) := by
    rw [pow_succ, mul_comm]
    congr 1
    rw [show (2 * Real.log d) * (h : ℝ) = ((2 * h : ℕ) : ℝ) * Real.log d by push_cast; ring,
      Real.exp_nat_mul, Real.exp_log hd0]
  calc N h ≤ C * (1 + (h : ℝ)) ^ k * d ^ (2 * h + 1) * Zc := hN5 h
    _ ≤ C * (k.factorial * Real.exp ε / ε ^ k * Real.exp (ε * h)) *
          (d * Real.exp ((2 * Real.log d) * h)) * Zc := by
        rw [hdpow]
        gcongr
    _ = (C * d * k.factorial * Real.exp ε / ε ^ k) *
          (Real.exp ((2 * Real.log d) * h) * Real.exp (ε * h)) * Zc := by ring
    _ = _ := by rw [← Real.exp_add]; ring_nf

/-- **Pivot count of a cap** (`levels.md:235`, "By (N5), at most C e^{b_- r}Z rows have H_i ≤ r"):
the (N5) count `#{p : a_p ≤ h} ≤ C₅ e^{b₅h} Z` gives `#{p : C(1+a_p) ≤ r} ≤ C₅ e^{(b₅/C) r} Z`. -/
theorem cap_count {P : Type*} [Fintype P] (a : P → ℕ∞) {C : ℕ} (hC : 0 < C) {C5 b5 Zc : ℝ}
    (hC5 : 0 ≤ C5) (hb5 : 0 ≤ b5) (hZ : 0 ≤ Zc)
    (hN5 : ∀ h : ℕ, ∑ p, ind (a p ≤ (h : ℕ∞)) ≤ C5 * Real.exp (b5 * h) * Zc) (r : ℕ) :
    ∑ p, ind (capH C (a p) ≤ (r : ℕ∞)) ≤ C5 * Real.exp (b5 / C * r) * Zc := by
  calc ∑ p, ind (capH C (a p) ≤ (r : ℕ∞))
      ≤ ∑ p, ind (a p ≤ ((r / C : ℕ) : ℕ∞)) :=
        sum_le_sum fun p _ => ind_mono (cap_le_imp hC)
    _ ≤ C5 * Real.exp (b5 * ((r / C : ℕ) : ℝ)) * Zc := hN5 _
    _ ≤ C5 * Real.exp (b5 / C * r) * Zc := by
        have h1 : ((r / C : ℕ) : ℝ) ≤ (r : ℝ) / C := Nat.cast_div_le
        have h2 : b5 * ((r / C : ℕ) : ℝ) ≤ b5 / C * r :=
          calc b5 * ((r / C : ℕ) : ℝ) ≤ b5 * ((r : ℝ) / C) := mul_le_mul_of_nonneg_left h1 hb5
            _ = b5 / C * r := by ring
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h2) hC5) hZ

/-- **Pivot count of a scaled cap** (`levels.md:238`, "the deterministic candidate set H_i < r/M₀
… cost at most Ce^{b_- r/M₀ − 2δr}Z"): `#{p : M₀C(1+a_p) < r} ≤ C₅ e^{(b₅/(M₀C)) r} Z`. -/
theorem cap_count_scaled {P : Type*} [Fintype P] (a : P → ℕ∞) {C M : ℕ} (hC : 0 < C)
    (hM : 0 < M) {C5 b5 Zc : ℝ} (hC5 : 0 ≤ C5) (hb5 : 0 ≤ b5) (hZ : 0 ≤ Zc)
    (hN5 : ∀ h : ℕ, ∑ p, ind (a p ≤ (h : ℕ∞)) ≤ C5 * Real.exp (b5 * h) * Zc) (r : ℕ) :
    ∑ p, ind ((M : ℕ∞) * capH C (a p) < (r : ℕ∞)) ≤
      C5 * Real.exp (b5 / (M * C) * r) * Zc := by
  calc ∑ p, ind ((M : ℕ∞) * capH C (a p) < (r : ℕ∞))
      ≤ ∑ p, ind (a p ≤ ((r / (M * C) : ℕ) : ℕ∞)) :=
        sum_le_sum fun p _ => ind_mono (cap_lt_scaled_imp hC hM)
    _ ≤ C5 * Real.exp (b5 * ((r / (M * C) : ℕ) : ℝ)) * Zc := hN5 _
    _ ≤ C5 * Real.exp (b5 / (M * C) * r) * Zc := by
        have h1 : ((r / (M * C) : ℕ) : ℝ) ≤ (r : ℝ) / ((M * C : ℕ) : ℝ) := Nat.cast_div_le
        push_cast at h1
        have h2 : b5 * ((r / (M * C) : ℕ) : ℝ) ≤ b5 / (M * C) * r :=
          calc b5 * ((r / (M * C) : ℕ) : ℝ) ≤ b5 * ((r : ℝ) / (M * C)) :=
                mul_le_mul_of_nonneg_left h1 hb5
            _ = b5 / (M * C) * r := by ring
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h2) hC5) hZ

/-- **Rows from pivots** (`levels.md:104`, "one prescription per pivot, allowing bounded
multiplicity"; derivation B §1 "At fixed (m, o) every pivot carries a bounded number Δ_r of
rows"): `Σ_i f(piv i) ≤ mult · Σ_p f(p)` for `f ≥ 0` when every pivot carries at most `mult`
rows. -/
theorem rows_le_mult {ι P : Type*} [Fintype ι] [Fintype P] (piv : ι → P) {mult : ℝ}
    (hmult : ∀ p, ∑ i, ind (piv i = p) ≤ mult) (f : P → ℝ) (hf : ∀ p, 0 ≤ f p) :
    ∑ i, f (piv i) ≤ mult * ∑ p, f p := by
  have e : ∀ i, f (piv i) = ∑ p, ind (piv i = p) * f p := by
    intro i
    rw [Finset.sum_eq_single (piv i)]
    · simp [ind]
    · intro p _ hp; simp [ind, Ne.symm hp]
    · simp
  calc ∑ i, f (piv i) = ∑ i, ∑ p, ind (piv i = p) * f p := sum_congr rfl fun i _ => e i
    _ = ∑ p, (∑ i, ind (piv i = p)) * f p := by rw [sum_comm]; simp [sum_mul]
    _ ≤ ∑ p, mult * f p := sum_le_sum fun p _ => mul_le_mul_of_nonneg_right (hmult p) (hf p)
    _ = mult * ∑ p, f p := by rw [mul_sum]

/-! ## (N9) inputs: monotonicity and weights of the bilinear norm bound; (N9w) -/

/-- **Norm bound on subsets.** The bilinear hypothesis of `SCProb.tilt_core` on a set `J₁` passes to
every subset `J ⊆ J₁` (nonnegative entries). Source (`levels.md:99`): (N9) holds for "any fixed set
of rows with H_i ≥ βr − O(1)"; the norm input is the operator norm on the whole cap class (`levels.md:63`,
(N6) for `J ⊂ {H_i ≥ R − O(1)}`). -/
theorem hnorm_mono {χ Z : Type*} [Fintype Z] (L B : χ → Z → ℝ) (hL : ∀ x z, 0 ≤ L x z)
    (hB : ∀ x z, 0 ≤ B x z) {J J1 : Finset χ} (hJ : J ⊆ J1) {κ : ℝ}
    (hnorm : ∀ y : χ → ℝ, (∀ x, 0 ≤ y x) →
      ∑ x ∈ J1, ∑ x' ∈ J1, y x * (∑ z, L x z * B x' z) * y x' ≤ κ * ∑ x ∈ J1, y x ^ 2) :
    ∀ y : χ → ℝ, (∀ x, 0 ≤ y x) →
      ∑ x ∈ J, ∑ x' ∈ J, y x * (∑ z, L x z * B x' z) * y x' ≤ κ * ∑ x ∈ J, y x ^ 2 := by
  intro y hy
  set y' : χ → ℝ := fun x => if x ∈ J then y x else 0 with hy'
  have hy'0 : ∀ x, 0 ≤ y' x := fun x => by simp only [hy']; split_ifs <;> simp [hy x]
  have h := hnorm y' hy'0
  have e1 : ∑ x ∈ J1, ∑ x' ∈ J1, y' x * (∑ z, L x z * B x' z) * y' x' =
      ∑ x ∈ J, ∑ x' ∈ J, y x * (∑ z, L x z * B x' z) * y x' := by
    rw [← sum_subset hJ (fun x _ hx => by
      refine sum_eq_zero fun x' _ => ?_
      simp [hy', hx])]
    refine sum_congr rfl fun x hx => ?_
    rw [← sum_subset hJ (fun x' _ hx' => by simp [hy', hx'])]
    exact sum_congr rfl fun x' hx' => by simp [hy', hx, hx']
  have e2 : ∑ x ∈ J1, y' x ^ 2 = ∑ x ∈ J, y x ^ 2 := by
    rw [← sum_subset hJ (fun x _ hx => by simp [hy', hx])]
    exact sum_congr rfl fun x hx => by simp [hy', hx]
  rw [e1, e2] at h
  exact h

/-- **Weights cost `W²`** (repair R-L1 of derivation A, LV-1 of derivation B). If the bilinear form of
the depth-scaled matrices `u_x L_xz`, `u_x' B_x'z` (`u_x = d^{-|y_x|}`) is bounded by `κ_u`, then
for weights `0 ≤ w_x ≤ W u_x` the bilinear form of `w_x L_xz`, `w_x' B_x'z` is bounded by `W² κ_u`.
Source: derivation A §3.2 step 3 ("w_iQ_iz ≤ W Σ_b d^{−|b|}"), derivation B §6 ("the scaled entries
satisfy w_iQ_iz ≤ C_wΣ_{r′}T_{r′}(i, z)"). -/
theorem hnorm_weight {χ Z : Type*} [Fintype Z] (L B : χ → Z → ℝ) (J : Finset χ)
    (u w : χ → ℝ) (hu : ∀ x, 0 < u x) (hw0 : ∀ x, 0 ≤ w x) {W : ℝ}
    (hwW : ∀ x ∈ J, w x ≤ W * u x) {κu : ℝ} (hκu : 0 ≤ κu)
    (hnorm : ∀ y : χ → ℝ, (∀ x, 0 ≤ y x) →
      ∑ x ∈ J, ∑ x' ∈ J, y x * (∑ z, (u x * L x z) * (u x' * B x' z)) * y x' ≤
        κu * ∑ x ∈ J, y x ^ 2) :
    ∀ y : χ → ℝ, (∀ x, 0 ≤ y x) →
      ∑ x ∈ J, ∑ x' ∈ J, y x * (∑ z, (w x * L x z) * (w x' * B x' z)) * y x' ≤
        (W ^ 2 * κu) * ∑ x ∈ J, y x ^ 2 := by
  intro y hy
  set y' : χ → ℝ := fun x => y x * w x / u x with hy'
  have hy'0 : ∀ x, 0 ≤ y' x := fun x => div_nonneg (mul_nonneg (hy x) (hw0 x)) (hu x).le
  have h := hnorm y' hy'0
  have key : ∀ x x', y x * (∑ z, (w x * L x z) * (w x' * B x' z)) * y x' =
      y' x * (∑ z, (u x * L x z) * (u x' * B x' z)) * y' x' := by
    intro x x'
    have hs1 : ∑ z, (w x * L x z) * (w x' * B x' z) = w x * w x' * ∑ z, L x z * B x' z := by
      rw [mul_sum]; exact sum_congr rfl fun z _ => by ring
    have hs2 : ∑ z, (u x * L x z) * (u x' * B x' z) = u x * u x' * ∑ z, L x z * B x' z := by
      rw [mul_sum]; exact sum_congr rfl fun z _ => by ring
    rw [hs1, hs2]
    simp only [hy']
    have h1 := (hu x).ne'
    have h2 := (hu x').ne'
    field_simp
  have hsq : ∀ x ∈ J, y' x ^ 2 ≤ W ^ 2 * y x ^ 2 := by
    intro x hx
    have hr0 : 0 ≤ w x / u x := div_nonneg (hw0 x) (hu x).le
    have hr1 : w x / u x ≤ W := by rw [div_le_iff₀ (hu x)]; exact hwW x hx
    have : y' x = y x * (w x / u x) := by simp only [hy']; ring
    rw [this, mul_pow]
    have : (w x / u x) ^ 2 ≤ W ^ 2 := pow_le_pow_left₀ hr0 hr1 2
    nlinarith [sq_nonneg (y x)]
  calc ∑ x ∈ J, ∑ x' ∈ J, y x * (∑ z, (w x * L x z) * (w x' * B x' z)) * y x'
      = ∑ x ∈ J, ∑ x' ∈ J, y' x * (∑ z, (u x * L x z) * (u x' * B x' z)) * y' x' :=
        sum_congr rfl fun x _ => sum_congr rfl fun x' _ => key x x'
    _ ≤ κu * ∑ x ∈ J, y' x ^ 2 := h
    _ ≤ κu * ∑ x ∈ J, W ^ 2 * y x ^ 2 := mul_le_mul_of_nonneg_left (sum_le_sum hsq) hκu
    _ = (W ^ 2 * κu) * ∑ x ∈ J, y x ^ 2 := by rw [← mul_sum]; ring

section N9w

variable {Z : Type*} [Fintype Z] [DecidableEq Z] {χ : Type*}

open CritFPTAS.SCProb

/-- **(N9w)** — the single weighted lemma covering (N9), (N9′) and the (U5) form (derivation A §3.1,
derivation B §6), as an instance of `SCProb.tilt_core` with row-dependent errors.

Hypotheses (each one named step):
* `hrep`, `homit`, `hc`, `hξ`, `hflip`: (N7) (`levels.md:71–75`) with the bounds `L, B, ε` of (N8)
  (`levels.md:78–82`), for the rows of `J`;
* `hu`, `hwW`: the weights `0 ≤ w_x ≤ W u_x` with `u_x = d^{-|y_x|} > 0` (derivation A §3.1);
* `hnorm`: the bilinear bound of the depth-scaled matrices `u L`, `u B` on `J` by `κ_u` — the norm
  input of (N6)+(N8) (`levels.md:104`, "concatenating the prescribed route with each terminal route in
  Q", "(N6) for R = βr gives …"; derivation A §3.2 step 3).

Conclusion: `E_ν Σ_J (w_x S_x)² ≤ 2 Σ_J w_x²(Σ_z L B + ε_x²) + 8 W² κ_u KL(ν‖μ)`. -/
theorem n9w (μ : (Z → Bool) → ℝ) (hμ : ∀ σ, 0 ≤ μ σ) (hμ1 : ∑ σ, μ σ = 1)
    (ν : (Z → Bool) → ℝ) (hν : ∀ σ, 0 ≤ ν σ) (hν1 : ∑ σ, ν σ = 1)
    (hac : ∀ σ, μ σ = 0 → ν σ = 0) (J : Finset χ)
    (S ξ : χ → (Z → Bool) → ℝ) (c : χ → Z → (Z → Bool) → ℝ) (L B : χ → Z → ℝ)
    (hL : ∀ x z, 0 ≤ L x z) (hB : ∀ x z, 0 ≤ B x z) (ε : χ → ℝ)
    (u w : χ → ℝ) (hu : ∀ x, 0 < u x) (hw0 : ∀ x, 0 ≤ w x) {W κu : ℝ}
    (hwW : ∀ x ∈ J, w x ≤ W * u x) (hκu : 0 ≤ κu)
    (hrep : ∀ x ∈ J, ∀ σ, 0 < μ σ → S x σ = ∑ z, c x z σ * hbRes μ z σ + ξ x σ)
    (homit : ∀ x ∈ J, ∀ z σ, c x z (flipAt σ z) = c x z σ)
    (hc : ∀ x ∈ J, ∀ z σ, 0 < μ σ → |c x z σ| ≤ L x z)
    (hξ : ∀ x ∈ J, ∀ σ, 0 < μ σ → |ξ x σ| ≤ ε x)
    (hflip : ∀ x ∈ J, ∀ z σ, 0 < μ σ → 0 < μ (flipAt σ z) → |S x σ - S x (flipAt σ z)| ≤ B x z)
    (hnorm : ∀ y : χ → ℝ, (∀ x, 0 ≤ y x) →
      ∑ x ∈ J, ∑ x' ∈ J, y x * (∑ z, (u x * L x z) * (u x' * B x' z)) * y x' ≤
        κu * ∑ x ∈ J, y x ^ 2) :
    ∑ σ, ν σ * ∑ x ∈ J, (w x * S x σ) ^ 2 ≤
      2 * ∑ x ∈ J, w x ^ 2 * (∑ z, L x z * B x z + ε x ^ 2) + 8 * (W ^ 2 * κu) * kl ν μ := by
  have hW2 : 0 ≤ W ^ 2 * κu := mul_nonneg (sq_nonneg W) hκu
  have h := tilt_core μ hμ hμ1 ν hν hν1 hac J
    (fun x σ => w x * S x σ) (fun x σ => w x * ξ x σ) (fun x z σ => w x * c x z σ)
    (fun x z => w x * L x z) (fun x z => w x * B x z)
    (fun x z => mul_nonneg (hw0 x) (hL x z)) (fun x z => mul_nonneg (hw0 x) (hB x z))
    (fun x => w x * ε x) hW2
    (fun x hx σ hσ => by
      rw [hrep x hx σ hσ, mul_add, mul_sum]
      congr 1
      exact sum_congr rfl fun z _ => by ring)
    (fun x hx z σ => by rw [homit x hx z σ])
    (fun x hx z σ hσ => by
      rw [abs_mul, abs_of_nonneg (hw0 x)]
      exact mul_le_mul_of_nonneg_left (hc x hx z σ hσ) (hw0 x))
    (fun x hx σ hσ => by
      rw [abs_mul, abs_of_nonneg (hw0 x)]
      exact mul_le_mul_of_nonneg_left (hξ x hx σ hσ) (hw0 x))
    (fun x hx z σ h1 h2 => by
      rw [← mul_sub, abs_mul, abs_of_nonneg (hw0 x)]
      exact mul_le_mul_of_nonneg_left (hflip x hx z σ h1 h2) (hw0 x))
    (hnorm_weight L B J u w hu hw0 hwW hκu hnorm)
  simp only [sqSum] at h
  have e : (∑ x ∈ J, ∑ z, w x * L x z * (w x * B x z)) + ∑ x ∈ J, (w x * ε x) ^ 2 =
      ∑ x ∈ J, w x ^ 2 * (∑ z, L x z * B x z + ε x ^ 2) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_add, mul_sum]
    congr 1
    · exact sum_congr rfl fun z _ => by ring
    · ring
  rw [e] at h
  exact h

/-- **(N9w), record version** (`levels.md:115`: "For a set selected by a finite random record R …
Replace |J| by its expectation and K by K + H_ν(R)"), from `SCProb.tilt_core_rec`. All hypotheses
of `n9w` are required for every record value, with one `κ_u`. -/
theorem n9w_rec {ρ : Type*} [Fintype ρ] [DecidableEq ρ]
    (μ : (Z → Bool) → ℝ) (hμ : ∀ σ, 0 ≤ μ σ) (hμ1 : ∑ σ, μ σ = 1)
    (ν : (Z → Bool) → ℝ) (hν : ∀ σ, 0 ≤ ν σ) (hν1 : ∑ σ, ν σ = 1)
    (hac : ∀ σ, μ σ = 0 → ν σ = 0) (Rec : (Z → Bool) → ρ) (Jr : ρ → Finset χ)
    (S ξ : χ → (Z → Bool) → ℝ) (c : χ → Z → (Z → Bool) → ℝ) (L B : χ → Z → ℝ)
    (hL : ∀ x z, 0 ≤ L x z) (hB : ∀ x z, 0 ≤ B x z) (ε : χ → ℝ)
    (u w : χ → ℝ) (hu : ∀ x, 0 < u x) (hw0 : ∀ x, 0 ≤ w x) {W κu : ℝ}
    (hwW : ∀ q, ∀ x ∈ Jr q, w x ≤ W * u x) (hκu : 0 ≤ κu)
    (hrep : ∀ q, ∀ x ∈ Jr q, ∀ σ, 0 < μ σ → S x σ = ∑ z, c x z σ * hbRes μ z σ + ξ x σ)
    (homit : ∀ q, ∀ x ∈ Jr q, ∀ z σ, c x z (flipAt σ z) = c x z σ)
    (hc : ∀ q, ∀ x ∈ Jr q, ∀ z σ, 0 < μ σ → |c x z σ| ≤ L x z)
    (hξ : ∀ q, ∀ x ∈ Jr q, ∀ σ, 0 < μ σ → |ξ x σ| ≤ ε x)
    (hflip : ∀ q, ∀ x ∈ Jr q, ∀ z σ, 0 < μ σ → 0 < μ (flipAt σ z) →
      |S x σ - S x (flipAt σ z)| ≤ B x z)
    (hnorm : ∀ q, ∀ y : χ → ℝ, (∀ x, 0 ≤ y x) →
      ∑ x ∈ Jr q, ∑ x' ∈ Jr q, y x * (∑ z, (u x * L x z) * (u x' * B x' z)) * y x' ≤
        κu * ∑ x ∈ Jr q, y x ^ 2) :
    ∑ σ, ν σ * ∑ x ∈ Jr (Rec σ), (w x * S x σ) ^ 2 ≤
      2 * ∑ σ, ν σ * ∑ x ∈ Jr (Rec σ), w x ^ 2 * (∑ z, L x z * B x z + ε x ^ 2) +
        8 * (W ^ 2 * κu) * (kl ν μ + entR ν Rec) := by
  have hW2 : 0 ≤ W ^ 2 * κu := mul_nonneg (sq_nonneg W) hκu
  have h := tilt_core_rec μ hμ hμ1 ν hν hν1 hac Rec Jr
    (fun x σ => w x * S x σ) (fun x σ => w x * ξ x σ) (fun x z σ => w x * c x z σ)
    (fun x z => w x * L x z) (fun x z => w x * B x z)
    (fun x z => mul_nonneg (hw0 x) (hL x z)) (fun x z => mul_nonneg (hw0 x) (hB x z))
    (fun x => w x * ε x) hW2
    (fun q x hx σ hσ => by
      rw [hrep q x hx σ hσ, mul_add, mul_sum]
      congr 1
      exact sum_congr rfl fun z _ => by ring)
    (fun q x hx z σ => by rw [homit q x hx z σ])
    (fun q x hx z σ hσ => by
      rw [abs_mul, abs_of_nonneg (hw0 x)]
      exact mul_le_mul_of_nonneg_left (hc q x hx z σ hσ) (hw0 x))
    (fun q x hx σ hσ => by
      rw [abs_mul, abs_of_nonneg (hw0 x)]
      exact mul_le_mul_of_nonneg_left (hξ q x hx σ hσ) (hw0 x))
    (fun q x hx z σ h1 h2 => by
      rw [← mul_sub, abs_mul, abs_of_nonneg (hw0 x)]
      exact mul_le_mul_of_nonneg_left (hflip q x hx z σ h1 h2) (hw0 x))
    (fun q => hnorm_weight L B (Jr q) u w hu hw0 (hwW q) hκu (hnorm q))
  simp only [sqSum] at h
  have e : ∀ q, (∑ x ∈ Jr q, ∑ z, w x * L x z * (w x * B x z)) + ∑ x ∈ Jr q, (w x * ε x) ^ 2 =
      ∑ x ∈ Jr q, w x ^ 2 * (∑ z, L x z * B x z + ε x ^ 2) := by
    intro q
    rw [← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_add, mul_sum]
    congr 1
    · exact sum_congr rfl fun z _ => by ring
    · ring
  simp only [e] at h
  exact h

end N9w

/-- **Weight instance (N9)**: `w ≡ 1`, `W = d^{g+C_B}`, `u = d^{-|y|}`: `1 ≤ W u` whenever
`|y| ≤ g + C_B` (`levels.md:69`, prescriptions at depth `≤ g + O(1)`). -/
theorem wt_n9 {d : ℝ} (hd : 1 ≤ d) {y g CB : ℕ} (hy : y ≤ g + CB) :
    (1 : ℝ) ≤ d ^ (g + CB) * (d ^ y)⁻¹ := by
  have hdy : 0 < d ^ y := pow_pos (by linarith) y
  rw [← div_eq_mul_inv, le_div_iff₀ hdy, one_mul]
  exact pow_le_pow_right₀ hd hy

/-- **Weight instance (N9′)** (WN F6): `w = u = d^{-|y|}`, `W = 1`. -/
theorem wt_n9p (u : ℝ) : u ≤ 1 * u := by rw [one_mul]

/-- **Weight instance (U5)** (`stops.md` §2): `w = d^{-g}`, `W = d^{C_B}`: `d^{-g} ≤ d^{C_B} d^{-|y|}`
whenever `|y| ≤ g + C_B`. -/
theorem wt_u5 {d : ℝ} (hd : 1 ≤ d) {y g CB : ℕ} (hy : y ≤ g + CB) :
    (d ^ g)⁻¹ ≤ d ^ CB * (d ^ y)⁻¹ := by
  have hd0 : 0 < d := by linarith
  have hdy : 0 < d ^ y := pow_pos hd0 y
  have hdg : 0 < d ^ g := pow_pos hd0 g
  rw [← div_eq_mul_inv, inv_le_comm₀ hdg (div_pos (pow_pos hd0 CB) hdy), inv_div,
    div_le_iff₀ (pow_pos hd0 CB), ← pow_add]
  exact pow_le_pow_right₀ hd (by omega)

/-! ## Absorbing `e^{Cg}` -/

/-- **Absorption of `e^{Cg}`** (`levels.md:240`, "Increase M last to absorb these factors"; derivation
A §6.6 `M ≥ 2C_g/κ₀`, `κ = κ₀/2`): for `r ≥ M(1+g)` and `2C_g ≤ κ₀ M`,
`e^{C_g g} e^{-κ₀ r} ≤ e^{-(κ₀/2) r}`. -/
theorem absorb_g {M Cg κ0 g r : ℝ} (hM : 0 < M) (hCg : 0 ≤ Cg) (hg : 0 ≤ g)
    (hκ : 2 * Cg ≤ κ0 * M) (hr : M * (1 + g) ≤ r) :
    Real.exp (Cg * g) * Real.exp (-κ0 * r) ≤ Real.exp (-(κ0 / 2) * r) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.2
  have hr0 : 0 ≤ r := le_trans (by positivity) hr
  have h1 : M * g ≤ r := by nlinarith
  have h2 : Cg * (M * g) ≤ Cg * r := mul_le_mul_of_nonneg_left h1 hCg
  have h3 : 2 * Cg * r ≤ κ0 * M * r := mul_le_mul_of_nonneg_right hκ hr0
  have h4 : 2 * (Cg * g) * M ≤ κ0 * r * M := by nlinarith
  have h5 : 2 * (Cg * g) ≤ κ0 * r := le_of_mul_le_mul_right h4 hM
  linarith

/-! ## Lemma BK: per level summed over rows ⇒ exponential moment of the level-weighted score -/

/-- Geometric partial sums: `Σ_{r<n} q^r ≤ 1/(1 − q)` for `0 ≤ q < 1`. -/
theorem geom_partial_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (n : ℕ) :
    ∑ r ∈ range n, q ^ r ≤ 1 / (1 - q) := by
  rw [geom_sum_eq hq1.ne n]
  have h1 : 0 < 1 - q := by linarith
  have hqn : 0 ≤ q ^ n := pow_nonneg hq0 n
  rw [← neg_sub 1 (q ^ n), ← neg_sub 1 q, neg_div_neg_eq]
  exact (div_le_div_iff_of_pos_right h1).2 (by linarith)

/-- Reordering a triple sum. -/
theorem triple_swap {Ω ι : Type*} [Fintype Ω] [Fintype ι] (n : ℕ) (f : Ω → ι → ℕ → ℝ) :
    ∑ ω, ∑ i, ∑ r ∈ range n, f ω i r = ∑ r ∈ range n, ∑ ω, ∑ i, f ω i r := by
  calc ∑ ω, ∑ i, ∑ r ∈ range n, f ω i r = ∑ ω, ∑ r ∈ range n, ∑ i, f ω i r :=
        sum_congr rfl fun ω _ => sum_comm
    _ = ∑ r ∈ range n, ∑ ω, ∑ i, f ω i r := sum_comm

/-- `e^{κ′r} e^{-κr} = (e^{-(κ−κ′)})^r`. -/
theorem exp_level (κ κ' : ℝ) (r : ℕ) :
    Real.exp (κ' * r) * Real.exp (-κ * r) = Real.exp (-(κ - κ')) ^ r := by
  rw [← Real.exp_add, ← Real.exp_nat_mul]; ring_nf

/-- **Lemma BK** (derivation B §12.1; `levels.md:255`, "For the remaining squares apply (N15), (N16)
and weighted Cauchy–Schwarz in r … and use entropy duality again"). Hypothesis `hlev`: for every law
`ν ≪ μ` and every level `r < R`, `E_ν Σ_i X_{i,r} ≤ C_X e^{-κr}(Z + KL(ν‖μ))` — the per-level form of
(N15), summed over rows, with `K` counted once. Conclusion: with
`c = (1 − e^{-(κ−κ′)})/C_X` and `κ′ < κ`,
`log E_μ exp(c Σ_i Σ_{r<R} e^{κ′r} X_{i,r}) ≤ Z` — uniform in the number of rows and of levels. -/
theorem bk_level_sum {Ω ι : Type*} [Fintype Ω] [Fintype ι] (μ : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω)
    (hμ1 : ∑ ω, μ ω = 1) (X : ι → ℕ → Ω → ℝ) (Rmax : ℕ) {CX κ κ' Zc : ℝ} (hCX : 0 < CX)
    (hκκ : κ' < κ) (hZ : 0 ≤ Zc)
    (hlev : ∀ ν : Ω → ℝ, (∀ ω, 0 ≤ ν ω) → ∑ ω, ν ω = 1 → (∀ ω, μ ω = 0 → ν ω = 0) →
      ∀ r < Rmax, ∑ ω, ν ω * ∑ i, X i r ω ≤ CX * Real.exp (-κ * r) * (Zc + SCProb.kl ν μ)) :
    Real.log (∑ ω, μ ω * Real.exp ((1 - Real.exp (-(κ - κ'))) / CX *
      ∑ i, ∑ r ∈ range Rmax, Real.exp (κ' * r) * X i r ω)) ≤ Zc := by
  set q := Real.exp (-(κ - κ')) with hq
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := by
    have : Real.exp (-(κ - κ')) < Real.exp 0 := Real.exp_lt_exp.2 (by linarith)
    rwa [Real.exp_zero] at this
  set c := (1 - q) / CX with hc
  have hc0 : 0 ≤ c := div_nonneg (by linarith) hCX.le
  set F : Ω → ℝ := fun ω => c * ∑ i, ∑ r ∈ range Rmax, Real.exp (κ' * r) * X i r ω with hF
  have hW : 0 < ∑ ω, μ ω * Real.exp (F ω) := by
    obtain ⟨ω, hω⟩ : ∃ ω, 0 < μ ω := by
      by_contra hcon
      simp only [not_exists, not_lt] at hcon
      have : ∑ ω, μ ω = 0 := sum_eq_zero fun ω _ => le_antisymm (hcon ω) (hμ ω)
      linarith
    exact lt_of_lt_of_le (mul_pos hω (Real.exp_pos _))
      (single_le_sum (fun ω _ => mul_nonneg (hμ ω) (Real.exp_pos _).le) (mem_univ ω))
  set ν := SCProb.tilt μ F with hνdef
  have hν0 : ∀ ω, 0 ≤ ν ω := fun ω =>
    div_nonneg (mul_nonneg (hμ ω) (Real.exp_pos _).le) hW.le
  have hν1 : ∑ ω, ν ω = 1 := by
    simp only [hνdef, SCProb.tilt]; rw [← sum_div, div_self hW.ne']
  have hac : ∀ ω, μ ω = 0 → ν ω = 0 := fun ω h => by simp [hνdef, SCProb.tilt, h]
  have hK0 : 0 ≤ SCProb.kl ν μ :=
    SCProb.kl_nonneg_of_le ν μ hν0 hμ hac (by rw [hμ1, hν1])
  have heq := SCProb.kl_tilt_eq μ F hμ hW
  -- the tilted mean of `F`, level by level
  have e1 : ∑ ω, ν ω * F ω =
      ∑ r ∈ range Rmax, c * Real.exp (κ' * r) * ∑ ω, ν ω * ∑ i, X i r ω := by
    have h1 : ∀ ω, ν ω * F ω =
        ∑ i, ∑ r ∈ range Rmax, (c * Real.exp (κ' * r)) * (ν ω * X i r ω) := by
      intro ω; simp only [hF, mul_sum]
      exact sum_congr rfl fun i _ => sum_congr rfl fun r _ => by ring
    rw [sum_congr rfl fun ω _ => h1 ω, triple_swap]
    refine sum_congr rfl fun r _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun ω _ => ?_
    rw [mul_sum, mul_sum]
  have hmean : ∑ ω, ν ω * F ω ≤ Zc + SCProb.kl ν μ := by
    rw [e1]
    have hZK : 0 ≤ Zc + SCProb.kl ν μ := add_nonneg hZ hK0
    calc ∑ r ∈ range Rmax, c * Real.exp (κ' * r) * ∑ ω, ν ω * ∑ i, X i r ω
        ≤ ∑ r ∈ range Rmax, c * Real.exp (κ' * r) *
            (CX * Real.exp (-κ * r) * (Zc + SCProb.kl ν μ)) := by
          refine sum_le_sum fun r hr => ?_
          exact mul_le_mul_of_nonneg_left (hlev ν hν0 hν1 hac r (mem_range.1 hr))
            (mul_nonneg hc0 (Real.exp_pos _).le)
      _ = c * CX * (Zc + SCProb.kl ν μ) * ∑ r ∈ range Rmax, q ^ r := by
          rw [mul_sum]
          refine sum_congr rfl fun r _ => ?_
          rw [← exp_level κ κ' r]; ring
      _ ≤ c * CX * (Zc + SCProb.kl ν μ) * (1 / (1 - q)) :=
          mul_le_mul_of_nonneg_left (geom_partial_le hq0.le hq1 Rmax)
            (mul_nonneg (mul_nonneg hc0 hCX.le) hZK)
      _ = Zc + SCProb.kl ν μ := by
          have : (1 - q) ≠ 0 := by linarith
          simp only [hc]; field_simp
  have : Real.log (∑ ω, μ ω * Real.exp (F ω)) ≤ Zc := by
    have h2 : ∑ ω, SCProb.tilt μ F ω * F ω = ∑ ω, ν ω * F ω := rfl
    linarith
  exact this

/-! ## (N16) and the weighted Cauchy–Schwarz of (N17)'s proof -/

/-- Telescoping: `t(x) − t(R) = Σ_{r<R} 1[x ≤ r](t(r) − t(r+1))` for `x ≤ R`. -/
theorem tele_from (t : ℕ → ℝ) {x R : ℕ} (h : x ≤ R) :
    t x - t R = ∑ r ∈ range R, ind (x ≤ r) * (t r - t (r + 1)) := by
  induction R, h using Nat.le_induction with
  | base =>
    rw [sub_self]; symm
    exact sum_eq_zero fun r hr => by
      rw [ind_false (by simp only [mem_range] at hr; omega)]; ring
  | succ R hxR ih =>
    rw [sum_range_succ, ← ih, ind_true hxR]; ring

/-- The capped depth `ρ_i = min(R_i, H_i, F_i)` of (N4) (`levels.md:51`), as a natural number. -/
def rhoCap (R : ℕ) (H F : ℕ∞) : ℕ := (min (R : ℕ∞) (min H F)).toNat

theorem rhoCap_le (R : ℕ) (H F : ℕ∞) : rhoCap R H F ≤ R := by
  unfold rhoCap
  have hle : min (R : ℕ∞) (min H F) ≤ R := min_le_left _ _
  have hne : min (R : ℕ∞) (min H F) ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top R) hle
  have : ((min (R : ℕ∞) (min H F)).toNat : ℕ∞) ≤ R := by rwa [ENat.natCast_toNat hne]
  exact_mod_cast this

theorem rhoCap_le_iff {R r : ℕ} (H F : ℕ∞) (hr : r < R) :
    rhoCap R H F ≤ r ↔ (H ≤ (r : ℕ∞) ∨ F ≤ (r : ℕ∞)) := by
  unfold rhoCap
  have hle : min (R : ℕ∞) (min H F) ≤ R := min_le_left _ _
  have hne : min (R : ℕ∞) (min H F) ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top R) hle
  have e : (min (R : ℕ∞) (min H F)).toNat ≤ r ↔ min (R : ℕ∞) (min H F) ≤ r := by
    rw [← ENat.natCast_toNat hne]; simp only [ENat.toNat_natCast]; exact_mod_cast Iff.rfl
  rw [e, min_le_iff, min_le_iff]
  have hR : ¬ ((R : ℕ∞) ≤ r) := by exact_mod_cast not_le.2 hr
  tauto

/-- **(N16)** (`levels.md:242–245`): with `D(r) = t(r) − t(r+1)`,
`A(r) = (1[ℓ ≤ r] − 1[H ≤ r])D(r)`, `E(r) = −1[F ≤ r < H]D(r)` and `ρ = min(R, H, F)`, for `ℓ ≤ R`:
`p − t(ρ) = (p − t(ℓ)) + Σ_{r<R}(A(r) + E(r))`. -/
theorem n16_telescope (t : ℕ → ℝ) (p : ℝ) {R ℓ : ℕ} (H F : ℕ∞) (hℓ : ℓ ≤ R) :
    p - t (rhoCap R H F) = (p - t ℓ) + ∑ r ∈ range R,
      ((ind (ℓ ≤ r) - ind (H ≤ (r : ℕ∞))) * (t r - t (r + 1)) +
        -(ind (F ≤ (r : ℕ∞) ∧ (r : ℕ∞) < H) * (t r - t (r + 1)))) := by
  have h1 := tele_from t hℓ
  have h2 := tele_from t (rhoCap_le R H F)
  have hind : ∀ r ∈ range R, ind (rhoCap R H F ≤ r) =
      ind (H ≤ (r : ℕ∞)) + ind (F ≤ (r : ℕ∞) ∧ (r : ℕ∞) < H) := by
    intro r hr
    have hρ := rhoCap_le_iff H F (mem_range.1 hr)
    by_cases hH : H ≤ (r : ℕ∞)
    · rw [ind_true (hρ.2 (Or.inl hH)), ind_true hH, ind_false (fun h => (not_lt.2 hH) h.2)]
      ring
    · by_cases hF : F ≤ (r : ℕ∞)
      · rw [ind_true (hρ.2 (Or.inr hF)), ind_false hH, ind_true ⟨hF, not_le.1 hH⟩]; ring
      · rw [ind_false (fun h => by rcases hρ.1 h with h | h; exacts [hH h, hF h]), ind_false hH,
          ind_false (fun h => hF h.1)]; ring
  have e : p - t (rhoCap R H F) = (p - t ℓ) + ((t ℓ - t R) - (t (rhoCap R H F) - t R)) := by ring
  rw [e, h1, h2, ← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun r hr => ?_
  rw [hind r hr]; ring

/-- **Weighted Cauchy–Schwarz in `r`** (`levels.md:255`, "For the remaining squares apply (N15),
(N16) and weighted Cauchy–Schwarz in r"; derivation A §7.2, derivation B §12.2): if
`x = B + Σ_{r<R}(A(r) + E(r))` with `|E(r)| ≤ 1` then, pointwise,
`B² ≤ 2x² + 4/(1 − e^{-κ′}) Σ_{r<R} e^{κ′r}(A(r)² + |E(r)|)`. This is the only place where a sum per
row over levels occurs; its expectation is taken per level and summed over rows (`bk_level_sum`). -/
theorem n17_row_cs (A E : ℕ → ℝ) (R : ℕ) {κ' : ℝ} (hκ' : 0 < κ') (hE : ∀ r, |E r| ≤ 1)
    (Bv x : ℝ) (h16 : x = Bv + ∑ r ∈ range R, (A r + E r)) :
    Bv ^ 2 ≤ 2 * x ^ 2 + 4 / (1 - Real.exp (-κ')) *
      ∑ r ∈ range R, Real.exp (κ' * r) * (A r ^ 2 + |E r|) := by
  set q := Real.exp (-κ') with hq
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := by
    have : Real.exp (-κ') < Real.exp 0 := Real.exp_lt_exp.2 (by linarith)
    rwa [Real.exp_zero] at this
  set S := ∑ r ∈ range R, (A r + E r) with hS
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (range R) (fun r => Real.exp (-κ' * r / 2))
    (fun r => Real.exp (κ' * r / 2) * (A r + E r))
  have e1 : ∑ r ∈ range R, Real.exp (-κ' * r / 2) * (Real.exp (κ' * r / 2) * (A r + E r)) = S := by
    refine sum_congr rfl fun r _ => ?_
    rw [← mul_assoc, ← Real.exp_add]; ring_nf; simp
  have e2 : ∀ r : ℕ, Real.exp (-κ' * r / 2) ^ 2 = q ^ r := by
    intro r; rw [sq, ← Real.exp_add, hq, ← Real.exp_nat_mul]; ring_nf
  have e3 : ∀ r : ℕ, (Real.exp (κ' * r / 2) * (A r + E r)) ^ 2 =
      Real.exp (κ' * r) * (A r + E r) ^ 2 := by
    intro r; rw [mul_pow, sq (Real.exp _), ← Real.exp_add]; ring_nf
  simp only [e1, e2, e3] at hcs
  have hgeo := geom_partial_le hq0.le hq1 R
  have hAE : ∀ r, (A r + E r) ^ 2 ≤ 2 * (A r ^ 2 + |E r|) := by
    intro r
    have h1 : E r ^ 2 ≤ |E r| := by
      rw [← sq_abs]; nlinarith [abs_nonneg (E r), hE r]
    nlinarith [sq_nonneg (A r - E r)]
  have hsum : ∑ r ∈ range R, Real.exp (κ' * r) * (A r + E r) ^ 2 ≤
      2 * ∑ r ∈ range R, Real.exp (κ' * r) * (A r ^ 2 + |E r|) := by
    rw [mul_sum]
    exact sum_le_sum fun r _ => by nlinarith [hAE r, Real.exp_pos (κ' * r)]
  have hT0 : 0 ≤ ∑ r ∈ range R, Real.exp (κ' * r) * (A r ^ 2 + |E r|) :=
    sum_nonneg fun r _ => mul_nonneg (Real.exp_pos _).le (add_nonneg (sq_nonneg _) (abs_nonneg _))
  have hS2 : S ^ 2 ≤ 2 / (1 - q) * ∑ r ∈ range R, Real.exp (κ' * r) * (A r ^ 2 + |E r|) := by
    have hG0 : 0 ≤ ∑ r ∈ range R, q ^ r := sum_nonneg fun r _ => pow_nonneg hq0.le r
    have hP0 : 0 ≤ ∑ r ∈ range R, Real.exp (κ' * r) * (A r + E r) ^ 2 :=
      sum_nonneg fun r _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
    calc S ^ 2 ≤ (∑ r ∈ range R, q ^ r) * ∑ r ∈ range R, Real.exp (κ' * r) * (A r + E r) ^ 2 := hcs
      _ ≤ (1 / (1 - q)) * (2 * ∑ r ∈ range R, Real.exp (κ' * r) * (A r ^ 2 + |E r|)) :=
          mul_le_mul hgeo hsum hP0 (by have : 0 < 1 - q := by linarith
                                       positivity)
      _ = 2 / (1 - q) * ∑ r ∈ range R, Real.exp (κ' * r) * (A r ^ 2 + |E r|) := by ring
  have hB : Bv = x - S := by rw [h16]; ring
  rw [hB]
  have : 4 / (1 - q) * ∑ r ∈ range R, Real.exp (κ' * r) * (A r ^ 2 + |E r|) =
      2 * (2 / (1 - q) * ∑ r ∈ range R, Real.exp (κ' * r) * (A r ^ 2 + |E r|)) := by ring
  rw [this]
  nlinarith [sq_nonneg (x + S)]

/-! ## U-m: summing per-window bounds against `e^{-b₀ m}` -/

/-- **Window sum** (`levels.md:253–255`, "Sum over length and offset … Sum with η < b₀ over all m with
at most m + O(1) offsets"; derivation A §7.2, derivation B §12.2): per-window bounds `X m o ≤ B` that
are **uniform in the window** `(m, o)` sum against `e^{-b₀m}`, with `m + c₀` offsets at length `m`, to
`B(q/(1−q)² + c₀/(1−q))`, `q = e^{-b₀}` — a bound free of the number `N` of window lengths. -/
theorem window_weight_sum (X : ℕ → ℕ → ℝ) (N c0 : ℕ) {b0 Bd : ℝ} (hb0 : 0 < b0) (hB : 0 ≤ Bd)
    (hX : ∀ m o, X m o ≤ Bd) :
    ∑ m ∈ range N, ∑ o ∈ range (m + c0), Real.exp (-b0 * m) * X m o ≤
      Bd * (Real.exp (-b0) / (1 - Real.exp (-b0)) ^ 2 + c0 / (1 - Real.exp (-b0))) := by
  set q := Real.exp (-b0) with hq
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := by
    have : Real.exp (-b0) < Real.exp 0 := Real.exp_lt_exp.2 (by linarith)
    rwa [Real.exp_zero] at this
  have hqm : ∀ m : ℕ, Real.exp (-b0 * m) = q ^ m := by
    intro m; rw [hq, ← Real.exp_nat_mul]; ring_nf
  have h1 : ∀ m ∈ range N, ∑ o ∈ range (m + c0), Real.exp (-b0 * m) * X m o ≤
      Bd * ((m : ℝ) * q ^ m + c0 * q ^ m) := by
    intro m _
    calc ∑ o ∈ range (m + c0), Real.exp (-b0 * m) * X m o
        ≤ ∑ o ∈ range (m + c0), Real.exp (-b0 * m) * Bd :=
          sum_le_sum fun o _ => mul_le_mul_of_nonneg_left (hX m o) (Real.exp_pos _).le
      _ = Bd * ((m : ℝ) * q ^ m + c0 * q ^ m) := by
          rw [sum_const, card_range, nsmul_eq_mul, hqm]; push_cast; ring
  have hs1 : ∑ m ∈ range N, (m : ℝ) * q ^ m ≤ q / (1 - q) ^ 2 := by
    have hnorm : ‖q‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos hq0]; exact hq1
    exact sum_le_hasSum (range N) (fun m _ => mul_nonneg (Nat.cast_nonneg m) (pow_nonneg hq0.le m))
      (hasSum_coe_mul_geometric_of_norm_lt_one hnorm)
  have hs2 := geom_partial_le hq0.le hq1 N
  calc ∑ m ∈ range N, ∑ o ∈ range (m + c0), Real.exp (-b0 * m) * X m o
      ≤ ∑ m ∈ range N, Bd * ((m : ℝ) * q ^ m + c0 * q ^ m) := sum_le_sum h1
    _ = Bd * ((∑ m ∈ range N, (m : ℝ) * q ^ m) + c0 * ∑ m ∈ range N, q ^ m) := by
        rw [← mul_sum, sum_add_distrib, mul_sum]
    _ ≤ Bd * (q / (1 - q) ^ 2 + c0 * (1 / (1 - q))) := by
        gcongr
    _ = Bd * (q / (1 - q) ^ 2 + c0 / (1 - q)) := by ring

/-! ## The Schur test (how the norm inputs are produced) -/

/-- **Schur test** (`levels.md:59–63`, "The row and column sums are bounded … Reversing the last r − h
steps now gives … ‖T_r|_J‖ ≤ Cd^{−h/2}"; derivation A §4 "Schur gives"): for a nonnegative kernel on
`J` with row and column sums at most `κ`, `Σ_{x,x'∈J} y_x M_{xx'} y_{x'} ≤ κ Σ_J y_x²`. -/
theorem schur_bilinear {χ : Type*} (J : Finset χ) (M : χ → χ → ℝ) (hM : ∀ x x', 0 ≤ M x x')
    {κ : ℝ} (hrow : ∀ x ∈ J, ∑ x' ∈ J, M x x' ≤ κ) (hcol : ∀ x' ∈ J, ∑ x ∈ J, M x x' ≤ κ)
    (y : χ → ℝ) : ∑ x ∈ J, ∑ x' ∈ J, y x * M x x' * y x' ≤ κ * ∑ x ∈ J, y x ^ 2 := by
  have h1 : ∀ x x', y x * M x x' * y x' ≤ M x x' * (y x ^ 2 + y x' ^ 2) / 2 := by
    intro x x'
    have := mul_le_mul_of_nonneg_left (two_mul_le_add_sq (y x) (y x')) (hM x x')
    nlinarith
  calc ∑ x ∈ J, ∑ x' ∈ J, y x * M x x' * y x'
      ≤ ∑ x ∈ J, ∑ x' ∈ J, M x x' * (y x ^ 2 + y x' ^ 2) / 2 :=
        sum_le_sum fun x _ => sum_le_sum fun x' _ => h1 x x'
    _ = (∑ x ∈ J, ∑ x' ∈ J, M x x' * y x ^ 2) / 2 +
          (∑ x ∈ J, ∑ x' ∈ J, M x x' * y x' ^ 2) / 2 := by
        rw [← add_div, ← sum_add_distrib, sum_div]
        refine sum_congr rfl fun x _ => ?_
        rw [← sum_add_distrib, sum_div]
        exact sum_congr rfl fun x' _ => by ring
    _ = (∑ x ∈ J, y x ^ 2 * ∑ x' ∈ J, M x x') / 2 +
          (∑ x' ∈ J, y x' ^ 2 * ∑ x ∈ J, M x x') / 2 := by
        congr 2
        · exact sum_congr rfl fun x _ => by rw [mul_sum]; exact sum_congr rfl fun x' _ => by ring
        · rw [sum_comm]
          exact sum_congr rfl fun x' _ => by rw [mul_sum]; exact sum_congr rfl fun x _ => by ring
    _ ≤ (∑ x ∈ J, y x ^ 2 * κ) / 2 + (∑ x' ∈ J, y x' ^ 2 * κ) / 2 := by
        gcongr with x hx x' hx'
        · exact hrow x hx
        · exact hcol x' hx'
    _ = κ * ∑ x ∈ J, y x ^ 2 := by rw [← sum_mul]; ring

end CritFPTAS.Probe3LEVELS
