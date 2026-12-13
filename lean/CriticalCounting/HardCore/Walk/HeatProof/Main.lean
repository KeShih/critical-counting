import CriticalCounting.HardCore.Walk.Completion
import CriticalCounting.HardCore.Walk.HeatProof.Eigen

/-!
# Proof of the heat bound `‖P^m − P^{m−2}‖_{2→2} ≤ C/m` (Appendix C.1, "Heat")

Paper, Appendix C.1:

> Furthermore `‖P^j − P^{j−2}‖_{2→2} ≤ C/j`. Indeed the tail and head lifts of each adjacency
> eigenvector span an invariant block, mutually orthogonal across eigenvectors; on the
> complementary zero incoming/outgoing sums `P` is minus reversal divided by `d`. The two roots
> in a block solve `u² − λu/d + 1/d = 0`. Near `λ = ±Δ` the roots separate and the slow real
> root satisfies `|u|^{j−2}(1 − u²) ≤ C/j`; the one-dimensional endpoint blocks act as `±1`.
> Elsewhere both moduli are uniformly below one; the triangular block power contributes at most
> `C j ρ^{j−1}`. Contractivity and the explicit two-root projectors bound the block constants.

## Main results

* `heatBound_regular`: for a `(d + 1)`-regular graph with `d ≥ 2`,
  `HeatBound G d (2 + 20 (d+1)(d+2)/(d−1)²)`, i.e. `‖v (P^m − P^{m−2})‖₂ ≤ (C_d/m) ‖v‖₂` for all
  `m ≥ 2` and all row vectors `v` on darts.
* `heatBound_regular_242`: the uniform constant `242` (`C_d ≤ 242` for all `d ≥ 2`, equality at
  `d = 2`; `C_d → 22` as `d → ∞`).
* `G1_of_completion_tail_regular`, `G1_of_completion_regular`: (G1) for every graph of maximum
  degree `≤ d + 1` (`d ≥ 2`) with the heat hypothesis discharged; the only remaining analytic
  hypothesis is restricted visits for the regular completion.

## Proof

`v P^m = R(P^m (R v))` (`vecMul_nbK_pow`) reduces the row-vector statement to column vectors.
For `g = R v`, `P^m g − P^{m−2} g = c_m R^m g + S(y_m − y_{m−2}) + H(x_m − x_{m−2})`
(`nbK_pow_sub_mulVec`) with `|c_m| = d^{2−m}(1 − d^{−2}) ≤ 2/m`, `‖S y‖ = ‖H y‖ = √(d+1)‖y‖`,
`y_m = −x_{m−1}/d`, and `‖x_n − x_{n−2}‖ ≤ 20 √(d+1) d/(d−1)² ‖g‖/n` (`l2_xs_sub_le`, from the
eigen-coordinates and the scalar estimate `n |a_n − a_{n−2}| ≤ 20`). Collecting,
`‖P^m g − P^{m−2} g‖ ≤ (2 + 40(d+1)/(d−1)² + 20 d(d+1)/(d−1)²) ‖g‖/m`.

## Deviations

* Constant: the paper's unspecified `C` is `C_d = 2 + 20(d+1)(d+2)/(d−1)² ≤ 242`. It is not
  sharp: numerically `m‖P^m − P^{m−2}‖ ≤ 4.5` for `2 ≤ m ≤ 25` on `K₄`, `K₅`, `K₃,₃`, Petersen
  and two random regular graphs, and the scalar supremum `sup n|a_n − a_{n−2}|` is about `4.5`
  (at `d = 2`, `λ = 0`, `n = 3`) against the proved `20`.
* `d ≥ 2` is assumed (for `d = 1` the graph is a union of cycles, `P` is a permutation and the
  bound is false). The paper's `Δ` is `d + 1`.
* The proof uses an exact lift formula plus Parseval in the adjacency eigenbasis instead of the
  orthogonal block decomposition with two-root projectors (see `HeatProof/Lift.lean`,
  `HeatProof/Eigen.lean`); no separate treatment of the endpoint blocks is needed.

Audit note (2026-12-13). Statement fidelity:
- `HeatBound G d C` is the paper's ‖P^j − P^{j−2}‖_{2→2} ≤ C/j for the raw nonbacktracking kernel `nbK` (entry 1/d when e.snd = f.fst and f ≠ ē), for all m ≥ 2. It is stated for row vectors; that is equivalent because the transpose has the same 2→2 norm.
- `heatBound_regular` proves it for every (d+1)-regular graph with d ≥ 2. That is the paper's scope Δ = d + 1 ≥ 3 (paper lines 14 and 248), not an extra assumption.
- The constant C_d = 2 + 20(d+1)(d+2)/(d−1)² ≤ 242 depends only on d. It is not sharp: numerically, sup_m m‖P^m − P^{m−2}‖ ≈ 4.5 on K₃,₃ and sup n|a_n − a_{n−2}| = 3(1 + 1/d).
- This constant, `heatBoundConst` (renamed from `heatConst` on integration to avoid a clash), is unrelated to `Walk.heatConst d K C` in Bootstrap.lean, which is the bootstrap constant inside `g1Const`.
- In `G1_of_completion_regular` and `G1_of_completion_tail_regular`, the (G1) constants depend on d and on the restricted-visits constants K (resp. Ct, ct). They are uniform in the graph exactly to the extent that `RestrictedVisitsMean`/`RestrictedVisitsTail` on `cube G d` is, and that is proved elsewhere.
- The proof uses no orthogonal block projection. The paper's two-root projectors are bounded near λ = ±Δ, because the eigenvectors become nearly orthogonal there. They blow up only at the double root λ² = 4d, which the paper covers with the triangular block power. The Lean route sidesteps both points by feeding inputs only through the outgoing sums Sᵀ R^j g.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset Real

namespace CriticalCounting.HardCore.Walk.HeatProof

open CriticalCounting.HardCore.Walk

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ}

/-- The complementary coefficient: `|(−1/d)^m − (−1/d)^{m−2}| ≤ 2/m` for `d ≥ 2`, `m ≥ 2`. -/
lemma abs_coef_le (hd : 2 ≤ d) {m : ℕ} (hm : 2 ≤ m) :
    |(-(d : ℝ)⁻¹) ^ m - (-(d : ℝ)⁻¹) ^ (m - 2)| ≤ 2 / m := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
  rw [show n + 2 - 2 = n by omega]
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  set x : ℝ := (d : ℝ)⁻¹ with hx
  have hx0 : 0 ≤ x := by positivity
  have hx2 : x ≤ 1 / 2 := by
    rw [hx, one_div]; exact inv_anti₀ (by norm_num) hd2
  have he : (-x) ^ (n + 2) - (-x) ^ n = (-x) ^ n * (x ^ 2 - 1) := by ring
  rw [he, abs_mul, abs_pow, abs_neg, abs_of_nonneg hx0]
  have h1 : |x ^ 2 - 1| ≤ 1 := by
    rw [abs_le]; constructor <;> nlinarith
  have h2 : x ^ n ≤ (1 / 2) ^ n := pow_le_pow_left₀ hx0 hx2 n
  have h3 : ((1 : ℝ) / 2) ^ n ≤ 2 / ((n + 2 : ℕ) : ℝ) := by
    have hc : n + 2 ≤ 2 * 2 ^ n := by
      have := @Nat.lt_two_pow_self (n + 1)
      rw [pow_succ] at this
      omega
    have hc' : ((n + 2 : ℕ) : ℝ) ≤ 2 * 2 ^ n := by exact_mod_cast hc
    rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  calc x ^ n * |x ^ 2 - 1| ≤ x ^ n * 1 := mul_le_mul_of_nonneg_left h1 (pow_nonneg hx0 n)
    _ ≤ (1 / 2) ^ n := by rw [mul_one]; exact h2
    _ ≤ 2 / ((n + 2 : ℕ) : ℝ) := h3

/-- The heat constant `C_d = 2 + 20 (d+1)(d+2)/(d−1)²`. -/
def heatBoundConst (d : ℕ) : ℝ := 2 + 20 * ((d : ℝ) + 1) * ((d : ℝ) + 2) / ((d : ℝ) - 1) ^ 2

lemma heatBoundConst_le (hd : 2 ≤ d) : heatBoundConst d ≤ 242 := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  unfold heatBoundConst
  have hpos : (0 : ℝ) < ((d : ℝ) - 1) ^ 2 := by nlinarith
  rw [show (242 : ℝ) = 2 + 240 by norm_num, add_le_add_iff_left, div_le_iff₀ hpos]
  nlinarith

lemma heatBoundConst_nonneg (hd : 2 ≤ d) : 0 ≤ heatBoundConst d := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  unfold heatBoundConst
  have : 0 ≤ 20 * ((d : ℝ) + 1) * ((d : ℝ) + 2) / ((d : ℝ) - 1) ^ 2 := by positivity
  linarith

/-- **The heat bound for regular graphs** (Appendix C.1): for a `(d + 1)`-regular graph with
`d ≥ 2`, `‖v (P^m − P^{m−2})‖₂ ≤ (C_d/m) ‖v‖₂` for all `m ≥ 2`, `C_d = 2 + 20(d+1)(d+2)/(d−1)²`.
-/
theorem heatBound_regular (hd : 2 ≤ d) (hreg : ∀ v, G.degree v = d + 1) :
    HeatBound G d (heatBoundConst d) := by
  intro m hm v
  have hd1 : 1 ≤ d := by omega
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < d := by linarith
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  set g := rev v with hg
  set L := l2 g with hL
  have hL0 : 0 ≤ L := l2_nonneg g
  have hgv : l2 g = l2 v := l2_rev v
  have hrow : Matrix.vecMul v (nbK G d ^ m - nbK G d ^ (m - 2)) =
      rev ((nbK G d ^ m).mulVec g - (nbK G d ^ (m - 2)).mulVec g) := by
    rw [Matrix.vecMul_sub, vecMul_nbK_pow, vecMul_nbK_pow, rev_sub]
  rw [hrow, l2_rev, nbK_pow_sub_mulVec hd1 hreg g hm, ← hgv]
  set c := (-(d : ℝ)⁻¹) ^ m - (-(d : ℝ)⁻¹) ^ (m - 2) with hc
  set X := (liftXY G d g m).1 - (liftXY G d g (m - 2)).1 with hX
  set X' := (liftXY G d g (m - 1)).1 - (liftXY G d g (m - 1 - 2)).1 with hX'
  set Y := (liftXY G d g m).2 - (liftXY G d g (m - 2)).2 with hY
  have hYX : Y = (-(d : ℝ)⁻¹) • X' := by
    rw [hY, hX', liftXY_snd_eq g m, liftXY_snd_eq g (m - 2), show m - 2 - 1 = m - 1 - 2 by omega,
      smul_sub, neg_smul, neg_smul]
  set s := √((d : ℝ) + 1) with hs
  have hs2 : s * s = (d : ℝ) + 1 := mul_self_sqrt (by positivity)
  set q := (d : ℝ) / ((d : ℝ) - 1) ^ 2 with hq
  have hdm1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  -- the three pieces
  have hT1 : l2 (c • revPow g m) ≤ 2 / m * L := by
    rw [l2_smul, l2_revPow]
    exact mul_le_mul_of_nonneg_right (abs_coef_le hd hm) hL0
  have hT3 : l2 (headLift X : G.Dart → ℝ) ≤ (20 * ((d : ℝ) + 1) * d / ((d : ℝ) - 1) ^ 2) / m * L := by
    rw [l2_headLift hreg]
    calc s * l2 X ≤ s * (20 * s * (q / m) * L) :=
          mul_le_mul_of_nonneg_left (l2_xs_sub_le hd hreg g (by omega)) (sqrt_nonneg _)
      _ = 20 * (s * s) * (q / m) * L := by ring
      _ = (20 * ((d : ℝ) + 1) * d / ((d : ℝ) - 1) ^ 2) / m * L := by rw [hs2, hq]; ring
  have hT2 : l2 (tailLift Y : G.Dart → ℝ) ≤ (40 * ((d : ℝ) + 1) / ((d : ℝ) - 1) ^ 2) / m * L := by
    have hm1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
    have hm1pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
    have hX'b := l2_xs_sub_le hd hreg g (m := m - 1) (by omega)
    rw [hm1] at hX'b
    have hfrac : 1 / ((m : ℝ) - 1) ≤ 2 / m := by
      rw [div_le_div_iff₀ hm1pos hm0]; linarith
    have hA0 : 0 ≤ 20 * ((d : ℝ) + 1) / ((d : ℝ) - 1) ^ 2 * L := by positivity
    rw [l2_tailLift hreg, hYX, l2_smul, abs_neg, abs_inv, Nat.abs_cast]
    calc s * ((d : ℝ)⁻¹ * l2 X') ≤ s * ((d : ℝ)⁻¹ * (20 * s * (q / ((m : ℝ) - 1)) * L)) := by
          gcongr
      _ = 20 * ((d : ℝ) + 1) / ((d : ℝ) - 1) ^ 2 * L * (1 / ((m : ℝ) - 1)) := by
          rw [show s * ((d : ℝ)⁻¹ * (20 * s * (q / ((m : ℝ) - 1)) * L)) =
            (d : ℝ)⁻¹ * 20 * (s * s) * q * L * (1 / ((m : ℝ) - 1)) by ring, hs2, hq]
          field_simp
      _ ≤ 20 * ((d : ℝ) + 1) / ((d : ℝ) - 1) ^ 2 * L * (2 / m) :=
          mul_le_mul_of_nonneg_left hfrac hA0
      _ = (40 * ((d : ℝ) + 1) / ((d : ℝ) - 1) ^ 2) / m * L := by ring
  calc l2 (c • revPow g m + tailLift Y + headLift X)
      ≤ l2 (c • revPow g m + tailLift Y) + l2 (headLift X : G.Dart → ℝ) := l2_add_le _ _
    _ ≤ l2 (c • revPow g m) + l2 (tailLift Y : G.Dart → ℝ) + l2 (headLift X : G.Dart → ℝ) := by
        gcongr; exact l2_add_le _ _
    _ ≤ 2 / m * L + (40 * ((d : ℝ) + 1) / ((d : ℝ) - 1) ^ 2) / m * L +
          (20 * ((d : ℝ) + 1) * d / ((d : ℝ) - 1) ^ 2) / m * L := by gcongr
    _ = heatBoundConst d / m * L := by unfold heatBoundConst; ring

/-- The heat bound with the uniform constant `242` (all `d ≥ 2`). -/
theorem heatBound_regular_242 (hd : 2 ≤ d) (hreg : ∀ v, G.degree v = d + 1) :
    HeatBound G d 242 := by
  intro m hm v
  refine (heatBound_regular hd hreg m hm v).trans ?_
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (heatBoundConst_le hd) hm0.le) (l2_nonneg v)

/-! ### (G1) with the heat hypothesis discharged -/

/-- **(G1) for every graph of maximum degree `≤ d + 1`, `d ≥ 2`**, assuming only expected
restricted visits (`RestrictedVisitsMean`) for the `(d + 1)`-regular completion; the heat bound
is now proved (`heatBound_regular_242` applied to `cube G d`). -/
theorem G1_of_completion_regular (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {K : ℝ}
    (hK : 0 < K) (hvis : RestrictedVisitsMean (cube G d) d K) :
    (∀ j x, ∑ y, greenJ G d j x y ≤ ((d : ℝ) + 1) / d) ∧
    (∀ j x y, greenJ G d j x y ≤ g1Const d K 242 / ((j : ℝ) + 1) ^ 2) ∧
    (∀ x, ∑ y, green G d x y ^ 2 ≤ 2 * K ^ 2 * ((d : ℝ) + 2) * log (2 * Fintype.card V)) :=
  G1_of_completion (by omega) hdeg hK (by norm_num) hvis
    (heatBound_regular_242 hd (cube_degree hdeg))

/-- **(G1) from the restricted-visits tail alone** (the paper's claim as stated), for every
graph of maximum degree `≤ d + 1`, `d ≥ 2`; the heat bound is discharged. -/
theorem G1_of_completion_tail_regular (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    {Ct ct : ℝ} (hCt : 0 < Ct) (hct : 0 < ct) (htail : RestrictedVisitsTail (cube G d) d Ct ct) :
    (∀ j x, ∑ y, greenJ G d j x y ≤ ((d : ℝ) + 1) / d) ∧
    (∀ j x y, greenJ G d j x y ≤ g1Const d (Ct * (1 + 2 / ct)) 242 / ((j : ℝ) + 1) ^ 2) ∧
    (∀ x, ∑ y, green G d x y ^ 2 ≤
      2 * (Ct * (1 + 2 / ct)) ^ 2 * ((d : ℝ) + 2) * log (2 * Fintype.card V)) :=
  G1_of_completion_tail (by omega) hdeg hCt hct (by norm_num) htail
    (heatBound_regular_242 hd (cube_degree hdeg))

end CriticalCounting.HardCore.Walk.HeatProof
