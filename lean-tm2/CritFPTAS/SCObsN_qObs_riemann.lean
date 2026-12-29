import CritFPTAS.SCObsDefsPlan
import Mathlib.Algebra.Order.Field.GeomSum

/-!
# SC-OBS (obligation `scobs`): node `qObs_riemann` (node file)

Round-1 plan: report `formalization/reports/SCOBS-design.md` §11 (convention §11.2), node
`qObs_riemann` (frozen statement `SCObsNodes.lean`, frozen copy `frozen/scobs/SCObsNodes.lean`
l. 147). `may_assume`: none.

Source (observations.md §2, end): "On integration the kernel in the cross terms is bounded by
`C√(kk')/(k+k')`, with bounded row sums on dyadic scales. This proves (O4)". The grid form: the
Riemann sum `Σ_{k<K} ε q_i(t_k)` on `t_k = −k log(1−ε)` is at most `C₃ K_i + ε q_i(0)`.

Proof (pure real analysis; the graph enters only through the nonnegative numbers
`X_j = N_{2^j}(M_{2^j})^{1+1/b}`):
1. `√(a e^{-y}) = √a e^{-y/2}` and `(Σ_j α_j β_j)² = Σ_{j,j'} α_jα_{j'} β_jβ_{j'}`, so
   `q_i(t) = Σ_{j,j'} α_jα_{j'} e^{-(cσ min(t,1) + ct)}`, `σ = (2^j + 2^{j'})/2`,
   `α_j = √(C₂2^jX_j)` (`qObs_riemann_sq`).
2. One pair on the grid: `e^{-(cσ min(t,1)+ct)} ≤ e^{-cσt} + e^{-cσ}e^{-ct}` and the root
   RIEMANN bound `SCClock.riemann_exp` (`Σ_k ε e^{-c t_k} ≤ ε + 1/c`) twice give
   `Σ_k ε e^{-(cσ min(t_k,1)+ct_k)} ≤ ε + (2+1/c)/(cσ)` (`qObs_riemann_pair`). The `ε` terms
   recombine to exactly `ε q_i(0)`.
3. Kernel: `α_jα_{j'}/σ ≤ C₂ ρ^{|j−j'|}(X_j + X_{j'})`, `ρ = 2^{-1/2}` (`qObs_riemann_kern`;
   this is `√(X_jX_{j'}) · 2√(2^{j+j'})/(2^j+2^{j'})` with `√(xy) ≤ (x+y)/2`).
4. Schur test on dyadic scales: row sums `Σ_{j'} ρ^{|j−j'|} ≤ 2/(1−ρ)` (`qObs_riemann_row`),
   so `Σ_{j,j'} ρ^{|j−j'|}(X_j + X_{j'}) ≤ 4/(1−ρ) Σ_j X_j` (`qObs_riemann_schur`).

Constant: `C₃ = (2 + 1/c)/c · C₂ · 4/(1 − 2^{-1/2})`, fixed before the graph (P16).
`|j − j'|` is written `(j − j') + (j' − j)` in `ℕ`.

Reuse: root `CritFPTAS.SCClock.riemann_exp`, `CritFPTAS.SCClock.gridT_bounds`; Mathlib
`Finset.sum_mul_sum`, `Finset.sum_comm`, `Finset.sum_range_reflect`, `Finset.sum_Ico_eq_sum_range`,
`geom_sum_Ico_le_of_lt_one`, `four_mul_le_sq_add`, `Real.sqrt_mul`, `Real.sqrt_sq`,
`Real.sqrt_le_left`, `Real.add_one_le_exp`.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CritFPTAS.SCObs.N

open Finset SimpleGraph Walks SCGreen SCClock

/-- One pair, pointwise in time: `e^{-(cσ min(t,1) + ct)} ≤ e^{-cσt} + e^{-cσ} e^{-ct}`. -/
private lemma qObs_riemann_pt {c σ t : ℝ} (hc : 0 < c) (ht : 0 ≤ t) :
    Real.exp (-(c * σ * min t 1 + c * t)) ≤
      Real.exp (-(c * σ * t)) + Real.exp (-(c * σ)) * Real.exp (-(c * t)) := by
  rcases le_total t 1 with h | h
  · rw [min_eq_left h]
    have h1 : Real.exp (-(c * σ * t + c * t)) ≤ Real.exp (-(c * σ * t)) := by
      apply Real.exp_le_exp.mpr
      have : 0 ≤ c * t := mul_nonneg hc.le ht
      linarith
    have h2 : 0 ≤ Real.exp (-(c * σ)) * Real.exp (-(c * t)) := by positivity
    linarith
  · rw [min_eq_right h, mul_one, ← Real.exp_add, neg_add]
    have : 0 ≤ Real.exp (-(c * σ * t)) := (Real.exp_pos _).le
    linarith

/-- **One pair on the grid**: `Σ_{k<K} ε e^{-(cσ min(t_k,1) + ct_k)} ≤ ε + (2 + 1/c)/(cσ)`. -/
theorem qObs_riemann_pair {c σ ε : ℝ} (hc : 0 < c) (hσ : 0 < σ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (K : ℕ) :
    ∑ k ∈ range K, ε * Real.exp (-(c * σ * min (gridT ε k) 1 + c * gridT ε k)) ≤
      ε + (2 + 1 / c) / (c * σ) := by
  have hcσ : 0 < c * σ := mul_pos hc hσ
  have ht : ∀ k : ℕ, 0 ≤ gridT ε k := fun k => by
    have h1 := (gridT_bounds hε1 k).1
    have h2 : (0 : ℝ) ≤ (k : ℝ) * ε := by positivity
    linarith
  have h1 := riemann_exp hcσ hε0 hε1 K
  have h2 := riemann_exp hc hε0 hε1 K
  have hE : Real.exp (-(c * σ)) ≤ 1 / (c * σ) := by
    rw [Real.exp_neg, ← one_div]
    apply one_div_le_one_div_of_le hcσ
    have := Real.add_one_le_exp (c * σ)
    linarith
  have hE0 : 0 ≤ Real.exp (-(c * σ)) := (Real.exp_pos _).le
  calc ∑ k ∈ range K, ε * Real.exp (-(c * σ * min (gridT ε k) 1 + c * gridT ε k))
      ≤ ∑ k ∈ range K, (ε * Real.exp (-(c * σ * gridT ε k)) +
          Real.exp (-(c * σ)) * (ε * Real.exp (-(c * gridT ε k)))) := by
        refine sum_le_sum fun k _ => ?_
        have := qObs_riemann_pt (σ := σ) hc (ht k)
        calc ε * Real.exp (-(c * σ * min (gridT ε k) 1 + c * gridT ε k))
            ≤ ε * (Real.exp (-(c * σ * gridT ε k)) +
                Real.exp (-(c * σ)) * Real.exp (-(c * gridT ε k))) :=
              mul_le_mul_of_nonneg_left this hε0.le
          _ = _ := by ring
    _ = ∑ k ∈ range K, ε * Real.exp (-(c * σ * gridT ε k)) +
          Real.exp (-(c * σ)) * ∑ k ∈ range K, ε * Real.exp (-(c * gridT ε k)) := by
        rw [sum_add_distrib, mul_sum]
    _ ≤ (ε + 1 / (c * σ)) + Real.exp (-(c * σ)) * (ε + 1 / c) := by
        have := mul_le_mul_of_nonneg_left h2 hE0
        linarith
    _ ≤ (ε + 1 / (c * σ)) + 1 / (c * σ) * (1 + 1 / c) := by
        have h3 : ε + 1 / c ≤ 1 + 1 / c := by linarith
        have h4 : 0 ≤ ε + 1 / c := by positivity
        have := mul_le_mul hE h3 h4 (by positivity)
        linarith
    _ = ε + (2 + 1 / c) / (c * σ) := by
        field_simp
        ring

/-- `√(a e^{y}) = √a · e^{y/2}`. -/
private lemma qObs_riemann_sqrt_exp {a : ℝ} (ha : 0 ≤ a) (y : ℝ) :
    Real.sqrt (a * Real.exp y) = Real.sqrt a * Real.exp (y / 2) := by
  rw [Real.sqrt_mul ha]
  congr 1
  rw [show Real.exp y = Real.exp (y / 2) ^ 2 by rw [sq, ← Real.exp_add, add_halves]]
  exact Real.sqrt_sq (Real.exp_pos _).le

/-- **Expansion of the square**: `q(t) = Σ_{j,j'} α_jα_{j'} e^{-(cσ_{jj'} min(t,1) + ct)}`. -/
theorem qObs_riemann_sq (c C₂ t : ℝ) (hC₂ : 0 ≤ C₂) (N : ℕ) (X : ℕ → ℝ)
    (hX : ∀ j, 0 ≤ X j) :
    (∑ j ∈ range N,
        Real.sqrt (C₂ * 2 ^ j * X j * Real.exp (-(c * 2 ^ j * min t 1 + c * t)))) ^ 2 =
      ∑ j ∈ range N, ∑ j' ∈ range N,
        Real.sqrt (C₂ * 2 ^ j * X j) * Real.sqrt (C₂ * 2 ^ j' * X j') *
          Real.exp (-(c * (((2 : ℝ) ^ j + 2 ^ j') / 2) * min t 1 + c * t)) := by
  have ha : ∀ j : ℕ, 0 ≤ C₂ * (2 : ℝ) ^ j * X j := fun j =>
    mul_nonneg (mul_nonneg hC₂ (pow_nonneg (by norm_num) j)) (hX j)
  rw [sq, sum_mul_sum]
  refine sum_congr rfl fun j _ => sum_congr rfl fun j' _ => ?_
  rw [qObs_riemann_sqrt_exp (ha j), qObs_riemann_sqrt_exp (ha j')]
  have e : Real.exp (-(c * 2 ^ j * min t 1 + c * t) / 2) *
      Real.exp (-(c * 2 ^ j' * min t 1 + c * t) / 2) =
      Real.exp (-(c * (((2 : ℝ) ^ j + 2 ^ j') / 2) * min t 1 + c * t)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [← e]
  ring

/-- **Kernel, ordered pair** `j ≤ j + l`:
`α_jα_{j+l}/σ ≤ C ρ^l (X + Y)` with `ρ² = 1/2`. -/
theorem qObs_riemann_kern {C X Y ρ : ℝ} (hC : 0 ≤ C) (hX : 0 ≤ X) (hY : 0 ≤ Y) (hρ0 : 0 ≤ ρ)
    (hρ : ρ ^ 2 = 1 / 2) (j l : ℕ) :
    Real.sqrt (C * 2 ^ j * X) * Real.sqrt (C * 2 ^ (j + l) * Y) /
        (((2 : ℝ) ^ j + 2 ^ (j + l)) / 2) ≤ C * ρ ^ l * (X + Y) := by
  set P : ℝ := 2 ^ j with hP
  set Q : ℝ := 2 ^ l with hQ
  set R : ℝ := ρ ^ l with hR
  have hPQ : (2 : ℝ) ^ (j + l) = P * Q := by rw [pow_add]
  rw [hPQ]
  have hP0 : 0 < P := by positivity
  have hQ1 : 1 ≤ Q := one_le_pow₀ (by norm_num)
  have hR0 : 0 ≤ R := pow_nonneg hρ0 l
  have hRQ : R ^ 2 * Q = 1 := by
    rw [hR, hQ, ← pow_mul, mul_comm l 2, pow_mul, hρ, ← mul_pow]
    norm_num
  have hσ : 0 < (P + P * Q) / 2 := by positivity
  have hA : 0 ≤ C * P * X := by positivity
  have hB : 0 ≤ C * (P * Q) * Y := by positivity
  rw [div_le_iff₀ hσ, ← Real.sqrt_mul hA, Real.sqrt_le_left (by positivity)]
  have key : 4 * X * Y * Q ^ 2 ≤ (X + Y) ^ 2 * (1 + Q) ^ 2 :=
    mul_le_mul (four_mul_le_sq_add X Y) (pow_le_pow_left₀ (by positivity) (by linarith) 2)
      (by positivity) (by positivity)
  calc C * P * X * (C * (P * Q) * Y) = C ^ 2 * P ^ 2 * R ^ 2 / 4 * (4 * X * Y * Q ^ 2) := by
        linear_combination (-(C ^ 2 * P ^ 2 * X * Y * Q)) * hRQ
    _ ≤ C ^ 2 * P ^ 2 * R ^ 2 / 4 * ((X + Y) ^ 2 * (1 + Q) ^ 2) :=
        mul_le_mul_of_nonneg_left key (by positivity)
    _ = (C * R * (X + Y) * ((P + P * Q) / 2)) ^ 2 := by ring

/-- **Kernel, any pair**: `α_jα_{j'}/σ_{jj'} ≤ C ρ^{|j−j'|} (X_j + X_{j'})`. -/
theorem qObs_riemann_kern2 {C ρ : ℝ} (hC : 0 ≤ C) (hρ0 : 0 ≤ ρ) (hρ : ρ ^ 2 = 1 / 2)
    (X : ℕ → ℝ) (hX : ∀ j, 0 ≤ X j) (j j' : ℕ) :
    Real.sqrt (C * 2 ^ j * X j) * Real.sqrt (C * 2 ^ j' * X j') /
        (((2 : ℝ) ^ j + 2 ^ j') / 2) ≤ C * ρ ^ ((j - j') + (j' - j)) * (X j + X j') := by
  rcases le_total j j' with h | h
  · obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le h
    have e : (j - (j + l)) + (j + l - j) = l := by omega
    rw [e]
    exact qObs_riemann_kern hC (hX j) (hX (j + l)) hρ0 hρ j l
  · obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le h
    have e : (j' + l - j') + (j' - (j' + l)) = l := by omega
    rw [e, mul_comm (Real.sqrt _), add_comm ((2 : ℝ) ^ (j' + l)), add_comm (X (j' + l))]
    exact qObs_riemann_kern hC (hX j') (hX (j' + l)) hρ0 hρ j' l

/-- Finite geometric sums: `Σ_{i<n} ρ^i ≤ 1/(1−ρ)`. -/
private lemma qObs_riemann_geom {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) (n : ℕ) :
    ∑ i ∈ range n, ρ ^ i ≤ 1 / (1 - ρ) := by
  have := geom_sum_Ico_le_of_lt_one (m := 0) (n := n) h0 h1
  rwa [← range_eq_Ico, pow_zero] at this

/-- **Row sums on dyadic scales**: `Σ_{j'<N} ρ^{|j−j'|} ≤ 2/(1−ρ)`. -/
theorem qObs_riemann_row {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) (N j : ℕ) :
    ∑ j' ∈ range N, ρ ^ ((j - j') + (j' - j)) ≤ 2 / (1 - ρ) := by
  have hpos : ∀ n : ℕ, 0 ≤ ρ ^ n := fun n => pow_nonneg h0 n
  rw [← sum_filter_add_sum_filter_not (range N) (fun j' => j' ≤ j)]
  have hA : ∑ j' ∈ (range N).filter (fun j' => j' ≤ j), ρ ^ ((j - j') + (j' - j)) ≤
      1 / (1 - ρ) := by
    calc ∑ j' ∈ (range N).filter (fun j' => j' ≤ j), ρ ^ ((j - j') + (j' - j))
        ≤ ∑ j' ∈ range (j + 1), ρ ^ ((j - j') + (j' - j)) := by
          refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => hpos _
          intro x hx
          rw [mem_filter] at hx
          rw [mem_range]
          omega
      _ = ∑ j' ∈ range (j + 1), ρ ^ (j + 1 - 1 - j') := by
          refine sum_congr rfl fun x hx => ?_
          rw [mem_range] at hx
          congr 1
          omega
      _ = ∑ i ∈ range (j + 1), ρ ^ i := sum_range_reflect (fun i => ρ ^ i) (j + 1)
      _ ≤ 1 / (1 - ρ) := qObs_riemann_geom h0 h1 _
  have hB : ∑ j' ∈ (range N).filter (fun j' => ¬ j' ≤ j), ρ ^ ((j - j') + (j' - j)) ≤
      1 / (1 - ρ) := by
    calc ∑ j' ∈ (range N).filter (fun j' => ¬ j' ≤ j), ρ ^ ((j - j') + (j' - j))
        ≤ ∑ j' ∈ Ico j N, ρ ^ ((j - j') + (j' - j)) := by
          refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => hpos _
          intro x hx
          rw [mem_filter, mem_range] at hx
          rw [mem_Ico]
          omega
      _ = ∑ i ∈ range (N - j), ρ ^ ((j - (j + i)) + (j + i - j)) := sum_Ico_eq_sum_range _ _ _
      _ = ∑ i ∈ range (N - j), ρ ^ i := by
          refine sum_congr rfl fun i _ => ?_
          congr 1
          omega
      _ ≤ 1 / (1 - ρ) := qObs_riemann_geom h0 h1 _
  have e : 2 / (1 - ρ) = 1 / (1 - ρ) + 1 / (1 - ρ) := by ring
  rw [e]
  exact add_le_add hA hB

/-- **Schur test**: `Σ_{j,j'<N} ρ^{|j−j'|} (X_j + X_{j'}) ≤ 4/(1−ρ) Σ_{j<N} X_j`. -/
theorem qObs_riemann_schur {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) (N : ℕ) (X : ℕ → ℝ)
    (hX : ∀ j, 0 ≤ X j) :
    ∑ j ∈ range N, ∑ j' ∈ range N, ρ ^ ((j - j') + (j' - j)) * (X j + X j') ≤
      4 / (1 - ρ) * ∑ j ∈ range N, X j := by
  have hsplit : ∑ j ∈ range N, ∑ j' ∈ range N, ρ ^ ((j - j') + (j' - j)) * (X j + X j') =
      ∑ j ∈ range N, X j * ∑ j' ∈ range N, ρ ^ ((j - j') + (j' - j)) +
        ∑ j ∈ range N, X j * ∑ j' ∈ range N, ρ ^ ((j - j') + (j' - j)) := by
    have e1 : ∑ j ∈ range N, ∑ j' ∈ range N, ρ ^ ((j - j') + (j' - j)) * (X j + X j') =
        ∑ j ∈ range N, ∑ j' ∈ range N, ρ ^ ((j - j') + (j' - j)) * X j +
          ∑ j ∈ range N, ∑ j' ∈ range N, ρ ^ ((j - j') + (j' - j)) * X j' := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      rw [← sum_add_distrib]
      refine sum_congr rfl fun j' _ => ?_
      ring
    rw [e1]
    congr 1
    · refine sum_congr rfl fun j _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun j' _ => ?_
      ring
    · rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun j' _ => ?_
      rw [add_comm (j' - j)]
      ring
  rw [hsplit]
  have hrow : ∀ j ∈ range N, X j * ∑ j' ∈ range N, ρ ^ ((j - j') + (j' - j)) ≤
      X j * (2 / (1 - ρ)) := fun j _ =>
    mul_le_mul_of_nonneg_left (qObs_riemann_row h0 h1 N j) (hX j)
  have h2 := sum_le_sum hrow
  rw [← sum_mul] at h2
  have e : 4 / (1 - ρ) * ∑ j ∈ range N, X j =
      (∑ j ∈ range N, X j) * (2 / (1 - ρ)) + (∑ j ∈ range N, X j) * (2 / (1 - ρ)) := by ring
  rw [e]
  exact add_le_add h2 h2

/-- `ρ = 2^{-1/2}`: `0 ≤ ρ`, `ρ² = 1/2`, `ρ < 1`. -/
private lemma qObs_riemann_rho :
    0 ≤ (Real.sqrt 2)⁻¹ ∧ ((Real.sqrt 2)⁻¹) ^ 2 = 1 / 2 ∧ (Real.sqrt 2)⁻¹ < 1 := by
  have h0 : 0 ≤ (Real.sqrt 2)⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg 2)
  have h2 : ((Real.sqrt 2)⁻¹) ^ 2 = 1 / 2 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]
  refine ⟨h0, h2, ?_⟩
  nlinarith

/-- **Core inequality** (abstract form of `qObs_riemann`, any `N` and any `X ≥ 0`). -/
theorem qObs_riemann_core {c C₂ : ℝ} (hc : 0 < c) (hC₂ : 0 ≤ C₂) (N : ℕ) (X : ℕ → ℝ)
    (hX : ∀ j, 0 ≤ X j) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (K : ℕ) :
    ∑ k ∈ range K, ε * (∑ j ∈ range N, Real.sqrt (C₂ * 2 ^ j * X j *
        Real.exp (-(c * 2 ^ j * min (gridT ε k) 1 + c * gridT ε k)))) ^ 2 ≤
      (2 + 1 / c) / c * (C₂ * (4 / (1 - (Real.sqrt 2)⁻¹))) * ∑ j ∈ range N, X j +
        ε * (∑ j ∈ range N, Real.sqrt (C₂ * 2 ^ j * X j *
          Real.exp (-(c * 2 ^ j * min 0 1 + c * 0)))) ^ 2 := by
  obtain ⟨hρ0, hρ2, hρ1⟩ := qObs_riemann_rho
  set ρ := (Real.sqrt 2)⁻¹ with hρdef
  set M := 2 + 1 / c with hM
  have hM0 : 0 ≤ M := by positivity
  set α : ℕ → ℝ := fun j => Real.sqrt (C₂ * 2 ^ j * X j) with hα
  have hα0 : ∀ j, 0 ≤ α j := fun j => Real.sqrt_nonneg _
  have hσ : ∀ j j' : ℕ, 0 < ((2 : ℝ) ^ j + 2 ^ j') / 2 := fun j j' => by positivity
  -- the value at `t = 0`
  have hq0 : (∑ j ∈ range N, Real.sqrt (C₂ * 2 ^ j * X j *
      Real.exp (-(c * 2 ^ j * min 0 1 + c * 0)))) ^ 2 =
      ∑ j ∈ range N, ∑ j' ∈ range N, α j * α j' := by
    have h0 : ∀ j : ℕ, Real.sqrt (C₂ * 2 ^ j * X j *
        Real.exp (-(c * 2 ^ j * min 0 1 + c * 0))) = α j := fun j => by
      simp [hα]
    rw [sum_congr rfl fun j _ => h0 j, sq, sum_mul_sum]
  rw [hq0]
  calc ∑ k ∈ range K, ε * (∑ j ∈ range N, Real.sqrt (C₂ * 2 ^ j * X j *
        Real.exp (-(c * 2 ^ j * min (gridT ε k) 1 + c * gridT ε k)))) ^ 2
      = ∑ k ∈ range K, ∑ j ∈ range N, ∑ j' ∈ range N, α j * α j' *
          (ε * Real.exp (-(c * (((2 : ℝ) ^ j + 2 ^ j') / 2) * min (gridT ε k) 1 +
            c * gridT ε k))) := by
        refine sum_congr rfl fun k _ => ?_
        rw [qObs_riemann_sq c C₂ (gridT ε k) hC₂ N X hX, mul_sum]
        refine sum_congr rfl fun j _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun j' _ => ?_
        simp only [hα]
        ring
    _ = ∑ j ∈ range N, ∑ j' ∈ range N, ∑ k ∈ range K, α j * α j' *
          (ε * Real.exp (-(c * (((2 : ℝ) ^ j + 2 ^ j') / 2) * min (gridT ε k) 1 +
            c * gridT ε k))) := by
        rw [sum_comm]
        refine sum_congr rfl fun j _ => ?_
        rw [sum_comm]
    _ = ∑ j ∈ range N, ∑ j' ∈ range N, α j * α j' * ∑ k ∈ range K,
          ε * Real.exp (-(c * (((2 : ℝ) ^ j + 2 ^ j') / 2) * min (gridT ε k) 1 +
            c * gridT ε k)) := by
        refine sum_congr rfl fun j _ => sum_congr rfl fun j' _ => ?_
        rw [mul_sum]
    _ ≤ ∑ j ∈ range N, ∑ j' ∈ range N, α j * α j' *
          (ε + M / (c * (((2 : ℝ) ^ j + 2 ^ j') / 2))) := by
        refine sum_le_sum fun j _ => sum_le_sum fun j' _ => ?_
        exact mul_le_mul_of_nonneg_left (qObs_riemann_pair hc (hσ j j') hε0 hε1 K)
          (mul_nonneg (hα0 j) (hα0 j'))
    _ = ε * ∑ j ∈ range N, ∑ j' ∈ range N, α j * α j' +
          M / c * ∑ j ∈ range N, ∑ j' ∈ range N,
            α j * α j' / (((2 : ℝ) ^ j + 2 ^ j') / 2) := by
        rw [mul_sum, mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun j _ => ?_
        rw [mul_sum, mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun j' _ => ?_
        have := hσ j j'
        field_simp
    _ ≤ ε * ∑ j ∈ range N, ∑ j' ∈ range N, α j * α j' +
          M / c * ∑ j ∈ range N, ∑ j' ∈ range N,
            C₂ * ρ ^ ((j - j') + (j' - j)) * (X j + X j') := by
        have hMc : 0 ≤ M / c := div_nonneg hM0 hc.le
        have : ∑ j ∈ range N, ∑ j' ∈ range N, α j * α j' / (((2 : ℝ) ^ j + 2 ^ j') / 2) ≤
            ∑ j ∈ range N, ∑ j' ∈ range N, C₂ * ρ ^ ((j - j') + (j' - j)) * (X j + X j') :=
          sum_le_sum fun j _ => sum_le_sum fun j' _ =>
            qObs_riemann_kern2 hC₂ hρ0 hρ2 X hX j j'
        have := mul_le_mul_of_nonneg_left this hMc
        linarith
    _ ≤ ε * ∑ j ∈ range N, ∑ j' ∈ range N, α j * α j' +
          M / c * (C₂ * (4 / (1 - ρ) * ∑ j ∈ range N, X j)) := by
        have hMc : 0 ≤ M / c := div_nonneg hM0 hc.le
        have e : ∑ j ∈ range N, ∑ j' ∈ range N, C₂ * ρ ^ ((j - j') + (j' - j)) * (X j + X j') =
            C₂ * ∑ j ∈ range N, ∑ j' ∈ range N, ρ ^ ((j - j') + (j' - j)) * (X j + X j') := by
          rw [mul_sum]
          refine sum_congr rfl fun j _ => ?_
          rw [mul_sum]
          refine sum_congr rfl fun j' _ => ?_
          ring
        rw [e]
        have := mul_le_mul_of_nonneg_left (qObs_riemann_schur hρ0 hρ1 N X hX) hC₂
        have := mul_le_mul_of_nonneg_left this hMc
        linarith
    _ = M / c * (C₂ * (4 / (1 - ρ))) * ∑ j ∈ range N, X j +
          ε * ∑ j ∈ range N, ∑ j' ∈ range N, α j * α j' := by ring

/-- **`∫ q_i ≤ C K_i`, grid form** (observations.md §2, end: "On integration the kernel in the
cross terms is bounded by `C√(kk')/(k+k')`, with bounded row sums on dyadic scales. This proves
(O4)"). On the grid `t_k = −k log(1−ε)` the Riemann sum costs one extra `ε q_i(0)` (the summand is
decreasing and `t_{k+1} − t_k ≥ ε`). Pure real analysis; no graph hypothesis. May assume: none.
(Frozen statement `SCObs.qObs_riemann`, verbatim.) -/
theorem qObs_riemann {c C₂ : ℝ} (hc : 0 < c) (hC₂ : 0 ≤ C₂) :
    ∃ C₃ : ℝ, 0 ≤ C₃ ∧ ∀ {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
      [DecidableRel H.Adj] (d : ℕ) (D : Finset V) (b : ℝ) (i : V) (ε : ℝ), 0 < ε → ε < 1 →
      ∀ K : ℕ, Qsum ε (qObs H d D b C₂ c) K i ≤
        C₃ * Kobs H d D b i + ε * qObs H d D b C₂ c i 0 := by
  obtain ⟨_, _, hρ1⟩ := qObs_riemann_rho
  refine ⟨(2 + 1 / c) / c * (C₂ * (4 / (1 - (Real.sqrt 2)⁻¹))), ?_, ?_⟩
  · have : 0 < 1 - (Real.sqrt 2)⁻¹ := by linarith
    positivity
  · intro V _ _ H _ d D b i ε hε0 hε1 K
    have hX : ∀ j : ℕ, 0 ≤ Nk D b (2 ^ j) (Mk H d D i (2 ^ j)) ^ (1 + 1 / b) := fun j => by
      unfold Nk
      exact Real.rpow_nonneg (Real.rpow_nonneg (mul_nonneg (by positivity)
        (sum_nonneg fun z _ => Real.rpow_nonneg (abs_nonneg _) _)) _) _
    unfold Qsum qObs Kobs
    exact qObs_riemann_core hc hC₂ (Fintype.card V + 1)
      (fun j => Nk D b (2 ^ j) (Mk H d D i (2 ^ j)) ^ (1 + 1 / b)) hX hε0 hε1 K

/-- The name used in the prover task text (same type as `qObs_riemann`). -/
theorem qObs_riemann_proof {c C₂ : ℝ} (hc : 0 < c) (hC₂ : 0 ≤ C₂) :
    ∃ C₃ : ℝ, 0 ≤ C₃ ∧ ∀ {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
      [DecidableRel H.Adj] (d : ℕ) (D : Finset V) (b : ℝ) (i : V) (ε : ℝ), 0 < ε → ε < 1 →
      ∀ K : ℕ, Qsum ε (qObs H d D b C₂ c) K i ≤
        C₃ * Kobs H d D b i + ε * qObs H d D b C₂ c i 0 :=
  qObs_riemann hc hC₂

end CritFPTAS.SCObs.N
