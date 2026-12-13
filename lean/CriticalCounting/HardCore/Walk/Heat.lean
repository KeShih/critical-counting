import CriticalCounting.HardCore.Walk.L2
import CriticalCounting.HardCore.Walk.Bubble

/-!
# Endpoint heat: the `M`-bootstrap and the assembly of (G1) (Appendix C.1)

Paper, Appendix C.1:

> Heat. [...] The same visit estimate applies to any partial sum of distinct rows `B_j(e, ·)` in
> the time index: its decreasing rearrangement is `O(q^{−1/2})`. Furthermore
> `‖P^j − P^{j−2}‖_{2→2} ≤ C/j`. [...]
> Set `M = max_{j≤T,e} (j + 1)‖B_j(e, ·)‖₂ ≥ 1`. By reversal and the middle split,
> `B_j(e, f) ≤ C M²/(j + 1)²`. For `t ≥ 16` average `B_t ≤ B_j P^{t−j}` over even
> `j ∈ [t/4, t/2]`. Each initial partial sum of those rows has decreasing rearrangement bounded by
> `C min(M²/t, q^{−1/2}, t/q)`, using respectively the middle split, restricted visits, and total
> mass. Its squared norm is `O(1 + log M)` [...]. Summation by parts and the even-step power
> bound yield `(t + 1)‖B_t(e, ·)‖₂ ≤ C √(1 + log M)`. Small `t` cost a constant. Maximizing
> implies a uniform bound on `M`; split again and sum over the bounded first and last darts.
> This proves (G1).

## Contents

* `HeatBound G d C` (Prop): `‖v (P^m − P^{m−2})‖₂ ≤ (C/m) ‖v‖₂` for all `m ≥ 2` and all row
  vectors `v` on darts, i.e. `‖P^m − P^{m−2}‖_{2→2} ≤ C/m` (the paper's spectral claim; its
  block algebra is proved in `Walk/Spectral.lean`).
* `sum_sq_le_of_three`: the three-way rearrangement `min(α, κ q^{−1/2}, μ/q)` bound
  `Σ f² ≤ 2κ² (1 + log(1 + (μ²/κ² + 1) α²/κ²))`.
* `sum_sum_kerB_le`: restricted visits for partial sums of distinct dart rows.
* `kerB_le_l2_mul`: the middle split in `ℓ²` form, `B_{a+b}(e, f) ≤ ‖B_a(e, ·)‖ ‖B_b(f̄, ·)‖`,
  and `kerB_entry_le`: `B_j(e, f) ≤ 4A²/(j + 1)²` from `(s + 1)‖B_s‖ ≤ A` for `s ≤ j`.

The bootstrap itself (`row_heat`) and the assembly of (G1) (`G1`) are in `Walk/Bootstrap.lean`;
the transfer to graphs with missing slots (`G1_of_completion`) is in `Walk/Completion.lean`.

## Deviations (of this file and `Walk/Bootstrap.lean`)

* The paper's maximum `M` over `j ≤ T` is replaced by strong induction on `t` (same argument:
  only `B_s` with `s < t` enter the step at `t`).
* `√(1 + log M)` is weakened to `O(√(1 + M))` via `log M ≤ M − 1`; this still closes the
  bootstrap (any `o(M)` bound does) and gives explicit constants.
* The averaging uses `j = ⌊t/4⌋ + 2i`, `i < ⌊t/16⌋` (consecutive exponents `t − j` differ by
  two, which is what "even `j`" is for).
* The graph is only assumed to have maximum degree `≤ d + 1`; the two analytic inputs
  `RestrictedVisitsMean` and `HeatBound` are hypotheses (the paper proves them for the regular
  completion; see `Walk/Completion.lean` for the transfer).
* Restricted visits for partial sums of dart rows is derived from the vertex form with an extra
  factor `d` (`sum_sum_kerB_le`; the dart weight `d^{−j}` fixes the first step).

Update (wave-4 integration, 2026-12-13): `HeatBound` is proved for every `(d+1)`-regular graph with `d ≥ 2` in `Walk/HeatProof/Main.lean` (`heatBound_regular`, constant `≤ 242`; `heatBound_regular_242`).
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset Real

namespace CriticalCounting.HardCore.Walk

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (d : ℕ)

/-- **The heat bound** (Prop; the paper's spectral claim for the nonbacktracking kernel on a
`(d + 1)`-regular graph): `‖P^m − P^{m−2}‖_{2→2} ≤ C/m` for `m ≥ 2`, stated for row vectors. -/
def HeatBound (C : ℝ) : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∀ v : G.Dart → ℝ,
    l2 (Matrix.vecMul v (nbK G d ^ m - nbK G d ^ (m - 2))) ≤ C / m * l2 v

variable {G d}

/-! ### The three-way rearrangement -/

lemma min_le_two_mul_div {A B x : ℝ} (hA : 0 < A) (hB : 0 < B) (hx : 0 < x) :
    min A (B / x) ≤ 2 * B / (x + B / A) := by
  have hpos : 0 < x + B / A := by positivity
  rcases le_total x (B / A) with h | h
  · refine (min_le_left _ _).trans ?_
    rw [le_div_iff₀ hpos]
    have hAx : A * x ≤ B := by
      have := mul_le_mul_of_nonneg_left h hA.le
      rwa [mul_div_cancel₀ _ hA.ne'] at this
    have : A * (x + B / A) = A * x + B := by rw [mul_add, mul_div_cancel₀ _ hA.ne']
    rw [this]
    linarith
  · refine (min_le_right _ _).trans ?_
    rw [div_le_div_iff₀ hx hpos]
    nlinarith

/-- **Three-way rearrangement.** If `0 ≤ f ≤ α`, `Σ_T f ≤ κ √|T|` on every `T`, and
`Σ f ≤ μ`, then `Σ f² ≤ 2κ² (1 + log(1 + (μ²/κ² + 1) α²/κ²))`. -/
theorem sum_sq_le_of_three {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → ℝ)
    (hf : ∀ i, 0 ≤ f i) {α κ μ : ℝ} (hα : 0 < α) (hκ : 0 < κ)
    (hle : ∀ i, f i ≤ α) (hsub : ∀ T : Finset ι, ∑ i ∈ T, f i ≤ κ * √(T.card))
    (htot : ∑ i, f i ≤ μ) :
    ∑ i, f i ^ 2 ≤ 2 * κ ^ 2 * (1 + log (1 + (μ ^ 2 / κ ^ 2 + 1) * α ^ 2 / κ ^ 2)) := by
  set Q : ℕ := ⌈μ ^ 2 / κ ^ 2⌉₊ with hQ
  let φ : ℕ → ℝ := fun q => if q ≤ Q then min (α ^ 2) (κ ^ 2 / q) else μ ^ 2 * ((q : ℝ) ^ 2)⁻¹
  have hmin : ∀ T : Finset ι, ∀ y ∈ T, (∀ z ∈ T, f y ≤ f z) → f y ^ 2 ≤ φ T.card := by
    intro T y hy hmy
    have hc : (0 : ℝ) < T.card := by exact_mod_cast card_pos.2 ⟨y, hy⟩
    have h1 : f y ^ 2 ≤ α ^ 2 := pow_le_pow_left₀ (hf y) (hle y) 2
    have h2 : f y ^ 2 ≤ κ ^ 2 / T.card := min_sq_le_of_sum_le f κ T y hy hmy (hf y) (hsub T)
    have h3 : f y ^ 2 ≤ μ ^ 2 * ((T.card : ℝ) ^ 2)⁻¹ := by
      have hTy : (T.card : ℝ) * f y ≤ μ := by
        calc (T.card : ℝ) * f y = ∑ _z ∈ T, f y := by rw [sum_const, nsmul_eq_mul]
          _ ≤ ∑ z ∈ T, f z := sum_le_sum hmy
          _ ≤ ∑ z, f z := sum_le_sum_of_subset_of_nonneg (subset_univ T) fun z _ _ => hf z
          _ ≤ μ := htot
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      have := pow_le_pow_left₀ (mul_nonneg hc.le (hf y)) hTy 2
      nlinarith [this]
    simp only [φ]
    split_ifs
    · exact le_min h1 h2
    · exact h3
  refine (sum_sq_le_of_min f φ hmin univ).trans ?_
  set n := (univ : Finset ι).card
  rw [← sum_filter_add_sum_filter_not (range n) (fun q => q + 1 ≤ Q)]
  set r : ℝ := κ ^ 2 / α ^ 2 with hr
  have hr0 : 0 < r := by positivity
  -- the bubble part
  have hA : ∑ q ∈ (range n).filter (fun q => q + 1 ≤ Q), φ (q + 1) ≤
      2 * κ ^ 2 * log (1 + (μ ^ 2 / κ ^ 2 + 1) * α ^ 2 / κ ^ 2) := by
    calc ∑ q ∈ (range n).filter (fun q => q + 1 ≤ Q), φ (q + 1)
        = ∑ q ∈ (range n).filter (fun q => q + 1 ≤ Q), min (α ^ 2) (κ ^ 2 / ((q : ℝ) + 1)) := by
          refine sum_congr rfl fun q hq => ?_
          simp only [φ, if_pos (mem_filter.1 hq).2]; push_cast; rfl
      _ ≤ ∑ q ∈ range Q, min (α ^ 2) (κ ^ 2 / ((q : ℝ) + 1)) := by
          refine sum_le_sum_of_subset_of_nonneg ?_ fun q _ _ => by positivity
          intro q hq; rw [mem_filter] at hq; rw [mem_range]; omega
      _ ≤ ∑ q ∈ range Q, 2 * κ ^ 2 * ((q : ℝ) + 1 + r)⁻¹ := by
          refine sum_le_sum fun q _ => ?_
          have := min_le_two_mul_div (pow_pos hα 2) (pow_pos hκ 2) (show (0 : ℝ) < q + 1 by positivity)
          rw [← hr] at this
          rwa [div_eq_mul_inv] at this
      _ = 2 * κ ^ 2 * ∑ q ∈ range Q, ((q : ℝ) + 1 + r)⁻¹ := by rw [mul_sum]
      _ ≤ 2 * κ ^ 2 * (log (Q + r) - log r) :=
          mul_le_mul_of_nonneg_left (sum_inv_shift_le_log hr0 Q) (by positivity)
      _ ≤ 2 * κ ^ 2 * log (1 + (μ ^ 2 / κ ^ 2 + 1) * α ^ 2 / κ ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [← log_div (by positivity) hr0.ne']
          refine log_le_log (by positivity) ?_
          have hQle : (Q : ℝ) ≤ μ ^ 2 / κ ^ 2 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
          rw [div_le_iff₀ hr0, hr]
          have : (1 + (μ ^ 2 / κ ^ 2 + 1) * α ^ 2 / κ ^ 2) * (κ ^ 2 / α ^ 2) =
              κ ^ 2 / α ^ 2 + (μ ^ 2 / κ ^ 2 + 1) := by
            field_simp
          rw [this]
          linarith
  -- the tail part
  have hB : ∑ q ∈ (range n).filter (fun q => ¬ q + 1 ≤ Q), φ (q + 1) ≤ 2 * κ ^ 2 := by
    calc ∑ q ∈ (range n).filter (fun q => ¬ q + 1 ≤ Q), φ (q + 1)
        = ∑ q ∈ (range n).filter (fun q => ¬ q + 1 ≤ Q), μ ^ 2 * (((q + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
          refine sum_congr rfl fun q hq => ?_
          simp only [φ, if_neg (mem_filter.1 hq).2]
      _ = μ ^ 2 * ∑ i ∈ ((range n).filter (fun q => ¬ q + 1 ≤ Q)).map
            ⟨Nat.succ, Nat.succ_injective⟩, ((i : ℝ) ^ 2)⁻¹ := by
          rw [mul_sum, sum_map]; rfl
      _ ≤ μ ^ 2 * ∑ i ∈ Ioo Q (n + 1), ((i : ℝ) ^ 2)⁻¹ := by
          refine mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg ?_
            fun i _ _ => by positivity) (sq_nonneg μ)
          intro i hi
          simp only [mem_map, mem_filter, mem_range, Function.Embedding.coeFn_mk] at hi
          obtain ⟨q, ⟨hq1, hq2⟩, rfl⟩ := hi
          rw [mem_Ioo]; omega
      _ ≤ μ ^ 2 * (2 / (Q + 1)) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast sum_Ioo_inv_sq_le Q (n + 1)) (sq_nonneg μ)
      _ ≤ 2 * κ ^ 2 := by
          have hQ' : μ ^ 2 / κ ^ 2 ≤ Q := Nat.le_ceil _
          have hQ1 : (0 : ℝ) < Q + 1 := by positivity
          rw [div_le_iff₀ (by positivity)] at hQ'
          rw [show μ ^ 2 * (2 / ((Q : ℝ) + 1)) = 2 * μ ^ 2 / (Q + 1) by ring,
            div_le_iff₀ hQ1]
          nlinarith
  have := add_le_add hA hB
  linarith

/-! ### Restricted visits for partial sums of dart rows -/

/-- `#{f : f.snd = y} = deg y`. -/
lemma card_filter_snd (y : V) : (univ.filter (fun f : G.Dart => f.snd = y)).card = G.degree y := by
  rw [← G.dart_fst_fiber_card_eq_degree y]
  refine card_bij (fun f _ => f.symm) ?_ ?_ ?_
  · intro f hf; simp only [mem_filter, mem_univ, true_and] at hf ⊢; rw [symm_fst, hf]
  · intro f _ f' _ h
    have := congrArg SimpleGraph.Dart.symm h
    simpa using this
  · intro f hf
    refine ⟨f.symm, ?_, by simp⟩
    simp only [mem_filter, mem_univ, true_and] at hf ⊢
    rw [symm_snd, hf]

/-- One row of `B_j`, restricted to `T`, is bounded by `d` times a restricted Green sum. -/
lemma sum_kerB_le_greenJ (hd : 1 ≤ d) (e : G.Dart) (T : Finset G.Dart) (j : ℕ) :
    ∑ f ∈ T, kerB G d j e f ≤ d * ∑ y ∈ T.image (·.snd), greenJ G d (j + 1) e.fst y := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  rw [← sum_fiberwise_of_maps_to (g := fun f : G.Dart => f.snd) (t := T.image (·.snd))
    (fun f hf => mem_image_of_mem _ hf), mul_sum]
  refine sum_le_sum fun y _ => ?_
  rw [greenJ_succ_eq, ← mul_assoc, mul_inv_cancel₀ hd0.ne', one_mul]
  calc ∑ f ∈ T.filter (fun f : G.Dart => f.snd = y), kerB G d j e f
      ≤ ∑ f ∈ univ.filter (fun f : G.Dart => f.snd = y), kerB G d j e f := by
        refine sum_le_sum_of_subset_of_nonneg ?_ fun f _ _ => kerB_nonneg _ _ _
        intro f hf; simp only [mem_filter, mem_univ, true_and] at hf ⊢; exact hf.2
    _ ≤ ∑ e' ∈ univ.filter (fun e' : G.Dart => e'.fst = e.fst),
          ∑ f ∈ univ.filter (fun f : G.Dart => f.snd = y), kerB G d j e' f :=
        single_le_sum (f := fun e' => ∑ f ∈ univ.filter (fun f : G.Dart => f.snd = y),
          kerB G d j e' f) (fun e' _ => sum_nonneg fun f _ => kerB_nonneg _ _ _)
          (by simp)

/-- Shifted Green sums over distinct times are bounded by `G`. -/
lemma sum_greenJ_succ_le_green (J : Finset ℕ) (x y : V) :
    ∑ j ∈ J, greenJ G d (j + 1) x y ≤ green G d x y := by
  have : ∑ j ∈ J, greenJ G d (j + 1) x y =
      ∑ i ∈ J.map ⟨Nat.succ, Nat.succ_injective⟩, greenJ G d i x y := by
    rw [sum_map]; rfl
  rw [this, green, ← sum_filter_add_sum_filter_not _ (fun i => i < Fintype.card V)]
  have h0 : ∑ i ∈ (J.map ⟨Nat.succ, Nat.succ_injective⟩).filter
      (fun i => ¬ i < Fintype.card V), greenJ G d i x y = 0 :=
    sum_eq_zero fun i hi => greenJ_eq_zero_of_card_le (by
      simp only [mem_filter] at hi; omega) x y
  rw [h0, add_zero]
  refine sum_le_sum_of_subset_of_nonneg ?_ fun i _ _ => greenJ_nonneg _ _ _
  intro i hi; simp only [mem_filter] at hi; exact mem_range.2 hi.2

/-- **Restricted visits for partial sums of distinct rows:**
`Σ_{f∈T} Σ_{j∈J} B_j(e, f) ≤ d K √|T|`. -/
theorem sum_sum_kerB_le (hd : 1 ≤ d) {K : ℝ} (hK : 0 ≤ K) (hvis : RestrictedVisitsMean G d K)
    (e : G.Dart) (T : Finset G.Dart) (J : Finset ℕ) :
    ∑ f ∈ T, ∑ j ∈ J, kerB G d j e f ≤ d * K * √(T.card) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  rw [sum_comm]
  calc ∑ j ∈ J, ∑ f ∈ T, kerB G d j e f
      ≤ ∑ j ∈ J, d * ∑ y ∈ T.image (·.snd), greenJ G d (j + 1) e.fst y :=
        sum_le_sum fun j _ => sum_kerB_le_greenJ hd e T j
    _ = d * ∑ y ∈ T.image (·.snd), ∑ j ∈ J, greenJ G d (j + 1) e.fst y := by
        rw [← mul_sum, sum_comm]
    _ ≤ d * ∑ y ∈ T.image (·.snd), green G d e.fst y :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun y _ => sum_greenJ_succ_le_green J _ _) hd0.le
    _ ≤ d * (K * √((T.image (·.snd)).card)) :=
        mul_le_mul_of_nonneg_left (hvis _ _) hd0.le
    _ ≤ d * (K * √(T.card)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hK) hd0.le
        exact sqrt_le_sqrt (by exact_mod_cast card_image_le)
    _ = d * K * √(T.card) := by ring

/-! ### The middle split in `ℓ²` form -/

theorem kerB_le_l2_mul (a b : ℕ) (e f : G.Dart) :
    kerB G d (a + b) e f ≤ l2 (kerB G d a e) * l2 (kerB G d b f.symm) := by
  refine (kerB_add_le a b e f).trans ?_
  rw [← l2_comp_symm (kerB G d b f.symm)]
  exact sum_mul_le_l2_mul_l2 _ _

/-- `4 (⌊j/2⌋ + 1)(j − ⌊j/2⌋ + 1) ≥ (j + 1)²`. -/
lemma four_mul_half_ge (j : ℕ) :
    ((j : ℝ) + 1) ^ 2 ≤ 4 * (((j / 2 : ℕ) : ℝ) + 1) * (((j - j / 2 : ℕ) : ℝ) + 1) := by
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' j
  · have h1 : 2 * k / 2 = k := by omega
    have h2 : 2 * k - k = k := by omega
    rw [h1, h2]; push_cast; nlinarith
  · have h1 : (2 * k + 1) / 2 = k := by omega
    have h2 : 2 * k + 1 - k = k + 1 := by omega
    rw [h1, h2]; push_cast; nlinarith

/-- Entry bound from the induction hypothesis: `B_j(e, f) ≤ 4A²/(j + 1)²`. -/
lemma kerB_entry_le {A : ℝ} {j : ℕ}
    (hIH : ∀ s ≤ j, ∀ e : G.Dart, ((s : ℝ) + 1) * l2 (kerB G d s e) ≤ A) (e f : G.Dart) :
    kerB G d j e f ≤ 4 * A ^ 2 / ((j : ℝ) + 1) ^ 2 := by
  set a := j / 2
  set b := j - j / 2
  have hab : a + b = j := by omega
  have h1 := hIH a (by omega) e
  have h2 := hIH b (by omega) f.symm
  have hA : 0 ≤ A := le_trans (mul_nonneg (by positivity) (l2_nonneg _)) h1
  have ha : l2 (kerB G d a e) ≤ A / ((a : ℝ) + 1) := by
    rw [le_div_iff₀ (by positivity), mul_comm]; exact h1
  have hb : l2 (kerB G d b f.symm) ≤ A / ((b : ℝ) + 1) := by
    rw [le_div_iff₀ (by positivity), mul_comm]; exact h2
  have key := kerB_le_l2_mul (d := d) a b e f
  rw [hab] at key
  have hprod : l2 (kerB G d a e) * l2 (kerB G d b f.symm) ≤
      A / ((a : ℝ) + 1) * (A / ((b : ℝ) + 1)) :=
    mul_le_mul ha hb (l2_nonneg _) (by positivity)
  refine key.trans (hprod.trans ?_)
  have h4 := four_mul_half_ge j
  rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
  have : A * A * ((j : ℝ) + 1) ^ 2 ≤ A * A * (4 * ((a : ℝ) + 1) * ((b : ℝ) + 1)) :=
    mul_le_mul_of_nonneg_left h4 (mul_nonneg hA hA)
  nlinarith [this]

end CriticalCounting.HardCore.Walk
