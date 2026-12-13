import CriticalCounting.HardCore.Walk.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.PSeries
import Mathlib.Data.Nat.Sqrt

/-!
# Restricted visits and the logarithmic row bubble (Appendix C.1, third bound of (G1))

Paper, Appendix C.1:

> Restricted visits. The number of vertices of any fixed `m`-set visited before the first repeat
> has tail `C e^{−c k²/m}` at `k`. [...] In particular expected restricted visits are `O(√m)`.
> The rank-`q` decreasing value of `G(x, ·)` is `O(q^{−1/2})`, giving the logarithmic bubble.

and the third bound of (G1): `Σ_y G(x, y)² ≤ C log(2n)`.

## Contents

* `sum_sq_le_of_min`: the rearrangement principle behind "rank-`q` decreasing value": if, on
  every subset `T`, the square of a minimal value is at most `φ |T|`, then
  `Σ_{y∈s} f(y)² ≤ Σ_{q=1}^{|s|} φ(q)` (peel off a minimum, induct).
* `sum_inv_shift_le_log`, `sum_range_inv_le`: `Σ_{q<N} 1/(q + 1 + r) ≤ log(N + r) − log r` and
  `Σ_{q=1}^N 1/q ≤ 1 + log N` (elementary, no integrals).
* `sum_sq_le_of_subset_sum_le`: **the rank deduction**: `f ≥ 0` with `Σ_{y∈T} f(y) ≤ K √|T|`
  for every `T` gives `Σ_y f(y)² ≤ K² (1 + log n)`.
* `RestrictedVisitsMean G d K`: expected restricted visits `Σ_{y∈S} G(x, y) ≤ K √|S|` (Prop).
* `bubble_of_restrictedVisits`: **the third bound of (G1)** from it:
  `Σ_y G(x, y)² ≤ K² (1 + log n) ≤ 2 K² log(2n)`.
* `visitMass G d x S k`: the `d^{−j}`-mass of the simple paths from `x` whose last vertex is
  their `k`-th vertex in `S` (the weight of the event "at least `k` vertices of `S` are visited
  before the first repeat"; the probability of following a given simple path of length `j ≥ 1`
  from a loose start is `(d/(d+1)) d^{−j}`).
* `RestrictedVisitsTail G d C c`: the paper's tail claim `visitMass ≤ C e^{−c k²/|S|}` (Prop).
* `restrictedVisitsMean_of_tail`: tail ⇒ mean with `K = C (1 + 2/c)` (proved).

## Deviations

* The tail claim itself (port matrices, collision lower bound, entropy) is not proved here; it
  is the Prop `RestrictedVisitsTail` (see `Walk/Ports.lean` for its proved algebraic steps).
* The decreasing rearrangement is replaced by the equivalent "peel off a minimum" induction.

Update (wave-4 integration, 2026-12-13): `RestrictedVisitsTail G d (3e¹²) (1/(16(4d+5)))` is proved for every graph of maximum degree `≤ d + 1` with `d ≥ 2` (`Visits.restrictedVisitsTail`, `Walk/Visits/Tail.lean`; `RestrictedVisitsMean` follows, `Visits.restrictedVisitsMean`). With the heat bound this gives (G1) unconditionally (`Visits.G1_unconditional`).
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset Real

namespace CriticalCounting.HardCore.Walk

/-! ### The rearrangement principle -/

/-- **Rearrangement.** If on every finite set `T` a minimal value `f y` of `f` on `T` has
`f y ^ 2 ≤ φ |T|`, then `Σ_{y ∈ s} f y ^ 2 ≤ Σ_{q < |s|} φ (q + 1)`. -/
theorem sum_sq_le_of_min {ι : Type*} [DecidableEq ι] (f : ι → ℝ) (φ : ℕ → ℝ)
    (h : ∀ T : Finset ι, ∀ y ∈ T, (∀ z ∈ T, f y ≤ f z) → f y ^ 2 ≤ φ T.card)
    (s : Finset ι) : ∑ y ∈ s, f y ^ 2 ≤ ∑ q ∈ range s.card, φ (q + 1) := by
  induction hn : s.card generalizing s with
  | zero => rw [card_eq_zero] at hn; simp [hn]
  | succ n ih =>
    have hs : s.Nonempty := by rw [← card_pos, hn]; omega
    obtain ⟨y, hy, hmin⟩ := s.exists_min_image f hs
    have hcard : (s.erase y).card = n := by rw [card_erase_of_mem hy, hn]; rfl
    rw [← add_sum_erase s _ hy, sum_range_succ, add_comm]
    refine add_le_add (ih _ hcard) ?_
    rw [← hn]
    exact h s y hy hmin

/-- On a set `T` with `Σ_T f ≤ K √|T|`, a minimal nonnegative value has `f y ^ 2 ≤ K² / |T|`. -/
lemma min_sq_le_of_sum_le {ι : Type*} (f : ι → ℝ) (K : ℝ) (T : Finset ι) (y : ι) (hy : y ∈ T)
    (hmin : ∀ z ∈ T, f y ≤ f z) (hf : 0 ≤ f y) (hT : ∑ z ∈ T, f z ≤ K * √(T.card)) :
    f y ^ 2 ≤ K ^ 2 / T.card := by
  have hc : (0 : ℝ) < T.card := by exact_mod_cast card_pos.2 ⟨y, hy⟩
  have h1 : (T.card : ℝ) * f y ≤ K * √(T.card) := by
    calc (T.card : ℝ) * f y = ∑ _z ∈ T, f y := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ z ∈ T, f z := sum_le_sum hmin
      _ ≤ _ := hT
  have hs : √(T.card : ℝ) ^ 2 = T.card := sq_sqrt hc.le
  have hsp : 0 < √(T.card : ℝ) := sqrt_pos.2 hc
  -- f y ≤ K / √|T|
  have h2 : f y * √(T.card : ℝ) ≤ K := by
    have h1' : √(T.card : ℝ) * (f y * √(T.card : ℝ)) ≤ √(T.card : ℝ) * K := by
      have e : √(T.card : ℝ) * (f y * √(T.card : ℝ)) = (T.card : ℝ) * f y := by
        rw [show √(T.card : ℝ) * (f y * √(T.card : ℝ)) = (√(T.card : ℝ)) ^ 2 * f y by ring, hs]
      rw [e, mul_comm (√(T.card : ℝ)) K]
      exact h1
    exact le_of_mul_le_mul_left h1' hsp
  rw [le_div_iff₀ hc, ← hs]
  have : (f y * √(T.card : ℝ)) ^ 2 ≤ K ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hf hsp.le) h2 2
  nlinarith [this]

/-! ### Harmonic sums -/

/-- `Σ_{q<N} 1/(q + 1 + r) ≤ log(N + r) − log r` for `r > 0`. -/
lemma sum_inv_shift_le_log {r : ℝ} (hr : 0 < r) (N : ℕ) :
    ∑ q ∈ range N, ((q : ℝ) + 1 + r)⁻¹ ≤ log (N + r) - log r := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ]
    have hN : (0 : ℝ) < N + r := by positivity
    have hN1 : (0 : ℝ) < N + 1 + r := by positivity
    have key : log (N + r) - log (N + 1 + r) ≤ -((N : ℝ) + 1 + r)⁻¹ := by
      rw [← log_div hN.ne' hN1.ne']
      calc log ((N + r) / (N + 1 + r)) ≤ (N + r) / (N + 1 + r) - 1 :=
            log_le_sub_one_of_pos (div_pos hN hN1)
        _ = -((N : ℝ) + 1 + r)⁻¹ := by field_simp; ring
    push_cast
    linarith

/-- `Σ_{q=1}^N 1/q ≤ 1 + log N`. -/
lemma sum_range_inv_le (N : ℕ) : ∑ q ∈ range N, ((q : ℝ) + 1)⁻¹ ≤ 1 + log N := by
  cases N with
  | zero => simp
  | succ N =>
    rw [sum_range_succ']
    have := sum_inv_shift_le_log (r := 1) one_pos N
    simp only [log_one, sub_zero] at this
    push_cast at this ⊢
    simp only [zero_add, inv_one]
    linarith

/-! ### The rank deduction and the bubble -/

/-- **Rank deduction.** If `f ≥ 0` and `Σ_{y∈T} f y ≤ K √|T|` for every finite set `T`, then
`Σ_{y∈s} f y² ≤ K² (1 + log |s|)`. -/
theorem sum_sq_le_of_subset_sum_le {ι : Type*} [DecidableEq ι] (f : ι → ℝ) (hf : ∀ y, 0 ≤ f y)
    (K : ℝ) (hK : ∀ T : Finset ι, ∑ y ∈ T, f y ≤ K * √(T.card)) (s : Finset ι) :
    ∑ y ∈ s, f y ^ 2 ≤ K ^ 2 * (1 + log s.card) := by
  have := sum_sq_le_of_min f (fun q => K ^ 2 / q)
    (fun T y hy hmin => min_sq_le_of_sum_le f K T y hy hmin (hf y) (hK T)) s
  refine this.trans ?_
  simp only [div_eq_mul_inv, ← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg K)
  have := sum_range_inv_le s.card
  push_cast
  exact this

/-- `1 + log n ≤ 2 log (2n)` for `n ≥ 1`. -/
lemma one_add_log_le_two_log_two_mul {n : ℕ} (hn : 1 ≤ n) :
    1 + log n ≤ 2 * log (2 * n) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hl : 0 ≤ log (n : ℝ) := log_nonneg hn'
  have h2 : (1 : ℝ) / 2 ≤ log 2 := by
    have := one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num); norm_num at this ⊢
    linarith
  rw [log_mul (by norm_num) (by positivity)]
  nlinarith

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (d : ℕ)

/-- **Expected restricted visits are `O(√m)`** (Prop): the `d^{−j}`-weighted number of vertices
of any `S` visited by the simple prefix from `x` is at most `K √|S|`. -/
def RestrictedVisitsMean (K : ℝ) : Prop :=
  ∀ (x : V) (S : Finset V), ∑ y ∈ S, green G d x y ≤ K * √(S.card)

/-- **The logarithmic row bubble (third bound of (G1))**, from expected restricted visits:
`Σ_y G(x, y)² ≤ K² (1 + log n)`. -/
theorem bubble_of_restrictedVisits {K : ℝ} (h : RestrictedVisitsMean G d K) (x : V) :
    ∑ y, green G d x y ^ 2 ≤ K ^ 2 * (1 + log (Fintype.card V)) :=
  sum_sq_le_of_subset_sum_le (green G d x) (green_nonneg x) K (h x) univ

/-- The bubble in the paper's form `Σ_y G(x, y)² ≤ C log(2n)`, `C = 2K²`. -/
theorem bubble_log_two_mul {K : ℝ} (h : RestrictedVisitsMean G d K) (x : V) :
    ∑ y, green G d x y ^ 2 ≤ 2 * K ^ 2 * log (2 * Fintype.card V) := by
  have hn : 1 ≤ Fintype.card V := Fintype.card_pos_iff.2 ⟨x⟩
  calc _ ≤ K ^ 2 * (1 + log (Fintype.card V)) := bubble_of_restrictedVisits G d h x
    _ ≤ K ^ 2 * (2 * log (2 * Fintype.card V)) :=
        mul_le_mul_of_nonneg_left (one_add_log_le_two_log_two_mul hn) (sq_nonneg K)
    _ = _ := by ring

/-! ### The tail form of restricted visits -/

/-- The `d^{−j}`-mass of the simple paths from `x` whose current end lies in `S` and which
contain exactly `k` vertices of `S`: the weight of the event "the `k`-th vertex of `S` is
visited before the first repeat". -/
def visitMass (x : V) (S : Finset V) (k : ℕ) : ℝ :=
  ∑ j ∈ range (Fintype.card V), ∑ p ∈ spaths G j x,
    if (∃ y ∈ S, p.head? = some y) ∧ p.countP (· ∈ S) = k then ((d : ℝ) ^ j)⁻¹ else 0

/-- **Restricted visits, tail form** (Prop; the paper's claim): the number of vertices of any
fixed `m`-set visited before the first repeat has tail `C e^{−c k²/m}` at `k`. -/
def RestrictedVisitsTail (C c : ℝ) : Prop :=
  ∀ (x : V) (S : Finset V) (k : ℕ), visitMass G d x S k ≤ C * exp (-(c * k ^ 2 / S.card))

variable {G d}

lemma visitMass_nonneg (x : V) (S : Finset V) (k : ℕ) : 0 ≤ visitMass G d x S k :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split_ifs <;> positivity

/-- A simple path contains at most `|S|` vertices of `S`. -/
lemma countP_le_card {p : List V} (hp : p.Nodup) (S : Finset V) :
    p.countP (· ∈ S) ≤ S.card := by
  rw [List.countP_eq_length_filter]
  have hnd : (p.filter (· ∈ S)).Nodup := hp.filter _
  rw [← List.toFinset_card_of_nodup hnd]
  refine card_le_card fun y hy => ?_
  simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hy
  exact hy.2

/-- The restricted Green sum is the sum of the visit masses over `k = 1, …, |S|`. -/
lemma sum_green_eq_sum_visitMass (x : V) (S : Finset V) :
    ∑ y ∈ S, green G d x y = ∑ k ∈ Icc 1 S.card, visitMass G d x S k := by
  simp only [green, greenJ, visitMass]
  rw [sum_comm (s := Icc 1 S.card)]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm (s := Icc 1 S.card), sum_comm]
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨hlen, -, hnd, -⟩ := mem_spaths.1 hp
  obtain ⟨v, p', rfl⟩ : ∃ v p', p = v :: p' := List.exists_cons_of_ne_nil (by
    intro h; simp [h] at hlen)
  simp only [List.head?_cons, Option.some.injEq]
  rw [sum_ite_eq]
  by_cases hv : v ∈ S
  · rw [if_pos hv]
    have hk1 : 1 ≤ (v :: p').countP (· ∈ S) := by
      rw [List.countP_cons]; simp [hv]
    have hk2 := countP_le_card hnd S
    have hS : ∃ y ∈ S, v = y := ⟨v, hv, rfl⟩
    simp only [hS, true_and]
    rw [Finset.sum_ite_eq, if_pos (mem_Icc.2 ⟨hk1, hk2⟩)]
  · rw [if_neg hv]
    refine (sum_eq_zero fun k _ => ?_).symm
    rw [if_neg]
    rintro ⟨⟨y, hy, rfl⟩, -⟩
    exact hv hy

/-- `Σ_{k=1}^m e^{−c k²/m} ≤ (1 + 2/c) √m` for `c > 0`. -/
lemma sum_exp_neg_sq_le {c : ℝ} (hc : 0 < c) (m : ℕ) :
    ∑ k ∈ Icc 1 m, exp (-(c * k ^ 2 / m)) ≤ (1 + 2 / c) * √m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  set a := Nat.sqrt m with ha
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have ha_le : a ≤ m := Nat.sqrt_le_self m
  have hsplit : Icc 1 m = Icc 1 a ∪ Ioo a (m + 1) := by
    ext k; simp only [mem_union, mem_Icc, mem_Ioo]; omega
  have hdisj : Disjoint (Icc 1 a) (Ioo a (m + 1)) := by
    rw [disjoint_left]; intro k h1 h2; simp only [mem_Icc, mem_Ioo] at h1 h2; omega
  rw [hsplit, sum_union hdisj]
  have hsq : (a : ℝ) ≤ √m := by
    rw [show (a : ℝ) = √((a : ℝ) ^ 2) from (sqrt_sq (by positivity)).symm]
    exact sqrt_le_sqrt (by exact_mod_cast Nat.sqrt_le' m)
  have hlt : √(m : ℝ) < a + 1 := by
    rw [sqrt_lt' (by positivity)]
    exact_mod_cast Nat.lt_succ_sqrt' m
  -- first part: each term ≤ 1
  have h1 : ∑ k ∈ Icc 1 a, exp (-(c * k ^ 2 / m)) ≤ √m := by
    calc ∑ k ∈ Icc 1 a, exp (-(c * (k : ℝ) ^ 2 / m)) ≤ ∑ _k ∈ Icc 1 a, (1 : ℝ) :=
          sum_le_sum fun k _ => exp_le_one_iff.2 (by
            have : 0 ≤ c * (k : ℝ) ^ 2 / m := by positivity
            linarith)
      _ = a := by simp
      _ ≤ √m := hsq
  -- second part: e^{-t} ≤ 1/t
  have h2 : ∑ k ∈ Ioo a (m + 1), exp (-(c * k ^ 2 / m)) ≤ 2 / c * √m := by
    have hterm : ∀ k ∈ Ioo a (m + 1), exp (-(c * (k : ℝ) ^ 2 / m)) ≤ m / c * ((k : ℝ) ^ 2)⁻¹ := by
      intro k hk
      have hk0 : (0 : ℝ) < k := by
        have : 0 < k := by simp only [mem_Ioo] at hk; omega
        exact_mod_cast this
      have ht : 0 < c * (k : ℝ) ^ 2 / m := by positivity
      rw [exp_neg, inv_le_comm₀ (exp_pos _) (by positivity)]
      calc (m / c * ((k : ℝ) ^ 2)⁻¹)⁻¹ = c * (k : ℝ) ^ 2 / m := by field_simp
        _ ≤ c * (k : ℝ) ^ 2 / m + 1 := by linarith
        _ ≤ exp (c * (k : ℝ) ^ 2 / m) := by linarith [add_one_le_exp (c * (k : ℝ) ^ 2 / m)]
    calc ∑ k ∈ Ioo a (m + 1), exp (-(c * (k : ℝ) ^ 2 / m))
        ≤ ∑ k ∈ Ioo a (m + 1), m / c * ((k : ℝ) ^ 2)⁻¹ := sum_le_sum hterm
      _ = m / c * ∑ k ∈ Ioo a (m + 1), ((k : ℝ) ^ 2)⁻¹ := by rw [mul_sum]
      _ ≤ m / c * (2 / (a + 1)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact_mod_cast sum_Ioo_inv_sq_le a (m + 1)
      _ ≤ 2 / c * √m := by
          have hpos : (0 : ℝ) < a + 1 := by positivity
          rw [show (m : ℝ) / c * (2 / (a + 1)) = 2 / c * (m / (a + 1)) by ring]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [div_le_iff₀ hpos]
          have e : (m : ℝ) = √(m : ℝ) * √(m : ℝ) := (mul_self_sqrt hm'.le).symm
          calc (m : ℝ) = √(m : ℝ) * √(m : ℝ) := e
            _ ≤ √(m : ℝ) * (a + 1) := mul_le_mul_of_nonneg_left hlt.le (sqrt_nonneg _)
  linarith

/-- **Tail ⇒ mean.** The tail form of restricted visits gives expected restricted visits
`≤ C (1 + 2/c) √m`. -/
theorem restrictedVisitsMean_of_tail {C c : ℝ} (hC : 0 ≤ C) (hc : 0 < c)
    (h : RestrictedVisitsTail G d C c) : RestrictedVisitsMean G d (C * (1 + 2 / c)) := by
  intro x S
  rw [sum_green_eq_sum_visitMass]
  calc ∑ k ∈ Icc 1 S.card, visitMass G d x S k
      ≤ ∑ k ∈ Icc 1 S.card, C * exp (-(c * k ^ 2 / S.card)) := sum_le_sum fun k _ => h x S k
    _ = C * ∑ k ∈ Icc 1 S.card, exp (-(c * k ^ 2 / S.card)) := by rw [mul_sum]
    _ ≤ C * ((1 + 2 / c) * √(S.card)) :=
        mul_le_mul_of_nonneg_left (sum_exp_neg_sq_le hc S.card) hC
    _ = _ := by ring

/-- The bubble from the tail form: `Σ_y G(x, y)² ≤ 2 (C (1 + 2/c))² log(2n)`. -/
theorem bubble_of_tail {C c : ℝ} (hC : 0 ≤ C) (hc : 0 < c)
    (h : RestrictedVisitsTail G d C c) (x : V) :
    ∑ y, green G d x y ^ 2 ≤ 2 * (C * (1 + 2 / c)) ^ 2 * log (2 * Fintype.card V) :=
  bubble_log_two_mul G d (restrictedVisitsMean_of_tail hC hc h) x

end CriticalCounting.HardCore.Walk
