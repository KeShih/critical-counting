import CriticalCounting.Walks.Prop31.Top.Markov
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Order.Group.Nat
import Mathlib.Data.Nat.Factorization.Basic

/-!
# Walks/Prop31/Top/Dyadic: dyadic intervals of a history, truncated at the depth

Paper: *Critical Ising and hard-core counting by compressing walks* (December 2026), §4,
paragraph "The projections" (`paper/critical-counting-walks.tex`, l. 377–379):

> Pad to a power of two by repeating the terminal state without further erasures. … For a dyadic
> interval `I` of at least two steps, let `E_I` integrate out the strict interior given all other
> states under the nominal law. … What remains is determined by the endpoints and the midpoints
> of the active intervals.

## Formalization

Positions of a history of depth `t` are `0, …, t`.  The index `(m, k)` stands for the dyadic
interval `[k 2^m, (k+1) 2^m]` of scale `m`, truncated at `t`:
  `lo t (m, k) = min (k 2^m) t`, `hi t (m, k) = min ((k+1) 2^m) t`.
`nsc t = ⌈log₂ t⌉` is the number of scales (`t ≤ 2^{nsc t}`).  `ivs t` lists the intervals of
scales `1 ≤ m ≤ nsc t` with nonempty strict interior (`lo + 2 ≤ hi`), `scale t m` those of scale
`m`, and `mid (m, k) = k 2^m + 2^{m-1}` is the dyadic midpoint.

* `lam`: any two truncated dyadic intervals are nested or have disjoint interiors.
* `exists_mid`: every position `0 < j < t` is the midpoint of an interval of `ivs t` whose strict
  interior contains it.

## Deviation (padding)

The paper pads the history to length `2^K` by repeating the terminal state.  Here the dyadic
intervals are instead truncated at `t`.  This gives the same projections: with padding, `E_I`
for an interval `[a, b]` with `a ≥ t` conditions on a copy of the terminal state, hence is the
identity, and for `a < t < b` it conditions on the states at `0, …, a` and on the terminal state,
which is the truncated interval `[a, t]`.  Intervals without interior are omitted (their `E_I`
is the identity on functions of the states).
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CriticalCounting.Walks.Prop31.Top

open Finset

/-- Left end of the truncated dyadic interval `(m, k)`. -/
def lo (t : ℕ) (i : ℕ × ℕ) : ℕ := min (i.2 * 2 ^ i.1) t

/-- Right end of the truncated dyadic interval `(m, k)`. -/
def hi (t : ℕ) (i : ℕ × ℕ) : ℕ := min ((i.2 + 1) * 2 ^ i.1) t

/-- The dyadic midpoint of `(m, k)`. -/
def mid (i : ℕ × ℕ) : ℕ := i.2 * 2 ^ i.1 + 2 ^ (i.1 - 1)

/-- The number of scales: `⌈log₂ t⌉`. -/
def nsc (t : ℕ) : ℕ := Nat.clog 2 t

/-- The truncated dyadic intervals of scales `1, …, nsc t` with nonempty strict interior. -/
def ivs (t : ℕ) : Finset (ℕ × ℕ) :=
  ((Icc 1 (nsc t)) ×ˢ (range t)).filter (fun i => lo t i + 2 ≤ hi t i)

/-- The intervals of scale `m`. -/
def scale (t m : ℕ) : Finset (ℕ × ℕ) := (ivs t).filter (fun i => i.1 = m)

lemma lo_le_hi (t : ℕ) (i : ℕ × ℕ) : lo t i ≤ hi t i := by
  unfold lo hi
  exact min_le_min_right _ (Nat.mul_le_mul_right _ (Nat.le_succ _))

lemma hi_le (t : ℕ) (i : ℕ × ℕ) : hi t i ≤ t := min_le_right _ _

lemma lo_le (t : ℕ) (i : ℕ × ℕ) : lo t i ≤ t := min_le_right _ _

lemma scale_subset (t m : ℕ) : scale t m ⊆ ivs t := filter_subset _ _

lemma nsc_le (t : ℕ) : nsc t ≤ t :=
  Nat.clog_le_of_le_pow (Nat.lt_two_pow_self).le

lemma card_ivs_le (t : ℕ) : #(ivs t) ≤ nsc t * t := by
  unfold ivs
  refine (card_filter_le _ _).trans ?_
  rw [card_product, Nat.card_Icc, card_range, Nat.add_sub_cancel]

lemma Lam.symm {a b a' b' : ℕ} (h : Lam a b a' b') : Lam a' b' a b := by
  unfold Lam at *; omega

lemma Lam.trunc {a b a' b' : ℕ} (t : ℕ) (h : Lam a b a' b') :
    Lam (min a t) (min b t) (min a' t) (min b' t) := by
  unfold Lam at *
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | h | h
  · exact Or.inl ⟨min_le_min_right _ h1, min_le_min_right _ h2⟩
  · exact Or.inr (Or.inl ⟨min_le_min_right _ h1, min_le_min_right _ h2⟩)
  · exact Or.inr (Or.inr (Or.inl (min_le_min_right _ h)))
  · exact Or.inr (Or.inr (Or.inr (min_le_min_right _ h)))

/-- Two untruncated dyadic intervals are nested or interior-disjoint. -/
lemma lam_raw {m k m' k' : ℕ} (hm : m ≤ m') :
    Lam (k * 2 ^ m) ((k + 1) * 2 ^ m) (k' * 2 ^ m') ((k' + 1) * 2 ^ m') := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hm
  set q := 2 ^ e with hq
  have hq0 : 0 < q := by positivity
  have hpow : 2 ^ (m + e) = 2 ^ m * q := by rw [pow_add]
  rw [hpow]
  set p := 2 ^ m with hp
  have hp0 : 0 < p := by positivity
  set c := k / q with hc
  have hdm : c * q + k % q = k := by rw [mul_comm]; exact Nat.div_add_mod k q
  have hmod := Nat.mod_lt k hq0
  -- reduce to comparisons of the coefficients of `p`
  have key : (k' * q ≤ k ∧ k + 1 ≤ (k' + 1) * q) ∨ k + 1 ≤ k' * q ∨ (k' + 1) * q ≤ k := by
    rcases lt_trichotomy c k' with h | h | h
    · right; left
      have : (c + 1) * q ≤ k' * q := Nat.mul_le_mul_right _ h
      have e1 : (c + 1) * q = c * q + q := by ring
      omega
    · left
      rw [← h]
      have e1 : (c + 1) * q = c * q + q := by ring
      constructor <;> omega
    · right; right
      have : (k' + 1) * q ≤ c * q := Nat.mul_le_mul_right _ h
      omega
  unfold Lam
  rcases key with ⟨h1, h2⟩ | h | h
  · left
    constructor
    · calc k' * (p * q) = (k' * q) * p := by ring
        _ ≤ k * p := Nat.mul_le_mul_right _ h1
    · calc (k + 1) * p ≤ ((k' + 1) * q) * p := Nat.mul_le_mul_right _ h2
        _ = (k' + 1) * (p * q) := by ring
  · right; right; left
    calc (k + 1) * p ≤ (k' * q) * p := Nat.mul_le_mul_right _ h
      _ = k' * (p * q) := by ring
  · right; right; right
    calc (k' + 1) * (p * q) = ((k' + 1) * q) * p := by ring
      _ ≤ k * p := Nat.mul_le_mul_right _ h

/-- Truncated dyadic intervals are nested or interior-disjoint. -/
theorem lam (t : ℕ) (i j : ℕ × ℕ) : Lam (lo t i) (hi t i) (lo t j) (hi t j) := by
  unfold lo hi
  rcases le_total i.1 j.1 with h | h
  · exact (lam_raw (k := i.2) (k' := j.2) h).trunc t
  · exact ((lam_raw (k := j.2) (k' := i.2) h).trunc t).symm

/-- Every position `0 < j < t` is the dyadic midpoint of an interval of `ivs t` containing it in
its strict interior. -/
theorem exists_mid {t j : ℕ} (hj0 : 0 < j) (hjt : j < t) :
    ∃ i ∈ ivs t, lo t i < j ∧ j < hi t i ∧ mid i = j := by
  obtain ⟨v, o, ho, hjo⟩ := Nat.exists_eq_two_pow_mul_odd hj0.ne'
  obtain ⟨c, rfl⟩ := ho
  set P := 2 ^ v with hP
  have hP0 : 0 < P := by positivity
  set L := c * 2 ^ (v + 1) with hL
  have hL' : L = 2 * c * P := by rw [hL, hP, pow_succ]; ring
  have hj : j = L + P := by rw [hjo, hL']; ring
  have hlo : lo t (v + 1, c) = L := by
    simp only [lo]; rw [← hL]; exact min_eq_left (by omega)
  have hhi' : (c + 1) * 2 ^ (v + 1) = L + 2 * P := by rw [hL', hP, pow_succ]; ring
  have hhi : hi t (v + 1, c) = min (L + 2 * P) t := by simp only [hi]; rw [hhi']
  have hmid : mid (v + 1, c) = L + P := by simp only [mid, Nat.add_sub_cancel]; rw [hL, hP]
  have hjhi : j < hi t (v + 1, c) := by rw [hhi]; exact lt_min (by omega) hjt
  refine ⟨(v + 1, c), ?_, by rw [hlo]; omega, hjhi, by rw [hmid]; omega⟩
  simp only [ivs, mem_filter, mem_product, mem_Icc, mem_range]
  refine ⟨⟨⟨by omega, ?_⟩, ?_⟩, by rw [hlo]; omega⟩
  · by_contra hcon
    push Not at hcon
    have h1 : nsc t ≤ v := by omega
    have h2 : t ≤ 2 ^ v := (Nat.clog_le_iff_le_pow (by norm_num)).1 h1
    rw [← hP] at h2
    omega
  · have : c ≤ L := by rw [hL']; nlinarith
    omega

/-- A subset of `ivs t` has at most `nsc t * p` elements if each scale has at most `p`. -/
lemma card_le_of_scale {t p : ℕ} {A : Finset (ℕ × ℕ)} (hA : A ⊆ ivs t)
    (hp : ∀ m ∈ Icc 1 (nsc t), #(A.filter (fun i => i.1 = m)) ≤ p) : #A ≤ nsc t * p := by
  have hmaps : ∀ i ∈ A, i.1 ∈ Icc 1 (nsc t) := by
    intro i hi
    have := hA hi
    simp only [ivs, mem_filter, mem_product] at this
    exact this.1.1
  rw [card_eq_sum_card_fiberwise hmaps]
  calc ∑ m ∈ Icc 1 (nsc t), #(A.filter (fun i => i.1 = m)) ≤ ∑ _m ∈ Icc 1 (nsc t), p :=
        sum_le_sum hp
    _ = nsc t * p := by rw [sum_const, Nat.card_Icc, smul_eq_mul]; congr 1

lemma filter_scale_eq {t m : ℕ} {A : Finset (ℕ × ℕ)} (hA : A ⊆ ivs t) :
    A.filter (fun i => i.1 = m) = A ∩ scale t m := by
  ext i
  simp only [mem_filter, mem_inter, scale]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, hA h1, h2⟩
  · rintro ⟨h1, _, h2⟩; exact ⟨h1, h2⟩

end CriticalCounting.Walks.Prop31.Top
