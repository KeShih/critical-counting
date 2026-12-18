import CriticalCounting.Walks.Prop31.Transport.Tree
import CriticalCounting.Walks.HardCore.Hist

/-!
# Walks Prop 3.1, lane L17 (Wire9): stopped-tree expectations as uniform word averages

Blueprint B4.2.13.  Lane L4 (`Transport/Tree.lean`) models the paper's stopped `d`-ary trees
(§7, Lemma 7.1 and (eq:rbound)) by the recursions `Transport.tE` (expectation at the terminal
node) and `Transport.tS` (expected sum over the visited nonstopped nodes).  The paper's
continuation averages are instead uniform averages over slot words `γ : Fin n → Fin d`.  This
file identifies the two.

## Definitions
* `pl y γ k`: the node reached from the list node `y` after the first `k` letters of `γ`
  (`y` itself if `k > n`; this case never occurs below).
* `sigL stop y γ`: the first stop time along `γ` from `y` (`n` if it never stops), via `Nat.find`.

## Main statements
* `lt_sigL_iff`: `k < sigL stop y γ ↔ k < n ∧ ∀ k' ≤ k, stop (pl y γ k') = false`;
  `sigL_le`, `sigL_spec`, `sigL_cons`, `pl_zero`, `pl_cons_succ`.
* `tS_eq_avg`: `tS stop f y n = d^{-n} ∑_γ ∑_{k < σ(γ)} f (pl y γ k)`.
* `tE_eq_avg`: `tE stop g y n = d^{-n} ∑_γ g (pl y γ σ(γ))`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CriticalCounting.Walks.Prop31.Wire9

/-- The node reached after `k` letters of `γ` from the list node `y` (`y` itself if `k > n`). -/
def pl {d : ℕ} (y : List (Fin d)) {n : ℕ} (γ : Fin n → Fin d) (k : ℕ) : List (Fin d) :=
  if h : k ≤ n then y ++ List.ofFn (CriticalCounting.Walks.HardCore.pre γ k h) else y

/-- First stop time along `γ` from `y` (`n` if it never stops). -/
def sigL {d : ℕ} (stop : List (Fin d) → Bool) (y : List (Fin d)) {n : ℕ} (γ : Fin n → Fin d) :
    ℕ :=
  Nat.find (⟨n, Or.inl rfl⟩ : ∃ k, k = n ∨ stop (pl y γ k) = true)

variable {d : ℕ}

@[simp] lemma pl_zero (y : List (Fin d)) {n : ℕ} (γ : Fin n → Fin d) : pl y γ 0 = y := by
  simp [pl]

lemma pl_cons_succ (y : List (Fin d)) {n : ℕ} (i : Fin d) (γ : Fin n → Fin d) {k : ℕ}
    (hk : k ≤ n) : pl y (Fin.cons i γ : Fin (n + 1) → Fin d) (k + 1) = pl (y ++ [i]) γ k := by
  have hk' : k + 1 ≤ n + 1 := Nat.succ_le_succ hk
  simp only [pl, dif_pos hk, dif_pos hk', List.ofFn_succ, List.append_assoc, List.singleton_append]
  congr 2

lemma sigL_le (stop : List (Fin d) → Bool) (y : List (Fin d)) {n : ℕ} (γ : Fin n → Fin d) :
    sigL stop y γ ≤ n :=
  Nat.find_min' _ (Or.inl rfl)

lemma sigL_spec (stop : List (Fin d) → Bool) (y : List (Fin d)) {n : ℕ} (γ : Fin n → Fin d) :
    sigL stop y γ = n ∨ stop (pl y γ (sigL stop y γ)) = true :=
  Nat.find_spec (⟨n, Or.inl rfl⟩ : ∃ k, k = n ∨ stop (pl y γ k) = true)

/-- Before the stop time: not yet at the fuel bound, and no stopped node visited. -/
theorem lt_sigL_iff (stop : List (Fin d) → Bool) (y : List (Fin d)) {n : ℕ} (γ : Fin n → Fin d)
    (k : ℕ) : k < sigL stop y γ ↔ k < n ∧ ∀ k' ≤ k, stop (pl y γ k') = false := by
  unfold sigL
  rw [Nat.lt_find_iff]
  constructor
  · intro h
    refine ⟨?_, fun k' hk' => ?_⟩
    · by_contra hn
      exact h n (not_lt.mp hn) (Or.inl rfl)
    · have := h k' hk'
      simp only [not_or, Bool.not_eq_true] at this
      exact this.2
  · rintro ⟨hn, h⟩ m hm hor
    rcases hor with hor | hor
    · omega
    · rw [h m hm] at hor; exact absurd hor (by simp)

@[simp] lemma sigL_zero (stop : List (Fin d) → Bool) (y : List (Fin d)) (γ : Fin 0 → Fin d) :
    sigL stop y γ = 0 :=
  Nat.le_zero.mp (sigL_le stop y γ)

lemma sigL_cons (stop : List (Fin d) → Bool) (y : List (Fin d)) {n : ℕ} (i : Fin d)
    (γ : Fin n → Fin d) :
    sigL stop y (Fin.cons i γ : Fin (n + 1) → Fin d) =
      if stop y then 0 else sigL stop (y ++ [i]) γ + 1 := by
  apply eq_of_forall_lt_iff
  intro k
  rw [lt_sigL_iff]
  by_cases hy : stop y = true
  · simp only [hy, if_true, Nat.not_lt_zero, iff_false, not_and]
    intro _ h
    have := h 0 (Nat.zero_le _)
    rw [pl_zero, hy] at this
    exact absurd this (by simp)
  · have hy' : stop y = false := by simpa using hy
    simp only [hy', Bool.false_eq_true, if_false]
    rcases k with _ | m
    · simp only [Nat.zero_lt_succ, true_and, iff_true]
      intro k' hk'
      rw [Nat.le_zero.mp hk', pl_zero, hy']
    · rw [Nat.succ_lt_succ_iff, Nat.succ_lt_succ_iff, lt_sigL_iff]
      constructor
      · rintro ⟨hm, h⟩
        refine ⟨hm, fun k' hk' => ?_⟩
        rw [← pl_cons_succ y i γ (by omega)]
        exact h (k' + 1) (by omega)
      · rintro ⟨hm, h⟩
        refine ⟨hm, fun k' hk' => ?_⟩
        rcases k' with _ | j
        · rw [pl_zero, hy']
        · rw [pl_cons_succ y i γ (by omega)]
          exact h j (by omega)

/-- Splitting a sum over words of length `n + 1` by the first letter. -/
lemma sum_cons {M : Type*} [AddCommMonoid M] {n : ℕ} (F : (Fin (n + 1) → Fin d) → M) :
    ∑ γ : Fin (n + 1) → Fin d, F γ =
      ∑ i : Fin d, ∑ γ : Fin n → Fin d, F (Fin.cons i γ : Fin (n + 1) → Fin d) := by
  rw [← (Fin.consEquiv fun _ => Fin d).sum_comp, Fintype.sum_prod_type]
  rfl

/-- The stopped-tree row sum `tS` is the uniform average over words of the sum of `f` over the
nodes visited strictly before the stop time. -/
theorem tS_eq_avg (hd : 0 < d) (stop : List (Fin d) → Bool) (f : List (Fin d) → ℝ) :
    ∀ (n : ℕ) (y : List (Fin d)), Transport.tS stop f y n =
      ((d : ℝ)⁻¹) ^ n * ∑ γ : Fin n → Fin d, ∑ k ∈ range (sigL stop y γ), f (pl y γ k) := by
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  intro n
  induction n with
  | zero => intro y; simp
  | succ n ih =>
    intro y
    rw [Transport.tS_succ, sum_cons]
    by_cases hy : stop y = true
    · simp [hy, sigL_cons]
    · have hy' : stop y = false := by simpa using hy
      have hrow : ∀ (i : Fin d) (γ : Fin n → Fin d),
          ∑ k ∈ range (sigL stop y (Fin.cons i γ : Fin (n + 1) → Fin d)),
              f (pl y (Fin.cons i γ : Fin (n + 1) → Fin d) k) =
            ∑ k ∈ range (sigL stop (y ++ [i]) γ), f (pl (y ++ [i]) γ k) + f y := by
        intro i γ
        simp only [sigL_cons, hy', Bool.false_eq_true, if_false]
        rw [sum_range_succ', pl_zero]
        congr 1
        refine sum_congr rfl fun k hk => ?_
        rw [pl_cons_succ y i γ]
        exact (Nat.lt_of_lt_of_le (mem_range.mp hk) (sigL_le stop _ γ)).le
      simp only [hy', Bool.false_eq_true, if_false, hrow, ih]
      simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin,
        nsmul_eq_mul, ← mul_sum]
      push_cast
      generalize (∑ i : Fin d, ∑ γ : Fin n → Fin d,
        ∑ k ∈ range (sigL stop (y ++ [i]) γ), f (pl (y ++ [i]) γ k)) = X
      simp only [inv_pow]
      field_simp
      ring

/-- The stopped-tree terminal expectation `tE` is the uniform average over words of `g` at the
node reached at the stop time. -/
theorem tE_eq_avg (hd : 0 < d) (stop : List (Fin d) → Bool) (g : List (Fin d) → ℝ) :
    ∀ (n : ℕ) (y : List (Fin d)), Transport.tE stop g y n =
      ((d : ℝ)⁻¹) ^ n * ∑ γ : Fin n → Fin d, g (pl y γ (sigL stop y γ)) := by
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  intro n
  induction n with
  | zero => intro y; simp
  | succ n ih =>
    intro y
    rw [Transport.tE_succ, sum_cons]
    by_cases hy : stop y = true
    · simp only [hy, if_true, sigL_cons, pl_zero, sum_const, card_univ, Fintype.card_fun,
        Fintype.card_fin, nsmul_eq_mul]
      push_cast
      simp only [inv_pow]
      field_simp
      ring
    · have hy' : stop y = false := by simpa using hy
      have hterm : ∀ (i : Fin d) (γ : Fin n → Fin d),
          g (pl y (Fin.cons i γ : Fin (n + 1) → Fin d)
              (sigL stop y (Fin.cons i γ : Fin (n + 1) → Fin d))) =
            g (pl (y ++ [i]) γ (sigL stop (y ++ [i]) γ)) := by
        intro i γ
        simp only [sigL_cons, hy', Bool.false_eq_true, if_false]
        rw [pl_cons_succ y i γ (sigL_le stop _ γ)]
      simp only [hy', Bool.false_eq_true, if_false, hterm, ih, ← mul_sum]
      generalize (∑ i : Fin d, ∑ γ : Fin n → Fin d,
        g (pl (y ++ [i]) γ (sigL stop (y ++ [i]) γ))) = X
      simp only [inv_pow]
      field_simp
      ring

end CriticalCounting.Walks.Prop31.Wire9
