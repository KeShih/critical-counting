import CriticalCounting.Walks.Prop31.Concrete8.Defs

/-!
# Concrete8/Prob: conditional probabilities of path events on the `d`-ary list tree

Lane L15. Blueprint B3 §1.2 ("Raw law. On `𝒯_y` the raw path chooses a uniform slot at each row
and dies when it leaves the tree; row `w` has mass `P(w) = d^{-|w|}`") and S8.13:

> (a) `s_j(p) := P_p(the raw continuation reaches z_j before any vertex of D^{(j)})` … It is a
> martingale (dead children count 0) … (d) (Doob / optional stopping on the finite tree.)

Here a path event `F : List (Fin d) → Prop` is a property of the *whole* word (past included), and
`cp n F y = tE ⊥ 1_F y (n − |y|)` (`Defs.lean`) is its conditional probability given the prefix `y`,
for the uniform letters up to the horizon `n`.

## Main statements
* `tE_false_eq_sum`, `cp_eq_sum`: `cp n F y = Σ_{x ∈ [d]^{n−|y|}} d^{-(n−|y|)} 1_F(y x)`.
* `cp_nonneg`, `cp_le_one`, `cp_mono`, `cp_or_le` (union bound for two events),
  `cp_of_all`, `cp_of_none`.
* `cp_mart`: `cp n F y = (Σ_i cp n F (y i)) / d` for `|y| < n` (martingale).
* `tE_le_cp`: if at every *reachable* terminal node `r ⊇ y` of a stopped walk (stopped, or at the
  horizon, with no stop strictly between `y` and `r`) `g r ≤ cp n F r`, then
  `tE stop g y (n − |y|) ≤ cp n F y` (optional stopping for the martingale `cp n F`).
* `cp_le_prefix`: the **prefix union bound**: if every terminal word `y x` in `F` has some prefix
  `x↾k` of its continuation with `B k (x↾k)`, then
  `cp n F y ≤ Σ_{k ≤ n−|y|} d^{-k} #{x' ∈ [d]^k : B k x'}`.

## Deviations
* `cp_le_prefix` is stated for continuations `x` with `|x| = n − |y|` (instead of `|y x| = n`), so
  that it also covers `|y| > n`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset
open scoped Classical

namespace CriticalCounting.Walks.Prop31.Concrete8

open Transport

variable {d : ℕ}

lemma ind_nonneg (p : Prop) : 0 ≤ ind p := by unfold ind; split_ifs <;> norm_num

lemma ind_le_one (p : Prop) : ind p ≤ 1 := by unfold ind; split_ifs <;> norm_num

lemma ind_pos {p : Prop} (h : p) : ind p = 1 := by unfold ind; rw [if_pos h]

lemma ind_neg {p : Prop} (h : ¬ p) : ind p = 0 := by unfold ind; rw [if_neg h]

lemma ind_mono {p q : Prop} (h : p → q) : ind p ≤ ind q := by
  by_cases hp : p
  · rw [ind_pos hp, ind_pos (h hp)]
  · rw [ind_neg hp]; exact ind_nonneg _

lemma ind_or_le (p q : Prop) : ind (p ∨ q) ≤ ind p + ind q := by
  by_cases hp : p
  · rw [ind_pos (Or.inl hp), ind_pos hp]; linarith [ind_nonneg q]
  · by_cases hq : q
    · rw [ind_pos (Or.inr hq), ind_pos hq]; linarith [ind_nonneg p]
    · rw [ind_neg (by tauto), ind_neg hp, ind_neg hq]; norm_num

/-! ### The unstopped expectation as a finite average -/

/-- `tE ⊥ g y N = Σ_{x ∈ [d]^N} d^{-N} g(y x)`. -/
lemma tE_false_eq_sum (g : List (Fin d) → ℝ) : ∀ (N : ℕ) (y : List (Fin d)),
    tE (fun _ => false) g y N =
      ∑ x : Fin N → Fin d, ((d : ℝ) ^ N)⁻¹ * g (y ++ List.ofFn x)
  | 0, y => by simp
  | N + 1, y => by
    rw [tE_succ_of_not (fun _ => false) g rfl N, Glue.sum_fun_succ]
    simp_rw [tE_false_eq_sum g N, Glue.ofFn_cons]
    rw [Finset.sum_div]
    refine sum_congr rfl fun i _ => ?_
    rw [Finset.sum_div]
    refine sum_congr rfl fun r _ => ?_
    simp only [List.append_assoc, List.singleton_append, pow_succ, mul_inv]
    ring

lemma cp_eq_sum (n : ℕ) (F : List (Fin d) → Prop) (y : List (Fin d)) :
    cp n F y = ∑ x : Fin (n - y.length) → Fin d,
      ((d : ℝ) ^ (n - y.length))⁻¹ * ind (F (y ++ List.ofFn x)) :=
  tE_false_eq_sum _ _ _

/-! ### Elementary properties -/

variable (n : ℕ) (F : List (Fin d) → Prop) (y : List (Fin d))

lemma cp_nonneg : 0 ≤ cp n F y := tE_nonneg' _ (fun _ => ind_nonneg _) _ _

lemma cp_le_one [NeZero d] : cp n F y ≤ 1 := by
  unfold cp
  calc tE (fun _ => false) (fun ω => ind (F ω)) y (n - y.length)
      ≤ tE (fun _ => false) (fun _ => (1 : ℝ)) y (n - y.length) :=
        tE_mono _ fun _ _ _ => ind_le_one _
    _ = 1 := tE_const _ 1 y _

variable {n F y}

lemma cp_mono {F' : List (Fin d) → Prop} (h : ∀ ω, F ω → F' ω) : cp n F y ≤ cp n F' y :=
  tE_mono _ fun _ _ _ => ind_mono (h _)

lemma cp_or_le (F' : List (Fin d) → Prop) :
    cp n (fun ω => F ω ∨ F' ω) y ≤ cp n F y + cp n F' y := by
  unfold cp
  rw [← tE_add]
  exact tE_mono _ fun _ _ _ => ind_or_le _ _

lemma cp_mart (hy : y.length < n) : cp n F y = (∑ i, cp n F (y ++ [i])) / d := by
  unfold cp
  have e1 : n - y.length = (n - y.length - 1) + 1 := by omega
  have e2 : ∀ i : Fin d, n - (y ++ [i]).length = n - y.length - 1 := by
    intro i; simp; omega
  rw [e1, tE_succ_of_not (fun _ => false) _ rfl]
  simp only [e2]

lemma cp_of_all [NeZero d] (h : ∀ x, F (y ++ x)) : cp n F y = 1 := by
  unfold cp
  rw [tE_congr _ (g' := fun _ => (1 : ℝ)) fun x _ _ => ind_pos (h x), tE_const]

lemma cp_of_none [NeZero d] (h : ∀ x, ¬ F (y ++ x)) : cp n F y = 0 := by
  unfold cp
  rw [tE_congr _ (g' := fun _ => (0 : ℝ)) fun x _ _ => ind_neg (h x), tE_const]

/-! ### Optional stopping -/

/-- **Optional stopping** for the martingale `cp n F`: a stopped expectation of `g` is bounded by
`cp n F` if `g ≤ cp n F` at every reachable terminal node (no stop strictly between `y` and it;
stopped there, or at the horizon). -/
theorem tE_le_cp {stop : List (Fin d) → Bool} {g : List (Fin d) → ℝ}
    (hg : ∀ x : List (Fin d), (∀ k < x.length, stop (y ++ x.take k) = false) →
      (stop (y ++ x) = true ∨ n ≤ (y ++ x).length) → g (y ++ x) ≤ cp n F (y ++ x)) :
    tE stop g y (n - y.length) ≤ cp n F y := by
  suffices H : ∀ (m : ℕ) (y : List (Fin d)), m = n - y.length →
      (∀ x : List (Fin d), (∀ k < x.length, stop (y ++ x.take k) = false) →
        (stop (y ++ x) = true ∨ n ≤ (y ++ x).length) → g (y ++ x) ≤ cp n F (y ++ x)) →
      tE stop g y m ≤ cp n F y from H _ y rfl hg
  intro m
  induction m with
  | zero =>
    intro y hm hg
    have := hg [] (by simp) (Or.inr (by simp; omega))
    simpa using this
  | succ m ih =>
    intro y hm hg
    by_cases hs : stop y = true
    · rw [tE_of_stop _ hs]
      have := hg [] (by simp) (Or.inl (by simpa using hs))
      simpa using this
    · have hsf : stop y = false := by simpa using hs
      rw [tE_succ_of_not _ _ hsf, cp_mart (by omega)]
      refine div_le_div_of_nonneg_right (sum_le_sum fun i _ => ?_) (Nat.cast_nonneg _)
      refine ih (y ++ [i]) (by simp; omega) fun x hpre hx => ?_
      have hpre' : ∀ k < ([i] ++ x).length, stop (y ++ ([i] ++ x).take k) = false := by
        intro k hk
        cases k with
        | zero => simpa using hsf
        | succ k =>
          have := hpre k (by simp at hk; omega)
          simpa [List.take_succ_cons] using this
      have := hg ([i] ++ x) hpre' (by simpa using hx)
      simpa using this

/-! ### The prefix union bound -/

/-- The average of a function of the first `k` letters of the continuation. -/
lemma tE_false_take [NeZero d] (h : List (Fin d) → ℝ) {k N : ℕ} (hk : k ≤ N) (y : List (Fin d)) :
    tE (fun _ => false) (fun ω => h ((ω.drop y.length).take k)) y N =
      ∑ x' : Fin k → Fin d, ((d : ℝ) ^ k)⁻¹ * h (List.ofFn x') := by
  have hc := tE_cut (fun _ => false) (fun ω' : List (Fin d) => h (ω'.drop y.length)) hk y
  have e : (fun ω : List (Fin d) => h ((ω.drop y.length).take k)) =
      fun ω => h ((cut y k ω).drop y.length) := by
    funext ω
    simp only [cut]
    rw [List.drop_take]
    congr 2
    omega
  rw [e, hc, tE_false_eq_sum]
  refine sum_congr rfl fun x' _ => ?_
  simp

/-- **Prefix union bound**: `cp n F y ≤ Σ_{k ≤ n−|y|} d^{-k} #{x' ∈ [d]^k : B k x'}` if every
terminal continuation in `F` has a prefix in `B`. -/
theorem cp_le_prefix [NeZero d] {B : ℕ → List (Fin d) → Prop}
    (h : ∀ x : List (Fin d), x.length = n - y.length → F (y ++ x) →
      ∃ k ≤ x.length, B k (x.take k)) :
    cp n F y ≤ ∑ k ∈ range (n - y.length + 1),
      ((d : ℝ) ^ k)⁻¹ * ((univ.filter fun x' : Fin k → Fin d => B k (List.ofFn x')).card : ℝ) := by
  unfold cp
  set N := n - y.length
  have hpt : tE (fun _ => false) (fun ω => ind (F ω)) y N ≤
      tE (fun _ => false) (fun ω => ∑ k ∈ range (N + 1),
        ind (B k ((ω.drop y.length).take k))) y N := by
    refine tE_mono _ fun x hx ht => ?_
    have hxN : x.length = N := by
      rcases ht with ht | ht
      · exact ht
      · simp at ht
    by_cases hF : F (y ++ x)
    · obtain ⟨k, hk, hB⟩ := h x hxN hF
      rw [ind_pos hF]
      have hmem : k ∈ range (N + 1) := mem_range.mpr (by omega)
      calc (1 : ℝ) = ind (B k (((y ++ x).drop y.length).take k)) := by
            rw [List.drop_left]; exact (ind_pos hB).symm
        _ ≤ _ := single_le_sum (f := fun k => ind (B k (((y ++ x).drop y.length).take k)))
            (fun _ _ => ind_nonneg _) hmem
    · rw [ind_neg hF]
      exact sum_nonneg fun _ _ => ind_nonneg _
  refine hpt.trans (le_of_eq ?_)
  rw [tE_sum]
  refine sum_congr rfl fun k hk => ?_
  rw [tE_false_take (fun l => ind (B k l)) (by simp at hk; omega) y, ← mul_sum]
  congr 1
  simp only [ind]
  rw [Finset.sum_boole]

end CriticalCounting.Walks.Prop31.Concrete8
