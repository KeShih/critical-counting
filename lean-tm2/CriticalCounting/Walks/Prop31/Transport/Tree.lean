import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-!
# Transport/Tree: expectations along a stopped `d`-ary tree

Lane L4 of the Prop 3.1 campaign (paper `critical-counting-walks.tex`, §7):

> Use `d` uniform slots per node in a finite tree of depth at most `H`. Write `E_i` or a bar for a
> slot average and `E` for expectation along a path. … Freeze at a stop by taking `K_i = 1` and
> `A_i = B = D = 0` thereafter.

Model.  Nodes are words `Word d = List (Fin d)`; the children of `y` are `y ++ [i]`.  A stopped
tree is a root `v`, a fuel `n` (depth bound) and a predicate `stop : Word d → Bool`.  The walk
from `v` takes uniform slots and halts at the first stopped node or after `n` steps.

* `tE stop g v n` — expectation of `g` at the terminal node (`E g(ω)`, `ω` the stopped path);
* `tS stop f v n` — expected sum of `f` over the visited nonstopped nodes before the fuel runs
  out (`E ∑_{j<σ} f_j`);
* `cut v j ω = ω.take (|v| + j)` — the node at relative time `j` of the path `ω`; for `j` beyond
  the stopping time this is the terminal node (the paper's freezing).

Results (all by induction on the fuel): linearity, monotonicity at terminal nodes, the time
slice `tE (g ∘ cut v t) v n = tE g v t`, the one-step rule `tE g v (t+1) = tE (step g) v t`, the
tower property, the row-sum formula, and the stopping split for a larger stop predicate.

Deviation: stopping is native rather than by freezing; the two are equivalent (on a frozen row
`e = D = 0` and `Z` is constant).
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CriticalCounting.Walks.Prop31.Transport

/-- Nodes of the `d`-ary tree. -/
abbrev Word (d : ℕ) := List (Fin d)

variable {d : ℕ}

/-- Path expectation of a function of the terminal node. -/
def tE (stop : Word d → Bool) (g : Word d → ℝ) : Word d → ℕ → ℝ
  | v, 0 => g v
  | v, n + 1 => if stop v then g v else (∑ i : Fin d, tE stop g (v ++ [i]) n) / d

/-- Expected sum over the visited nonstopped nodes (rows). -/
def tS (stop : Word d → Bool) (f : Word d → ℝ) : Word d → ℕ → ℝ
  | _, 0 => 0
  | v, n + 1 => if stop v then 0 else f v + (∑ i : Fin d, tS stop f (v ++ [i]) n) / d

/-- Terminal expectation passing the remaining fuel to the terminal function. -/
def tEk (stop : Word d → Bool) (g : Word d → ℕ → ℝ) : Word d → ℕ → ℝ
  | v, 0 => g v 0
  | v, n + 1 => if stop v then g v (n + 1) else (∑ i : Fin d, tEk stop g (v ++ [i]) n) / d

/-- The node at relative time `j` of the path `ω` started at `v`. -/
def cut (v : Word d) (j : ℕ) (ω : Word d) : Word d := ω.take (v.length + j)

/-- One step of the walk applied to a node function. -/
def step (stop : Word d → Bool) (g : Word d → ℝ) (y : Word d) : ℝ :=
  if stop y then g y else (∑ i : Fin d, g (y ++ [i])) / d

/-- A function restricted to rows (zero at stopped nodes). -/
def rowPart (stop : Word d → Bool) (f : Word d → ℝ) (y : Word d) : ℝ :=
  if stop y then 0 else f y

variable (stop : Word d → Bool)

@[simp] lemma tE_zero (g : Word d → ℝ) (v : Word d) : tE stop g v 0 = g v := rfl

lemma tE_succ (g : Word d → ℝ) (v : Word d) (n : ℕ) :
    tE stop g v (n + 1) = if stop v then g v else (∑ i : Fin d, tE stop g (v ++ [i]) n) / d := rfl

@[simp] lemma tS_zero (f : Word d → ℝ) (v : Word d) : tS stop f v 0 = 0 := rfl

lemma tS_succ (f : Word d → ℝ) (v : Word d) (n : ℕ) :
    tS stop f v (n + 1) = if stop v then 0 else f v + (∑ i : Fin d, tS stop f (v ++ [i]) n) / d :=
  rfl

lemma tE_of_stop {g : Word d → ℝ} {v : Word d} (h : stop v = true) (n : ℕ) :
    tE stop g v n = g v := by
  cases n <;> simp [tE, h]

lemma tS_of_stop {f : Word d → ℝ} {v : Word d} (h : stop v = true) (n : ℕ) :
    tS stop f v n = 0 := by
  cases n <;> simp [tS, h]

lemma tE_succ_of_not (g : Word d → ℝ) {v : Word d} (h : stop v = false) (n : ℕ) :
    tE stop g v (n + 1) = (∑ i : Fin d, tE stop g (v ++ [i]) n) / d := by
  simp [tE, h]

lemma tS_succ_of_not (f : Word d → ℝ) {v : Word d} (h : stop v = false) (n : ℕ) :
    tS stop f v (n + 1) = f v + (∑ i : Fin d, tS stop f (v ++ [i]) n) / d := by
  simp [tS, h]

/-! ### Linearity -/

lemma tE_add (g g' : Word d → ℝ) (v : Word d) (n : ℕ) :
    tE stop (fun y => g y + g' y) v n = tE stop g v n + tE stop g' v n := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    simp only [tE_succ]; split_ifs
    · rfl
    · simp only [ih, sum_add_distrib, add_div]

lemma tE_mul_left (a : ℝ) (g : Word d → ℝ) (v : Word d) (n : ℕ) :
    tE stop (fun y => a * g y) v n = a * tE stop g v n := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    simp only [tE_succ]; split_ifs
    · rfl
    · simp only [ih, ← mul_sum, mul_div_assoc]

lemma tE_neg (g : Word d → ℝ) (v : Word d) (n : ℕ) :
    tE stop (fun y => -g y) v n = -tE stop g v n := by
  have := tE_mul_left stop (-1) g v n
  simpa using this

lemma tE_sub (g g' : Word d → ℝ) (v : Word d) (n : ℕ) :
    tE stop (fun y => g y - g' y) v n = tE stop g v n - tE stop g' v n := by
  have := tE_add stop g (fun y => -g' y) v n
  simp only [← sub_eq_add_neg] at this
  rw [this, tE_neg, sub_eq_add_neg]

lemma tE_sum {κ : Type*} (s : Finset κ) (g : κ → Word d → ℝ) (v : Word d) (n : ℕ) :
    tE stop (fun y => ∑ k ∈ s, g k y) v n = ∑ k ∈ s, tE stop (g k) v n := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have := tE_mul_left stop 0 (fun _ => (0 : ℝ)) v n
    simpa using this
  | insert a s ha ih =>
    simp only [sum_insert ha]
    rw [tE_add stop (g a) (fun y => ∑ k ∈ s, g k y), ih]

lemma tE_const [NeZero d] (a : ℝ) (v : Word d) (n : ℕ) : tE stop (fun _ => a) v n = a := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    simp only [tE_succ]; split_ifs
    · rfl
    · simp only [ih, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      have : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
      field_simp

lemma tS_add (f f' : Word d → ℝ) (v : Word d) (n : ℕ) :
    tS stop (fun y => f y + f' y) v n = tS stop f v n + tS stop f' v n := by
  induction n generalizing v with
  | zero => simp
  | succ n ih =>
    simp only [tS_succ]; split_ifs
    · simp
    · simp only [ih, sum_add_distrib, add_div]; ring

lemma tS_mul_left (a : ℝ) (f : Word d → ℝ) (v : Word d) (n : ℕ) :
    tS stop (fun y => a * f y) v n = a * tS stop f v n := by
  induction n generalizing v with
  | zero => simp
  | succ n ih =>
    simp only [tS_succ]; split_ifs
    · simp
    · simp only [ih, ← mul_sum, mul_div_assoc, mul_add]

lemma tS_sum {κ : Type*} (s : Finset κ) (f : κ → Word d → ℝ) (v : Word d) (n : ℕ) :
    tS stop (fun y => ∑ k ∈ s, f k y) v n = ∑ k ∈ s, tS stop (f k) v n := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have := tS_mul_left stop 0 (fun _ => (0 : ℝ)) v n
    simpa using this
  | insert a s ha ih =>
    simp only [sum_insert ha]
    rw [tS_add stop (f a) (fun y => ∑ k ∈ s, f k y), ih]

/-! ### Congruence and monotonicity -/

lemma tE_mono {g g' : Word d → ℝ} {v : Word d} {n : ℕ}
    (h : ∀ x : Word d, x.length ≤ n → (x.length = n ∨ stop (v ++ x) = true) →
      g (v ++ x) ≤ g' (v ++ x)) :
    tE stop g v n ≤ tE stop g' v n := by
  induction n generalizing v with
  | zero => simpa using h [] le_rfl (Or.inl rfl)
  | succ n ih =>
    simp only [tE_succ]; split_ifs with hs
    · simpa using h [] (Nat.zero_le _) (Or.inr (by simpa using hs))
    · gcongr with i
      refine ih fun x hx ht => ?_
      have := h ([i] ++ x) (by simp; omega) (by
        rcases ht with ht | ht
        · left; simp; omega
        · right; simpa using ht)
      simpa using this

lemma tE_congr {g g' : Word d → ℝ} {v : Word d} {n : ℕ}
    (h : ∀ x : Word d, x.length ≤ n → (x.length = n ∨ stop (v ++ x) = true) →
      g (v ++ x) = g' (v ++ x)) :
    tE stop g v n = tE stop g' v n :=
  le_antisymm (tE_mono stop fun x hx ht => (h x hx ht).le)
    (tE_mono stop fun x hx ht => (h x hx ht).ge)

lemma tE_nonneg {g : Word d → ℝ} {v : Word d} {n : ℕ}
    (h : ∀ x : Word d, x.length ≤ n → (x.length = n ∨ stop (v ++ x) = true) → 0 ≤ g (v ++ x)) :
    0 ≤ tE stop g v n := by
  induction n generalizing v with
  | zero => simpa using h [] le_rfl (Or.inl rfl)
  | succ n ih =>
    simp only [tE_succ]; split_ifs with hs
    · simpa using h [] (Nat.zero_le _) (Or.inr (by simpa using hs))
    · refine div_nonneg (sum_nonneg fun i _ => ih fun x hx ht => ?_) (Nat.cast_nonneg _)
      have := h ([i] ++ x) (by simp; omega) (by
        rcases ht with ht | ht
        · left; simp; omega
        · right; simpa using ht)
      simpa using this

lemma tE_nonneg' {g : Word d → ℝ} (hg : ∀ y, 0 ≤ g y) (v : Word d) (n : ℕ) :
    0 ≤ tE stop g v n := tE_nonneg stop fun _ _ _ => hg _

lemma tS_mono {f f' : Word d → ℝ} {v : Word d} {n : ℕ}
    (h : ∀ x : Word d, x.length < n → stop (v ++ x) = false → f (v ++ x) ≤ f' (v ++ x)) :
    tS stop f v n ≤ tS stop f' v n := by
  induction n generalizing v with
  | zero => simp
  | succ n ih =>
    simp only [tS_succ]; split_ifs with hs
    · rfl
    · have h0 := h [] (by simp) (by simpa using hs)
      simp only [List.append_nil] at h0
      gcongr with i
      refine ih fun x hx ht => ?_
      have := h ([i] ++ x) (by simp; omega) (by simpa using ht)
      simpa using this

lemma tS_nonneg {f : Word d → ℝ} {v : Word d} {n : ℕ}
    (h : ∀ x : Word d, x.length < n → stop (v ++ x) = false → 0 ≤ f (v ++ x)) :
    0 ≤ tS stop f v n := by
  induction n generalizing v with
  | zero => simp
  | succ n ih =>
    simp only [tS_succ]; split_ifs with hs
    · rfl
    · have h0 := h [] (by simp) (by simpa using hs)
      simp only [List.append_nil] at h0
      refine add_nonneg h0 (div_nonneg (sum_nonneg fun i _ => ih fun x hx ht => ?_)
        (Nat.cast_nonneg _))
      have := h ([i] ++ x) (by simp; omega) (by simpa using ht)
      simpa using this

lemma tS_nonneg' {f : Word d → ℝ} (hf : ∀ y, 0 ≤ f y) (v : Word d) (n : ℕ) :
    0 ≤ tS stop f v n := tS_nonneg stop fun _ _ _ => hf _

lemma tS_congr {f f' : Word d → ℝ} {v : Word d} {n : ℕ}
    (h : ∀ x : Word d, x.length < n → stop (v ++ x) = false → f (v ++ x) = f' (v ++ x)) :
    tS stop f v n = tS stop f' v n :=
  le_antisymm (tS_mono stop fun x hx ht => (h x hx ht).le)
    (tS_mono stop fun x hx ht => (h x hx ht).ge)

/-! ### Time slice, one step, tower -/

lemma cut_append (v x : Word d) : cut v 0 (v ++ x) = v := by simp [cut]

/-- The value at relative time `t ≤ n` of a path depends only on the walk up to time `t`. -/
lemma tE_cut [NeZero d] (g : Word d → ℝ) {t n : ℕ} (htn : t ≤ n) (v : Word d) :
    tE stop (fun ω => g (cut v t ω)) v n = tE stop g v t := by
  induction t generalizing v n with
  | zero =>
    rw [tE_congr stop (g' := fun _ => g v) (fun x _ _ => by simp [cut]), tE_const]; rfl
  | succ t ih =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [tE_succ]
    split_ifs with hs
    · simp only [cut]; rw [List.take_of_length_le (by omega)]
    · congr 1; refine sum_congr rfl fun i _ => ?_
      have : (fun ω => g (cut v (t + 1) ω)) = fun ω => g (cut (v ++ [i]) t ω) := by
        funext ω; simp only [cut, List.length_append, List.length_singleton]; congr 2; omega
      rw [this, ih (by omega)]

lemma tE_step (g : Word d → ℝ) (v : Word d) (t : ℕ) :
    tE stop g v (t + 1) = tE stop (step stop g) v t := by
  induction t generalizing v with
  | zero => simp [tE_succ, step]
  | succ t ih =>
    rw [tE_succ, tE_succ]
    split_ifs with hs
    · simp [step, hs]
    · simp only [ih]

/-- One step along a path: for `j < n`, `E g(ω↾(j+1)) = E (step g)(ω↾j)`. -/
lemma tE_cut_succ [NeZero d] (g : Word d → ℝ) {j n : ℕ} (hjn : j < n) (v : Word d) :
    tE stop (fun ω => g (cut v (j + 1) ω)) v n = tE stop (fun ω => step stop g (cut v j ω)) v n := by
  rw [tE_cut stop _ hjn, tE_cut stop _ hjn.le, tE_step]

lemma tE_tower (F : Word d → ℝ) {s n : ℕ} (hsn : s ≤ n) (v : Word d) :
    tE stop F v n = tE stop (fun y => tE stop F y (n - s)) v s := by
  induction s generalizing v n with
  | zero => simp
  | succ s ih =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [tE_succ, tE_succ]
    split_ifs with hs
    · rw [tE_of_stop stop hs]
    · congr 1; refine sum_congr rfl fun i _ => ?_
      rw [ih (by omega)]
      have : m + 1 - (s + 1) = m - s := by omega
      rw [this]

/-! ### Row sums -/

lemma tS_eq_sum (f : Word d → ℝ) (v : Word d) (n : ℕ) :
    tS stop f v n = ∑ j ∈ range n, tE stop (rowPart stop f) v j := by
  induction n generalizing v with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ', tS_succ]
    simp only [tE_succ, tE_zero, rowPart]
    split_ifs with hs
    · simp
    · simp only [ih, Finset.sum_div, add_comm (f v)]
      rw [Finset.sum_comm]

/-- Row sums as expectations of path functionals. -/
lemma tS_eq_tE [NeZero d] (f : Word d → ℝ) (v : Word d) (n : ℕ) :
    tS stop f v n =
      tE stop (fun ω => ∑ j ∈ range n, rowPart stop f (cut v j ω)) v n := by
  rw [tS_eq_sum, tE_sum]
  exact sum_congr rfl fun j hj => (tE_cut stop _ (mem_range.mp hj).le v).symm

lemma tS_fuel_mono {f : Word d → ℝ} (hf : ∀ y, 0 ≤ f y) (v : Word d) {m n : ℕ} (hmn : m ≤ n) :
    tS stop f v m ≤ tS stop f v n := by
  rw [tS_eq_sum, tS_eq_sum]
  refine sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr hmn) fun j _ _ => ?_
  exact tE_nonneg' stop (fun y => by unfold rowPart; split_ifs; exacts [le_rfl, hf y]) v j

lemma tS_le_of_row {f : Word d → ℝ} (hf : ∀ y, 0 ≤ f y) {v : Word d} (hv : stop v = false)
    {n : ℕ} (hn : 0 < n) : f v ≤ tS stop f v n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [tS_succ_of_not stop f hv]
  have : 0 ≤ (∑ i : Fin d, tS stop f (v ++ [i]) m) / d :=
    div_nonneg (sum_nonneg fun i _ => tS_nonneg' stop hf _ _) (Nat.cast_nonneg _)
  linarith

/-! ### Stopping split -/

lemma tEk_of_stop {g : Word d → ℕ → ℝ} {v : Word d} (h : stop v = true) (n : ℕ) :
    tEk stop g v n = g v n := by
  cases n <;> simp [tEk, h]

lemma tEk_nonneg {g : Word d → ℕ → ℝ} (hg : ∀ y k, 0 ≤ g y k) (v : Word d) (n : ℕ) :
    0 ≤ tEk stop g v n := by
  induction n generalizing v with
  | zero => exact hg v 0
  | succ n ih =>
    simp only [tEk]; split_ifs
    · exact hg _ _
    · exact div_nonneg (sum_nonneg fun i _ => ih _) (Nat.cast_nonneg _)

lemma tEk_mono {g g' : Word d → ℕ → ℝ} (h : ∀ y k, g y k ≤ g' y k) (v : Word d) (n : ℕ) :
    tEk stop g v n ≤ tEk stop g' v n := by
  induction n generalizing v with
  | zero => exact h v 0
  | succ n ih =>
    simp only [tEk]; split_ifs
    · exact h _ _
    · gcongr with i; exact ih _

lemma tEk_add (g g' : Word d → ℕ → ℝ) (v : Word d) (n : ℕ) :
    tEk stop (fun y k => g y k + g' y k) v n = tEk stop g v n + tEk stop g' v n := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    simp only [tEk]; split_ifs
    · rfl
    · simp only [ih, sum_add_distrib, add_div]

/-- **Stopping split.** For a larger stop predicate `stop'`, the row sum splits into the rows
before the `stop'`-time and the row sums started at the `stop'`-terminal nodes. -/
lemma tS_split {stop' : Word d → Bool} (hst : ∀ y, stop y = true → stop' y = true)
    (f : Word d → ℝ) (v : Word d) (n : ℕ) :
    tS stop f v n = tS stop' f v n + tEk stop' (fun y k => tS stop f y k) v n := by
  induction n generalizing v with
  | zero => simp [tEk]
  | succ n ih =>
    rw [tS_succ stop', tEk]
    by_cases h' : stop' v = true
    · simp [h']
    · have hs : stop v = false := by
        cases h : stop v
        · rfl
        · exact absurd (hst v h) h'
      simp only [h', if_false, Bool.false_eq_true]
      rw [tS_succ_of_not stop f hs]
      simp only [ih, sum_add_distrib, add_div]; ring

lemma tE_split {stop' : Word d → Bool} (hst : ∀ y, stop y = true → stop' y = true)
    (g : Word d → ℝ) (v : Word d) (n : ℕ) :
    tE stop g v n = tEk stop' (fun y k => tE stop g y k) v n := by
  induction n generalizing v with
  | zero => simp [tEk]
  | succ n ih =>
    rw [tEk]
    by_cases h' : stop' v = true
    · simp [h']
    · have hs : stop v = false := by
        cases h : stop v
        · rfl
        · exact absurd (hst v h) h'
      simp only [h', if_false, Bool.false_eq_true]
      rw [tE_succ_of_not stop g hs]
      simp only [ih]

lemma tS_le_of_le_stop {stop' : Word d → Bool} (hst : ∀ y, stop y = true → stop' y = true)
    {f : Word d → ℝ} (hf : ∀ y, 0 ≤ f y) (v : Word d) (n : ℕ) :
    tS stop' f v n ≤ tS stop f v n := by
  rw [tS_split stop hst f v n]
  have := tEk_nonneg stop' (g := fun y k => tS stop f y k) (fun y k => tS_nonneg' stop hf y k) v n
  linarith

end CriticalCounting.Walks.Prop31.Transport
