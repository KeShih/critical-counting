import CriticalCounting.Ising.Cost.TimeM
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.List.Dedup
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Walks/Cost/HCBase: grids, uniform operation costs and list combinators (hard-core cost lane)

Paper: *Critical Ising and hard-core counting by compressing walks* (December 2026), §3.3
"Arithmetic" (`paper/critical-counting-walks.tex`):

> All sizes and reciprocal tolerances through this trial are bounded by
> `exp(poly_Δ(1+log((n+2)/ε)))`. All calculations can use rationals. … Rounding each response
> anew bounds its bit length. Markov probabilities have polynomial bit length. Clearing
> denominators and bounding minors gives polynomial bit length in the listed sizes for all solves.

This file holds the generic tools of the hard-core cost lane (no graph, no algorithm):

* **Grids.** `OnGrid D B x`: `x · D ∈ ℤ` and `|x| ≤ B` (`D, B : ℕ`).  `OnGrid.sizeQ_le`:
  `sizeQ x ≤ gsz D B = size (B·D) + size D`.  Closure under `+`, `−`, `·`, division by a
  natural number, refinement of the grid (`OnGrid.of_dvd`), list sums (`OnGrid.list_sum`,
  every suffix sum `OnGrid.drop_sum`).  This is "clearing denominators": iterated sums are
  bounded through a common grid, never by iterating `sizeQ_add_le`.
* **Uniform operation costs.** `opQ_le`: an operation on two rationals of size `≤ S` costs at most
  `(2S+1)²` in the model of `Ising/Cost/TimeM.lean`.
* **Combinators** (each with a value theorem and a time bound): `tabF` (build a table indexed by
  `Fin s`; the cost is the sum of the entry costs plus `s + 1`, as for `mapL`), `read2`
  (two-dimensional table access, cost `i·s + j + 1`), `foldlL` (monadic left fold),
  `findL` (`List.find?`), `anyL`, `countL`, `flatMapL`, `sumF` (a `Finset.sum` over `Fin s`
  evaluated as the `foldr` list sum), `prodL`, `dedupL` (`List.dedup` with a charged equality
  test), `groupKL` (`Sample.groupK`, grouping a keyed list), and natural division `divN`,
  floor `floorQ`, `natFloorQ`, integer square root `sqrtN`.

## Cost-model conventions added here (deviations / choices, all conservative)

* Natural division `divN a b` is charged `(size a + size b + 1)²` (the rule of `TimeM.lean` for
  `/` on `ℕ`, which `TimeM.lean` states but does not define).
* `⌊x⌋` and `⌊x⌋₊` on `ℚ` are charged `(sizeQ x + 1)²` (one integer division, as `ceilQ`).
* `Nat.sqrt n` is charged `(size n + 1)³` (bisection over `size n` bits, one squaring of
  numbers of size `≤ size n + 1` per bit).
* A table indexed by `Fin s` (`tabF`) is a value of type `Fin s → α`; building it costs the sum of
  the entry costs plus `s + 1`; reading entry `i` costs `i + 1` (`readF` of `TimeM.lean`) and
  entry `(i, j)` of an `s × s` table costs `i·s + j + 1` (`read2`).
* (Not conservative by itself.) In `flatMapL f`, the append `x ++ r` of the block `x = f a` to
  the rest is charged `1`, whatever `|x|` is.  In every use in this lane (`mstepM` in
  `HCMarkov.lean`, the sample steps in `HCSampleDefs.lean`) the block `x` is built by a mirror
  that charges at least one unit per cell of `x`, so charging the append `|x| + 1` instead would
  at most double those costs.
-/

namespace CriticalCounting.Walks.Cost

open CriticalCounting.Ising.Cost TimeM

/-! ## Grids -/

/-- `x` is an integer multiple of `1/D` and `|x| ≤ B`. -/
def OnGrid (D B : ℕ) (x : ℚ) : Prop := ∃ z : ℤ, x * D = z ∧ |x| ≤ B

/-- The size bound attached to a grid: `size (B·D) + size D`. -/
def gsz (D B : ℕ) : ℕ := Nat.size (B * D) + Nat.size D

theorem gsz_mono {D D' B B' : ℕ} (hD : D ≤ D') (hB : B ≤ B') : gsz D B ≤ gsz D' B' :=
  Nat.add_le_add (size_mono (Nat.mul_le_mul hB hD)) (size_mono hD)

namespace OnGrid

variable {D D' B B' : ℕ} {x y : ℚ}

theorem sizeQ_le (hD : 0 < D) (h : OnGrid D B x) : sizeQ x ≤ gsz D B := by
  obtain ⟨z, hz, hb⟩ := h
  refine (sizeQ_le_of_clear hD hz).trans (Nat.add_le_add_right (size_mono ?_) _)
  have e : |(z : ℚ)| = |x| * D := by
    rw [← hz, abs_mul, Nat.abs_cast]
  have h2 : (z.natAbs : ℚ) ≤ ((B * D : ℕ) : ℚ) := by
    rw [Nat.cast_natAbs, Int.cast_abs, e]
    push_cast
    exact mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg _)
  exact_mod_cast h2

theorem mono (h : OnGrid D B x) (hB : B ≤ B') : OnGrid D B' x := by
  obtain ⟨z, hz, hb⟩ := h
  exact ⟨z, hz, hb.trans (by exact_mod_cast hB)⟩

theorem of_dvd (h : OnGrid D B x) (hD : D ∣ D') : OnGrid D' B x := by
  obtain ⟨z, hz, hb⟩ := h
  obtain ⟨c, rfl⟩ := hD
  exact ⟨z * c, by push_cast; rw [← hz]; ring, hb⟩

theorem zero : OnGrid D 0 0 := ⟨0, by simp, by simp⟩

theorem natCast {n : ℕ} (hn : n ≤ B) : OnGrid D B n :=
  ⟨n * D, by push_cast; ring, by rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast hn⟩

theorem add (hx : OnGrid D B x) (hy : OnGrid D B' y) : OnGrid D (B + B') (x + y) := by
  obtain ⟨z, hz, hb⟩ := hx
  obtain ⟨z', hz', hb'⟩ := hy
  refine ⟨z + z', by push_cast; rw [← hz, ← hz']; ring, ?_⟩
  push_cast
  exact (abs_add_le _ _).trans (add_le_add hb hb')

theorem neg (hx : OnGrid D B x) : OnGrid D B (-x) := by
  obtain ⟨z, hz, hb⟩ := hx
  exact ⟨-z, by push_cast; rw [← hz]; ring, by rwa [abs_neg]⟩

theorem sub (hx : OnGrid D B x) (hy : OnGrid D B' y) : OnGrid D (B + B') (x - y) := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg

theorem mul (hx : OnGrid D B x) (hy : OnGrid D' B' y) : OnGrid (D * D') (B * B') (x * y) := by
  obtain ⟨z, hz, hb⟩ := hx
  obtain ⟨z', hz', hb'⟩ := hy
  refine ⟨z * z', by push_cast; rw [← hz, ← hz']; ring, ?_⟩
  rw [abs_mul]
  push_cast
  exact mul_le_mul hb hb' (abs_nonneg _) (Nat.cast_nonneg _)

theorem div_nat (hx : OnGrid D B x) {m : ℕ} (hm : 0 < m) : OnGrid (D * m) B (x / m) := by
  obtain ⟨z, hz, hb⟩ := hx
  have hm' : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  refine ⟨z, by push_cast; rw [← hz]; field_simp, ?_⟩
  rw [abs_div, abs_of_pos (by exact_mod_cast hm : (0 : ℚ) < m)]
  refine (div_le_self (abs_nonneg _) (by exact_mod_cast hm)).trans hb

theorem list_sum {l : List ℚ} (h : ∀ x ∈ l, OnGrid D B x) : OnGrid D (l.length * B) l.sum := by
  induction l with
  | nil => simpa using (zero : OnGrid D 0 0)
  | cons a l ih =>
    have h1 := (h a List.mem_cons_self).add (ih fun x hx => h x (List.mem_cons_of_mem a hx))
    rw [List.sum_cons, List.length_cons]
    exact h1.mono (by rw [Nat.succ_mul]; omega)

/-- Every suffix sum of a list of grid points is a grid point. -/
theorem drop_sum {l : List ℚ} (h : ∀ x ∈ l, OnGrid D B x) (j : ℕ) :
    OnGrid D (l.length * B) (l.drop j).sum :=
  (list_sum fun x hx => h x (List.mem_of_mem_drop hx)).mono
    (Nat.mul_le_mul_right _ (by simp))

end OnGrid

/-! ## Uniform operation costs -/

theorem opQ_le {a b : ℚ} {S : ℕ} (ha : sizeQ a ≤ S) (hb : sizeQ b ≤ S) :
    (sizeQ a + sizeQ b + 1) ^ 2 ≤ (2 * S + 1) ^ 2 :=
  Nat.pow_le_pow_left (by omega) 2

theorem sizeQ_two : sizeQ 2 = 3 := by decide

/-- Natural division (charged as natural multiplication). -/
def divN (a b : ℕ) : TimeM ℕ := charge (a / b) ((sizeN a + sizeN b + 1) ^ 2)

/-- `⌊x⌋` on `ℚ` (one integer division). -/
def floorQ (x : ℚ) : TimeM ℤ := charge ⌊x⌋ ((sizeQ x + 1) ^ 2)

/-- `⌊x⌋₊` on `ℚ` (one integer division). -/
def natFloorQ (x : ℚ) : TimeM ℕ := charge ⌊x⌋₊ ((sizeQ x + 1) ^ 2)

/-- Integer square root (bisection over the bits). -/
def sqrtN (n : ℕ) : TimeM ℕ := charge (Nat.sqrt n) ((sizeN n + 1) ^ 3)

/-- Rational comparison `a ≤ b`. -/
def hc_leQ (a b : ℚ) : TimeM Bool := charge (decide (a ≤ b)) ((sizeQ a + sizeQ b + 1) ^ 2)

/-- Cast of an integer to `ℚ`. -/
def castZ (z : ℤ) : TimeM ℚ := charge (z : ℚ) (Nat.size z.natAbs + 1)

/-! ## Sum bounds -/

theorem hc_sum_map_le_mul {α : Type} (l : List α) (f : α → ℕ) {c : ℕ} (h : ∀ a ∈ l, f a ≤ c) :
    (l.map f).sum ≤ l.length * c := by
  have := List.sum_le_card_nsmul (l.map f) c (by simpa using h)
  simpa using this

/-! ## Combinators -/

section Comb

variable {α β : Type}

/-- Build a table indexed by `Fin s` (a loop over the indices). -/
def tabF {s : ℕ} (f : Fin s → TimeM α) : TimeM (Fin s → α) :=
  ⟨fun j => (f j).val, ∑ j, (f j).time + s + 1⟩

@[simp] theorem tabF_val {s : ℕ} (f : Fin s → TimeM α) : (tabF f).val = fun j => (f j).val := rfl

theorem tabF_time_le {s : ℕ} (f : Fin s → TimeM α) {c : ℕ} (h : ∀ j, (f j).time ≤ c) :
    (tabF f).time ≤ s * (c + 1) + 1 := by
  have : ∑ j, (f j).time ≤ ∑ _j : Fin s, c := Finset.sum_le_sum fun j _ => h j
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at this
  show ∑ j, (f j).time + s + 1 ≤ s * (c + 1) + 1
  rw [Nat.mul_succ]; omega

/-- Access to entry `(i, j)` of an `s × s` table. -/
def read2 {s : ℕ} (G : Fin s → Fin s → α) (i j : Fin s) : TimeM α :=
  charge (G i j) (i.val * s + j.val + 1)

@[simp] theorem read2_val {s : ℕ} (G : Fin s → Fin s → α) (i j : Fin s) :
    (read2 G i j).val = G i j := rfl

theorem read2_time_le {s : ℕ} (G : Fin s → Fin s → α) (i j : Fin s) :
    (read2 G i j).time ≤ s * s := by
  show i.val * s + j.val + 1 ≤ s * s
  have hi := i.isLt
  have hj := j.isLt
  have : i.val * s + s ≤ s * s := by
    rw [mul_comm s s]; nlinarith
  omega

theorem readF_time_le {s : ℕ} (f : Fin s → α) (i : Fin s) : (readF f i).time ≤ s := by
  show i.val + 1 ≤ s; exact i.isLt

/-- Monadic left fold, one structural step per cell. -/
def foldlL (f : β → α → TimeM β) : β → List α → TimeM β
  | b, [] => charge b 1
  | b, a :: l => do
    let b' ← f b a
    let r ← foldlL f b' l
    charge r 1

theorem foldlL_val (f : β → α → TimeM β) (g : β → α → β) (hg : ∀ b a, (f b a).val = g b a) :
    ∀ (b : β) (l : List α), (foldlL f b l).val = l.foldl g b
  | b, [] => rfl
  | b, a :: l => by
    simp only [foldlL, val_bind, val_charge, List.foldl_cons, hg]
    exact foldlL_val f g hg _ l

theorem foldlL_time_le (f : β → α → TimeM β) {c : ℕ} (hc : ∀ b a, (f b a).time ≤ c) :
    ∀ (b : β) (l : List α), (foldlL f b l).time ≤ l.length * (c + 1) + 1
  | b, [] => by simp [foldlL]
  | b, a :: l => by
    simp only [foldlL, time_bind, time_charge, List.length_cons]
    have h1 := hc b a
    have h2 := foldlL_time_le f hc ((f b a).val) l
    rw [Nat.succ_mul]; omega

/-- `List.find?` with a monadic predicate. -/
def findL (p : α → TimeM Bool) : List α → TimeM (Option α)
  | [] => charge none 1
  | a :: l => do
    let c ← p a
    if c then charge (some a) 1 else do
      let r ← findL p l
      charge r 1

theorem findL_val (p : α → TimeM Bool) :
    ∀ l : List α, (findL p l).val = l.find? fun a => (p a).val
  | [] => rfl
  | a :: l => by
    rw [List.find?_cons]
    simp only [findL, val_bind]
    cases (p a).val
    · simp [findL_val p l]
    · simp

theorem findL_time_le (p : α → TimeM Bool) {c : ℕ} (hc : ∀ a, (p a).time ≤ c) :
    ∀ l : List α, (findL p l).time ≤ l.length * (c + 1) + 1
  | [] => by simp [findL]
  | a :: l => by
    simp only [findL, time_bind, List.length_cons]
    have h1 := hc a
    have h2 := findL_time_le p hc l
    split
    · simp only [time_charge]; rw [Nat.succ_mul]; omega
    · simp only [time_bind, time_charge]; rw [Nat.succ_mul]; omega

/-- `List.any` with a monadic predicate (no short circuit). -/
def anyL (p : α → TimeM Bool) : List α → TimeM Bool
  | [] => charge false 1
  | a :: l => do
    let c ← p a
    let r ← anyL p l
    charge (c || r) 1

theorem anyL_val (p : α → TimeM Bool) : ∀ l : List α, (anyL p l).val = l.any fun a => (p a).val
  | [] => rfl
  | a :: l => by simp [anyL, anyL_val p l]

theorem anyL_time_le (p : α → TimeM Bool) {c : ℕ} (hc : ∀ a, (p a).time ≤ c) :
    ∀ l : List α, (anyL p l).time ≤ l.length * (c + 1) + 1
  | [] => by simp [anyL]
  | a :: l => by
    simp only [anyL, time_bind, time_charge, List.length_cons]
    have h1 := hc a
    have h2 := anyL_time_le p hc l
    rw [Nat.succ_mul]; omega

/-- Count the elements satisfying a monadic predicate. -/
def countL (p : α → TimeM Bool) (l : List α) : TimeM ℕ := do
  let r ← filterL p l
  lengthL r

theorem countL_val (p : α → TimeM Bool) (l : List α) :
    (countL p l).val = (l.filter fun a => (p a).val).length := by
  simp [countL, lengthL]

theorem countL_time_le (p : α → TimeM Bool) {c : ℕ} (hc : ∀ a, (p a).time ≤ c) (l : List α) :
    (countL p l).time ≤ l.length * (c + 2) + 2 := by
  simp only [countL, time_bind, lengthL, time_charge, filterL_time, filterL_val]
  have h1 := hc_sum_map_le_mul l (fun a => (p a).time) (fun a _ => hc a)
  have h2 := List.length_filter_le (fun a => (p a).val) l
  rw [Nat.mul_succ, Nat.mul_succ]; omega

/-- `List.flatMap` with a monadic body, one structural step per cell. -/
def flatMapL (f : α → TimeM (List β)) : List α → TimeM (List β)
  | [] => charge [] 1
  | a :: l => do
    let x ← f a
    let r ← flatMapL f l
    charge (x ++ r) 1

@[simp] theorem flatMapL_val (f : α → TimeM (List β)) :
    ∀ l : List α, (flatMapL f l).val = l.flatMap fun a => (f a).val
  | [] => rfl
  | a :: l => by simp [flatMapL, flatMapL_val f l, List.flatMap_cons]

theorem flatMapL_time (f : α → TimeM (List β)) :
    ∀ l : List α, (flatMapL f l).time = (l.map fun a => (f a).time).sum + l.length + 1
  | [] => rfl
  | a :: l => by simp [flatMapL, flatMapL_time f l]; omega

theorem flatMapL_time_le (f : α → TimeM (List β)) {c : ℕ} (hc : ∀ a, (f a).time ≤ c)
    (l : List α) : (flatMapL f l).time ≤ l.length * (c + 1) + 1 := by
  rw [flatMapL_time]
  have := hc_sum_map_le_mul l (fun a => (f a).time) (fun a _ => hc a)
  rw [Nat.mul_succ]; omega

theorem hc_mapL_time_le (f : α → TimeM β) {c : ℕ} (hc : ∀ a, (f a).time ≤ c) (l : List α) :
    (mapL f l).time ≤ l.length * (c + 1) + 1 := by
  rw [mapL_time]
  have := hc_sum_map_le_mul l (fun a => (f a).time) (fun a _ => hc a)
  rw [Nat.mul_succ]; omega

theorem mapL_time_le_mem (f : α → TimeM β) {c : ℕ} (l : List α) (hc : ∀ a ∈ l, (f a).time ≤ c) :
    (mapL f l).time ≤ l.length * (c + 1) + 1 := by
  rw [mapL_time]
  have := hc_sum_map_le_mul l (fun a => (f a).time) hc
  rw [Nat.mul_succ]; omega

theorem filterL_time_le (p : α → TimeM Bool) {c : ℕ} (hc : ∀ a, (p a).time ≤ c) (l : List α) :
    (filterL p l).time ≤ l.length * (c + 1) + 1 := by
  rw [filterL_time]
  have := hc_sum_map_le_mul l (fun a => (p a).time) (fun a _ => hc a)
  rw [Nat.mul_succ]; omega

theorem allL_time_le (p : α → TimeM Bool) {c : ℕ} (hc : ∀ a, (p a).time ≤ c) (l : List α) :
    (allL p l).time ≤ l.length * (c + 1) + 1 := by
  rw [allL_time]
  have := hc_sum_map_le_mul l (fun a => (p a).time) (fun a _ => hc a)
  rw [Nat.mul_succ]; omega

/-- A `Finset.sum` over `Fin s`, evaluated as the `foldr` list sum. -/
def sumF {s : ℕ} (f : Fin s → TimeM ℚ) : TimeM ℚ := sumL f (List.finRange s)

@[simp] theorem sumF_val {s : ℕ} (f : Fin s → TimeM ℚ) : (sumF f).val = ∑ i, (f i).val := by
  simp [sumF, Fin.sum_univ_def]

/-- Time of a grid sum: every summand costs at most `c` and lies on the grid `(D, B)`. -/
theorem sumL_time_grid (f : α → TimeM ℚ) (l : List α) {D B c : ℕ} (hD : 0 < D)
    (hc : ∀ a ∈ l, (f a).time ≤ c) (hg : ∀ a ∈ l, OnGrid D B (f a).val) :
    (sumL f l).time ≤ l.length * (c + (2 * gsz D (l.length * B) + 1) ^ 2) := by
  have hg' : ∀ x ∈ l.map (fun a => (f a).val), OnGrid D B x := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    exact hg a ha
  have hB : B ≤ l.length * B ∨ l = [] := by
    rcases l with _ | ⟨a, l⟩
    · right; rfl
    · left; simp only [List.length_cons]; nlinarith
  rcases hB with hB | hB
  · refine (sumL_time_le f l (gsz D (l.length * B)) (fun a ha => ((hg a ha).mono hB).sizeQ_le hD)
      (fun j => ?_)).trans ?_
    · have := OnGrid.drop_sum hg' j
      rw [List.length_map, ← List.map_drop] at this
      exact this.sizeQ_le hD
    · have := hc_sum_map_le_mul l (fun a => (f a).time) hc
      rw [Nat.mul_add]; omega
  · subst hB; simp [sumL]

theorem sumF_time_grid {s : ℕ} (f : Fin s → TimeM ℚ) {D B c : ℕ} (hD : 0 < D)
    (hc : ∀ i, (f i).time ≤ c) (hg : ∀ i, OnGrid D B (f i).val) :
    (sumF f).time ≤ s * (c + (2 * gsz D (s * B) + 1) ^ 2) := by
  have := sumL_time_grid f (List.finRange s) hD (fun a _ => hc a) (fun a _ => hg a)
  simpa [sumF] using this

/-- Product of a list of monadically computed rationals (`foldr` order). -/
def prodL (f : α → TimeM ℚ) : List α → TimeM ℚ
  | [] => pure 1
  | a :: l => do
    let x ← f a
    let p ← prodL f l
    mulQ x p

@[simp] theorem prodL_val (f : α → TimeM ℚ) :
    ∀ l : List α, (prodL f l).val = (l.map fun a => (f a).val).prod
  | [] => rfl
  | a :: l => by simp [prodL, mulQ, prodL_val f l]

theorem sizeQ_list_prod_le (l : List ℚ) {S : ℕ} (h : ∀ x ∈ l, sizeQ x ≤ S) :
    sizeQ l.prod ≤ l.length * S + 2 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.prod_cons, List.length_cons]
    have h1 := h a List.mem_cons_self
    have h2 := ih fun x hx => h x (List.mem_cons_of_mem a hx)
    have h3 := sizeQ_mul_le a l.prod
    rw [Nat.succ_mul]; omega

/-- A product of `len` factors of size `≤ S` costs at most `len · (c + (2(len·S+2)+1)²)`. -/
theorem prodL_time_le (f : α → TimeM ℚ) (l : List α) {S c : ℕ}
    (hc : ∀ a ∈ l, (f a).time ≤ c) (hs : ∀ a ∈ l, sizeQ (f a).val ≤ S) :
    (prodL f l).time ≤ l.length * (c + (2 * (l.length * S + 2) + 1) ^ 2) := by
  induction l with
  | nil => simp [prodL]
  | cons a l ih =>
    have ih' := ih (fun b hb => hc b (List.mem_cons_of_mem a hb))
      (fun b hb => hs b (List.mem_cons_of_mem a hb))
    simp only [prodL, time_bind, mulQ, time_charge, List.length_cons]
    have h1 := hc a List.mem_cons_self
    have h2 := hs a List.mem_cons_self
    have h3 : sizeQ (prodL f l).val ≤ l.length * S + 2 := by
      rw [prodL_val]
      have := sizeQ_list_prod_le (l.map fun a => (f a).val) (S := S) fun x hx => by
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
        exact hs b (List.mem_cons_of_mem a hb)
      rwa [List.length_map] at this
    have h4 : (sizeQ (f a).val + sizeQ (prodL f l).val + 1) ^ 2 ≤
        (2 * ((l.length + 1) * S + 2) + 1) ^ 2 := Nat.pow_le_pow_left (by nlinarith) 2
    have h5 : l.length * (c + (2 * (l.length * S + 2) + 1) ^ 2) ≤
        l.length * (c + (2 * ((l.length + 1) * S + 2) + 1) ^ 2) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.pow_le_pow_left (by nlinarith) 2) _)
    rw [Nat.succ_mul]; omega

end Comb

/-! ## Deduplication and grouping with a charged equality test -/

section Group

variable {α β : Type} [DecidableEq α]

/-- An equality test of cost `ce`. -/
def eqC (ce : ℕ) (a b : α) : TimeM Bool := charge (decide (a = b)) ce

@[simp] theorem eqC_val (ce : ℕ) (a b : α) : (eqC ce a b).val = decide (a = b) := rfl
@[simp] theorem eqC_time (ce : ℕ) (a b : α) : (eqC ce a b).time = ce := rfl

/-- `List.dedup` with a charged equality test. -/
def dedupL (ce : ℕ) : List α → TimeM (List α)
  | [] => charge [] 1
  | a :: l => do
    let r ← dedupL ce l
    let c ← anyL (eqC ce a) l
    charge (if c then r else a :: r) 1

theorem anyL_eqC_val (ce : ℕ) (a : α) (l : List α) : (anyL (eqC ce a) l).val = decide (a ∈ l) := by
  rw [anyL_val]
  by_cases h : a ∈ l
  · rw [decide_eq_true h, List.any_eq_true]
    exact ⟨a, h, by simp⟩
  · rw [decide_eq_false h]
    rw [Bool.eq_false_iff]
    intro h'
    rw [List.any_eq_true] at h'
    obtain ⟨x, hx, hx'⟩ := h'
    simp only [eqC_val, decide_eq_true_eq] at hx'
    exact h (hx' ▸ hx)

@[simp] theorem dedupL_val (ce : ℕ) : ∀ l : List α, (dedupL ce l).val = l.dedup
  | [] => rfl
  | a :: l => by
    simp only [dedupL, val_bind, val_charge, anyL_eqC_val, dedupL_val ce l]
    by_cases h : a ∈ l
    · simp [h, List.dedup_cons_of_mem h]
    · simp [h, List.dedup_cons_of_notMem h]

theorem dedupL_time_le (ce : ℕ) : ∀ l : List α,
    (dedupL ce l).time ≤ (l.length + 1) ^ 2 * (ce + 2)
  | [] => by simp [dedupL]
  | a :: l => by
    simp only [dedupL, time_bind, time_charge, List.length_cons]
    have h1 := dedupL_time_le ce l
    have h2 := anyL_time_le (eqC ce a) (c := ce) (fun _ => le_rfl) l
    nlinarith

/-- `Sample.groupK` with a charged key equality test. -/
def groupKL (ce : ℕ) (l : List (α × β)) : TimeM (List (α × List β)) := do
  let ks ← mapL (fun p => pure p.1) l
  let ks' ← dedupL ce ks
  mapL (fun a => do
    let f ← filterL (fun p => eqC ce p.1 a) l
    let g ← mapL (fun p => pure p.2) f
    pure (a, g)) ks'

theorem groupKL_val (ce : ℕ) (l : List (α × β)) :
    (groupKL ce l).val =
      (l.map Prod.fst).dedup.map fun a => (a, (l.filter fun p => p.1 = a).map Prod.snd) := by
  simp [groupKL]

theorem groupKL_time_le (ce : ℕ) (l : List (α × β)) :
    (groupKL ce l).time ≤ 3 * (l.length + 1) ^ 2 * (ce + 2) := by
  simp only [groupKL, time_bind, mapL_val]
  have h1 : (mapL (fun p : α × β => (pure p.1 : TimeM α)) l).time = l.length + 1 := by
    rw [mapL_time]; simp
  have h2 := dedupL_time_le ce (l.map fun p => p.1)
  rw [List.length_map] at h2
  have hlen : ((l.map fun p => p.1).dedup).length ≤ l.length := by
    have := List.Sublist.length_le (List.dedup_sublist (l.map fun p => p.1))
    simpa using this
  have h3 := mapL_time_le_mem (fun a : α => (do
      let f ← filterL (fun p => eqC ce p.1 a) l
      let g ← mapL (fun p : α × β => (pure p.2 : TimeM β)) f
      pure (a, g) : TimeM (α × List β))) ((l.map fun p => p.1).dedup)
    (c := l.length * (ce + 1) + 1 + (l.length + 1)) (fun a _ => by
      simp only [time_bind, time_pure, filterL_val]
      have := filterL_time_le (fun p : α × β => eqC ce p.1 a) (c := ce) (fun _ => le_rfl) l
      have h4 : (mapL (fun p : α × β => (pure p.2 : TimeM β))
          (l.filter fun p => (eqC ce p.1 a).val)).time ≤ l.length + 1 := by
        rw [mapL_time]
        have := List.length_filter_le (fun p : α × β => (eqC ce p.1 a).val) l
        simp only [time_pure, List.map_const', List.sum_replicate, smul_eq_mul, mul_zero,
          zero_add]
        omega
      omega)
  have h5 : ((l.map fun p => p.1).dedup).length * (l.length * (ce + 1) + 1 + (l.length + 1) + 1)
      ≤ l.length * (l.length * (ce + 1) + 1 + (l.length + 1) + 1) := Nat.mul_le_mul_right _ hlen
  have e1 : (List.map (fun a => (pure a.1 : TimeM α).val) l) = l.map fun p => p.1 := rfl
  rw [e1, dedupL_val]
  nlinarith

end Group

end CriticalCounting.Walks.Cost
