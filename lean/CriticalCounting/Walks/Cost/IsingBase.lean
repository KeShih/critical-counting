import CriticalCounting.Ising.Cost.TimeM
import CriticalCounting.Walks.Ising.Gram
import Mathlib.Algebra.Order.BigOperators.Group.List

/-!
# Walks/Cost/IsingBase: clearing witnesses, network oracles and scanning primitives

Paper: *Critical Ising and hard-core counting by compressing walks* (December 2026), §2, last
paragraph:

> There are `O_Δ((M+1)²)` candidates per compression, each with at most `N` signed darts.
> Compression resets the weights to `1/M`. The only other mixture weights use a bounded number of
> the input fractions and turn probabilities. The Gram calculations use at most `N` raw steps.
> Each transition has denominator at most `d`, so a common denominator for raw path
> probabilities divides `(d!)^N`. All arithmetic and comparisons therefore take polynomial bit
> time in the input size and `1/ε`.

This file fixes the common infrastructure of the `IsingBase*` cost files (lane I-cost-pre).  The
cost model is `Ising/Cost/TimeM.lean` (unchanged): every rational operation, including the
comparisons `leQ`, `eqQ` and the absolute value `absQ` defined here, is charged
`(sizeQ a + sizeQ b + 1)²`; structural steps cost `1`.

## Clearing witnesses

`Wit x D B` (`0 < D`, `x · D ∈ ℤ`, `|x · D| ≤ B`) is the paper's "common denominator" device.
`Wit.sizeQ_le : sizeQ x ≤ size B + size D`; witnesses propagate through `+`, `−`, `·`, list and
`Finset` sums (`Wit.add`, `Wit.sub`, `Wit.mul`, `Wit.list_sum`, `Wit.finset_sum`), so iterated
sums are bounded by clearing denominators, never by iterating `sizeQ_add_le`.
`sumL_time_wit` is the time of a `sumL` whose summands share a witness.

## Network oracles

The building blocks are stated for an arbitrary rational turn network `N : TurnNet V D ℚ` whose
primitive operations are supplied as **monadic oracles** `o : NetOps V D` (`head`, `Q`, `r`, and
equality tests on vertices and darts), subject to

* `o.Computes N`: the oracle values are those of `N` (`head`, `Q`, `r`, `decide (u = v)`);
* `o.TimeLe c`: every oracle call is charged at most `c`.

So the mirrors are genuine `TimeM` programs: a later lane plugs in costed oracles for the port
network (e.g. table lookups) and composes.  `NetOps.ofNet N c` is the oracle that charges a
declared tariff `c` per primitive call.

## Scanning primitives

* `memM eq v l`: membership by a linear scan (value `decide (v ∈ l)`, time `≤ |l|(c+1) + 1`);
* `fetchM eq dflt T a`: lookup in an association list (value `Lists.fetch dflt T a`,
  time `≤ |T|(c+1) + 1`).

## Deviations

* Frozen sets are represented by lists of vertices (possibly with repetitions) and tested by a
  linear scan with the oracle `eqV`; the value theorems only use membership.
* Equality of vertices/darts is an oracle (its cost is a parameter `c`), since `V` and `D` are
  abstract types here.
-/

namespace CriticalCounting.Walks.Cost

open CriticalCounting.Ising.Cost CriticalCounting.Ising.Cost.TimeM
open CriticalCounting.Walks.Ising

/-! ## Clearing witnesses -/

/-- `x` has the clearing witness `(D, B)`: `D > 0` and `x · D` is an integer of absolute value at
most `B`. -/
def Wit (x : ℚ) (D B : ℕ) : Prop := 0 < D ∧ ∃ z : ℤ, x * D = z ∧ z.natAbs ≤ B

namespace Wit

variable {x y : ℚ} {D E B C : ℕ}

theorem pos (h : Wit x D B) : 0 < D := h.1

/-- **A witness bounds the bit size.** -/
theorem sizeQ_le (h : Wit x D B) : sizeQ x ≤ Nat.size B + Nat.size D := by
  obtain ⟨hD, z, hz, hzB⟩ := h
  exact (sizeQ_le_of_clear hD hz).trans (Nat.add_le_add_right (size_mono hzB) _)

/-- Size bound through a dominating pair. -/
theorem sizeQ_le_of (h : Wit x D B) {D' B' : ℕ} (hD : D ≤ D') (hB : B ≤ B') :
    sizeQ x ≤ Nat.size B' + Nat.size D' :=
  h.sizeQ_le.trans (Nat.add_le_add (size_mono hB) (size_mono hD))

theorem mono (h : Wit x D B) (hB : B ≤ C) : Wit x D C := by
  obtain ⟨hD, z, hz, hzB⟩ := h
  exact ⟨hD, z, hz, hzB.trans hB⟩

theorem add (hx : Wit x D B) (hy : Wit y D C) : Wit (x + y) D (B + C) := by
  obtain ⟨hD, z, hz, hzB⟩ := hx
  obtain ⟨-, w, hw, hwC⟩ := hy
  refine ⟨hD, z + w, ?_, (Int.natAbs_add_le z w).trans (Nat.add_le_add hzB hwC)⟩
  push_cast
  rw [add_mul, hz, hw]

theorem neg (hx : Wit x D B) : Wit (-x) D B := by
  obtain ⟨hD, z, hz, hzB⟩ := hx
  exact ⟨hD, -z, by push_cast; rw [neg_mul, hz], by rwa [Int.natAbs_neg]⟩

theorem sub (hx : Wit x D B) (hy : Wit y D C) : Wit (x - y) D (B + C) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

theorem mul (hx : Wit x D B) (hy : Wit y E C) : Wit (x * y) (D * E) (B * C) := by
  obtain ⟨hD, z, hz, hzB⟩ := hx
  obtain ⟨hE, w, hw, hwC⟩ := hy
  refine ⟨Nat.mul_pos hD hE, z * w, ?_, ?_⟩
  · push_cast
    rw [← hz, ← hw]
    ring
  · rw [Int.natAbs_mul]
    exact Nat.mul_le_mul hzB hwC

theorem scale (hx : Wit x D B) (hE : 0 < E) : Wit x (D * E) (B * E) := by
  obtain ⟨hD, z, hz, hzB⟩ := hx
  refine ⟨Nat.mul_pos hD hE, z * E, ?_, ?_⟩
  · push_cast
    rw [← hz]
    ring
  · rw [Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.mul_le_mul_right _ hzB

/-- Pass to a multiple of the denominator. -/
theorem dvd (hx : Wit x D B) (hDE : D ∣ E) (hE : 0 < E) : Wit x E (B * (E / D)) := by
  have hq : 0 < E / D := Nat.div_pos (Nat.le_of_dvd hE hDE) hx.pos
  have := hx.scale hq
  rwa [Nat.mul_div_cancel' hDE] at this

theorem zero (hD : 0 < D) : Wit 0 D 0 := ⟨hD, 0, by simp, le_rfl⟩

theorem one : Wit 1 1 1 := ⟨one_pos, 1, by simp, le_rfl⟩

theorem natCast (n : ℕ) : Wit (n : ℚ) 1 n := ⟨one_pos, n, by simp, by simp⟩

theorem abs (hx : Wit x D B) : Wit |x| D B := by
  obtain ⟨hD, z, hz, hzB⟩ := hx
  refine ⟨hD, |z|, ?_, by rwa [Int.natAbs_abs]⟩
  rw [Int.cast_abs, ← hz, abs_mul, Nat.abs_cast]

/-- The canonical witness. -/
theorem self (x : ℚ) : Wit x x.den x.num.natAbs := ⟨x.den_pos, x.num, Rat.mul_den_eq_num x, le_rfl⟩

theorem inv_nat {M : ℕ} (hM : 0 < M) : Wit ((M : ℚ)⁻¹) M 1 := by
  refine ⟨hM, 1, ?_, le_rfl⟩
  have : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [inv_mul_cancel₀ this, Int.cast_one]

/-- An integral multiple of absolute value at most `q`. -/
theorem of_abs_le (hD : 0 < D) (hz : ∃ z : ℤ, x * D = z) {q : ℚ} (hx : |x| ≤ q) {B : ℕ}
    (hB : q * D ≤ B) : Wit x D B := by
  obtain ⟨z, hz⟩ := hz
  refine ⟨hD, z, hz, ?_⟩
  have h1 : ((z.natAbs : ℕ) : ℚ) = |x| * D := by
    rw [Nat.cast_natAbs, Int.cast_abs, ← hz, abs_mul, Nat.abs_cast]
  have h2 : |x| * D ≤ q * D := mul_le_mul_of_nonneg_right hx (Nat.cast_nonneg _)
  have : ((z.natAbs : ℕ) : ℚ) ≤ B := by rw [h1]; exact h2.trans hB
  exact_mod_cast this

/-- An integral multiple with `|x| ≤ 1` has the witness `(D, D)`. -/
theorem of_abs_le_one (hD : 0 < D) (hz : ∃ z : ℤ, x * D = z) (hx : |x| ≤ 1) : Wit x D D :=
  of_abs_le hD hz hx (by simp)

theorem int (h : Wit x D B) : ∃ z : ℤ, x * D = z := let ⟨_, z, hz, _⟩ := h; ⟨z, hz⟩

theorem list_sum {l : List ℚ} (hD : 0 < D) (h : ∀ x ∈ l, Wit x D B) :
    Wit l.sum D (l.length * B) := by
  induction l with
  | nil => simpa using zero hD
  | cons a l ih =>
    have h1 := (h a List.mem_cons_self).add (ih fun x hx => h x (List.mem_cons_of_mem a hx))
    rw [List.sum_cons, List.length_cons]
    exact h1.mono (by rw [Nat.succ_mul]; omega)

theorem finset_sum {ι : Type*} {s : Finset ι} {f : ι → ℚ} (hD : 0 < D)
    (h : ∀ i ∈ s, Wit (f i) D B) : Wit (∑ i ∈ s, f i) D (s.card * B) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero hD
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have h1 := (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    exact h1.mono (by rw [Nat.succ_mul]; omega)

end Wit

/-! ## Arithmetic helpers -/

theorem sum_map_le_mul {α : Type*} (l : List α) (f : α → ℕ) (X : ℕ) (h : ∀ a ∈ l, f a ≤ X) :
    (l.map f).sum ≤ l.length * X := by
  have := List.sum_le_card_nsmul (l.map f) X (by
    intro y hy
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hy
    exact h a ha)
  simpa using this

theorem size_le_of_le {m n : ℕ} (h : m ≤ n) : Nat.size m ≤ Nat.size n := size_mono h

/-- A Finset sum over a complete list without repetitions is the list sum. -/
theorem sum_univ_eq_list_sum {D : Type*} [Fintype D] [DecidableEq D] {ds : List D}
    (hnd : ds.Nodup) (hds : ∀ b, b ∈ ds) {M : Type*} [AddCommMonoid M] (f : D → M) :
    ∑ b, f b = (ds.map f).sum := by
  rw [← List.sum_toFinset f hnd]
  congr 1
  ext b
  simp [hds]

/-- A nonnegative function summed over a list without repetitions is at most its full sum. -/
theorem list_sum_le_univ {D : Type*} [Fintype D] [DecidableEq D] {l : List D} (hnd : l.Nodup)
    (g : D → ℚ) (hg : ∀ b, 0 ≤ g b) : (l.map g).sum ≤ ∑ b, g b := by
  rw [← List.sum_toFinset g hnd]
  exact Finset.sum_le_univ_sum_of_nonneg hg

/-! ## Charged rational comparisons and absolute value -/

/-- Comparison `a ≤ b` (cross multiplication). -/
def leQ (a b : ℚ) : TimeM Bool := charge (decide (a ≤ b)) ((sizeQ a + sizeQ b + 1) ^ 2)
/-- Equality test `a = b`. -/
def eqQ (a b : ℚ) : TimeM Bool := charge (decide (a = b)) ((sizeQ a + sizeQ b + 1) ^ 2)
/-- Absolute value (one comparison with `0` and possibly a negation). -/
def absQ (a : ℚ) : TimeM ℚ := charge |a| ((sizeQ a + sizeQ 0 + 1) ^ 2)

@[simp] theorem leQ_val (a b : ℚ) : (leQ a b).val = decide (a ≤ b) := rfl
@[simp] theorem leQ_time (a b : ℚ) : (leQ a b).time = (sizeQ a + sizeQ b + 1) ^ 2 := rfl
@[simp] theorem eqQ_val (a b : ℚ) : (eqQ a b).val = decide (a = b) := rfl
@[simp] theorem eqQ_time (a b : ℚ) : (eqQ a b).time = (sizeQ a + sizeQ b + 1) ^ 2 := rfl
@[simp] theorem absQ_val (a : ℚ) : (absQ a).val = |a| := rfl
@[simp] theorem absQ_time (a : ℚ) : (absQ a).time = (sizeQ a + 2) ^ 2 := by
  simp [absQ]

@[simp] theorem addQ_val (a b : ℚ) : (addQ a b).val = a + b := rfl
@[simp] theorem addQ_time (a b : ℚ) : (addQ a b).time = (sizeQ a + sizeQ b + 1) ^ 2 := rfl
@[simp] theorem subQ_val (a b : ℚ) : (subQ a b).val = a - b := rfl
@[simp] theorem subQ_time (a b : ℚ) : (subQ a b).time = (sizeQ a + sizeQ b + 1) ^ 2 := rfl
@[simp] theorem mulQ_val (a b : ℚ) : (mulQ a b).val = a * b := rfl
@[simp] theorem mulQ_time (a b : ℚ) : (mulQ a b).time = (sizeQ a + sizeQ b + 1) ^ 2 := rfl
@[simp] theorem divQ_val (a b : ℚ) : (divQ a b).val = a / b := rfl
@[simp] theorem divQ_time (a b : ℚ) : (divQ a b).time = (sizeQ a + sizeQ b + 1) ^ 2 := rfl

@[simp] theorem val_ite {α : Type} (c : Prop) [Decidable c] (m n : TimeM α) :
    (if c then m else n).val = if c then m.val else n.val := by
  split_ifs <;> rfl

@[simp] theorem time_ite {α : Type} (c : Prop) [Decidable c] (m n : TimeM α) :
    (if c then m else n).time = if c then m.time else n.time := by
  split_ifs <;> rfl

/-- One rational operation on operands of size at most `S`. -/
theorem op_le {a b : ℚ} {S : ℕ} (ha : sizeQ a ≤ S) (hb : sizeQ b ≤ S) :
    (sizeQ a + sizeQ b + 1) ^ 2 ≤ (2 * S + 1) ^ 2 :=
  Nat.pow_le_pow_left (by omega) 2

/-- **Time of a sum whose summands share a witness `(D, B)`.** -/
theorem sumL_time_wit {α : Type} (f : α → TimeM ℚ) (l : List α) {D B : ℕ} (hD : 0 < D)
    (h : ∀ a ∈ l, Wit (f a).val D B) :
    (sumL f l).time ≤ (l.map fun a => (f a).time).sum +
      l.length * (2 * (Nat.size (l.length * B) + Nat.size D) + 1) ^ 2 := by
  refine sumL_time_le f l _ ?_ ?_
  · intro a ha
    have hl : 1 ≤ l.length := List.length_pos_of_mem ha
    exact (h a ha).sizeQ_le_of le_rfl (by nlinarith)
  · intro j
    have hw : Wit ((l.drop j).map fun a => (f a).val).sum D
        (((l.drop j).map fun a => (f a).val).length * B) := by
      refine Wit.list_sum hD fun x hx => ?_
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
      exact h a (List.mem_of_mem_drop ha)
    refine hw.sizeQ_le_of le_rfl (Nat.mul_le_mul_right _ ?_)
    simp

/-! ## Network oracles -/

/-- The primitive operations of a turn network, as monadic oracles. -/
structure NetOps (V D : Type) where
  /-- Head of a dart. -/
  head : D → TimeM V
  /-- Turn weight `Q_ab`. -/
  Q : D → D → TimeM ℚ
  /-- Dart factor `r_a`. -/
  r : D → TimeM ℚ
  /-- Equality test on vertices. -/
  eqV : V → V → TimeM Bool
  /-- Equality test on darts. -/
  eqD : D → D → TimeM Bool

namespace NetOps

variable {V D : Type} [DecidableEq V] [DecidableEq D]

/-- The oracles compute the values of the network `N`. -/
structure Computes (o : NetOps V D) (N : TurnNet V D ℚ) : Prop where
  head : ∀ a, (o.head a).val = N.head a
  Q : ∀ a b, (o.Q a b).val = N.Q a b
  r : ∀ a, (o.r a).val = N.r a
  eqV : ∀ u v, (o.eqV u v).val = decide (u = v)
  eqD : ∀ a b, (o.eqD a b).val = decide (a = b)

/-- Every oracle call is charged at most `c`. -/
structure TimeLe (o : NetOps V D) (c : ℕ) : Prop where
  head : ∀ a, (o.head a).time ≤ c
  Q : ∀ a b, (o.Q a b).time ≤ c
  r : ∀ a, (o.r a).time ≤ c
  eqV : ∀ u v, (o.eqV u v).time ≤ c
  eqD : ∀ a b, (o.eqD a b).time ≤ c

/-- The oracle charging a declared tariff `c` for every primitive call. -/
def ofNet (N : TurnNet V D ℚ) (c : ℕ) : NetOps V D where
  head a := charge (N.head a) c
  Q a b := charge (N.Q a b) c
  r a := charge (N.r a) c
  eqV u v := charge (decide (u = v)) c
  eqD a b := charge (decide (a = b)) c

theorem ofNet_computes (N : TurnNet V D ℚ) (c : ℕ) : (ofNet N c).Computes N :=
  ⟨fun _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

theorem ofNet_timeLe (N : TurnNet V D ℚ) (c : ℕ) : (ofNet N c).TimeLe c :=
  ⟨fun _ => le_rfl, fun _ _ => le_rfl, fun _ => le_rfl, fun _ _ => le_rfl, fun _ _ => le_rfl⟩

end NetOps

/-! ## Scanning primitives -/

section Scan

variable {α V D : Type}

/-- Membership by a linear scan with the equality oracle `eq` (stops at the first match). -/
def memM (eq : V → V → TimeM Bool) (v : V) : List V → TimeM Bool
  | [] => charge false 1
  | u :: l => do
    let b ← eq v u
    if b then charge true 1 else do
      let r ← memM eq v l
      charge r 1

theorem memM_val [DecidableEq V] {eq : V → V → TimeM Bool}
    (heq : ∀ u w, (eq u w).val = decide (u = w)) (v : V) (l : List V) :
    (memM eq v l).val = decide (v ∈ l) := by
  induction l with
  | nil => simp [memM]
  | cons u l ih =>
    simp only [memM, val_bind, val_ite, val_charge, heq, ih]
    by_cases h : v = u <;> simp [h]

theorem memM_time_le {eq : V → V → TimeM Bool} {c : ℕ} (hc : ∀ u w, (eq u w).time ≤ c)
    (v : V) (l : List V) : (memM eq v l).time ≤ l.length * (c + 1) + 1 := by
  induction l with
  | nil => simp [memM]
  | cons u l ih =>
    simp only [memM, time_bind, time_ite, time_charge, List.length_cons]
    have h1 := hc v u
    split_ifs <;> nlinarith

/-- Lookup in an association list with the equality oracle `eq` (first match). -/
def fetchM (eq : D → D → TimeM Bool) (dflt : α) : List (D × α) → D → TimeM α
  | [], _ => charge dflt 1
  | (b, y) :: T, a => do
    let e ← eq a b
    if e then charge y 1 else do
      let r ← fetchM eq dflt T a
      charge r 1

theorem fetchM_val [DecidableEq D] {eq : D → D → TimeM Bool}
    (heq : ∀ a b, (eq a b).val = decide (a = b)) (dflt : α) (T : List (D × α)) (a : D) :
    (fetchM eq dflt T a).val = Lists.fetch dflt T a := by
  induction T with
  | nil => rfl
  | cons p T ih =>
    obtain ⟨b, y⟩ := p
    simp only [fetchM, val_bind, val_ite, val_charge, heq, ih, Lists.fetch]
    by_cases h : a = b <;> simp [h]

theorem fetchM_time_le {eq : D → D → TimeM Bool} {c : ℕ} (hc : ∀ a b, (eq a b).time ≤ c)
    (dflt : α) (T : List (D × α)) (a : D) :
    (fetchM eq dflt T a).time ≤ T.length * (c + 1) + 1 := by
  induction T with
  | nil => simp [fetchM]
  | cons p T ih =>
    obtain ⟨b, y⟩ := p
    simp only [fetchM, time_bind, time_ite, time_charge, List.length_cons]
    have h1 := hc a b
    split_ifs <;> nlinarith

end Scan

end CriticalCounting.Walks.Cost
