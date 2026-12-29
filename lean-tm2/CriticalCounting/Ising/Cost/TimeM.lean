import Mathlib.Data.Nat.Size
import Mathlib.Data.Nat.Log
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Rat.Floor
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.LinearCombination

/-!
# A cost monad for the Ising algorithm (foundation)

Paper claim (Theorem 1, §1.4 of *Critical Ising and Hard-Core Counting: compact self-contained
proof*): zero-field Ising with rational `|t_e| ≤ 1/d` has a **deterministic FPTAS**, and in §1.4
"These are all polynomial-cost operations for `K = O_Δ(log(n/ε))` … Appendix A proves the
finite-state integration and its bit bound."

Nothing about time was formalized before this directory. This module fixes the *cost model*:

* `TimeM α` is a value together with a natural-number time (a writer monad over `(ℕ, +)`;
  Mathlib has `WriterT` but no ready-made time monad, so we define the two-field structure
  directly, which makes `val`/`time` lemmas definitional).
* Every monadic function in `Ising/Cost/` mirrors a pure function and comes with a value theorem
  `(fM x).val = f x` (the top-level ones under the callback hypothesis `OracleValue`, `checkM` on
  the true slot table), so the proved accuracy theorems transfer unchanged.
* **Bit model.** `sizeN n = Nat.size n`, `sizeQ q = Nat.size |num q| + Nat.size (den q)`.
  - natural-number `+`, `-`, comparisons: `sizeN a + sizeN b + 1`;
  - natural-number `*`, `/`, `%`: `(sizeN a + sizeN b + 1)^2`;
  - **every** rational operation (`+`, `-`, `*`, `/`, comparison) is charged
    `(sizeQ a + sizeQ b + 1)^2`, because each one multiplies numerators by denominators and
    normalises by a gcd (conservative for `+` and comparison);
  - `⌈x⌉₊` for `x : ℚ` (one integer division): `(sizeQ x + 1)^2`;
  - `Nat.clog 2 n` (at most `size n` doublings of numbers of size `≤ size n + 1`):
    `(sizeN n + 1)^2`;
  - `x ^ n` on `ℚ` is executed as `n` successive multiplications (`powQ`), each charged as above;
  - access to position `i` of a list, an array or an input table: `i + 1` (proportional to the
    index, conservative for arrays);
  - structural steps (one list cell visited, one recursion step) cost `1`.
* Branching is done on a Boolean produced by a charged comparison (value lemma
  `(ltN a b).val = decide (a < b)` etc.), so deciding is never free.

Deviations / caveats.
* This is a cost *model* for an evaluation strategy, not a statement about the code that Lean
  generates for the pure definitions (README: compiled closures may recompute). The monadic
  functions may evaluate in a different (e.g. tabulated) order; only their values are tied to the
  pure functions.
* `allL` does not short-circuit (charges the whole list): an upper bound.
* The rational size lemmas are crude (`sizeQ (a+b) ≤ 2(sizeQ a + sizeQ b) + 1`); iterated sums
  must be bounded through clearing denominators (see `Ising/Cost/Outer.lean`), not by iterating
  this lemma.
-/

namespace CriticalCounting.Ising.Cost

/-- A value together with the number of elementary steps charged to produce it. -/
structure TimeM (α : Type) where
  val : α
  time : ℕ

namespace TimeM

variable {α β γ : Type}

/-- `pure` costs nothing. -/
@[inline] protected def pure (a : α) : TimeM α := ⟨a, 0⟩

/-- `bind` adds the times. -/
@[inline] protected def bind (m : TimeM α) (f : α → TimeM β) : TimeM β :=
  ⟨(f m.val).val, m.time + (f m.val).time⟩

instance : Monad TimeM where
  pure := TimeM.pure
  bind := TimeM.bind

@[ext] theorem ext {m n : TimeM α} (h₁ : m.val = n.val) (h₂ : m.time = n.time) : m = n := by
  cases m; cases n; cases h₁; cases h₂; rfl

instance : LawfulMonad TimeM := LawfulMonad.mk'
  (id_map := fun _ => rfl)
  (pure_bind := fun _ f => TimeM.ext rfl (Nat.zero_add (f _).time))
  (bind_assoc := fun m f g => TimeM.ext rfl (Nat.add_assoc _ _ _))

@[simp] theorem val_pure (a : α) : (pure a : TimeM α).val = a := rfl
@[simp] theorem time_pure (a : α) : (pure a : TimeM α).time = 0 := rfl
@[simp] theorem val_bind (m : TimeM α) (f : α → TimeM β) : (m >>= f).val = (f m.val).val := rfl
@[simp] theorem time_bind (m : TimeM α) (f : α → TimeM β) :
    (m >>= f).time = m.time + (f m.val).time := rfl
@[simp] theorem val_map (f : α → β) (m : TimeM α) : (f <$> m).val = f m.val := rfl
@[simp] theorem time_map (f : α → β) (m : TimeM α) : (f <$> m).time = m.time := rfl

/-- Return `a` and charge `c` steps. -/
@[inline] def charge (a : α) (c : ℕ) : TimeM α := ⟨a, c⟩

@[simp] theorem val_charge (a : α) (c : ℕ) : (charge a c).val = a := rfl
@[simp] theorem time_charge (a : α) (c : ℕ) : (charge a c).time = c := rfl

/-- Charge `c` steps and return nothing. -/
@[inline] def tick (c : ℕ) : TimeM PUnit := ⟨⟨⟩, c⟩

@[simp] theorem time_tick (c : ℕ) : (tick c).time = c := rfl

/-- Attach a proof about the computed value (no extra cost). -/
@[inline] def certify (m : TimeM α) {P : α → Prop} (h : P m.val) : TimeM {a // P a} :=
  ⟨⟨m.val, h⟩, m.time⟩

@[simp] theorem val_certify (m : TimeM α) {P : α → Prop} (h : P m.val) :
    (certify m h).val.val = m.val := rfl
@[simp] theorem time_certify (m : TimeM α) {P : α → Prop} (h : P m.val) :
    (certify m h).time = m.time := rfl

end TimeM

open TimeM

/-! ## Sizes -/

/-- Bit size of a natural number. -/
def sizeN (n : ℕ) : ℕ := Nat.size n

/-- Bit size of a rational in lowest terms: numerator bits plus denominator bits. -/
def sizeQ (q : ℚ) : ℕ := Nat.size q.num.natAbs + Nat.size q.den

theorem size_mul_le (m n : ℕ) : Nat.size (m * n) ≤ Nat.size m + Nat.size n := by
  rw [Nat.size_le, pow_add]
  exact Nat.mul_lt_mul'' (Nat.lt_size_self m) (Nat.lt_size_self n)

theorem size_add_le (m n : ℕ) : Nat.size (m + n) ≤ Nat.size m + Nat.size n + 1 := by
  rw [Nat.size_le, pow_succ]
  have hm : m < 2 ^ (Nat.size m + Nat.size n) :=
    (Nat.lt_size_self m).trans_le (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right _ _))
  have hn : n < 2 ^ (Nat.size m + Nat.size n) :=
    (Nat.lt_size_self n).trans_le (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_left _ _))
  omega

theorem size_pow_le (n k : ℕ) : Nat.size (n ^ k) ≤ k * Nat.size n + 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    refine (size_mul_le _ _).trans ?_
    rw [Nat.succ_mul]
    omega

theorem size_le_self (n : ℕ) : Nat.size n ≤ n := by
  rw [Nat.size_le]
  exact Nat.lt_two_pow_self

theorem size_mono {m n : ℕ} (h : m ≤ n) : Nat.size m ≤ Nat.size n := Nat.size_le_size h

theorem size_one : Nat.size 1 = 1 := by decide

theorem size_den_pos (q : ℚ) : 1 ≤ Nat.size q.den := by
  rw [Nat.one_le_iff_ne_zero, Ne, Nat.size_eq_zero]
  exact q.den_nz

theorem sizeQ_pos (q : ℚ) : 1 ≤ sizeQ q := by
  have h := size_den_pos q
  unfold sizeQ
  omega

@[simp] theorem sizeQ_zero : sizeQ 0 = 1 := by decide
@[simp] theorem sizeQ_one : sizeQ 1 = 2 := by decide

theorem sizeQ_natCast (n : ℕ) : sizeQ (n : ℚ) = Nat.size n + 1 := by
  simp [sizeQ]

/-- A clearing multiplier bounds both fields of the reduced fraction. -/
theorem clear_le {x : ℚ} {D : ℕ} {z : ℤ} (hD : 0 < D) (h : x * D = z) :
    x.den ≤ D ∧ x.num.natAbs ≤ z.natAbs := by
  have hD' : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
  have hx : x = Rat.divInt z D := by
    rw [Rat.divInt_eq_div]
    exact_mod_cast eq_div_of_mul_eq hD' h
  constructor
  · have hd := Rat.den_dvd z D
    rw [← hx] at hd
    exact_mod_cast Int.le_of_dvd (by exact_mod_cast hD) hd
  · rcases eq_or_ne z 0 with hz | hz
    · subst hz
      have : x = 0 := by rw [hx]; simp
      simp [this]
    · have hn := Rat.num_dvd z (b := (D:ℤ)) (by exact_mod_cast hD.ne')
      rw [← hx] at hn
      exact Nat.le_of_dvd (Int.natAbs_pos.mpr hz) (Int.natAbs_dvd_natAbs.mpr hn)

theorem sizeQ_le_of_clear {x : ℚ} {D : ℕ} {z : ℤ} (hD : 0 < D) (h : x * D = z) :
    sizeQ x ≤ Nat.size z.natAbs + Nat.size D := by
  obtain ⟨h₁, h₂⟩ := clear_le hD h
  exact Nat.add_le_add (size_mono h₂) (size_mono h₁)

theorem sizeQ_mul_le (a b : ℚ) : sizeQ (a * b) ≤ sizeQ a + sizeQ b := by
  have h : a * b * ((a.den * b.den : ℕ) : ℚ) = ((a.num * b.num : ℤ) : ℚ) := by
    push_cast
    rw [mul_mul_mul_comm, Rat.mul_den_eq_num, Rat.mul_den_eq_num]
  refine (sizeQ_le_of_clear (Nat.mul_pos a.den_pos b.den_pos) h).trans ?_
  rw [Int.natAbs_mul]
  have h₁ := size_mul_le a.num.natAbs b.num.natAbs
  have h₂ := size_mul_le a.den b.den
  unfold sizeQ
  omega

private theorem size_lin (x y : ℕ) (u v : ℕ) :
    Nat.size (x * u + y * v) ≤ Nat.size x + Nat.size u + Nat.size y + Nat.size v + 1 := by
  have h₁ := size_mul_le x u
  have h₂ := size_mul_le y v
  have h₃ := size_add_le (x * u) (y * v)
  omega

theorem sizeQ_add_le (a b : ℚ) : sizeQ (a + b) ≤ 2 * (sizeQ a + sizeQ b) + 1 := by
  have h : (a + b) * ((a.den * b.den : ℕ) : ℚ) =
      ((a.num * b.den + b.num * a.den : ℤ) : ℚ) := by
    have ha := Rat.mul_den_eq_num a
    have hb := Rat.mul_den_eq_num b
    push_cast
    linear_combination (b.den : ℚ) * ha + (a.den : ℚ) * hb
  refine (sizeQ_le_of_clear (Nat.mul_pos a.den_pos b.den_pos) h).trans ?_
  have hz : (a.num * b.den + b.num * a.den).natAbs ≤
      a.num.natAbs * b.den + b.num.natAbs * a.den := by
    refine (Int.natAbs_add_le _ _).trans ?_
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
  have h₁ := (size_mono hz).trans (size_lin a.num.natAbs b.num.natAbs b.den a.den)
  have h₂ := size_mul_le a.den b.den
  unfold sizeQ
  omega

theorem sizeQ_neg (a : ℚ) : sizeQ (-a) = sizeQ a := by
  simp [sizeQ]

theorem sizeQ_sub_le (a b : ℚ) : sizeQ (a - b) ≤ 2 * (sizeQ a + sizeQ b) + 1 := by
  rw [sub_eq_add_neg]
  have := sizeQ_add_le a (-b)
  rwa [sizeQ_neg] at this

theorem sizeQ_inv_le (a : ℚ) : sizeQ a⁻¹ ≤ sizeQ a := by
  unfold sizeQ
  rw [Rat.num_inv, Rat.den_inv]
  by_cases h : a.num = 0
  · have h1 := size_den_pos a
    simp [h]
    omega
  · rw [if_neg h, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_sign_of_ne_zero h, one_mul]
    omega

theorem sizeQ_div_le (a b : ℚ) : sizeQ (a / b) ≤ sizeQ a + sizeQ b := by
  rw [div_eq_mul_inv]
  exact (sizeQ_mul_le a b⁻¹).trans (Nat.add_le_add_left (sizeQ_inv_le b) _)

theorem sizeQ_pow_le (a : ℚ) (n : ℕ) : sizeQ (a ^ n) ≤ n * sizeQ a + 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    refine (sizeQ_mul_le _ _).trans ?_
    rw [Nat.succ_mul]
    omega

theorem size_ceil_le (x : ℚ) : Nat.size ⌈x⌉₊ ≤ sizeQ x + 1 := by
  have hle : ⌈x⌉₊ ≤ x.num.natAbs + 1 := by
    rcases le_or_gt x 0 with hx | hx
    · rw [Nat.ceil_eq_zero.mpr hx]; exact Nat.zero_le _
    · have hnum : (x.num : ℚ) = x * x.den := (Rat.mul_den_eq_num x).symm
      have h1 : x ≤ (x.num.natAbs : ℚ) := by
        have hd : (1:ℚ) ≤ x.den := by exact_mod_cast x.den_pos
        have hn : (x.num : ℚ) ≤ (x.num.natAbs : ℚ) := by
          rw [Nat.cast_natAbs]; exact_mod_cast le_abs_self x.num
        nlinarith
      have := Nat.ceil_le.mpr h1
      omega
  have h2 := size_add_le x.num.natAbs 1
  rw [size_one] at h2
  have h3 := size_mono hle
  have h4 := size_den_pos x
  unfold sizeQ
  omega

theorem clog_le_size (n : ℕ) : Nat.clog 2 n ≤ Nat.size n :=
  Nat.clog_le_of_le_pow (Nat.lt_size_self n).le

/-! ## Primitive operations -/

/-- Natural addition. -/
def addN (a b : ℕ) : TimeM ℕ := charge (a + b) (sizeN a + sizeN b + 1)
/-- Natural truncated subtraction. -/
def subN (a b : ℕ) : TimeM ℕ := charge (a - b) (sizeN a + sizeN b + 1)
/-- Natural multiplication. -/
def mulN (a b : ℕ) : TimeM ℕ := charge (a * b) ((sizeN a + sizeN b + 1) ^ 2)
/-- Comparison `a ≤ b` (the Boolean is the computed decision). -/
def leN (a b : ℕ) : TimeM Bool := charge (decide (a ≤ b)) (sizeN a + sizeN b + 1)
/-- Comparison `a < b`. -/
def ltN (a b : ℕ) : TimeM Bool := charge (decide (a < b)) (sizeN a + sizeN b + 1)
/-- Equality test `a = b`. -/
def eqN (a b : ℕ) : TimeM Bool := charge (decide (a = b)) (sizeN a + sizeN b + 1)

@[simp] theorem leN_val (a b : ℕ) : (leN a b).val = decide (a ≤ b) := rfl
@[simp] theorem ltN_val (a b : ℕ) : (ltN a b).val = decide (a < b) := rfl
@[simp] theorem eqN_val (a b : ℕ) : (eqN a b).val = decide (a = b) := rfl
@[simp] theorem leN_time (a b : ℕ) : (leN a b).time = sizeN a + sizeN b + 1 := rfl
@[simp] theorem ltN_time (a b : ℕ) : (ltN a b).time = sizeN a + sizeN b + 1 := rfl
@[simp] theorem eqN_time (a b : ℕ) : (eqN a b).time = sizeN a + sizeN b + 1 := rfl

/-- Rational addition (with gcd normalisation). -/
def addQ (a b : ℚ) : TimeM ℚ := charge (a + b) ((sizeQ a + sizeQ b + 1) ^ 2)
/-- Rational subtraction. -/
def subQ (a b : ℚ) : TimeM ℚ := charge (a - b) ((sizeQ a + sizeQ b + 1) ^ 2)
/-- Rational multiplication. -/
def mulQ (a b : ℚ) : TimeM ℚ := charge (a * b) ((sizeQ a + sizeQ b + 1) ^ 2)
/-- Rational division. -/
def divQ (a b : ℚ) : TimeM ℚ := charge (a / b) ((sizeQ a + sizeQ b + 1) ^ 2)
/-- Rational comparison `a < b` (cross multiplication). -/
def ltQ (a b : ℚ) : TimeM Bool := charge (decide (a < b)) ((sizeQ a + sizeQ b + 1) ^ 2)
@[simp] theorem ltQ_val (a b : ℚ) : (ltQ a b).val = decide (a < b) := rfl
@[simp] theorem ltQ_time (a b : ℚ) : (ltQ a b).time = (sizeQ a + sizeQ b + 1) ^ 2 := rfl

/-- Cast of a natural number to `ℚ`. -/
def castQ (n : ℕ) : TimeM ℚ := charge (n : ℚ) (sizeN n + 1)
/-- `⌈x⌉₊` on `ℚ` (one integer division). -/
def ceilQ (x : ℚ) : TimeM ℕ := charge ⌈x⌉₊ ((sizeQ x + 1) ^ 2)
/-- `Nat.clog 2 n`. -/
def clog2 (n : ℕ) : TimeM ℕ := charge (Nat.clog 2 n) ((sizeN n + 1) ^ 2)

/-- `x ^ n` as `n` successive multiplications. -/
def powQ (x : ℚ) : ℕ → TimeM ℚ
  | 0 => pure 1
  | n + 1 => do
    let y ← powQ x n
    mulQ y x

@[simp] theorem powQ_val (x : ℚ) (n : ℕ) : (powQ x n).val = x ^ n := by
  induction n with
  | zero => simp [powQ]
  | succ n ih => simp [powQ, mulQ, ih, pow_succ]

theorem powQ_time (x : ℚ) (n : ℕ) : (powQ x n).time ≤ n * ((n + 1) * sizeQ x + 3) ^ 2 := by
  induction n with
  | zero => simp [powQ]
  | succ n ih =>
    simp only [powQ, time_bind, mulQ, time_charge, powQ_val]
    have hs := sizeQ_pow_le x n
    have h1 : sizeQ (x ^ n) + sizeQ x + 1 ≤ (n + 1 + 1) * sizeQ x + 3 := by nlinarith
    have h2 : (n + 1) * sizeQ x + 3 ≤ (n + 1 + 1) * sizeQ x + 3 := by nlinarith
    have h3 := Nat.pow_le_pow_left h1 2
    have h4 := Nat.mul_le_mul_left n (Nat.pow_le_pow_left h2 2)
    calc _ ≤ n * ((n + 1 + 1) * sizeQ x + 3) ^ 2 + ((n + 1 + 1) * sizeQ x + 3) ^ 2 :=
          Nat.add_le_add (ih.trans h4) h3
      _ = (n + 1) * ((n + 1 + 1) * sizeQ x + 3) ^ 2 := by ring

/-- Access to position `i` of a list (with default), cost `i + 1`. -/
def getL {α : Type} (l : List α) (i : ℕ) (d : α) : TimeM α := charge (l.getD i d) (i + 1)

/-- Read an input table at index `i`, cost `i + 1` (as for an array or list). -/
def readF {α : Type} {n : ℕ} (f : Fin n → α) (i : Fin n) : TimeM α := charge (f i) (i.val + 1)

/-! ## List combinators -/

section Lists

variable {α β : Type}

/-- `List.map` with a monadic body; one structural step per cell. -/
def mapL (f : α → TimeM β) : List α → TimeM (List β)
  | [] => charge [] 1
  | a :: l => do
    let b ← f a
    let bs ← mapL f l
    charge (b :: bs) 1

@[simp] theorem mapL_val (f : α → TimeM β) (l : List α) :
    (mapL f l).val = l.map (fun a => (f a).val) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [mapL, ih]

theorem mapL_time (f : α → TimeM β) (l : List α) :
    (mapL f l).time = (l.map (fun a => (f a).time)).sum + l.length + 1 := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [mapL, ih]; omega

/-- `List.filter` with a monadic predicate; one structural step per cell. -/
def filterL (p : α → TimeM Bool) : List α → TimeM (List α)
  | [] => charge [] 1
  | a :: l => do
    let c ← p a
    let r ← filterL p l
    charge (if c then a :: r else r) 1

@[simp] theorem filterL_val (p : α → TimeM Bool) (l : List α) :
    (filterL p l).val = l.filter (fun a => (p a).val) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [filterL, val_bind, val_charge, ih, List.filter_cons]

theorem filterL_time (p : α → TimeM Bool) (l : List α) :
    (filterL p l).time = (l.map (fun a => (p a).time)).sum + l.length + 1 := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [filterL, ih]; omega

/-- `List.all` with a monadic predicate; no short circuit (an upper bound). -/
def allL (p : α → TimeM Bool) : List α → TimeM Bool
  | [] => charge true 1
  | a :: l => do
    let c ← p a
    let r ← allL p l
    charge (c && r) 1

@[simp] theorem allL_val (p : α → TimeM Bool) (l : List α) :
    (allL p l).val = l.all (fun a => (p a).val) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [allL, ih]

theorem allL_time (p : α → TimeM Bool) (l : List α) :
    (allL p l).time = (l.map (fun a => (p a).time)).sum + l.length + 1 := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [allL, ih]; omega

/-- Length of a list, one step per cell. -/
def lengthL (l : List α) : TimeM ℕ := charge l.length (l.length + 1)

/-- Sum of a list of monadically computed rationals, in `foldr` order (suffix sums),
as `Finset.sum`/`List.sum` evaluate. -/
def sumL (f : α → TimeM ℚ) : List α → TimeM ℚ
  | [] => pure 0
  | a :: l => do
    let x ← f a
    let s ← sumL f l
    addQ x s

@[simp] theorem sumL_val (f : α → TimeM ℚ) (l : List α) :
    (sumL f l).val = (l.map (fun a => (f a).val)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [sumL, addQ, ih]

/-- If every summand and every suffix sum has size `≤ S`, the sum costs at most
`length · (2S+1)²` on top of the summands. -/
theorem sumL_time_le (f : α → TimeM ℚ) (l : List α) (S : ℕ)
    (hx : ∀ a ∈ l, sizeQ (f a).val ≤ S)
    (hs : ∀ j, sizeQ ((l.drop j).map (fun a => (f a).val)).sum ≤ S) :
    (sumL f l).time ≤ (l.map (fun a => (f a).time)).sum + l.length * (2 * S + 1) ^ 2 := by
  induction l with
  | nil => simp [sumL]
  | cons a l ih =>
    have ih' := ih (fun b hb => hx b (List.mem_cons_of_mem a hb)) (fun j => hs (j+1))
    have h1 := hx a List.mem_cons_self
    have h2 : sizeQ (sumL f l).val ≤ S := by
      rw [sumL_val]; exact hs 1
    have h3 : (sizeQ (f a).val + sizeQ (sumL f l).val + 1) ^ 2 ≤ (2 * S + 1) ^ 2 :=
      Nat.pow_le_pow_left (by omega) 2
    simp only [sumL, time_bind, addQ, time_charge, List.map_cons, List.sum_cons,
      List.length_cons]
    have h4 : (l.length + 1) * (2 * S + 1) ^ 2 = l.length * (2 * S + 1) ^ 2 + (2 * S + 1) ^ 2 := by
      ring
    omega

end Lists

end CriticalCounting.Ising.Cost
