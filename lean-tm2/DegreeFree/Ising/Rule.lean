import DegreeFree.Ising.Slots
import DegreeFree.Vacancy
import Mathlib.Algebra.BigOperators.Field

/-!
An update has a constant output, a projected child term and a scalar
retry term. Only coordinates removed from the numerator may be used in
the scalar. Each frozen edge and each padding position has price zero.
-/

namespace CriticalCounting.Threshold.Spin
open Finset Slot
noncomputable section
variable {E D : Type}

def mask [DecidableEq D] (C : Finset D) (f : D → ℝ) (b : D) :=
  if b ∈ C then 0 else f b

def both [DecidableEq E] (b : Slot E) : Finset (Slot E) := {b,opp b}

theorem mem_both [DecidableEq E] {b c : Slot E} : c ∈ both b ↔ c.1 = b.1 := by
  simp only [both,mem_insert,mem_singleton]
  constructor
  · rintro (rfl|rfl) <;> rfl
  · exact either

structure Rule (D : Type) where
  seed : D → ℝ
  gain : ℝ
  cut : Finset D
  retry : D
  rate : ℝ

namespace Rule
variable [DecidableEq D]

structure Valid (r : Rule D) : Prop where
  seed : ∀ c, |r.seed c| ≤ 1
  gain : |r.gain| ≤ 1
  rate : |r.rate| ≤ 1
  disjoint : r.rate = 0 ∨ r.retry ∈ r.cut

def base (r : Rule D) (x : D → ℝ) (c : D) := r.seed c + r.gain * mask r.cut x c
def price (r : Rule D) (x : D → ℝ) := r.rate * x r.retry
def step (r : Rule D) (x z : D → ℝ) (c : D) := r.base x c - r.price x * z c
def solve (r : Rule D) (x : D → ℝ) (c : D) := r.base x c / (1 + r.price x)

theorem solved {r : Rule D} {x : D → ℝ} (hp : |r.price x| ≤ 1/3) :
    r.solve x = r.step x (r.solve x) := by
  have hn : 0 < 1 + r.price x := by linarith [(abs_le.mp hp).1]
  funext c
  rw [step,solve]
  field_simp
  ring

theorem solution_bound {r : Rule D} (hv : r.Valid) {x : D → ℝ}
    (hx : ∀ c, |x c| ≤ 1) (hp : |r.price x| ≤ 1/3) (c : D) :
    |r.solve x c| ≤ 3 := by
  have hn : 0 < 1 + r.price x := by linarith [(abs_le.mp hp).1]
  have h₁ : |mask r.cut x c| ≤ 1 := by unfold mask; split; simp; exact hx _
  have h₂ : |r.gain * mask r.cut x c| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul hv.gain h₁ (abs_nonneg _) zero_le_one).trans_eq (mul_one _)
  rw [solve,abs_div,abs_of_pos hn,div_le_iff₀ hn,base]
  exact (abs_add_le _ _).trans (by linarith [hv.seed c,(abs_le.mp hp).1])

def copy (a : D) : Rule D := ⟨0,1,∅,a,0⟩
def empty (a : D) : Rule D := ⟨0,0,∅,a,0⟩
def stop (a : D) : Rule D := ⟨fun c => if c = a then 1 else 0,0,∅,a,0⟩

omit [DecidableEq D] in
theorem copy_valid (a : D) : (copy a).Valid := by constructor <;> simp [copy]
omit [DecidableEq D] in
theorem empty_valid (a : D) : (empty a).Valid := by constructor <;> simp [empty]
theorem stop_valid (a : D) : (stop a).Valid := by
  constructor <;> simp [stop]
  intro c
  split <;> simp

theorem copy_step (a : D) (x z : D → ℝ) : (copy a).step x z = x := by
  funext c
  simp [step,base,copy,price,mask]

theorem empty_step (a : D) (x z : D → ℝ) : (empty a).step x z = 0 := by
  funext c
  simp [step,base,empty,price]

theorem stop_step (a : D) (x z : D → ℝ) :
    (stop a).step x z = fun c => if c = a then 1 else 0 := by
  funext c
  simp [step,base,stop,price]

end Rule

variable [DecidableEq E]

def passRule (A : Finset E) (a : Slot E) (slot : Option (Slot E))
    (t : E → ℝ) (k : ℝ) : Rule (Slot E) :=
  match slot with
  | none => .copy a
  | some b => if b.1 ∈ A then ⟨0,1,both b,opp b,(k-1)*t b.1⟩ else .copy a

def takeRule (A : Finset E) (a : Slot E) (P : Finset (Slot E)) (slot : Option (Slot E))
    (t : E → ℝ) (d : ℕ) : Rule (Slot E) :=
  match slot with
  | none => .empty a
  | some b => if b.1 ∈ A then ⟨0,d*t b.1,P ∪ both b,a,d*t b.1⟩ else .stop b

theorem pass_valid {A : Finset E} (a : Slot E) (slot : Option (Slot E)) {t : E → ℝ}
    {k : ℝ} {d : ℕ} (hk : 1 ≤ k) (hk' : k ≤ d) (ht : ∀ e ∈ A, |t e| ≤ crit d e) :
    (passRule A a slot t k).Valid := by
  cases slot with
  | none => exact Rule.copy_valid _
  | some b =>
    by_cases hb : b.1 ∈ A
    · have hd : (0:ℝ) < d := by linarith
      rw [passRule,ite_eq_left hb]
      constructor
      · simp
      · simp
      · dsimp only
        rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ k-1)]
        refine (mul_le_mul (by linarith : k-1 ≤ (d:ℝ)) (ht _ hb) (abs_nonneg _) hd.le).trans ?_
        rw [crit,mul_div_cancel₀ _ hd.ne']
      · exact .inr (by simp [both])
    · simp only [passRule,hb,ite_false]
      exact Rule.copy_valid _

theorem take_valid {A : Finset E} {a : Slot E} {P : Finset (Slot E)} (slot : Option (Slot E))
    {t : E → ℝ} {d : ℕ} (hd : 0 < d) (ha : a ∈ P) (ht : ∀ e ∈ A, |t e| ≤ crit d e) :
    (takeRule A a P slot t d).Valid := by
  cases slot with
  | none => exact Rule.empty_valid _
  | some b =>
    by_cases hb : b.1 ∈ A
    · have h : |(d:ℝ)*t b.1| ≤ 1 := by
        rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
        refine (mul_le_mul_of_nonneg_left (ht _ hb) (Nat.cast_nonneg _)).trans ?_
        rw [crit,mul_div_cancel₀ _ (by exact_mod_cast hd.ne' : (d:ℝ) ≠ 0)]
      rw [takeRule,ite_eq_left hb]
      exact ⟨by simp,h,h,.inr (mem_union_left _ ha)⟩
    · simp only [takeRule,hb,ite_false]
      exact Rule.stop_valid _

end
end CriticalCounting.Threshold.Spin
