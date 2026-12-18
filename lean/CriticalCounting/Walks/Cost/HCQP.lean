import CriticalCounting.Walks.Cost.HCAlgM

/-!
# Walks/Cost/HCQP: quasipolynomial classes of bound functions

For the closed form of the hard-core time bound (`HCClosed*.lean`) every explicit bound of the
cost lane is shown to be at most `2^{c (Z+1)²}` for a parameter `Z` (later
`Z = Lst + size(n+2) + gridExp ε + 1`, with `Lst` the order bound of Proposition 3.1).  The
constant `c` is existential; it depends only on the degree `d` (a constant function).

* `QP Z f`: `∃ c, ∀ i, f i ≤ 2^{c (Z i + 1)²}`;
* `QPS Z f`: `QP Z (size ∘ f)` — for the large integers (denominators, minor bounds, Markov
  numerators) that appear only through their bit size;
* `EP Z f` / `EP1 Z f`: `f i ≤ c (Z i + 1)²` / `≤ c (Z i + 1)` — polynomially many bits; used
  for the sample size `M ≤ 2^{sizeQ X} + 1` (`QP.two_pow`).

Closure: constants, `+`, `*`, powers with constant exponent, `Nat.size`, `gsz`, `n!` (QPS),
powers with QP exponent (QPS), finite sums with QP length.  The tactic `qp` applies these rules
(and the lemmas `qp_*` of the formula definitions, proved in `HCQPDefs.lean`) repeatedly.
-/

namespace CriticalCounting.Walks.Cost

open CriticalCounting.Ising.Cost Finset

section Classes

variable {ι : Type*} (Z : ι → ℕ)

/-- Quasipolynomial in `Z`. -/
def QP (f : ι → ℕ) : Prop := ∃ c, ∀ i, f i ≤ 2 ^ (c * (Z i + 1) ^ 2)

/-- Bit size quasipolynomial in `Z`. -/
def QPS (f : ι → ℕ) : Prop := QP Z fun i => Nat.size (f i)

/-- Polynomial (quadratic) in `Z`. -/
def EP (f : ι → ℕ) : Prop := ∃ c, ∀ i, f i ≤ c * (Z i + 1) ^ 2

/-- Linear in `Z`. -/
def EP1 (f : ι → ℕ) : Prop := ∃ c, ∀ i, f i ≤ c * (Z i + 1)

variable {Z}

theorem pow_le_pow_of_le {a b : ℕ} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) h

theorem one_le_sq (z : ℕ) : 1 ≤ (z + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)

namespace QP

theorem mono {f g : ι → ℕ} (h : ∀ i, f i ≤ g i) (hg : QP Z g) : QP Z f := by
  obtain ⟨c, hc⟩ := hg
  exact ⟨c, fun i => (h i).trans (hc i)⟩

theorem const (k : ℕ) : QP Z fun _ => k :=
  ⟨k, fun i => (Nat.lt_two_pow_self).le.trans (pow_le_pow_of_le (Nat.le_mul_of_pos_right _
    (one_le_sq (Z i))))⟩

theorem add {f g : ι → ℕ} (hf : QP Z f) (hg : QP Z g) : QP Z fun i => f i + g i := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  refine ⟨a + b + 1, fun i => ?_⟩
  have h1 := ha i
  have h2 := hb i
  have e1 : 2 ^ (a * (Z i + 1) ^ 2) ≤ 2 ^ ((a + b) * (Z i + 1) ^ 2) :=
    pow_le_pow_of_le (Nat.mul_le_mul_right _ (by omega))
  have e2 : 2 ^ (b * (Z i + 1) ^ 2) ≤ 2 ^ ((a + b) * (Z i + 1) ^ 2) :=
    pow_le_pow_of_le (Nat.mul_le_mul_right _ (by omega))
  have e3 : 2 ^ ((a + b) * (Z i + 1) ^ 2) * 2 ≤ 2 ^ ((a + b + 1) * (Z i + 1) ^ 2) := by
    rw [← pow_succ]
    exact pow_le_pow_of_le (by rw [Nat.add_mul (a + b) 1, one_mul]; have := one_le_sq (Z i); omega)
  show f i + g i ≤ _
  omega

theorem mul {f g : ι → ℕ} (hf : QP Z f) (hg : QP Z g) : QP Z fun i => f i * g i := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  refine ⟨a + b, fun i => ?_⟩
  calc f i * g i ≤ 2 ^ (a * (Z i + 1) ^ 2) * 2 ^ (b * (Z i + 1) ^ 2) := Nat.mul_le_mul (ha i) (hb i)
    _ = 2 ^ ((a + b) * (Z i + 1) ^ 2) := by rw [← pow_add, Nat.add_mul]

theorem pow {f : ι → ℕ} (hf : QP Z f) (k : ℕ) : QP Z fun i => f i ^ k := by
  induction k with
  | zero => simpa using const (Z := Z) 1
  | succ k ih => simpa [pow_succ] using mul ih hf

theorem size {f : ι → ℕ} (hf : QP Z f) : QP Z fun i => Nat.size (f i) :=
  mono (fun i => size_le_self _) hf

theorem of_EP {f : ι → ℕ} (hf : EP Z f) : QP Z f := by
  obtain ⟨c, hc⟩ := hf
  exact ⟨c, fun i => (hc i).trans (Nat.lt_two_pow_self).le⟩

theorem two_pow {f : ι → ℕ} (hf : EP Z f) : QP Z fun i => 2 ^ f i := by
  obtain ⟨c, hc⟩ := hf
  exact ⟨c, fun i => pow_le_pow_of_le (hc i)⟩

/-- A finite sum of `A i + 1` terms, each bounded uniformly. -/
theorem sum_range {A : ι → ℕ} (hA : QP Z A) {f : ι → ℕ → ℕ}
    (hf : ∃ c, ∀ i, ∀ t ≤ A i, f i t ≤ 2 ^ (c * (Z i + 1) ^ 2)) :
    QP Z fun i => ∑ t ∈ range (A i + 1), f i t := by
  obtain ⟨c, hc⟩ := hf
  refine mono (g := fun i => (A i + 1) * 2 ^ (c * (Z i + 1) ^ 2)) (fun i => ?_)
    (mul (add hA (const 1)) ⟨c, fun i => le_rfl⟩)
  refine (sum_le_card_nsmul _ _ _ fun t ht => hc i t (by have := mem_range.mp ht; omega)).trans ?_
  simp

end QP

namespace QPS

theorem of_QP {f : ι → ℕ} (hf : QP Z f) : QPS Z f := QP.size hf

theorem mono {f g : ι → ℕ} (h : ∀ i, f i ≤ g i) (hg : QPS Z g) : QPS Z f :=
  QP.mono (fun i => size_mono (h i)) hg

theorem const (k : ℕ) : QPS Z fun _ => k := of_QP (QP.const k)

theorem mul {f g : ι → ℕ} (hf : QPS Z f) (hg : QPS Z g) : QPS Z fun i => f i * g i :=
  QP.mono (fun i => size_mul_le _ _) (QP.add hf hg)

theorem add {f g : ι → ℕ} (hf : QPS Z f) (hg : QPS Z g) : QPS Z fun i => f i + g i :=
  QP.mono (fun i => size_add_le _ _) (QP.add (QP.add hf hg) (QP.const 1))

theorem pow {f e : ι → ℕ} (hf : QPS Z f) (he : QP Z e) : QPS Z fun i => f i ^ e i :=
  QP.mono (fun i => size_pow_le _ _) (QP.add (QP.mul he hf) (QP.const 1))

theorem fact {f : ι → ℕ} (hf : QP Z f) : QPS Z fun i => (f i).factorial := by
  refine QP.mono (fun i => (size_mono (Nat.factorial_le_pow (f i))).trans (size_pow_le _ _))
    (QP.add (QP.mul hf (QP.size hf)) (QP.const 1))

end QPS

theorem QP.size_qps {f : ι → ℕ} (hf : QPS Z f) : QP Z fun i => Nat.size (f i) := hf

theorem QP.gszQ {D B : ι → ℕ} (hD : QPS Z D) (hB : QPS Z B) : QP Z fun i => gsz (D i) (B i) := by
  unfold gsz
  exact QP.add (QPS.mul hB hD) hD

namespace EP1

theorem mono {f g : ι → ℕ} (h : ∀ i, f i ≤ g i) (hg : EP1 Z g) : EP1 Z f := by
  obtain ⟨c, hc⟩ := hg
  exact ⟨c, fun i => (h i).trans (hc i)⟩

theorem const (k : ℕ) : EP1 Z fun _ => k := ⟨k, fun i => Nat.le_mul_of_pos_right _ (by omega)⟩

theorem add {f g : ι → ℕ} (hf : EP1 Z f) (hg : EP1 Z g) : EP1 Z fun i => f i + g i := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  exact ⟨a + b, fun i => by show f i + g i ≤ _; have := ha i; have := hb i; rw [Nat.add_mul]; omega⟩

theorem cmul {f : ι → ℕ} (k : ℕ) (hf : EP1 Z f) : EP1 Z fun i => k * f i := by
  obtain ⟨a, ha⟩ := hf
  exact ⟨k * a, fun i => by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (ha i)⟩

theorem size {f : ι → ℕ} (hf : EP1 Z f) : EP1 Z fun i => Nat.size (f i) :=
  mono (fun i => size_le_self _) hf

theorem self : EP1 Z Z := ⟨1, fun i => by omega⟩

end EP1

namespace EP

theorem mono {f g : ι → ℕ} (h : ∀ i, f i ≤ g i) (hg : EP Z g) : EP Z f := by
  obtain ⟨c, hc⟩ := hg
  exact ⟨c, fun i => (h i).trans (hc i)⟩

theorem const (k : ℕ) : EP Z fun _ => k :=
  ⟨k, fun i => Nat.le_mul_of_pos_right _ (by have := one_le_sq (Z i); omega)⟩

theorem add {f g : ι → ℕ} (hf : EP Z f) (hg : EP Z g) : EP Z fun i => f i + g i := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  exact ⟨a + b, fun i => by show f i + g i ≤ _; have := ha i; have := hb i; rw [Nat.add_mul]; omega⟩

theorem mul1 {f g : ι → ℕ} (hf : EP1 Z f) (hg : EP1 Z g) : EP Z fun i => f i * g i := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  refine ⟨a * b, fun i => ?_⟩
  calc f i * g i ≤ (a * (Z i + 1)) * (b * (Z i + 1)) := Nat.mul_le_mul (ha i) (hb i)
    _ = a * b * (Z i + 1) ^ 2 := by ring

theorem of_EP1 {f : ι → ℕ} (hf : EP1 Z f) : EP Z f := by
  obtain ⟨a, ha⟩ := hf
  refine ⟨a, fun i => (ha i).trans (Nat.mul_le_mul_left _ ?_)⟩
  nlinarith

theorem cmul {f : ι → ℕ} (k : ℕ) (hf : EP Z f) : EP Z fun i => k * f i := by
  obtain ⟨a, ha⟩ := hf
  exact ⟨k * a, fun i => by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (ha i)⟩

end EP

end Classes

end CriticalCounting.Walks.Cost
