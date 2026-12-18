import CriticalCounting.Walks.Prop31.Final.Arith

/-!
# Walks Prop 3.1, lane L18 (Final): a small calculus of polynomial bounds

Blueprint B4 §0: "`P` = a positive polynomial in `L` with fixed exponent". To keep track of the
constants of Proposition 6.1 (which may depend on `d` and on the exponents `c_S, K_S` of
`S = c_S L^{K_S}`, but not on `L`, `n`, the graph, or the inputs), every quantity is bounded in the
form `x ≤ c · L^k` (`PB x L c k`) with explicit `c ≥ 0`, `k`, and the bounds are combined by the
rules below. At the end `c ≤ L` (choice of `C_P`) gives `x ≤ L^{k+1}`.

## Main statements
`PB`, `PB.mono`, `PB.add`, `PB.mul`, `PB.pow`, `PB.const`, `PB.L`, `PB.le_pow_succ`.
-/

noncomputable section

namespace CriticalCounting.Walks.Prop31.Final

/-- `x ≤ c · L^k`. -/
def PB (x L c : ℝ) (k : ℕ) : Prop := x ≤ c * L ^ k

namespace PB

variable {x y L c c' : ℝ} {k k' : ℕ}

lemma mono (h : PB x L c k) (hc : c ≤ c') (hL : 0 ≤ L) : PB x L c' k :=
  h.trans (mul_le_mul_of_nonneg_right hc (pow_nonneg hL k))

lemma of_le (h : PB x L c k) (hy : y ≤ x) : PB y L c k := hy.trans h

lemma raise (h : PB x L c k) (hc : 0 ≤ c) (hL : 1 ≤ L) (hk : k ≤ k') : PB x L c k' :=
  h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL hk) hc)

lemma add (h : PB x L c k) (h' : PB y L c' k') (hc : 0 ≤ c) (hc' : 0 ≤ c') (hL : 1 ≤ L) :
    PB (x + y) L (c + c') (max k k') := by
  have h1 := h.raise hc hL (le_max_left k k')
  have h2 := h'.raise hc' hL (le_max_right k k')
  unfold PB at *
  linarith

lemma mul (h : PB x L c k) (h' : PB y L c' k') (hx : 0 ≤ x) (hy : 0 ≤ y) (_hc : 0 ≤ c) :
    PB (x * y) L (c * c') (k + k') := by
  unfold PB at *
  calc x * y ≤ (c * L ^ k) * (c' * L ^ k') := mul_le_mul h h' hy (le_trans hx h)
    _ = c * c' * L ^ (k + k') := by rw [pow_add]; ring

lemma pow (h : PB x L c k) (hx : 0 ≤ x) (_hc : 0 ≤ c) (n : ℕ) : PB (x ^ n) L (c ^ n) (k * n) := by
  unfold PB at *
  calc x ^ n ≤ (c * L ^ k) ^ n := pow_le_pow_left₀ hx h n
    _ = c ^ n * L ^ (k * n) := by rw [mul_pow, ← pow_mul]

lemma const (hx : x ≤ c) : PB x L c 0 := by unfold PB; rw [pow_zero, mul_one]; exact hx

lemma self (_hL : 0 ≤ L) : PB L L 1 1 := by unfold PB; rw [pow_one, one_mul]

lemma natPow (k : ℕ) : PB (L ^ k) L 1 k := by unfold PB; rw [one_mul]

/-- **Closing**: `c ≤ L` gives `x ≤ L^{k+1}`. -/
lemma le_pow_succ (h : PB x L c k) (hcL : c ≤ L) (hL : 0 ≤ L) : x ≤ L ^ (k + 1) := by
  unfold PB at h
  calc x ≤ c * L ^ k := h
    _ ≤ L * L ^ k := mul_le_mul_of_nonneg_right hcL (pow_nonneg hL k)
    _ = L ^ (k + 1) := by ring

end PB

end CriticalCounting.Walks.Prop31.Final
