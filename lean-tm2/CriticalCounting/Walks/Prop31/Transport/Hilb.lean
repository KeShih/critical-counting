import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Seminorm
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev

/-!
# Transport/Hilb: the weighted `ℓ²` space of Lemma 7.1

Lane L4 of the Prop 3.1 campaign (paper `critical-counting-walks.tex`, §7, Lemma 7.1):

> All diagonal multipliers use one basis. At each row let `K_i` be nonnegative diagonal operators
> and `B` a nonnegative diagonal multiplier …

We work on the finite-dimensional complex space `ι → ℂ` (`ι` finite) with a weighted inner product
`⟪u, z⟫ = ∑ₓ wₓ conj(uₓ) zₓ`, `‖u‖² = ∑ₓ wₓ |uₓ|²`, weights `w ≥ 0`.  This is exactly the space
`ℋ_s = ⊕_{|T|≤s} L²(χ_T)` of §6 with the atoms as the common basis (for `w ≡ 1` it is
`EuclideanSpace ℂ ι`).  A *diagonal* operator is multiplication by a real function `k : ι → ℝ`
(`dg k`); its quadratic form is `qf w k u = ∑ₓ wₓ kₓ |uₓ|² = Re⟪u, k u⟫`.

Deviation: the space is the concrete weighted `ℓ²` rather than an abstract Hilbert space with a
fixed basis; adjoints of non-diagonal operators are supplied as data (see `Local.lean`).
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset ComplexConjugate

namespace CriticalCounting.Walks.Prop31.Transport

variable {ι : Type*} [Fintype ι]

/-- The weighted inner product `⟪u, z⟫ = ∑ₓ wₓ conj(uₓ) zₓ` (conjugate-linear on the left). -/
def ip (w : ι → ℝ) (u z : ι → ℂ) : ℂ := ∑ x, (w x : ℂ) * (conj (u x) * z x)

/-- The squared weighted norm `‖u‖² = ∑ₓ wₓ |uₓ|²`. -/
def nsq (w : ι → ℝ) (u : ι → ℂ) : ℝ := ∑ x, w x * ‖u x‖ ^ 2

/-- The weighted norm. -/
def nrm (w : ι → ℝ) (u : ι → ℂ) : ℝ := √(nsq w u)

/-- Diagonal multiplication by a real function. -/
def dg (k : ι → ℝ) (u : ι → ℂ) : ι → ℂ := fun x => (k x : ℂ) * u x

/-- The quadratic form of a diagonal operator, `qf w k u = ∑ₓ wₓ kₓ |uₓ|²`. -/
def qf (w : ι → ℝ) (k : ι → ℝ) (u : ι → ℂ) : ℝ := ∑ x, w x * k x * ‖u x‖ ^ 2

variable (w : ι → ℝ)

@[simp] lemma dg_apply (k : ι → ℝ) (u : ι → ℂ) (x : ι) : dg k u x = (k x : ℂ) * u x := rfl

/-! ### Inner product algebra -/

lemma ip_add_left (u u' z : ι → ℂ) : ip w (u + u') z = ip w u z + ip w u' z := by
  simp only [ip, Pi.add_apply, map_add, add_mul, mul_add, sum_add_distrib]

lemma ip_add_right (u z z' : ι → ℂ) : ip w u (z + z') = ip w u z + ip w u z' := by
  simp only [ip, Pi.add_apply, mul_add, sum_add_distrib]

lemma ip_sub_left (u u' z : ι → ℂ) : ip w (u - u') z = ip w u z - ip w u' z := by
  simp only [ip, Pi.sub_apply, map_sub, sub_mul, mul_sub, sum_sub_distrib]

lemma ip_sub_right (u z z' : ι → ℂ) : ip w u (z - z') = ip w u z - ip w u z' := by
  simp only [ip, Pi.sub_apply, mul_sub, sum_sub_distrib]

lemma ip_smul_left (a : ℂ) (u z : ι → ℂ) : ip w (a • u) z = conj a * ip w u z := by
  simp only [ip, Pi.smul_apply, smul_eq_mul, map_mul, mul_sum]
  refine sum_congr rfl fun x _ => by ring

lemma ip_smul_right (a : ℂ) (u z : ι → ℂ) : ip w u (a • z) = a * ip w u z := by
  simp only [ip, Pi.smul_apply, smul_eq_mul, mul_sum]
  refine sum_congr rfl fun x _ => by ring

lemma ip_zero_left (z : ι → ℂ) : ip w 0 z = 0 := by simp [ip]

lemma ip_zero_right (u : ι → ℂ) : ip w u 0 = 0 := by simp [ip]

lemma ip_neg_left (u z : ι → ℂ) : ip w (-u) z = -ip w u z := by
  simp only [ip, Pi.neg_apply, map_neg, neg_mul, mul_neg, sum_neg_distrib]

lemma ip_neg_right (u z : ι → ℂ) : ip w u (-z) = -ip w u z := by
  simp only [ip, Pi.neg_apply, mul_neg, sum_neg_distrib]

lemma ip_sum_right {κ : Type*} (s : Finset κ) (u : ι → ℂ) (z : κ → ι → ℂ) :
    ip w u (∑ k ∈ s, z k) = ∑ k ∈ s, ip w u (z k) := by
  simp only [ip, Finset.sum_apply, mul_sum]
  exact sum_comm

lemma ip_sum_left {κ : Type*} (s : Finset κ) (u : κ → ι → ℂ) (z : ι → ℂ) :
    ip w (∑ k ∈ s, u k) z = ∑ k ∈ s, ip w (u k) z := by
  simp only [ip, Finset.sum_apply, map_sum, sum_mul, mul_sum]
  exact sum_comm

lemma conj_ip (u z : ι → ℂ) : conj (ip w u z) = ip w z u := by
  simp only [ip, map_sum, map_mul, Complex.conj_ofReal, Complex.conj_conj]
  refine sum_congr rfl fun x _ => by ring

lemma re_ip_comm (u z : ι → ℂ) : (ip w u z).re = (ip w z u).re := by
  rw [← conj_ip, Complex.conj_re]

lemma ip_self (u : ι → ℂ) : ip w u u = (nsq w u : ℂ) := by
  simp only [ip, nsq, Complex.ofReal_sum, Complex.ofReal_mul, Complex.conj_mul',
    Complex.ofReal_pow]

lemma re_ip_self (u : ι → ℂ) : (ip w u u).re = nsq w u := by
  rw [ip_self, Complex.ofReal_re]

lemma ip_dg_left (k : ι → ℝ) (u z : ι → ℂ) : ip w (dg k u) z = ip w u (dg k z) := by
  simp only [ip, dg_apply, map_mul, Complex.conj_ofReal]
  refine sum_congr rfl fun x _ => by ring

lemma dg_add (k : ι → ℝ) (u z : ι → ℂ) : dg k (u + z) = dg k u + dg k z := by
  ext x; simp [mul_add]

lemma dg_sub (k : ι → ℝ) (u z : ι → ℂ) : dg k (u - z) = dg k u - dg k z := by
  ext x; simp [mul_sub]

lemma dg_smul (k : ι → ℝ) (a : ℂ) (u : ι → ℂ) : dg k (a • u) = a • dg k u := by
  ext x; simp only [dg_apply, Pi.smul_apply, smul_eq_mul]; ring

lemma dg_sum {κ : Type*} (s : Finset κ) (k : ι → ℝ) (u : κ → ι → ℂ) :
    dg k (∑ j ∈ s, u j) = ∑ j ∈ s, dg k (u j) := by
  ext x; simp [Finset.sum_apply, mul_sum]

lemma dg_mul (k k' : ι → ℝ) (u : ι → ℂ) : dg k (dg k' u) = dg (k * k') u := by
  ext x; simp only [dg_apply, Pi.mul_apply, Complex.ofReal_mul]; ring

lemma dg_one (u : ι → ℂ) : dg 1 u = u := by ext x; simp

lemma dg_add_left (k k' : ι → ℝ) (u : ι → ℂ) : dg (k + k') u = dg k u + dg k' u := by
  ext x; simp [add_mul]

lemma dg_sub_left (k k' : ι → ℝ) (u : ι → ℂ) : dg (k - k') u = dg k u - dg k' u := by
  ext x; simp [sub_mul]

lemma dg_sum_left {κ : Type*} (s : Finset κ) (k : κ → ι → ℝ) (u : ι → ℂ) :
    dg (∑ j ∈ s, k j) u = ∑ j ∈ s, dg (k j) u := by
  ext x; simp [Finset.sum_apply, sum_mul]

/-! ### Norms and quadratic forms -/

lemma nsq_eq_qf_one (u : ι → ℂ) : nsq w u = qf w 1 u := by simp [nsq, qf]

lemma re_ip_dg (k : ι → ℝ) (u : ι → ℂ) : (ip w u (dg k u)).re = qf w k u := by
  have : ip w u (dg k u) = ((qf w k u : ℝ) : ℂ) := by
    simp only [ip, qf, dg_apply, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow]
    refine sum_congr rfl fun x _ => ?_
    rw [← Complex.conj_mul' (u x)]; ring
  rw [this, Complex.ofReal_re]

lemma nsq_dg (k : ι → ℝ) (u : ι → ℂ) : nsq w (dg k u) = qf w (k * k) u := by
  simp only [nsq, qf, dg_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs, Pi.mul_apply]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_pow, sq_abs]; ring

lemma qf_add (k k' : ι → ℝ) (u : ι → ℂ) : qf w (k + k') u = qf w k u + qf w k' u := by
  simp only [qf, Pi.add_apply, mul_add, add_mul, sum_add_distrib]

lemma qf_sub (k k' : ι → ℝ) (u : ι → ℂ) : qf w (k - k') u = qf w k u - qf w k' u := by
  simp only [qf, Pi.sub_apply, mul_sub, sub_mul, sum_sub_distrib]

lemma qf_smul (a : ℝ) (k : ι → ℝ) (u : ι → ℂ) : qf w (a • k) u = a * qf w k u := by
  simp only [qf, Pi.smul_apply, smul_eq_mul, mul_sum]
  refine sum_congr rfl fun x _ => by ring

lemma qf_sum {κ : Type*} (s : Finset κ) (k : κ → ι → ℝ) (u : ι → ℂ) :
    qf w (∑ j ∈ s, k j) u = ∑ j ∈ s, qf w (k j) u := by
  simp only [qf, Finset.sum_apply, mul_sum, sum_mul]
  exact sum_comm

variable {w}

lemma nsq_nonneg (hw : ∀ x, 0 ≤ w x) (u : ι → ℂ) : 0 ≤ nsq w u :=
  sum_nonneg fun x _ => mul_nonneg (hw x) (by positivity)

lemma qf_nonneg (hw : ∀ x, 0 ≤ w x) {k : ι → ℝ} (hk : ∀ x, 0 ≤ k x) (u : ι → ℂ) :
    0 ≤ qf w k u :=
  sum_nonneg fun x _ => mul_nonneg (mul_nonneg (hw x) (hk x)) (by positivity)

lemma qf_mono (hw : ∀ x, 0 ≤ w x) {k k' : ι → ℝ} (hk : ∀ x, k x ≤ k' x) (u : ι → ℂ) :
    qf w k u ≤ qf w k' u :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hk x) (hw x)) (by positivity)

lemma nrm_nonneg (u : ι → ℂ) : 0 ≤ nrm w u := Real.sqrt_nonneg _

lemma nrm_sq (hw : ∀ x, 0 ≤ w x) (u : ι → ℂ) : nrm w u ^ 2 = nsq w u :=
  Real.sq_sqrt (nsq_nonneg hw u)

lemma nrm_mul_self (hw : ∀ x, 0 ≤ w x) (u : ι → ℂ) : nrm w u * nrm w u = nsq w u :=
  Real.mul_self_sqrt (nsq_nonneg hw u)

lemma nsq_add (u z : ι → ℂ) : nsq w (u + z) = nsq w u + nsq w z + 2 * (ip w u z).re := by
  rw [← re_ip_self w (u + z), ip_add_left, ip_add_right, ip_add_right, ← re_ip_self w u,
    ← re_ip_self w z]
  simp only [Complex.add_re]
  rw [re_ip_comm w z u]; ring

lemma nsq_sub (u z : ι → ℂ) : nsq w (u - z) = nsq w u + nsq w z - 2 * (ip w u z).re := by
  rw [← re_ip_self w (u - z), ip_sub_left, ip_sub_right, ip_sub_right, ← re_ip_self w u,
    ← re_ip_self w z]
  simp only [Complex.sub_re]
  rw [re_ip_comm w z u]; ring

lemma nsq_neg (u : ι → ℂ) : nsq w (-u) = nsq w u := by simp [nsq]

lemma nsq_smul (a : ℂ) (u : ι → ℂ) : nsq w (a • u) = ‖a‖ ^ 2 * nsq w u := by
  simp only [nsq, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, mul_sum]
  refine sum_congr rfl fun x _ => by ring

lemma nsq_zero : nsq w (0 : ι → ℂ) = 0 := by simp [nsq]

/-- **Cauchy–Schwarz** for the weighted inner product, squared form. -/
lemma norm_ip_sq_le (hw : ∀ x, 0 ≤ w x) (u z : ι → ℂ) :
    ‖ip w u z‖ ^ 2 ≤ nsq w u * nsq w z := by
  have h1 : ‖ip w u z‖ ≤ ∑ x, w x * (‖u x‖ * ‖z x‖) := by
    refine (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun x _ => ?_))
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw x),
      Complex.norm_conj]
  have h2 : (∑ x, w x * (‖u x‖ * ‖z x‖)) ^ 2 ≤ nsq w u * nsq w z := by
    refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun x _ => mul_nonneg (hw x) (by positivity))
      (fun x _ => mul_nonneg (hw x) (by positivity)) (fun x _ => le_of_eq (by ring))
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2

/-- **Cauchy–Schwarz** for the weighted inner product. -/
lemma norm_ip_le (hw : ∀ x, 0 ≤ w x) (u z : ι → ℂ) : ‖ip w u z‖ ≤ nrm w u * nrm w z := by
  rw [nrm, nrm, ← Real.sqrt_mul (nsq_nonneg hw u)]
  exact Real.le_sqrt_of_sq_le (norm_ip_sq_le hw u z)

lemma re_ip_le (hw : ∀ x, 0 ≤ w x) (u z : ι → ℂ) : (ip w u z).re ≤ nrm w u * nrm w z :=
  (Complex.re_le_norm _).trans (norm_ip_le hw u z)

lemma abs_re_ip_le (hw : ∀ x, 0 ≤ w x) (u z : ι → ℂ) : |(ip w u z).re| ≤ nrm w u * nrm w z :=
  (Complex.abs_re_le_norm _).trans (norm_ip_le hw u z)

lemma nrm_add_le (hw : ∀ x, 0 ≤ w x) (u z : ι → ℂ) : nrm w (u + z) ≤ nrm w u + nrm w z := by
  rw [nrm, Real.sqrt_le_left (by positivity [nrm_nonneg (w := w) u, nrm_nonneg (w := w) z])]
  · rw [nsq_add, add_sq, nrm_sq hw, nrm_sq hw]
    nlinarith [re_ip_le hw u z]

lemma nrm_sub_le (hw : ∀ x, 0 ≤ w x) (u z : ι → ℂ) : nrm w (u - z) ≤ nrm w u + nrm w z := by
  have := nrm_add_le hw u (-z)
  simp only [nrm] at this ⊢
  rwa [← sub_eq_add_neg, nsq_neg] at this

lemma nsq_add_le (hw : ∀ x, 0 ≤ w x) (u z : ι → ℂ) :
    nsq w (u + z) ≤ 2 * nsq w u + 2 * nsq w z := by
  rw [nsq_add]
  have h1 := re_ip_le hw u z
  have h2 : 2 * (nrm w u * nrm w z) ≤ nsq w u + nsq w z := by
    rw [← nrm_sq hw u, ← nrm_sq hw z]; nlinarith [sq_nonneg (nrm w u - nrm w z)]
  linarith

lemma nsq_sub_le (hw : ∀ x, 0 ≤ w x) (u z : ι → ℂ) :
    nsq w (u - z) ≤ 2 * nsq w u + 2 * nsq w z := by
  have := nsq_add_le hw u (-z)
  rwa [← sub_eq_add_neg, nsq_neg] at this

lemma sqrt_nsq_eq (u : ι → ℂ) : √(nsq w u) = nrm w u := rfl

lemma nsq_le_of_nrm_le (hw : ∀ x, 0 ≤ w x) {u : ι → ℂ} {a : ℝ} (h : nrm w u ≤ a) :
    nsq w u ≤ a ^ 2 := by
  rw [← nrm_sq hw]; exact pow_le_pow_left₀ (nrm_nonneg u) h 2

lemma nrm_dg_le (hw : ∀ x, 0 ≤ w x) {k : ι → ℝ} {m : ℝ} (hk : ∀ x, |k x| ≤ m) (u : ι → ℂ) :
    nsq w (dg k u) ≤ m ^ 2 * nsq w u := by
  rw [nsq_dg, nsq_eq_qf_one, ← qf_smul]
  refine qf_mono hw (fun x => ?_) u
  simp only [Pi.mul_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
  have := hk x
  nlinarith [abs_nonneg (k x), sq_abs (k x), abs_mul_abs_self (k x)]

end CriticalCounting.Walks.Prop31.Transport
