import CriticalCounting.Integration.Tapes.Replacement

/-!
# A single greedy list for the normalization and the signed Ising observable

Fix a suffix cut and a boundary state. The prefix weights are NOT divided by their
mass. The exterior weights are NOT divided by the probability of reaching the
prescribed entry. The auxiliary point in `Option Z` is the normalization channel.

`Cut.gram_split` is the exact finite Gram identity. Only the avoidance mass
of the union of two suffix payloads requires an exterior oracle. The exterior signs
and the other exterior masks stay in the signed objective; no hypothesis says
they integrate to one. `Cut.replace_both` uses the same greedy list for both
objectives, including zero-mass rows. No division by the exterior mass occurs.

This file concerns a single conditional cut. Identifying a graph decoder with
the displayed factors and computing the exterior oracle are separate steps.

Integration notes (review). Scope. This file proves only an abstract single-step statement for one suffix cut and one boundary state. P, Z and C are arbitrary finite types, and nothing here ties them to stopped paths, emitted ancestor rows, or the split H = H_t*H_0, F = F_t*F_0. With q = mu x (delta_* + pi), sum pi <= 1, `eval_Q` and `eval_N` identify the two channel integrals with Q(c) = sum mu H_c H0 and N(c) = sum mu pi H_c H0 F_c F0 outside avoid(blocked, left union right_c). `gram_split` is an exact algebraic identity, Gram = U + V*phi(right a union right b), where phi is the unnormalized avoidance mass of pi. `gram_error` turns absolute accuracy zeta of an oracle for phi on all candidate pairs into Gram accuracy zeta * sum q; U and V are used exactly. `replace_both` applies `replacement_error_unit` with l = 1 twice, to the same greedy list, and bounds both replacement changes by 2*beta*(1/sqrt M + sqrt(6 zeta)). It assumes no lower bound on beta or on pi's mass. The following are NOT proved here: the instantiation of the fields by the Ising decoder; the realization or approximation of phi by spine matrices K_b^S; exact computation of U and V; the floor Q >= gamma required by (Tape 3) (the domination |N| <= Q is proved, see below); summation over boundary states and telescoping over cuts and rows; restriction of greedy candidates to the transition support; the normalized output list and any bridge to `TapeBridge`.
The domination `|N| ≤ Q` needed by (Tape 3) was added on integration (`abs_N_le_Q`, `abs_avg_N_le`).

Contributed through the Dot helper handoff ising-spine-lean-20261213 (paper route: IsingSpine.txt); rechecked here.
-/

noncomputable section
open Finset
open CriticalCounting.Integration
namespace CriticalCounting.Ising.Spine
set_option linter.unusedSectionVars false

variable {P Z C A : Type*} [Fintype Z]

/-- Prefix space `P`, exterior space `Z`, candidates `C`, vertex labels `A`. -/
structure Cut (P Z C A : Type*) [Fintype Z] where
  μ : P → ℝ
  π : Z → ℝ
  μ_nonneg : ∀ p, 0 ≤ μ p
  π_nonneg : ∀ z, 0 ≤ π z
  π_mass : ∑ z, π z ≤ 1
  H : C → P → ℝ
  F : C → P → ℝ
  H₀ : P → ℝ
  F₀ : P → ℝ
  outside : Z → ℝ
  H_bound : ∀ c p, 0 ≤ H c p ∧ H c p ≤ 1
  F_bound : ∀ c p, |F c p| ≤ 1
  H₀_bound : ∀ p, 0 ≤ H₀ p ∧ H₀ p ≤ 1
  F₀_bound : ∀ p, |F₀ p| ≤ 1
  outside_bound : ∀ z, |outside z| ≤ 1
  blocked : Z → Finset A
  left : P → Finset A
  right : C → Finset A

private lemma product_unit {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    |x * y| ≤ 1 := by
  rw [abs_mul]
  exact mul_le_one₀ hx (abs_nonneg _) hy

variable [DecidableEq A]

/-- Strict-ancestor avoidance: repeated labels do not incur repeated penalties. -/
def avoid (D S : Finset A) : ℝ := if Disjoint D S then 1 else 0

lemma avoid_union (D S T : Finset A) :
    avoid D (S ∪ T) = avoid D S * avoid D T := by
  by_cases h : Disjoint D S <;> simp [avoid, Finset.disjoint_union_right, h]

lemma abs_avoid_le (D S : Finset A) : |avoid D S| ≤ 1 := by
  unfold avoid
  split <;> simp

namespace Cut

variable (d : Cut P Z C A)

def q : P × Option Z → ℝ
  | (p, none) => d.μ p
  | (p, some z) => d.μ p * d.π z

def g (c : C) : P × Option Z → ℝ
  | (p, none) => d.H c p
  | (p, some z) => d.H c p * d.F c p * avoid (d.blocked z) (d.right c)

def testQ : P × Option Z → ℝ
  | (p, none) => d.H₀ p
  | (_, some _) => 0

def testN : P × Option Z → ℝ
  | (_, none) => 0
  | (p, some z) => d.H₀ p * d.F₀ p * d.outside z * avoid (d.blocked z) (d.left p)

lemma q_nonneg (w : P × Option Z) : 0 ≤ d.q w := by
  rcases w with ⟨p, o⟩
  cases o with
  | none => exact d.μ_nonneg p
  | some z => exact mul_nonneg (d.μ_nonneg p) (d.π_nonneg z)

lemma g_unit (c : C) (w : P × Option Z) : |d.g c w| ≤ 1 := by
  rcases w with ⟨p, o⟩
  have h : |d.H c p| ≤ 1 := (abs_of_nonneg (d.H_bound c p).1).trans_le (d.H_bound c p).2
  cases o with
  | none => exact h
  | some z => exact product_unit (product_unit h (d.F_bound c p)) (abs_avoid_le _ _)

lemma testQ_unit (w : P × Option Z) : |d.testQ w| ≤ 1 := by
  rcases w with ⟨p, o⟩
  cases o with
  | none => exact (abs_of_nonneg (d.H₀_bound p).1).trans_le (d.H₀_bound p).2
  | some z => simp [testQ]

lemma testN_unit (w : P × Option Z) : |d.testN w| ≤ 1 := by
  rcases w with ⟨p, o⟩
  cases o with
  | none => simp [testN]
  | some z =>
    have h : |d.H₀ p| ≤ 1 := (abs_of_nonneg (d.H₀_bound p).1).trans_le (d.H₀_bound p).2
    exact product_unit (product_unit (product_unit h (d.F₀_bound p)) (d.outside_bound z))
      (abs_avoid_le _ _)

/-- Unnormalized, unsigned exterior query. -/
def phi (S : Finset A) : ℝ := ∑ z, d.π z * avoid (d.blocked z) S

variable [Fintype P]

def beta : ℝ := ∑ p, d.μ p

lemma beta_nonneg : 0 ≤ d.beta := sum_nonneg fun p _ => d.μ_nonneg p

lemma mass_q : ∑ w, d.q w = d.beta * (1 + ∑ z, d.π z) := by
  rw [Fintype.sum_prod_type, beta, Finset.sum_mul]
  refine sum_congr rfl fun p _ => ?_
  rw [Fintype.sum_option]
  simp only [q, ← Finset.mul_sum, mul_add, mul_one]

lemma beta_le_mass : d.beta ≤ ∑ w, d.q w := by
  rw [d.mass_q]
  exact le_mul_of_one_le_right d.beta_nonneg
    (le_add_of_nonneg_right (sum_nonneg fun z _ => d.π_nonneg z))

lemma mass_le : ∑ w, d.q w ≤ 2 * d.beta := by
  rw [d.mass_q]
  calc d.beta * (1 + ∑ z, d.π z) ≤ d.beta * (1 + 1) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl d.π_mass) d.beta_nonneg
    _ = 2 * d.beta := by ring

/-- Two real objectives for an individual candidate. -/
def Q (c : C) : ℝ := ∑ p, d.μ p * d.H c p * d.H₀ p

def N (c : C) : ℝ :=
  ∑ p, ∑ z, d.μ p * d.π z * (d.H c p * d.H₀ p) * (d.F c p * d.F₀ p) *
    d.outside z * avoid (d.blocked z) (d.left p ∪ d.right c)

/-- Domination `|N| ≤ Q`, as needed by the ratio step (Tape 3, `Integration.abs_div_sub_div_le`):
the exterior weight has mass at most one and every other factor has modulus at most one. -/
lemma abs_N_le_Q (c : C) : |d.N c| ≤ d.Q c := by
  unfold N Q
  refine (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p _ => ?_)
  have hw : 0 ≤ d.μ p * (d.H c p * d.H₀ p) :=
    mul_nonneg (d.μ_nonneg p) (mul_nonneg (d.H_bound c p).1 (d.H₀_bound p).1)
  calc |∑ z, d.μ p * d.π z * (d.H c p * d.H₀ p) * (d.F c p * d.F₀ p) * d.outside z *
          avoid (d.blocked z) (d.left p ∪ d.right c)|
      ≤ ∑ z, |d.μ p * d.π z * (d.H c p * d.H₀ p) * (d.F c p * d.F₀ p) * d.outside z *
          avoid (d.blocked z) (d.left p ∪ d.right c)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ z, d.μ p * (d.H c p * d.H₀ p) * d.π z := by
        refine sum_le_sum fun z _ => ?_
        have hs : |(d.F c p * d.F₀ p) * d.outside z *
            avoid (d.blocked z) (d.left p ∪ d.right c)| ≤ 1 :=
          product_unit (product_unit (product_unit (d.F_bound c p) (d.F₀_bound p))
            (d.outside_bound z)) (abs_avoid_le _ _)
        have e : d.μ p * d.π z * (d.H c p * d.H₀ p) * (d.F c p * d.F₀ p) * d.outside z *
            avoid (d.blocked z) (d.left p ∪ d.right c) =
            (d.μ p * (d.H c p * d.H₀ p) * d.π z) *
              ((d.F c p * d.F₀ p) * d.outside z * avoid (d.blocked z) (d.left p ∪ d.right c)) := by
          ring
        rw [e, abs_mul, abs_of_nonneg (mul_nonneg hw (d.π_nonneg z))]
        exact mul_le_of_le_one_right (mul_nonneg hw (d.π_nonneg z)) hs
    _ = d.μ p * (d.H c p * d.H₀ p) * ∑ z, d.π z := by rw [Finset.mul_sum]
    _ ≤ d.μ p * (d.H c p * d.H₀ p) * 1 := mul_le_mul_of_nonneg_left d.π_mass hw
    _ = d.μ p * d.H c p * d.H₀ p := by ring

/-- The domination survives averaging over a list of chosen candidates. -/
lemma abs_avg_N_le (c : ℕ → C) (M : ℕ) :
    |(M : ℝ)⁻¹ * ∑ i ∈ range M, d.N (c i)| ≤ (M : ℝ)⁻¹ * ∑ i ∈ range M, d.Q (c i) := by
  rw [abs_mul, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun i _ => d.abs_N_le_Q (c i))) (by positivity)

def eval (h : P × Option Z → ℝ) (c : C) : ℝ := ∑ w, d.q w * d.g c w * h w

lemma eval_Q : d.eval d.testQ = d.Q := by
  funext c
  simp only [eval, Fintype.sum_prod_type, Fintype.sum_option, q, g, testQ, mul_zero,
    sum_const_zero, add_zero, Q]

lemma eval_N : d.eval d.testN = d.N := by
  funext c
  simp only [eval, Fintype.sum_prod_type, Fintype.sum_option, q, g, testN, mul_zero,
    zero_add, N, avoid_union]
  exact sum_congr rfl fun p _ => sum_congr rfl fun z _ => by ring

/-- The two purely prefix-dependent terms. -/
def U (a b : C) : ℝ := ∑ p, d.μ p * d.H a p * d.H b p

def V (a b : C) : ℝ :=
  ∑ p, d.μ p * ((d.H a p * d.F a p) * (d.H b p * d.F b p))

/-- The full two-channel Gram reduces to two prefix sums and one exterior query. -/
theorem gram_split (a b : C) :
    ∑ w, d.q w * d.g a w * d.g b w =
      d.U a b + d.V a b * d.phi (d.right a ∪ d.right b) := by
  rw [Fintype.sum_prod_type, U, V, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  rw [Fintype.sum_option]
  simp only [q, g]
  refine congrArg (fun t : ℝ => d.μ p * d.H a p * d.H b p + t) ?_
  rw [phi, Finset.mul_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [avoid_union]
  ring

lemma V_bound (a b : C) : |d.V a b| ≤ d.beta := by
  unfold V beta
  refine (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p _ => ?_)
  have h (c : C) : |d.H c p * d.F c p| ≤ 1 :=
    product_unit ((abs_of_nonneg (d.H_bound c p).1).trans_le (d.H_bound c p).2) (d.F_bound c p)
  rw [abs_mul, abs_of_nonneg (d.μ_nonneg p)]
  exact mul_le_of_le_one_right (d.μ_nonneg p) (product_unit (h a) (h b))

/-- Pairwise query table: no accuracy requirement for sets never queried. -/
def table (φ : C → C → ℝ) (a b : C) : ℝ := d.U a b + d.V a b * φ a b

def Accurate (φ : C → C → ℝ) (ζ : ℝ) : Prop :=
  ∀ a b, |φ a b - d.phi (d.right a ∪ d.right b)| ≤ ζ

lemma gram_error {ζ : ℝ} (_hζ : 0 ≤ ζ) {φ : C → C → ℝ} (hφ : d.Accurate φ ζ) (a b : C) :
    |1 * d.table φ a b - ∑ w, d.q w * d.g a w * d.g b w| ≤ ζ * ∑ w, d.q w := by
  rw [one_mul, d.gram_split, table, add_sub_add_left_eq_sub, ← mul_sub, abs_mul, mul_comm ζ]
  exact mul_le_mul ((d.V_bound a b).trans d.beta_le_mass) (hφ a b) (abs_nonneg _)
    (d.beta_nonneg.trans d.beta_le_mass)

variable [Fintype C]

/-- New minus old, before renormalization. -/
def changeOf (α : C → ℝ) (c : ℕ → C) (M : ℕ) (f : C → ℝ) : ℝ :=
  (M : ℝ)⁻¹ * ∑ i ∈ range M, f (c i) - ∑ b, α b * f b

lemma change_eval (α : C → ℝ) (c : ℕ → C) (M : ℕ) (h : P × Option Z → ℝ) :
    changeOf α c M (d.eval h) =
      ∑ w, d.q w * (((M : ℝ)⁻¹ * ∑ i ∈ range M, d.g (c i) w) - ∑ b, α b * d.g b w) * h w := by
  simp only [changeOf, mul_sub, sub_mul, Finset.sum_sub_distrib]
  congr 1
  · simp only [eval, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact sum_congr rfl fun w _ => sum_congr rfl fun i _ => by ring
  · simp only [eval, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact sum_congr rfl fun w _ => sum_congr rfl fun b _ => by ring

/-- A single greedy choice controls both objectives; no lower bound on either mass. -/
theorem replace_both {α : C → ℝ} (hα : ∀ b, 0 ≤ α b) (hα₁ : ∑ b, α b = 1)
    {ζ : ℝ} (hζ : 0 ≤ ζ) {φ : C → C → ℝ} (hφ : d.Accurate φ ζ)
    {c : ℕ → C} (hc : IsGreedy (d.table φ) α c) {M : ℕ} (hM : 1 ≤ M) :
    |changeOf α c M d.Q| ≤ 2 * d.beta * (1 / √(M : ℝ) + √(6 * ζ)) ∧
    |changeOf α c M d.N| ≤ 2 * d.beta * (1 / √(M : ℝ) + √(6 * ζ)) := by
  have step (h : P × Option Z → ℝ) (hh : ∀ w, |h w| ≤ 1) :
      |changeOf α c M (d.eval h)| ≤ 2 * d.beta * (1 / √(M : ℝ) + √(6 * ζ)) := by
    rw [d.change_eval]
    exact (Tapes.replacement_error_unit d.q d.q_nonneg α hα hα₁ d.g d.g_unit
      (d.table φ) zero_le_one hζ (d.gram_error hζ hφ) c hc hM h hh).trans
      (mul_le_mul_of_nonneg_right d.mass_le (by positivity))
  rw [← d.eval_Q, ← d.eval_N]
  exact ⟨step d.testQ d.testQ_unit, step d.testN d.testN_unit⟩

end Cut
end CriticalCounting.Ising.Spine
