import CriticalCounting.Ising.SpineOuter
import CriticalCounting.Ising.PortEvents.PooledBits
import CriticalCounting.Ising.PortEvents.Denominators

/-!
# Rational storage along an elimination order

The coefficient estimator gives an upper bound on a clearing denominator,
not in general a multiple of the reduced denominator. We keep a separate
witness, multiply the cap only for the orders and vertices actually visited,
and convert that witness to bounds for both fields of a reduced rational.

Integration notes (review). Scope (review 2026-12-13). This is abstract magnitude bookkeeping for SpineOuter.runQ. Price x A B means some 0 < D ≤ A clears x and |x| ≤ B. A is an upper bound on a clearing denominator, not a multiple of x.den. Under add and mul the caps multiply, and the magnitudes add or multiply. partial_sum and partial_factor cover every Finset ℕ of summands. run and run_fields: if every live query (x ∈ W, from any residual W) at order k+1 with k < K has Price (f W x (k+1)) (a k) (b k), then runQ f K U l (l Nodup, l ⊆ U) has den ≤ (∏_{k<K} a k)^|l| and |num| ≤ (1+∑ b k)^|l|·(∏ a k)^|l|. K is generic and can be SpineOuter.depth. The cap a k belongs to order k+1, i.e. layer k of the intended orc. Not done: the oracle orc U x k := SpineSolver.coefficient at layer k−1 is not defined, and h is not discharged for it. That needs Price for solve (from solve_price: den ≤ max(1,NP·M·2^B(Δ−1)!)·signScale q (k+1), |solve| ≤ 1), for c⁻¹^(k+1) and for w t t p (both still free parameters of coefficient), and a version of partial_sum over Finset PlaneShape (PlaneShape.layer k). With the product rule the layer cap is a product of about Catalan(k) per-shape caps. A common-denominator variant would be sharper and is not provided. It also needs the per-k M and B from SpineBudget.settings. There is no Nat.size statement (the 'bits' are magnitudes of den and num only). Nothing bounds intermediate values inside f. SpinePathOutput's 'coefficient has no denominator bound' and SpineOuter's open items (orc, generic-K end-to-end theorem, depth ≠ truncOrder) remain open. Clears is Denominators.Clears; Denominators and PooledBits are imported only for Clears, clears_zero, clears_one and reduced_bounds. Namespace 'RunCost' notwithstanding, the project has no cost model. Review finding (major): Nothing is specialized. The hypothesis h (per-order caps for every live query) is never discharged for the actual oracle. orc U x k := SpineSolver.coefficient at layer k−1 is not defined anywhere. coefficient still has free parameters c, w and emit whose denominators are unconstrained, so no caps can be derived yet. The module therefore gives no size bound on the actual algorithm's output and closes no README open item by itself. It supplies only the propagation combinators.

Contributed through the Dot helper handoff resumed-forecast-20261213/ising-spine-run-bits (sha256 fb2ffa2f...); rechecked here.
-/

open Finset
namespace CriticalCounting.Ising.Spine.Plan.RunCost
open PortEvents Denominators

def Price (x : ℚ) (A : ℕ) (B : ℝ) : Prop :=
  ∃ D : ℕ, 0 < D ∧ D ≤ A ∧ Clears D (x : ℝ) ∧ |(x : ℝ)| ≤ B

theorem zero : Price 0 1 0 := by
  refine ⟨1, Nat.one_pos, le_rfl, ?_, ?_⟩
  · rw [Rat.cast_zero]; exact clears_zero _
  · rw [Rat.cast_zero,abs_zero]

theorem one : Price 1 1 1 := by
  refine ⟨1, Nat.one_pos, le_rfl, ?_, ?_⟩
  · rw [Rat.cast_one]; exact clears_one _
  · rw [Rat.cast_one,abs_one]

variable {x y : ℚ} {A C : ℕ} {B D : ℝ}

theorem add (hx : Price x A B) (hy : Price y C D) :
    Price (x+y) (A*C) (B+D) := by
  obtain ⟨u,hu,hu',⟨a,ha⟩,hx'⟩ := hx
  obtain ⟨v,hv,hv',⟨b,hb⟩,hy'⟩ := hy
  refine ⟨u*v, Nat.mul_pos hu hv, Nat.mul_le_mul hu' hv', ?_, ?_⟩
  · refine ⟨a*v + b*u, ?_⟩
    rw [Rat.cast_add,Nat.cast_mul,Int.cast_add,Int.cast_mul,Int.cast_mul,
      Int.cast_natCast,Int.cast_natCast,← ha,← hb]
    ring
  · rw [Rat.cast_add]
    exact (abs_add_le _ _).trans (add_le_add hx' hy')

theorem mul (hx : Price x A B) (hy : Price y C D) :
    Price (x*y) (A*C) (B*D) := by
  obtain ⟨u,hu,hu',⟨a,ha⟩,hx'⟩ := hx
  obtain ⟨v,hv,hv',⟨b,hb⟩,hy'⟩ := hy
  refine ⟨u*v, Nat.mul_pos hu hv, Nat.mul_le_mul hu' hv', ?_, ?_⟩
  · refine ⟨a*b, ?_⟩
    rw [Rat.cast_mul,Nat.cast_mul,Int.cast_mul,← ha,← hb]
    ring
  · rw [Rat.cast_mul, abs_mul]
    exact mul_le_mul hx' hy' (abs_nonneg _) ((abs_nonneg _).trans hx')

/-- Actual fields of the reduced fraction, not only an abstract quotient. -/
theorem fields (hx : Price x A B) :
    x.den ≤ A ∧ (x.num.natAbs : ℝ) ≤ B * A := by
  obtain ⟨u,hu,hu',⟨a,ha⟩,hx'⟩ := hx
  have hq : x * u = (a : ℚ) := by
    apply Rat.cast_injective (α := ℝ)
    rw [Rat.cast_mul,Rat.cast_intCast,Rat.cast_natCast,ha]
  obtain ⟨hd,hn⟩ := IntegerTape.reduced_bounds hu hq
  refine ⟨(Nat.le_of_dvd hu hd).trans hu', ?_⟩
  calc
    (x.num.natAbs : ℝ) ≤ (a.natAbs : ℝ) := Nat.cast_le.mpr hn
    _ = |(a:ℝ)| := by rw [Nat.cast_natAbs,Int.cast_abs]
    _ = |(x:ℝ)| * u := by
      rw [← ha,abs_mul]
      exact congrArg (fun t : ℝ => |(x:ℝ)| * t)
        (abs_of_nonneg (show 0 ≤ (u:ℝ) from Nat.cast_nonneg u))
    _ ≤ B * A := mul_le_mul hx' (Nat.cast_le.mpr hu') (Nat.cast_nonneg _)
      ((abs_nonneg _).trans hx')

variable {g : ℕ → ℚ} {a : ℕ → ℕ} {b : ℕ → ℝ}

theorem partial_sum (s : Finset ℕ)
    (h : ∀ j ∈ s, Price (g j) (a j) (b j)) :
    Price (∑ j ∈ s, g j) (∏ j ∈ s, a j) (∑ j ∈ s, b j) := by
  induction s using Finset.induction_on with
  | empty => rw [sum_empty,prod_empty,sum_empty]; exact zero
  | @insert e s he ih =>
    rw [sum_insert he,prod_insert he,sum_insert he]
    exact add (h e (mem_insert_self _ _)) (ih (fun j hj => h j (mem_insert_of_mem hj)))

theorem partial_factor (s : Finset ℕ)
    (h : ∀ j ∈ s, Price (g j) (a j) (b j)) :
    Price (1 + ∑ j ∈ s, g j) (∏ j ∈ s, a j) (1 + ∑ j ∈ s, b j) := by
  simpa only [one_mul] using add one (partial_sum s h)

variable {V : Type} [DecidableEq V]
    (f : Finset V → V → ℕ → ℚ) (K : ℕ) (U : Finset V) (l : List V)

/-- Each coefficient cap is needed only on a live query and at order k+1.
The conclusion applies to every shorter removal sequence as well. -/
theorem run (hnd : l.Nodup) (hh : ∀ x ∈ l, x ∈ U)
    (h : ∀ W x, x ∈ W → ∀ k < K, Price (f W x (k+1)) (a k) (b k)) :
    Price (runQ f K U l) ((∏ k ∈ range K, a k)^l.length)
      ((1 + ∑ k ∈ range K, b k)^l.length) := by
  induction l generalizing U with
  | nil => rw [runQ,List.length_nil,pow_zero,pow_zero]; exact one
  | cons x xs ih =>
    have tail : ∀ v ∈ xs, v ∈ U.erase x := by
      intro v hv
      exact mem_erase.mpr ⟨fun h => (List.nodup_cons.mp hnd).1 (h ▸ hv),
        hh v (List.mem_cons_of_mem x hv)⟩
    rw [runQ,List.length_cons,pow_succ',pow_succ']
    exact mul (partial_factor (g := fun k => f U x (k+1)) (range K)
      (fun k hk => h U x (hh x (by simp)) k (mem_range.mp hk)))
      (ih (U.erase x) (List.nodup_cons.mp hnd).2 tail)

theorem run_fields (hnd : l.Nodup) (hh : ∀ x ∈ l, x ∈ U)
    (h : ∀ W x, x ∈ W → ∀ k < K, Price (f W x (k+1)) (a k) (b k)) :
    (runQ f K U l).den ≤ (∏ k ∈ range K, a k)^l.length ∧
    ((runQ f K U l).num.natAbs : ℝ) ≤
      (1 + ∑ k ∈ range K, b k)^l.length *
        (((∏ k ∈ range K, a k)^l.length : ℕ) : ℝ) :=
  fields (run f K U l hnd hh h)

end CriticalCounting.Ising.Spine.Plan.RunCost
