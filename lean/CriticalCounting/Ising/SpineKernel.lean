import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Rat.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

/-!
# The exact exterior query and its rational spine evaluator

A layer carries a finite main tape law, a deterministic launch, the strict
ancestor labels preceding that launch, and a joint conditional law of the
off-spine data. There is no condition on side rows at a zero-weight main tape.
Layers need not share tape sizes. Zero launch rows and the empty spine are legal.

The full trace space is a semantics, not an algorithm. `phi_matrix` eliminates
all normalized side data from this unsigned Gram query. The same elimination
is NOT applied to signs or masks in the original numerator. `column` implements
the matrix query over the rationals by materializing one vector per layer; its
input is already-tabulated kernels, not the space of full traces. Producing
those kernels efficiently from path descriptions is a separate requirement.

Integration notes (review). Scope (review). This file proves an exact identity for an abstract list of spine layers. Each layer has a substochastic rational main-tape law ν, a conditional side law normalized wherever ν ≠ 0, a deterministic launch, and strict-ancestor label sets. For these layers the unnormalized exterior avoidance mass phi(bs,u,x,S), restricted to final entry x and not divided by its probability, is the (u,x) entry of the ordered product of the substochastic kernels K_b^S, over ℚ (`phi_matrix`) and over ℝ (`phi_real`). The rational column evaluator computes it (`column_phi`). It is NOT yet connected to `Spine.Cut.phi`: a Cut on `Trace bs` with π = weight and blocked = `blocked` has not been built, and the bridge lemma is not stated. It also does NOT prove any of the following: that the Ising graph row codec supplies these Layers, including normalization of the side subtrees and launch uniqueness off support; approximation of Phi from estimated, clipped or row-normalized kernels (the l1 contraction bound giving `Cut.Accurate`); or computation of the kernels by gated path integration. `column` accepts arbitrary matrices, but only its exact-product value is proved. Update: the bridge to `Cut.phi` is now formal in `SpineScalar.lean` (`sweep_accurate`, conditional on `π = weight` and `blocked = blocked`), and `Cut.Accurate` is obtained there by a backward scalar column instead of a matrix perturbation bound. Originally open: a Lean bridge to `SpineGram`'s `Cut.phi` (instantiate `Cut` with `Z := Trace bs`, `π := weight x bs root`, `blocked := blocked bs root`), and the ℓ¹ perturbation bound for products of estimated substochastic kernels that would discharge `Cut.Accurate φ ζ`; the remark that the input matrices may be estimates has no proved content yet.

Contributed through the Dot helper handoff ising-spine-lean-20261213/kernel; rechecked here.
-/

open Finset
namespace CriticalCounting.Ising.Spine.Exterior

variable {U A : Type}

/-- The side index enumerates a complete joint outcome of the off-spine branches.
The starting entry is `u` and a main tape index is `i`. -/
structure Layer (U A : Type) where
  n : ℕ
  m : ℕ
  ν : U → Fin n → ℚ
  side : U → Fin n → Fin m → ℚ
  launch : U → Fin n → U
  before : U → Fin n → Finset A
  ν_nonneg : ∀ u i, 0 ≤ ν u i
  ν_mass : ∀ u, ∑ i, ν u i ≤ 1
  side_nonneg : ∀ u i j, 0 ≤ side u i j
  side_mass : ∀ u i, ν u i ≠ 0 → ∑ j, side u i j = 1

lemma Layer.eliminate (b : Layer U A) (u : U) (i : Fin b.n) :
    ∑ j, b.ν u i * b.side u i j = b.ν u i := by
  by_cases h : b.ν u i = 0
  · simp [h]
  · rw [← Finset.mul_sum, b.side_mass u i h, mul_one]

/-- All local main and side outcomes on a spine, in root-to-descendant order. -/
def Trace : List (Layer U A) → Type
  | [] => Unit
  | b :: bs => Fin b.n × Fin b.m × Trace bs

instance traceFintype : (bs : List (Layer U A)) → Fintype (Trace bs)
  | [] => inferInstanceAs (Fintype Unit)
  | b :: bs =>
      letI : Fintype (Trace bs) := traceFintype bs
      inferInstanceAs (Fintype (Fin b.n × Fin b.m × Trace bs))

variable [DecidableEq U]

/-- Restrict to entry `x` without conditioning or dividing by its probability. -/
def weight (x : U) : (bs : List (Layer U A)) → U → Trace bs → ℚ
  | [], u, _ => if u = x then 1 else 0
  | b :: bs, u, z => b.ν u z.1 * b.side u z.1 z.2.1 *
      weight x bs (b.launch u z.1) z.2.2

lemma weight_nonneg (bs : List (Layer U A)) (u x : U) (z : Trace bs) :
    0 ≤ weight x bs u z := by
  induction bs generalizing u with
  | nil => simp only [weight]; split <;> simp
  | cons b bs ih =>
    rw [weight]
    exact mul_nonneg (mul_nonneg (b.ν_nonneg _ _) (b.side_nonneg _ _ _)) (ih _ _)

variable [DecidableEq A]

def blocked : (bs : List (Layer U A)) → U → Trace bs → Finset A
  | [], _, _ => ∅
  | b :: bs, u, z => b.before u z.1 ∪ blocked bs (b.launch u z.1) z.2.2

def gate (D S : Finset A) : ℚ := if Disjoint D S then 1 else 0

lemma gate_union (D E S : Finset A) : gate (D ∪ E) S = gate D S * gate E S := by
  by_cases h : Disjoint D S <;> simp [gate, Finset.disjoint_union_left, h]

/-- The full, unsigned exterior integral with all off-spine data still present. -/
def phi (bs : List (Layer U A)) (u x : U) (S : Finset A) : ℚ :=
  ∑ z : Trace bs, weight x bs u z * gate (blocked bs u z) S

lemma phi_nil (u x : U) (S : Finset A) :
    phi [] u x S = if u = x then 1 else 0 := by
  change (∑ _z : Unit, (if u = x then (1 : ℚ) else 0) * gate ∅ S) = _
  simp [gate]

/-- Side data disappear by exact summation, including at zero-weight rows. -/
theorem phi_cons (b : Layer U A) (bs : List (Layer U A)) (u x : U) (S : Finset A) :
    phi (b :: bs) u x S =
      ∑ i, b.ν u i * gate (b.before u i) S * phi bs (b.launch u i) x S := by
  change (∑ z : Fin b.n × Fin b.m × Trace bs,
    b.ν u z.1 * b.side u z.1 z.2.1 * weight x bs (b.launch u z.1) z.2.2 *
    gate (b.before u z.1 ∪ blocked bs (b.launch u z.1) z.2.2) S) = _
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type]
  calc _ = (∑ j, b.ν u i * b.side u i j) * gate (b.before u i) S *
              phi bs (b.launch u i) x S := by
            rw [Finset.sum_mul, Finset.sum_mul]
            refine sum_congr rfl fun j _ => ?_
            rw [phi, Finset.mul_sum]
            refine sum_congr rfl fun z _ => ?_
            rw [gate_union]
            ring
       _ = _ := by rw [b.eliminate]

/-- Dropped rows contribute exactly zero, regardless of their unused side laws. -/
theorem phi_zero (b : Layer U A) (bs : List (Layer U A)) (u x : U) (S : Finset A)
    (h : ∀ i, b.ν u i = 0) : phi (b :: bs) u x S = 0 := by
  simp [phi_cons, h]

theorem phi_unit (bs : List (Layer U A)) (u x : U) (S : Finset A) :
    0 ≤ phi bs u x S ∧ phi bs u x S ≤ 1 := by
  induction bs generalizing u with
  | nil => rw [phi_nil]; split <;> simp
  | cons b bs ih =>
    rw [phi_cons]
    have bound (i : Fin b.n) :
        0 ≤ b.ν u i * gate (b.before u i) S * phi bs (b.launch u i) x S ∧
        b.ν u i * gate (b.before u i) S * phi bs (b.launch u i) x S ≤ b.ν u i := by
      unfold gate
      split
      · rw [mul_one]
        exact ⟨mul_nonneg (b.ν_nonneg _ _) (ih _).1,
          mul_le_of_le_one_right (b.ν_nonneg _ _) (ih _).2⟩
      · simp [b.ν_nonneg]
    exact ⟨sum_nonneg fun i _ => (bound i).1,
      (sum_le_sum fun i _ => (bound i).2).trans (b.ν_mass u)⟩

theorem weight_mass (bs : List (Layer U A)) (u x : U) :
    ∑ z, weight x bs u z ≤ 1 := by
  simpa [phi, gate] using (phi_unit bs u x ∅).2

/-- A kernel uses only the selected main tape law and the deterministic gate.
It contains no off-spine data and no division by the probability of `x`. -/
def Layer.kernel (b : Layer U A) (S : Finset A) : Matrix U U ℚ :=
  Matrix.of fun u v =>
    ∑ i, if b.launch u i = v then b.ν u i * gate (b.before u i) S else 0

lemma Layer.kernel_nonneg (b : Layer U A) (S : Finset A) (u v : U) :
    0 ≤ b.kernel S u v := by
  rw [kernel, Matrix.of_apply]
  refine sum_nonneg fun i _ => ?_
  unfold gate
  split_ifs <;> simp [b.ν_nonneg]

section Matrix

variable [Fintype U]

theorem Layer.kernel_mass (b : Layer U A) (S : Finset A) (u : U) :
    ∑ v, b.kernel S u v ≤ 1 := by
  simp only [kernel, Matrix.of_apply]
  rw [Finset.sum_comm]
  refine le_trans (sum_le_sum fun i _ => ?_) (b.ν_mass u)
  rw [Finset.sum_ite_eq, if_pos (mem_univ _)]
  unfold gate
  split <;> simp [b.ν_nonneg]

/-- The launch-destination sum is a standard matrix product. -/
lemma Layer.kernel_apply (b : Layer U A) (S : Finset A) (u : U) (f : U → ℚ) :
    ∑ v, b.kernel S u v * f v =
      ∑ i, b.ν u i * gate (b.before u i) S * f (b.launch u i) := by
  simp only [kernel, Matrix.of_apply, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, mem_univ, if_true]

/-- Exact spine-only formula for the full exterior Gram query, in the correct order. -/
theorem phi_matrix (bs : List (Layer U A)) (u x : U) (S : Finset A) :
    phi bs u x S = (bs.map fun b => b.kernel S).prod u x := by
  induction bs generalizing u with
  | nil => rw [phi_nil, List.map_nil, List.prod_nil, Matrix.one_apply]
  | cons b bs ih =>
    rw [phi_cons, List.map_cons, List.prod_cons, Matrix.mul_apply]
    simp only [ih]
    exact (b.kernel_apply S u (fun v => (bs.map fun a => a.kernel S).prod v x)).symm

/-- Real-valued form of the finite exterior integral used by the Gram split. -/
theorem phi_real (bs : List (Layer U A)) (u x : U) (S : Finset A) :
    (∑ z, (weight x bs u z : ℝ) * (if Disjoint (blocked bs u z) S then 1 else 0)) =
      ((bs.map fun b => b.kernel S).prod u x : ℝ) := by
  rw [← phi_matrix, phi, Rat.cast_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [Rat.cast_mul]
  unfold gate
  split <;> simp

end Matrix

section Column

variable {n : ℕ}

/-- Materialize each successive column. The input matrices may be estimates. -/
def column (x : Fin n) : List (Matrix (Fin n) (Fin n) ℚ) → Vector ℚ n
  | [] => Vector.ofFn fun u => if u = x then 1 else 0
  | B :: Bs =>
      let tail := column x Bs
      Vector.ofFn fun u => ∑ v, B u v * tail.get v

private lemma get_tab (f : Fin n → ℚ) (u : Fin n) : (Vector.ofFn f).get u = f u :=
  Vector.getElem_ofFn (f := f) u.isLt

theorem column_value (Bs : List (Matrix (Fin n) (Fin n) ℚ)) (u x : Fin n) :
    (column x Bs).get u = Bs.prod u x := by
  induction Bs generalizing u with
  | nil => rw [column, get_tab, List.prod_nil, Matrix.one_apply]
  | cons B Bs ih =>
    simp only [column, get_tab, List.prod_cons, Matrix.mul_apply, ih]

theorem column_phi (bs : List (Layer (Fin n) A)) (u x : Fin n) (S : Finset A) :
    (column x (bs.map fun b => b.kernel S)).get u = phi bs u x S := by
  rw [column_value, phi_matrix]

end Column
end CriticalCounting.Ising.Spine.Exterior
