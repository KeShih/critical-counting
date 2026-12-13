import CriticalCounting.HardCore.Forecast.TriangularStack

/-!
# Finite row induction for the Appendix E readout

A scalar family closed under normalized coordinate differences suffices.
The coordinate maps zᵢ include the division by the common radius. The
anchor is fixed only for the current row and draw. The envelope used by
all smaller rows is independent of that anchor, so that the eventual
squared-norm estimate only has to be applied to scoped inputs.

The scalar analytic verification and the smallness of the perturbations
of the physical fields are separate mathematical premises.

Integration notes (review). Scope. This module proves the finite, pointwise half of a substitute for the readout step (II) of Appendix E: the real scalar row recursion of ROW-READOUT.md, not the paper's operator-valued Cauchy/Neumann-series argument. It proves plus_kernel, plus_one and row_recur. It proves StableFamily.majorize: for σ-valued fields Y, any G in level k of a StableFamily and |A| ≤ k, |plus(G∘Y) u (A,x)| ≤ M · envelope_k(A,x) at every draw. It proves scoped_envelope: the envelope is a cylinder when u and the normalized fields are. StableFamily is a hypothesis, not constructed here. Its intended instance is the class of real functions on [0,2]^d with Cauchy bounds |∂^ν G| ≤ M ν! ρ^{-|ν|}, with z_i = y_i/ρ, which is closed under the anchored FTC descent; that scalar analytic fact is not formalized. Not proved here: the absolute-value stack bound and the resulting estimate ‖envelope_s‖² ≤ 4‖u‖²; the identification of plus(G∘Y)(δ_∅) with c_|A| ∂_A(G∘Y)(∅) (now proved as `ForecastSwap.plus_spike` in `ReadoutBudget.lean`); complex readouts (Re/Im); the estimate (II) itself; the order induction (I); smallness of the physical field perturbations; validity or dead-state handling (Y must be σ-valued on every activation and draw); the physical column estimate; and ForecastTheorem. Valid cube-valued extensions of the fields on a common static index family are required; the paper's "zero on invalidity" is not covered.

Contributed through the Dot helper handoff forecast-prelim-20261213; rechecked here.
-/

noncomputable section

namespace CriticalCounting.Triangular

open Finset

variable {ι J X σ : Type*} [DecidableEq ι] {c : ℕ → ℝ}

/-- The kernel of `plus c f u` at row `A` against `f T x`; it depends on `u` but not on the symbol `f`. -/
def rowKernel (c : ℕ → ℝ) (u : Finset ι → X → ℝ) (A T : Finset ι) (x : X) :=
  c A.card * (-1 : ℝ) ^ (A.card - T.card) * backward c u T x

theorem plus_kernel (hc : ∀ k, c k ≠ 0) (f u : Finset ι → X → ℝ)
    (A : Finset ι) (x : X) :
    plus c f u A x = ∑ T ∈ A.powerset, rowKernel c u A T x * f T x := by
  rw [plus_conjugate hc]
  simp only [forward, diff, empty_union, Pi.mul_apply, mul_sum, rowKernel]
  exact sum_congr rfl fun T _ => by ring

theorem plus_one (hc : ∀ k, c k ≠ 0) (u : Finset ι → X → ℝ) : plus c 1 u = u := by
  rw [plus_conjugate hc, one_mul, forward_backward hc]

/-- Scalar telescoping at the current output annihilates the diagonal.
The input relation is required only for the current draw and its subrows. -/
theorem row_recur (hc : ∀ k, c k ≠ 0) (I : Finset J) (f u : Finset ι → X → ℝ)
    (z h : J → Finset ι → X → ℝ) (A : Finset ι) (x : X) (r : ℝ)
    (he : ∀ T ∈ A.powerset, f T x = r + ∑ i ∈ I, (z i T x - z i A x) * h i T x) :
    plus c f u A x = r * u A x +
      ∑ i ∈ I, ∑ T ∈ lower A, coeff c (z i) A T x * plus c (h i) u T x := by
  calc
    _ = r * plus c 1 u A x +
        ∑ i ∈ I, (plus c (z i * h i) u A x - z i A x * plus c (h i) u A x) := by
      simp only [plus_kernel hc, Pi.one_apply, Pi.mul_apply, mul_one, mul_sum,
        ← sum_sub_distrib]
      rw [sum_comm (s := I), ← sum_add_distrib]
      refine sum_congr rfl fun T hT => ?_
      rw [he T hT, mul_add, mul_sum, mul_comm _ r]
      apply congrArg (r * rowKernel c u A T x + ·)
      exact sum_congr rfl fun i _ => by ring
    _ = _ := by
      simp only [plus_one hc, plus_mul hc, plus_sub_diag hc, lower]

/-- A scalar readout family uniformly stable under all anchored decompositions.
Only finite derivative depth is needed. The zᵢ may be normalized coordinates
on an arbitrary cube subtype; the readout need not be globally analytic. -/
structure StableFamily (I : Finset J) (z : J → σ → ℝ)
    (C : ℕ → (σ → ℝ) → Prop) (M : ℝ) : Prop where
  bounded : ∀ r G, C r G → ∀ a, |G a| ≤ M
  descend : ∀ r G, C (r + 1) G → ∀ a, ∃ H : J → σ → ℝ,
    (∀ i ∈ I, C r (H i)) ∧ ∀ y, G y = G a + ∑ i ∈ I, (z i y - z i a) * H i y

/-- Composition with the common tuple of field values. -/
def readout (Y : Finset ι → X → σ) (G : σ → ℝ) : Finset ι → X → ℝ :=
  fun T x => G (Y T x)

/-- A single envelope valid for all anchors, hence independent of the
particular scalar readout being estimated. -/
def envelope (c : ℕ → ℝ) (I : Finset J) (Z : J → Finset ι → X → ℝ)
    (u : Finset ι → X → ℝ) : ℕ → Finset ι → X → ℝ
  | 0, A, x => |u A x|
  | k+1, A, x => |u A x| +
    ∑ i ∈ I, ∑ T ∈ lower A, |coeff c (Z i) A T x| * envelope c I Z u k T x

variable [Fintype ι] {I : Finset J} {z : J → σ → ℝ} {C : ℕ → (σ → ℝ) → Prop} {M : ℝ}

/-- Uniform pointwise induction. A descendant may depend on the full current
anchor. The estimate is applied pointwise before any weighted integration. -/
theorem StableFamily.majorize (hs : StableFamily I z C M) (hc : ∀ k, c k ≠ 0)
    (Y : Finset ι → X → σ) (u : Finset ι → X → ℝ)
    (k : ℕ) (G : σ → ℝ) (hG : C k G) (A : Finset ι) (hA : A.card ≤ k) (x : X) :
    |plus c (readout Y G) u A x| ≤
      M * envelope c I (fun i => readout Y (z i)) u k A x := by
  induction k generalizing G A with
  | zero =>
    have he := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hA)
    subst A
    simp only [plus, powerset_empty, sum_singleton, coeff_diag hc, envelope, abs_mul]
    exact mul_le_mul_of_nonneg_right (hs.bounded 0 G hG (Y ∅ x)) (abs_nonneg _)
  | succ k ih =>
    obtain ⟨H, hH, hdec⟩ := hs.descend k G hG (Y A x)
    have he := row_recur hc I (readout Y G) u (fun i => readout Y (z i))
      (fun i => readout Y (H i)) A x (G (Y A x)) (fun T _ => hdec (Y T x))
    rw [he, envelope, mul_add]
    refine (abs_add_le ..).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hs.bounded (k+1) G hG (Y A x)) (abs_nonneg _)
    · rw [mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
      rw [mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun T hT => ?_)
      have hlt := grade_pos hT
      have ht : T.card ≤ k := by omega
      rw [abs_mul, mul_left_comm M]
      exact mul_le_mul_of_nonneg_left (ih (H i) (hH i hi) T ht) (abs_nonneg _)

/-- The common majorant really is a cylinder when the input and normalized
fields are cylinders. No such assumption on a varying family of anchors
is made or needed. -/
theorem scoped_envelope {Ω : ι → Type*} {Z : J → Vertex Ω} {u : Vertex Ω}
    (hZ : ∀ i ∈ I, Scoped (Z i)) (hu : Scoped u) (k : ℕ) :
    Scoped (envelope c I Z u k) := by
  induction k with
  | zero =>
    intro A x y h
    simp only [envelope, hu A h]
  | succ k ih =>
    intro A x y h
    rw [envelope, envelope, hu A h]
    apply congrArg (|u A y| + ·)
    refine sum_congr rfl fun i hi => sum_congr rfl fun T hT => ?_
    have hs := lower_subset hT
    rw [(hZ i hi).coeff (c := c) hs h, ih T (fun j hj => h j (hs hj))]

end CriticalCounting.Triangular


