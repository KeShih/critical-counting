import CriticalCounting.HardCore.Walk.L2
import CriticalCounting.HardCore.Walk.HeatProof.Scalar
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Algebra.Order.Chebyshev

/-!
# Lift representation of the powers of the nonbacktracking kernel (Appendix C.1, "Heat")

Paper, Appendix C.1:

> Indeed the tail and head lifts of each adjacency eigenvector span an invariant block, mutually
> orthogonal across eigenvectors; on the complementary zero incoming/outgoing sums `P` is minus
> reversal divided by `d`.

We use the block algebra of `Walk/Spectral.lean` (`P = d^{−1}(H Sᵀ − R)`, `P S = H`,
`P H = (A/d) H − S/d`) in a form that needs no orthogonal projection onto the blocks: for every
`g` on darts of a `(d + 1)`-regular graph and every `m`,

  `P^m g = (−1/d)^m R^m g + S y_m + H x_m`        (`nbK_pow_mulVec`)

with `S, H` the tail and head lifts, `R` the reversal and vertex functions given by the
inhomogeneous block recursion (`liftXY`)

  `x_0 = y_0 = 0`, `x_{m+1} = A x_m/d + y_m + d^{−1}(−1/d)^m Sᵀ R^m g`, `y_{m+1} = −x_m/d`.

(The complementary part is carried by `(−1/d)^m R^m g`; everything `P` feeds back into the lift
space enters through the outgoing sums `Sᵀ R^m g`.) This file also proves the norm identities
`‖S y‖ = ‖H y‖ = √(d+1) ‖y‖`, `‖R g‖ = ‖g‖`, `‖Sᵀ g‖ ≤ √(d+1) ‖g‖`, and the transfer from row
vectors to column vectors `v P^m = R (P^m (R v))` (`vecMul_nbK_pow`), which is how the Prop
`HeatBound` (stated for row vectors) is reduced to the column-vector computation.

## Deviations

* Instead of the paper's orthogonal block decomposition we use the exact formula above; the
  orthogonality of the blocks enters only through Parseval in the eigen-coordinates
  (`HeatProof/Eigen.lean`).
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset Real

namespace CriticalCounting.HardCore.Walk.HeatProof

open CriticalCounting.HardCore.Walk

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ}

/-- Outgoing sums `(Sᵀ g)(v) = Σ_{f.fst = v} g f`. -/
def outSum (g : G.Dart → ℝ) : V → ℝ :=
  fun v => ∑ f ∈ univ.filter (fun f : G.Dart => f.fst = v), g f

/-- Reversal `(R g)(e) = g(ē)`. -/
def rev (g : G.Dart → ℝ) : G.Dart → ℝ := fun e => g e.symm

lemma rev_rev (g : G.Dart → ℝ) : rev (rev g) = g := by
  funext e; simp [rev]

lemma rev_sub (g h : G.Dart → ℝ) : rev (g - h) = rev g - rev h := rfl

/-- `R^m g`. -/
def revPow (g : G.Dart → ℝ) : ℕ → G.Dart → ℝ
  | 0 => g
  | m + 1 => rev (revPow g m)

lemma revPow_add_two (g : G.Dart → ℝ) (m : ℕ) : revPow g (m + 2) = revPow g m :=
  rev_rev _

/-! ### Norms -/

lemma l2_rev (g : G.Dart → ℝ) : l2 (rev g) = l2 g := l2_comp_symm g

lemma l2_revPow (g : G.Dart → ℝ) (m : ℕ) : l2 (revPow g m) = l2 g := by
  induction m with
  | zero => rfl
  | succ m ih => rw [revPow, l2_rev, ih]

lemma tailLift_sub (x y : V → ℝ) :
    (tailLift (x - y) : G.Dart → ℝ) = tailLift x - tailLift y := rfl

lemma headLift_sub (x y : V → ℝ) :
    (headLift (x - y) : G.Dart → ℝ) = headLift x - headLift y := rfl

/-- `‖S y‖ = √(d + 1) ‖y‖` on a `(d + 1)`-regular graph. -/
lemma l2_tailLift (hreg : ∀ v, G.degree v = d + 1) (y : V → ℝ) :
    l2 (tailLift y : G.Dart → ℝ) = √((d : ℝ) + 1) * l2 y := by
  unfold l2
  have h := inner_tailLift_tailLift (G := G) hreg y y
  have h1 : ∑ e : G.Dart, (tailLift y e) ^ 2 = ((d : ℝ) + 1) * ∑ v, y v ^ 2 := by
    simp only [sq]; exact h
  rw [h1, sqrt_mul (by positivity)]

/-- `‖H x‖ = √(d + 1) ‖x‖` on a `(d + 1)`-regular graph. -/
lemma l2_headLift (hreg : ∀ v, G.degree v = d + 1) (x : V → ℝ) :
    l2 (headLift x : G.Dart → ℝ) = √((d : ℝ) + 1) * l2 x := by
  have : (headLift x : G.Dart → ℝ) = fun e => tailLift x e.symm := by
    funext e; simp [headLift, tailLift]
  rw [this, l2_comp_symm, l2_tailLift hreg]

/-- `‖Sᵀ g‖ ≤ √(d + 1) ‖g‖` when all degrees are `≤ d + 1`. -/
lemma l2_outSum_le (hdeg : ∀ v, G.degree v ≤ d + 1) (g : G.Dart → ℝ) :
    l2 (outSum g) ≤ √((d : ℝ) + 1) * l2 g := by
  unfold l2
  rw [← sqrt_mul (by positivity)]
  refine sqrt_le_sqrt ?_
  calc ∑ v, outSum g v ^ 2
      ≤ ∑ v, ((d : ℝ) + 1) * ∑ f ∈ univ.filter (fun f : G.Dart => f.fst = v), g f ^ 2 := by
        refine sum_le_sum fun v _ => ?_
        refine (sq_sum_le_card_mul_sum_sq).trans ?_
        refine mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ => sq_nonneg _)
        rw [G.dart_fst_fiber_card_eq_degree]
        exact_mod_cast hdeg v
    _ = ((d : ℝ) + 1) * ∑ f, g f ^ 2 := by
        rw [← mul_sum, sum_darts_eq_sum_fst (fun f => g f ^ 2)]

/-! ### One step of `P` on the three pieces -/

lemma sum_filter_tailLift (hreg : ∀ v, G.degree v = d + 1) (y : V → ℝ) (v : V) :
    ∑ f ∈ univ.filter (fun f : G.Dart => f.fst = v), (tailLift y : G.Dart → ℝ) f =
      ((d : ℝ) + 1) * y v := by
  simp only [tailLift]
  rw [sum_congr rfl fun f hf => by rw [(mem_filter.1 hf).2], sum_const,
    G.dart_fst_fiber_card_eq_degree, hreg, nsmul_eq_mul]
  push_cast; ring

lemma sum_filter_headLift (x : V → ℝ) (v : V) :
    ∑ f ∈ univ.filter (fun f : G.Dart => f.fst = v), (headLift x : G.Dart → ℝ) f =
      (G.adjMatrix ℝ).mulVec x v := by
  simp only [headLift]
  rw [sum_dart_fst v x, SimpleGraph.adjMatrix_mulVec_apply]

variable (G d) in
/-- The lift coefficients `(x_m, y_m)` of `P^m g = (−1/d)^m R^m g + S y_m + H x_m`. -/
def liftXY (g : G.Dart → ℝ) : ℕ → (V → ℝ) × (V → ℝ)
  | 0 => (0, 0)
  | m + 1 =>
    ((d : ℝ)⁻¹ • (G.adjMatrix ℝ).mulVec (liftXY g m).1 + (liftXY g m).2 +
        ((d : ℝ)⁻¹ * (-(d : ℝ)⁻¹) ^ m) • outSum (revPow g m),
      -((d : ℝ)⁻¹ • (liftXY g m).1))

lemma liftXY_zero (g : G.Dart → ℝ) : liftXY G d g 0 = (0, 0) := rfl

lemma liftXY_succ_fst (g : G.Dart → ℝ) (m : ℕ) :
    (liftXY G d g (m + 1)).1 = (d : ℝ)⁻¹ • (G.adjMatrix ℝ).mulVec (liftXY G d g m).1 +
      (liftXY G d g m).2 + ((d : ℝ)⁻¹ * (-(d : ℝ)⁻¹) ^ m) • outSum (revPow g m) := rfl

lemma liftXY_succ_snd (g : G.Dart → ℝ) (m : ℕ) :
    (liftXY G d g (m + 1)).2 = -((d : ℝ)⁻¹ • (liftXY G d g m).1) := rfl

/-- `y_m = −x_{m−1}/d` for every `m` (with `x_{0−1} = x_0 = 0`). -/
lemma liftXY_snd_eq (g : G.Dart → ℝ) (m : ℕ) :
    (liftXY G d g m).2 = -((d : ℝ)⁻¹ • (liftXY G d g (m - 1)).1) := by
  cases m with
  | zero => simp [liftXY_zero]
  | succ m => rfl

/-- **Lift representation:** `P^m g = (−1/d)^m R^m g + S y_m + H x_m` on a `(d+1)`-regular
graph. -/
theorem nbK_pow_mulVec (hd : 1 ≤ d) (hreg : ∀ v, G.degree v = d + 1) (g : G.Dart → ℝ)
    (m : ℕ) :
    (nbK G d ^ m).mulVec g = (-(d : ℝ)⁻¹) ^ m • revPow g m +
      tailLift (liftXY G d g m).2 + headLift (liftXY G d g m).1 := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  induction m with
  | zero =>
    funext e
    simp [liftXY_zero, revPow, tailLift, headLift]
  | succ m ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih]
    funext e
    rw [nbK_mulVec]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum]
    rw [sum_filter_tailLift hreg, sum_filter_headLift, liftXY_succ_fst, liftXY_succ_snd]
    simp only [revPow, rev, tailLift, headLift, Pi.add_apply, Pi.smul_apply, Pi.neg_apply,
      smul_eq_mul, symm_fst, symm_snd, outSum]
    linear_combination (liftXY G d g m).2 e.snd * mul_inv_cancel₀ hd0

/-- The difference `P^m g − P^{m−2} g` in lift form (`m ≥ 2`). -/
theorem nbK_pow_sub_mulVec (hd : 1 ≤ d) (hreg : ∀ v, G.degree v = d + 1) (g : G.Dart → ℝ) {m : ℕ}
    (hm : 2 ≤ m) :
    (nbK G d ^ m).mulVec g - (nbK G d ^ (m - 2)).mulVec g =
      ((-(d : ℝ)⁻¹) ^ m - (-(d : ℝ)⁻¹) ^ (m - 2)) • revPow g m +
        tailLift ((liftXY G d g m).2 - (liftXY G d g (m - 2)).2) +
        headLift ((liftXY G d g m).1 - (liftXY G d g (m - 2)).1) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
  rw [nbK_pow_mulVec hd hreg, nbK_pow_mulVec hd hreg, show n + 2 - 2 = n by omega,
    tailLift_sub, headLift_sub, revPow_add_two, sub_smul]
  abel

/-! ### Row vectors -/

lemma vecMul_rev_nbK (w : G.Dart → ℝ) :
    Matrix.vecMul (rev w) (nbK G d) = rev ((nbK G d).mulVec w) := by
  funext f
  simp only [Matrix.vecMul, Matrix.mulVec, dotProduct, rev]
  calc ∑ e, w e.symm * nbK G d e f = ∑ e, nbK G d f.symm (dartRev e) * w (dartRev e) := by
        refine sum_congr rfl fun e _ => ?_
        rw [nbK_symm e f, dartRev_apply, mul_comm]
    _ = ∑ e, nbK G d f.symm e * w e :=
        Equiv.sum_comp dartRev (fun e => nbK G d f.symm e * w e)

/-- `v P^m = R (P^m (R v))`. -/
theorem vecMul_nbK_pow (v : G.Dart → ℝ) (m : ℕ) :
    Matrix.vecMul v (nbK G d ^ m) = rev ((nbK G d ^ m).mulVec (rev v)) := by
  induction m with
  | zero => simp [rev_rev]
  | succ m ih =>
    rw [pow_succ, ← Matrix.vecMul_vecMul, ih, vecMul_rev_nbK, Matrix.mulVec_mulVec, ← pow_succ',
      ← pow_succ]

end CriticalCounting.HardCore.Walk.HeatProof
