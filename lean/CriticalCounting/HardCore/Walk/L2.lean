import CriticalCounting.HardCore.Walk.Spectral
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# `ℓ²` norms, contractivity of `P`, summation by parts (tools for Appendix C.1 "Heat")

Paper, Appendix C.1: "Summation by parts and the even-step power bound yield
`(t + 1)‖B_t(e, ·)‖₂ ≤ C √(1 + log M)`" and "Contractivity [...]".

* `l2 v = √(Σ_i v_i²)`, with the triangle inequality (`l2_add_le`, `l2_sum_le`), homogeneity
  (`l2_smul`), monotonicity on nonnegative vectors (`l2_mono`) and `l2 v ≤ Σ v` for `v ≥ 0`.
* `nbK_symm`: `P(e, f) = P(f̄, ē)` (reversal); `sum_nbK_row_le`, `sum_nbK_col_le`: row and
  column sums of `P` are `≤ 1` when all degrees are `≤ d + 1`;
* `l2_vecMul_nbK_le`, `l2_vecMul_nbK_pow_le`: `‖v P^m‖₂ ≤ ‖v‖₂` (Schur test);
* `abel_vecMul`: summation by parts for row vectors acting on matrices,
  `Σ_{i ≤ n} b_i X_i = S_n X_n + Σ_{i<n} S_i (X_i − X_{i+1})`, `S_i = Σ_{k ≤ i} b_k`.
* `l2_sum_dart_symm`: reindexing by dart reversal.

No deviation from the paper.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset Real

namespace CriticalCounting.HardCore.Walk

/-! ### The `ℓ²` norm -/

section L2

variable {ι : Type*} [Fintype ι]

/-- The Euclidean norm `√(Σ_i v_i²)` of a function on a finite type. -/
def l2 (v : ι → ℝ) : ℝ := √(∑ i, v i ^ 2)

lemma l2_eq_norm (v : ι → ℝ) : l2 v = ‖(WithLp.toLp 2 v : EuclideanSpace ℝ ι)‖ := by
  rw [EuclideanSpace.norm_eq, l2]
  simp

lemma l2_nonneg (v : ι → ℝ) : 0 ≤ l2 v := sqrt_nonneg _

lemma l2_sq (v : ι → ℝ) : l2 v ^ 2 = ∑ i, v i ^ 2 :=
  sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)

lemma l2_add_le (v w : ι → ℝ) : l2 (v + w) ≤ l2 v + l2 w := by
  simp only [l2_eq_norm, WithLp.toLp_add]
  exact norm_add_le _ _

lemma l2_sub_le (v w : ι → ℝ) : l2 (v - w) ≤ l2 v + l2 w := by
  simp only [l2_eq_norm, WithLp.toLp_sub]
  exact norm_sub_le _ _

lemma l2_sum_le {κ : Type*} (s : Finset κ) (v : κ → ι → ℝ) :
    l2 (∑ k ∈ s, v k) ≤ ∑ k ∈ s, l2 (v k) := by
  simp only [l2_eq_norm, WithLp.toLp_sum]
  exact norm_sum_le _ _

lemma l2_smul (c : ℝ) (v : ι → ℝ) : l2 (c • v) = |c| * l2 v := by
  simp only [l2_eq_norm, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs]

lemma l2_zero : l2 (0 : ι → ℝ) = 0 := by simp [l2]

/-- Monotonicity on nonnegative vectors. -/
lemma l2_mono {v w : ι → ℝ} (h0 : ∀ i, 0 ≤ v i) (h : ∀ i, v i ≤ w i) : l2 v ≤ l2 w :=
  sqrt_le_sqrt (sum_le_sum fun i _ => pow_le_pow_left₀ (h0 i) (h i) 2)

/-- `‖v‖₂ ≤ ‖v‖₁` for `v ≥ 0`. -/
lemma l2_le_sum {v : ι → ℝ} (h0 : ∀ i, 0 ≤ v i) : l2 v ≤ ∑ i, v i := by
  rw [l2, sqrt_le_left (sum_nonneg fun i _ => h0 i)]
  calc ∑ i, v i ^ 2 = ∑ i, v i * v i := by simp [sq]
    _ ≤ ∑ i, v i * ∑ j, v j :=
        sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
          (single_le_sum (fun j _ => h0 j) (mem_univ i)) (h0 i)
    _ = (∑ i, v i) ^ 2 := by rw [← sum_mul, sq]

/-- Cauchy–Schwarz. -/
lemma sum_mul_le_l2_mul_l2 (v w : ι → ℝ) : ∑ i, v i * w i ≤ l2 v * l2 w :=
  Real.sum_mul_le_sqrt_mul_sqrt _ _ _

/-- Invariance under reindexing. -/
lemma l2_comp_equiv (e : ι ≃ ι) (v : ι → ℝ) : l2 (v ∘ e) = l2 v := by
  simp only [l2, Function.comp]
  rw [Equiv.sum_comp e (fun i => v i ^ 2)]

end L2

/-! ### Contractivity of the nonbacktracking kernel -/

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ}

/-- Dart reversal as a permutation. -/
def dartRev : Equiv.Perm G.Dart :=
  Function.Involutive.toPerm _ SimpleGraph.Dart.symm_involutive

@[simp] lemma dartRev_apply (e : G.Dart) : dartRev e = e.symm := rfl

lemma symm_fst (e : G.Dart) : e.symm.fst = e.snd := by simp [SimpleGraph.Dart.symm]

lemma symm_snd (e : G.Dart) : e.symm.snd = e.fst := by simp [SimpleGraph.Dart.symm]

/-- Reversal symmetry `P(e, f) = P(f̄, ē)`. -/
lemma nbK_symm (e f : G.Dart) : nbK G d e f = nbK G d f.symm e.symm := by
  simp only [nbK, symm_fst, symm_snd]
  by_cases h : e.snd = f.fst ∧ f.snd ≠ e.fst
  · rw [if_pos h, if_pos ⟨h.1.symm, fun h' => h.2 h'.symm⟩]
  · rw [if_neg h, if_neg]
    exact fun h' => h ⟨h'.1.symm, fun h'' => h'.2 h''.symm⟩

/-- Row sums of `P` are at most one. -/
lemma sum_nbK_row_le (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (e : G.Dart) :
    ∑ f, nbK G d e f ≤ 1 := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have := nbK_mulVec (d := d) (fun _ => (1 : ℝ)) e
  simp only [Matrix.mulVec, dotProduct, mul_one] at this
  rw [this, sum_const, G.dart_fst_fiber_card_eq_degree, nsmul_eq_mul, mul_one]
  have hdeg' : (G.degree e.snd : ℝ) ≤ d + 1 := by exact_mod_cast hdeg e.snd
  rw [inv_mul_le_iff₀ hd0]
  linarith

/-- Column sums of `P` are at most one. -/
lemma sum_nbK_col_le (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (f : G.Dart) :
    ∑ e, nbK G d e f ≤ 1 := by
  calc ∑ e, nbK G d e f = ∑ e, nbK G d f.symm (dartRev e) := by
        refine sum_congr rfl fun e _ => ?_
        rw [nbK_symm]; rfl
    _ = ∑ e, nbK G d f.symm e := Equiv.sum_comp dartRev (fun e => nbK G d f.symm e)
    _ ≤ 1 := sum_nbK_row_le hd hdeg _

/-- **Contractivity** (Schur test): `‖v P‖₂ ≤ ‖v‖₂`. -/
theorem l2_vecMul_nbK_le (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (v : G.Dart → ℝ) :
    l2 (Matrix.vecMul v (nbK G d)) ≤ l2 v := by
  unfold l2
  refine sqrt_le_sqrt ?_
  have hcs : ∀ f, (Matrix.vecMul v (nbK G d) f) ^ 2 ≤ ∑ e, nbK G d e f * v e ^ 2 := by
    intro f
    have := sum_sq_le_sum_mul_sum_of_sq_le_mul univ (r := fun e => v e * nbK G d e f)
      (f := fun e => nbK G d e f) (g := fun e => nbK G d e f * v e ^ 2)
      (fun e _ => nbK_nonneg e f) (fun e _ => mul_nonneg (nbK_nonneg e f) (sq_nonneg _))
      (fun e _ => le_of_eq (by ring))
    calc (Matrix.vecMul v (nbK G d) f) ^ 2 = (∑ e, v e * nbK G d e f) ^ 2 := rfl
      _ ≤ (∑ e, nbK G d e f) * ∑ e, nbK G d e f * v e ^ 2 := this
      _ ≤ 1 * ∑ e, nbK G d e f * v e ^ 2 :=
          mul_le_mul_of_nonneg_right (sum_nbK_col_le hd hdeg f)
            (sum_nonneg fun e _ => mul_nonneg (nbK_nonneg e f) (sq_nonneg _))
      _ = _ := one_mul _
  calc ∑ f, (Matrix.vecMul v (nbK G d) f) ^ 2 ≤ ∑ f, ∑ e, nbK G d e f * v e ^ 2 :=
        sum_le_sum fun f _ => hcs f
    _ = ∑ e, v e ^ 2 * ∑ f, nbK G d e f := by
        rw [sum_comm]; refine sum_congr rfl fun e _ => ?_
        rw [mul_sum]; refine sum_congr rfl fun f _ => ?_; ring
    _ ≤ ∑ e, v e ^ 2 * 1 :=
        sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (sum_nbK_row_le hd hdeg e) (sq_nonneg _)
    _ = ∑ e, v e ^ 2 := by simp

theorem l2_vecMul_nbK_pow_le (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (m : ℕ)
    (v : G.Dart → ℝ) : l2 (Matrix.vecMul v (nbK G d ^ m)) ≤ l2 v := by
  induction m generalizing v with
  | zero => rw [pow_zero, Matrix.vecMul_one]
  | succ m ih =>
    rw [pow_succ, ← Matrix.vecMul_vecMul]
    exact (l2_vecMul_nbK_le hd hdeg _).trans (ih v)

/-! ### Summation by parts -/

/-- **Summation by parts**: with `S_i = Σ_{k ≤ i} b_k`,
`Σ_{i ≤ n} b_i X_i = S_n X_n + Σ_{i < n} S_i (X_i − X_{i+1})`. -/
theorem abel_vecMul {D : Type*} [Fintype D] (b : ℕ → D → ℝ) (X : ℕ → Matrix D D ℝ) (n : ℕ) :
    ∑ i ∈ range (n + 1), Matrix.vecMul (b i) (X i) =
      Matrix.vecMul (∑ k ∈ range (n + 1), b k) (X n) +
        ∑ i ∈ range n, Matrix.vecMul (∑ k ∈ range (i + 1), b k) (X i - X (i + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, sum_range_succ (fun i => Matrix.vecMul _ (X i - X (i + 1))),
      sum_range_succ b (n + 1), Matrix.add_vecMul, Matrix.vecMul_sub]
    abel

/-- `Σ_g F(ḡ)² = Σ_g F(g)²`. -/
lemma l2_comp_symm (F : G.Dart → ℝ) : l2 (fun g : G.Dart => F g.symm) = l2 F :=
  l2_comp_equiv dartRev F

end CriticalCounting.HardCore.Walk
