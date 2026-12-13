import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel

/-!
# Restricted visits: the port-mass bookkeeping (Appendix C.1)

Paper, Appendix C.1, inside the proof of "restricted visits":

> Use `d + 1` ports at each vertex, with the within-vertex departure matrix
> `C₀ = (11ᵀ − I)/d`. Tracing on the `m`-set gives the same rule followed by a symmetric
> stochastic port matrix `R` [...]. Write `D` for ports outside `Γ` and `b` for the launched
> ports. The masses `a₁ = bR`, `a_{j+1} = a_j D C₀ R` satisfy
> `Σ_{j≤l} a_j = (b + Σ_{j<l} a_j D C₀) R ≤ 1ᵀ`. Thus each return port gets mass at most one,
> and surviving mass outside `Γ` is at most `Δm/l`, since it decreases with time.

This file proves that bookkeeping in an abstract finite port space `ι` (row vectors act on the
right through `Matrix.vecMul`):

* `portC0`: the departure matrix `C₀ = (11ᵀ − I)/d` on the `d + 1` ports of a vertex, with row and
  column sums one (`portC0_row_sum`, `portC0_col_sum`);
* `portMass b DC R j`: `a_{j+1}` (`a₁ = bR`, `a_{j+1} = a_j (D C₀) R`);
* `sum_portMass_eq`: the identity `Σ_{j≤l} a_j = (b + Σ_{j<l} a_j D C₀) R`;
* `sum_portMass_le_one`: `Σ_{j≤l} a_j ≤ 1ᵀ` entrywise, from `1ᵀR ≤ 1ᵀ`, `b + 1ᵀ D C₀ ≤ 1ᵀ` and
  nonnegativity ("each return port gets mass at most one");
* `outMass_antitone`, `outMass_le`: with `D` the diagonal projection on a port set `O` and row sums
  of `C₀ R` at most one, the outside mass `Σ_{i∈O} a_j(i)` is nonincreasing and at time `l` is at
  most `|O|/(l + 1)` ("surviving mass outside `Γ` is at most `Δm/l`").

The tracing construction of `R` (symmetry, stochasticity), the collision lower bound and the
entropy step are not formalized; the conclusion is the Prop `RestrictedVisitsTail`
(`Walk/Bubble.lean`).

Update (wave-4 integration, 2026-12-13): `RestrictedVisitsTail G d (3e¹²) (1/(16(4d+5)))` is proved for every graph of maximum degree `≤ d + 1` with `d ≥ 2` (`Visits.restrictedVisitsTail`, `Walk/Visits/Tail.lean`; `RestrictedVisitsMean` follows, `Visits.restrictedVisitsMean`). With the heat bound this gives (G1) unconditionally (`Visits.G1_unconditional`).
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CriticalCounting.HardCore.Walk

/-! ### The departure matrix -/

/-- The within-vertex departure matrix `C₀ = (11ᵀ − I)/d` on `d + 1` ports. -/
def portC0 (d : ℕ) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := fun i k =>
  if i = k then 0 else (d : ℝ)⁻¹

lemma portC0_row_sum {d : ℕ} (hd : 1 ≤ d) (i : Fin (d + 1)) : ∑ k, portC0 d i k = 1 := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  simp only [portC0]
  rw [← sum_erase_add _ _ (mem_univ i), if_pos rfl, add_zero]
  rw [sum_congr rfl fun k hk => if_neg (Ne.symm (ne_of_mem_erase hk)), sum_const,
    card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp only [add_tsub_cancel_right]
  field_simp

lemma portC0_col_sum {d : ℕ} (hd : 1 ≤ d) (k : Fin (d + 1)) : ∑ i, portC0 d i k = 1 := by
  have : ∀ i, portC0 d i k = portC0 d k i := fun i => by
    simp only [portC0, eq_comm]
  simp only [this]
  exact portC0_row_sum hd k

/-! ### Port masses -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The return masses: `portMass b DC R j = a_{j+1}` with `a₁ = bR`,
`a_{j+1} = a_j (D C₀) R` (`DC` stands for the product `D C₀`). -/
def portMass (b : ι → ℝ) (DC R : Matrix ι ι ℝ) : ℕ → ι → ℝ
  | 0 => Matrix.vecMul b R
  | j + 1 => Matrix.vecMul (Matrix.vecMul (portMass b DC R j) DC) R

/-- **The identity** `Σ_{j≤l} a_j = (b + Σ_{j<l} a_j D C₀) R`. -/
theorem sum_portMass_eq (b : ι → ℝ) (DC R : Matrix ι ι ℝ) (l : ℕ) :
    ∑ j ∈ range (l + 1), portMass b DC R j =
      Matrix.vecMul (b + ∑ j ∈ range l, Matrix.vecMul (portMass b DC R j) DC) R := by
  induction l with
  | zero => simp [portMass]
  | succ l ih =>
    rw [sum_range_succ, ih, sum_range_succ (fun j => Matrix.vecMul (portMass b DC R j) DC),
      ← add_assoc, Matrix.add_vecMul (x := b + _), portMass]

lemma vecMul_nonneg {v : ι → ℝ} {M : Matrix ι ι ℝ} (hv : ∀ i, 0 ≤ v i)
    (hM : ∀ i k, 0 ≤ M i k) (k : ι) : 0 ≤ Matrix.vecMul v M k :=
  sum_nonneg fun i _ => mul_nonneg (hv i) (hM i k)

lemma portMass_nonneg {b : ι → ℝ} {DC R : Matrix ι ι ℝ} (hb : ∀ i, 0 ≤ b i)
    (hDC : ∀ i k, 0 ≤ DC i k) (hR : ∀ i k, 0 ≤ R i k) (j : ℕ) (k : ι) :
    0 ≤ portMass b DC R j k := by
  induction j generalizing k with
  | zero => exact vecMul_nonneg hb hR k
  | succ j ih => exact vecMul_nonneg (vecMul_nonneg ih hDC) hR k

/-- Monotonicity of `v ↦ v M` for a nonnegative matrix. -/
lemma vecMul_mono {v w : ι → ℝ} {M : Matrix ι ι ℝ} (hvw : ∀ i, v i ≤ w i)
    (hM : ∀ i k, 0 ≤ M i k) (k : ι) : Matrix.vecMul v M k ≤ Matrix.vecMul w M k :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hvw i) (hM i k)

/-- **Each return port gets total mass at most one**: if `1ᵀ R ≤ 1ᵀ` (column sums of `R` at
most one), `b + 1ᵀ (D C₀) ≤ 1ᵀ` and `D C₀`, `R` are nonnegative, then `Σ_{j≤l} a_j ≤ 1ᵀ`. -/
theorem sum_portMass_le_one {b : ι → ℝ} {DC R : Matrix ι ι ℝ}
    (hDC : ∀ i k, 0 ≤ DC i k) (hR : ∀ i k, 0 ≤ R i k) (hRcol : ∀ k, ∑ i, R i k ≤ 1)
    (hbDC : ∀ k, b k + ∑ i, DC i k ≤ 1) (l : ℕ) (k : ι) :
    (∑ j ∈ range (l + 1), portMass b DC R j) k ≤ 1 := by
  induction l generalizing k with
  | zero =>
    simp only [zero_add, range_one, sum_singleton, portMass]
    calc Matrix.vecMul b R k ≤ Matrix.vecMul (fun _ => (1 : ℝ)) R k :=
          vecMul_mono (fun i => (le_of_add_le_of_nonneg_left (hbDC i)
            (sum_nonneg fun i' _ => hDC i' i))) hR k
      _ = ∑ i, R i k := by simp [Matrix.vecMul, dotProduct]
      _ ≤ 1 := hRcol k
  | succ l ih =>
    rw [sum_portMass_eq]
    have hin : ∀ i, (b + ∑ j ∈ range (l + 1), Matrix.vecMul (portMass b DC R j) DC) i ≤ 1 := by
      intro i
      simp only [Pi.add_apply, Finset.sum_apply]
      have : ∑ j ∈ range (l + 1), Matrix.vecMul (portMass b DC R j) DC i =
          Matrix.vecMul (∑ j ∈ range (l + 1), portMass b DC R j) DC i := by
        rw [Matrix.sum_vecMul, Finset.sum_apply]
      rw [this]
      calc b i + Matrix.vecMul (∑ j ∈ range (l + 1), portMass b DC R j) DC i
          ≤ b i + Matrix.vecMul (fun _ => (1 : ℝ)) DC i := by
            gcongr
            exact vecMul_mono ih hDC i
        _ = b i + ∑ i', DC i' i := by simp [Matrix.vecMul, dotProduct]
        _ ≤ 1 := hbDC i
    calc Matrix.vecMul (b + ∑ j ∈ range (l + 1), Matrix.vecMul (portMass b DC R j) DC) R k
        ≤ Matrix.vecMul (fun _ => (1 : ℝ)) R k := vecMul_mono hin hR k
      _ = ∑ i, R i k := by simp [Matrix.vecMul, dotProduct]
      _ ≤ 1 := hRcol k

/-! ### The outside mass decreases -/

/-- The mass of `v` on the port set `O`. -/
def outMass (O : Finset ι) (v : ι → ℝ) : ℝ := ∑ i ∈ O, v i

/-- With `D` the diagonal projection on `O` and row sums of `C₀ R` at most one, the outside mass
is nonincreasing in time. -/
theorem outMass_antitone {b : ι → ℝ} {C0 R : Matrix ι ι ℝ} (O : Finset ι) (hb : ∀ i, 0 ≤ b i)
    (hC0 : ∀ i k, 0 ≤ C0 i k) (hR : ∀ i k, 0 ≤ R i k)
    (hrow : ∀ i, ∑ k, (C0 * R) i k ≤ 1) (j : ℕ) :
    outMass O (portMass b (Matrix.diagonal (fun i => if i ∈ O then (1 : ℝ) else 0) * C0) R (j + 1)) ≤
      outMass O (portMass b (Matrix.diagonal (fun i => if i ∈ O then (1 : ℝ) else 0) * C0) R j) := by
  set Dg : Matrix ι ι ℝ := Matrix.diagonal (fun i => if i ∈ O then (1 : ℝ) else 0)
  have hDC : ∀ i k, 0 ≤ (Dg * C0) i k := fun i k => by
    simp only [Dg, Matrix.diagonal_mul]; split_ifs <;> simp [hC0 i k]
  set a := portMass b (Dg * C0) R j
  have ha : ∀ i, 0 ≤ a i := portMass_nonneg hb hDC hR j
  have hnext : portMass b (Dg * C0) R (j + 1) = Matrix.vecMul (Matrix.vecMul a Dg) (C0 * R) := by
    simp only [portMass, a, Matrix.vecMul_vecMul, Matrix.mul_assoc]
  -- the projected vector
  have hproj : ∀ k, Matrix.vecMul a Dg k = if k ∈ O then a k else 0 := fun k => by
    simp only [Dg, Matrix.vecMul_diagonal]; split_ifs <;> simp
  have hCR : ∀ i k, 0 ≤ (C0 * R) i k := fun i k =>
    sum_nonneg fun l _ => mul_nonneg (hC0 i l) (hR l k)
  calc outMass O (portMass b (Dg * C0) R (j + 1))
      ≤ ∑ k, portMass b (Dg * C0) R (j + 1) k :=
        sum_le_sum_of_subset_of_nonneg (subset_univ O) fun k _ _ =>
          portMass_nonneg hb hDC hR (j + 1) k
    _ = ∑ k, ∑ i, Matrix.vecMul a Dg i * (C0 * R) i k := by rw [hnext]; rfl
    _ = ∑ i, Matrix.vecMul a Dg i * ∑ k, (C0 * R) i k := by
        rw [sum_comm]; refine sum_congr rfl fun i _ => by rw [mul_sum]
    _ ≤ ∑ i, Matrix.vecMul a Dg i * 1 := by
        refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hrow i) ?_
        rw [hproj]; split_ifs; exacts [ha i, le_refl 0]
    _ = outMass O a := by
        simp only [mul_one, hproj, outMass]
        rw [← sum_filter]; congr 1; ext; simp

/-- **Surviving mass outside `Γ`:** `(l + 1) · Σ_{i∈O} a_{l+1}(i) ≤ |O|`, i.e. the outside mass
at time `l` is at most `|O|/(l + 1)` (`|O| ≤ Δ m`). -/
theorem outMass_le {b : ι → ℝ} {C0 R : Matrix ι ι ℝ} (O : Finset ι) (hb : ∀ i, 0 ≤ b i)
    (hC0 : ∀ i k, 0 ≤ C0 i k) (hR : ∀ i k, 0 ≤ R i k) (hRcol : ∀ k, ∑ i, R i k ≤ 1)
    (hrow : ∀ i, ∑ k, (C0 * R) i k ≤ 1)
    (hbDC : ∀ k, b k + ∑ i, (Matrix.diagonal (fun i => if i ∈ O then (1 : ℝ) else 0) * C0) i k ≤ 1)
    (l : ℕ) :
    ((l : ℝ) + 1) *
        outMass O (portMass b (Matrix.diagonal (fun i => if i ∈ O then (1 : ℝ) else 0) * C0) R l) ≤
      O.card := by
  set Dg : Matrix ι ι ℝ := Matrix.diagonal (fun i => if i ∈ O then (1 : ℝ) else 0)
  have hDC : ∀ i k, 0 ≤ (Dg * C0) i k := fun i k => by
    simp only [Dg, Matrix.diagonal_mul]; split_ifs <;> simp [hC0 i k]
  -- the outside mass at time `l` is below every earlier one
  have hanti : ∀ j ≤ l, outMass O (portMass b (Dg * C0) R l) ≤
      outMass O (portMass b (Dg * C0) R j) := by
    intro j hj
    induction l, hj using Nat.le_induction with
    | base => exact le_refl _
    | succ l _ ih => exact (outMass_antitone O hb hC0 hR hrow l).trans ih
  calc ((l : ℝ) + 1) * outMass O (portMass b (Dg * C0) R l)
      = ∑ _j ∈ range (l + 1), outMass O (portMass b (Dg * C0) R l) := by
        rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
    _ ≤ ∑ j ∈ range (l + 1), outMass O (portMass b (Dg * C0) R j) :=
        sum_le_sum fun j hj => hanti j (Nat.lt_succ_iff.1 (mem_range.1 hj))
    _ = ∑ i ∈ O, (∑ j ∈ range (l + 1), portMass b (Dg * C0) R j) i := by
        simp only [outMass, Finset.sum_apply]; rw [sum_comm]
    _ ≤ ∑ _i ∈ O, (1 : ℝ) :=
        sum_le_sum fun i _ => sum_portMass_le_one hDC hR hRcol hbDC l i
    _ = O.card := by simp

end CriticalCounting.HardCore.Walk
