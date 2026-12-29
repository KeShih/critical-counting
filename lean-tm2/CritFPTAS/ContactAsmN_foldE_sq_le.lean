import CritFPTAS.ContactAsmDefsNodes

/-!
# Node **CA-E1** `foldE_sq_le` (CONTACT-ASM / CIT-N mirror, cost-first)

Frozen statement: `ContactAsmNodes.lean:128` (`CritFPTAS.ContactAsm.foldE_sq_le`); proposition form
`P_foldE_sq_le` (`ContactAsmDefsNodes.lean:158`, learner.md Lemma 2(b): "`foldLast` replaces `e'`
by `Λ_{hU}(A⊗1)*(e⊗vK)`, of norm `≤ θc`"). `may_assume`: none.

## Proof

Write `A p q := ∑ i, o.cores j i p q` (the real layer-`j` matrix, `AlgTSpec.ObjRepT.cores`). Two
bridges:

* `layerApply_eq_mulVec`: with `E = ℝ`, `M = id`, `o.layerApply j id z p = ∑ q, A p q * z q`
  (`ContinuousLinearMap.id_apply`, `Finset.sum_comm`, `Finset.sum_mul`).
* `foldE_eq_mulVecT`: `(o.foldE j y : ℝ) = ∑ x, (o.e x : ℝ) * A x y`, converting the `List.sum`
  definition of `foldE` (`IntegT4Contract.lean:59`) into the `Fin`-indexed sum of `cores`
  (`Fin.sum_univ_fun_getElem`, `Rat.cast_list_sum`), matching `AlgTSpec.ObjRepT.cores`'s own
  `if … then (entry).map cast else 0` shape entrywise (`Matrix.map_apply`).

`LayerCCP o h` at `E = ℝ`, `M = id` (`ContinuousLinearMap.norm_id_le`) gives, for every
`z : Fin o.r → ℝ`, `∑ p, (∑ q, A p q * z q) ^ 2 ≤ θ_h² * ∑ p, z p ^ 2` (`ccp_mulVec`), i.e.
`‖A z‖² ≤ θ_h² ‖z‖²`.  Put `u := o.foldE j` (so `u y = ∑ x, e x * A x y`, the transpose action on
`e`).  Then, purely by re-summing (`Finset.sum_comm`, `Finset.sum_mul`, `Finset.mul_sum`),
`∑ y, u y ^ 2 = ∑ x, e x * (∑ q, A x q * u q) = ∑ x, e x * (A u) x`.  Cauchy–Schwarz
(`Finset.sum_mul_sq_le_sq_mul_sq`) bounds this by `√(∑ e²) · √(∑ (A u)²)` in squared form:
`(∑ y, u y ^ 2) ^ 2 ≤ (∑ e²) · (∑ (A u)²) ≤ (∑ e²) · θ_h² · (∑ u²)` (the last step is `ccp_mulVec`
at `z = u`).  If `∑ u² = 0` the goal is immediate; otherwise divide by it (`mul_le_mul_right`,
`le_div_iff₀`) to get `∑ u² ≤ θ_h² · ∑ e²`, which is the statement (`u = o.foldE j`).

## Reuse

`CritFPTAS.ObjRepT.cores`, `.layerApply`, `.LayerCCP`, `.foldE` (`AlgTSpec.lean`, `IntegT4Contract.lean`,
`SpecV3Defs.lean`); `ContinuousLinearMap.id_apply`, `ContinuousLinearMap.norm_id_le`;
`Finset.sum_mul_sq_le_sq_mul_sq`, `Finset.sum_comm`, `Finset.sum_mul`, `Finset.mul_sum`,
`Fin.sum_univ_fun_getElem`, `Matrix.map_apply`, `Rat.cast_list_sum` (Mathlib; pattern of
`CritFPTAS.SCClkRows.NP.mrow_sq_le_list_cs` for the `Fin.sum_univ_fun_getElem` use, and of
`CritFPTAS.ObjRepT.valT_foldLast`/`sizeQ_foldE_le` in `IntegT4Contract.lean` for the `foldE` cast
pattern). Negative search: no existing root lemma gives an operator-norm bound for the transpose
action of a `LayerCCP` matrix (`grep -rn "foldE_sq\|transpose.*LayerCCP" CritFPTAS` finds none
besides this node and its frozen statement).
-/

set_option linter.unusedSectionVars false

open Finset

-- Reopen the root namespace `CritFPTAS.ObjRepT` (defined in `AlgTSpec.lean`) for the helper
-- bridges, so dot notation `o.layerMat` etc. resolves on `o : ObjRepT V d`.
namespace CritFPTAS.ObjRepT

variable {V : Type} [DecidableEq V] {d : ℕ}

/-- The real layer-`j` matrix of `o`, as a plain `Fin o.r → Fin o.r → ℝ` function (the entrywise
sum of `AlgTSpec.ObjRepT.cores`). -/
noncomputable def layerMat (o : CritFPTAS.ObjRepT V d) (j : ℕ) (p q : Fin o.r) : ℝ :=
  ∑ i, o.cores j i p q

/-- `layerApply` at `E = ℝ`, `M = id` is multiplication by `layerMat`. -/
theorem layerApply_id_eq (o : CritFPTAS.ObjRepT V d) (j : ℕ) (z : Fin o.r → ℝ) (p : Fin o.r) :
    o.layerApply j (fun _ : TKey V d => ContinuousLinearMap.id ℝ ℝ) z p
      = ∑ q, o.layerMat j p q * z q := by
  unfold ObjRepT.layerApply layerMat
  simp only [ContinuousLinearMap.id_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun q _ => (Finset.sum_mul _ _ _).symm

/-- `LayerCCP` at `E = ℝ`, `M = id`: the squared ℓ² bound for `layerMat`. -/
theorem ccp_mulVec {o : CritFPTAS.ObjRepT V d} {h j : ℕ} (hj : j < h) (hccp : o.LayerCCP h)
    (z : Fin o.r → ℝ) :
    ∑ p, (∑ q, o.layerMat j p q * z q) ^ 2 ≤ (1 + 1 / ((h : ℝ) + 1)) ^ 2 * ∑ p, z p ^ 2 := by
  have h1 := hccp j hj ℝ (fun _ : TKey V d => ContinuousLinearMap.id ℝ ℝ)
    (fun _ => ContinuousLinearMap.norm_id_le) z
  simpa only [layerApply_id_eq, Real.norm_eq_abs, sq_abs] using h1

/-- `cores` entrywise, matching `o.ent.get i` directly (`Matrix.map_apply`, the `ite` pushed
through the matrix application). -/
theorem cores_apply (o : CritFPTAS.ObjRepT V d) (j : ℕ) (i : Fin o.ent.length) (p q : Fin o.r) :
    o.cores j i p q = if (o.ent.get i).1.1 = j then ((o.ent.get i).2 p q : ℝ) else 0 := by
  unfold ObjRepT.cores
  split_ifs with hc
  · simp [Matrix.map_apply]
  · rfl

/-- The `List.sum` definition of `foldE`, converted to the `Fin`-indexed sum of `cores`: `foldE`
is the transpose action of `layerMat` on `e`. -/
theorem foldE_eq_mulVecT (o : CritFPTAS.ObjRepT V d) (j : ℕ) (y : Fin o.r) :
    ((o.foldE j y : ℚ) : ℝ) = ∑ x, (o.e x : ℝ) * o.layerMat j x y := by
  unfold ObjRepT.foldE layerMat
  push_cast
  refine Finset.sum_congr rfl fun x _ => ?_
  congr 1
  rw [List.map_map]
  have hfun : (Rat.cast ∘ fun e : TKey V d × Matrix (Fin o.r) (Fin o.r) ℚ =>
        if e.1.1 = j then e.2 x y else 0)
      = fun e => if e.1.1 = j then ((e.2 x y : ℚ) : ℝ) else 0 := by
    funext e; by_cases hc : e.1.1 = j <;> simp [hc]
  rw [hfun, ← Fin.sum_univ_fun_getElem o.ent (fun e => if e.1.1 = j then ((e.2 x y : ℚ) : ℝ) else 0)]
  exact Finset.sum_congr rfl fun i _ => (cores_apply o j i x y).symm

end CritFPTAS.ObjRepT

namespace CritFPTAS.ContactAsm.N

open CritFPTAS

variable {d : ℕ}

/-- **CA-E1** `foldE_sq_le`, verbatim the frozen statement
(`ContactAsmNodes.lean:128`, `P_foldE_sq_le`). -/
theorem foldE_sq_le_proof {V : Type} [DecidableEq V] (o : CritFPTAS.ObjRepT V d) (h j : ℕ)
    (hj : j < h) (hccp : o.LayerCCP h) :
    ∑ y, ((o.foldE j y : ℚ) : ℝ) ^ 2 ≤ (1 + 1 / ((h : ℝ) + 1)) ^ 2 * ∑ y, ((o.e y : ℚ) : ℝ) ^ 2 := by
  set θ : ℝ := 1 + 1 / ((h : ℝ) + 1) with hθdef
  set S : ℝ := ∑ y, ((o.foldE j y : ℚ) : ℝ) ^ 2 with hSdef
  set E : ℝ := ∑ y, ((o.e y : ℚ) : ℝ) ^ 2 with hEdef
  -- `u y = foldE j y`, the transpose action of `layerMat j` on `e`.
  have hu : ∀ y, ((o.foldE j y : ℚ) : ℝ) = ∑ x, (o.e x : ℝ) * o.layerMat j x y :=
    fun y => CritFPTAS.ObjRepT.foldE_eq_mulVecT o j y
  -- `∑ y, u y ^ 2 = ∑ x, e x * (layerMat j · u) x`, by re-summing.
  have step1 : ∀ q : Fin o.r, ((o.foldE j q : ℚ) : ℝ) ^ 2
      = ∑ x, (o.e x : ℝ) * o.layerMat j x q * ((o.foldE j q : ℚ) : ℝ) := by
    intro q
    rw [sq]
    nth_rewrite 1 [hu q]
    rw [Finset.sum_mul]
  have hre : S = ∑ x, (o.e x : ℝ) * (∑ q, o.layerMat j x q * ((o.foldE j q : ℚ) : ℝ)) := by
    calc S = ∑ q, ((o.foldE j q : ℚ) : ℝ) ^ 2 := hSdef
      _ = ∑ q, ∑ x, (o.e x : ℝ) * o.layerMat j x q * ((o.foldE j q : ℚ) : ℝ) :=
          Finset.sum_congr rfl fun q _ => step1 q
      _ = ∑ x, ∑ q, (o.e x : ℝ) * o.layerMat j x q * ((o.foldE j q : ℚ) : ℝ) := Finset.sum_comm
      _ = ∑ x, (o.e x : ℝ) * (∑ q, o.layerMat j x q * ((o.foldE j q : ℚ) : ℝ)) :=
          Finset.sum_congr rfl fun x _ => by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun q _ => by ring
  -- Cauchy–Schwarz: `(∑ x, e x * (A u) x)² ≤ (∑ e²) * (∑ (A u)²)`.
  have hCS : (∑ x, (o.e x : ℝ) * (∑ q, o.layerMat j x q * ((o.foldE j q : ℚ) : ℝ))) ^ 2
      ≤ (∑ x, ((o.e x : ℝ)) ^ 2) *
          (∑ x, (∑ q, o.layerMat j x q * ((o.foldE j q : ℚ) : ℝ)) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  -- `LayerCCP` applied to `z = u = foldE j` (already squared: the bound is `θ² * S`).
  have hCCP : (∑ x, (∑ q, o.layerMat j x q * ((o.foldE j q : ℚ) : ℝ)) ^ 2) ≤ θ ^ 2 * S := by
    have := CritFPTAS.ObjRepT.ccp_mulVec (o := o) (h := h) (j := j) hj hccp
      (fun y => ((o.foldE j y : ℚ) : ℝ))
    simpa [hθdef, hSdef] using this
  have hS2 : S ^ 2 ≤ E * (θ ^ 2 * S) := by
    calc S ^ 2 = (∑ x, (o.e x : ℝ) * (∑ q, o.layerMat j x q * ((o.foldE j q : ℚ) : ℝ))) ^ 2 := by
          rw [hre]
      _ ≤ (∑ x, ((o.e x : ℝ)) ^ 2) *
          (∑ x, (∑ q, o.layerMat j x q * ((o.foldE j q : ℚ) : ℝ)) ^ 2) := hCS
      _ = E * (∑ x, (∑ q, o.layerMat j x q * ((o.foldE j q : ℚ) : ℝ)) ^ 2) := by rw [hEdef]
      _ ≤ E * (θ ^ 2 * S) := by
          have hE0 : 0 ≤ E := Finset.sum_nonneg fun _ _ => sq_nonneg _
          exact mul_le_mul_of_nonneg_left hCCP hE0
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hθ0 : 0 ≤ θ := by
    have : (0:ℝ) ≤ 1 / ((h : ℝ) + 1) := by positivity
    rw [hθdef]; linarith
  show S ≤ θ ^ 2 * E
  rcases eq_or_lt_of_le hS0 with hS0' | hS0'
  · rw [← hS0']; positivity
  · -- `S² ≤ S·(θ²E)` and `S > 0` give `S ≤ θ²E`.
    have hSsq : S * S ≤ S * (θ ^ 2 * E) := by nlinarith [hS2]
    exact le_of_mul_le_mul_left hSsq hS0'

end CritFPTAS.ContactAsm.N
