import CritFPTAS.SCProbMart

/-!
# SCPROB node `mcdiarmid_fintype`: McDiarmid over an arbitrary finite index type

Node file for the frozen statement `CritFPTAS.SCProb.mcdiarmid_fintype` (`SCProbNodes.lean:281`);
design report `formalization/reports/SCPROB-design.md` §11 (review nit (d)) and §12 (proving plan).
`may_assume`: none.

* `N.mcdiarmid_fintype` — the frozen statement, verbatim (assembly name, §12.2 convention).
* `N.mcdiarmid_fintype_proof` — the same statement under the name requested by the prover task.

Source (`proof/interpolation.md:161`, (I8)): "Apply the independent bounded-difference inequality
at both signs of a sufficiently small exponent."

Proof: transport to the proved `SCProb.mcdiarmid` (`SCProbMart.lean:279`, coordinates `Fin n`)
along `e := Fintype.equivFin ι`, with `p' j := p (e.symm j)`, `f' y := f (y ∘ e)`,
`c' j := c (e.symm j)`.  The bounded-difference hypothesis transports by Mathlib's
`Function.update_comp_equiv` (`update y j a ∘ e = update (y ∘ e) (e.symm j) a`); the sum over
`Fin n → α` is re-indexed along `E := e.arrowCongr (Equiv.refl α)` (`E x = x ∘ e.symm`) by
`Equiv.sum_comp`, and the products over `Fin n` and the sum `Σ c'²` along `e.symm` by
`Equiv.prod_comp`/`Equiv.sum_comp`.

Reused: `CritFPTAS.SCProb.mcdiarmid` (`SCProbMart`); Mathlib `Fintype.equivFin`,
`Equiv.arrowCongr`, `Equiv.sum_comp`, `Equiv.prod_comp`, `Function.update_comp_equiv`.
No hypotheses beyond the frozen statement; no `sorry`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCProb.N

open Finset Real

section McDiarmidFintype

variable {α : Type*} [Fintype α]

/-- **McDiarmid over an arbitrary finite index type** (review nit (d)): `mcdiarmid` with
coordinates indexed by any `Fintype ι`.  Source (`proof/interpolation.md:161`, (I8)): "Apply the
independent bounded-difference inequality at both signs of a sufficiently small exponent." -/
theorem mcdiarmid_fintype {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → α → ℝ)
    (hp : ∀ i a, 0 ≤ p i a) (hp1 : ∀ i, ∑ a, p i a = 1) (f : (ι → α) → ℝ) (c : ι → ℝ)
    (hf : ∀ x i a, |f (Function.update x i a) - f x| ≤ c i) (l : ℝ) :
    ∑ x, (∏ i, p i (x i)) * Real.exp (l * (f x - ∑ y, (∏ i, p i (y i)) * f y)) ≤
      Real.exp (l ^ 2 * (∑ i, c i ^ 2) / 2) := by
  classical
  set n := Fintype.card ι
  set e : ι ≃ Fin n := Fintype.equivFin ι
  -- the transported data on `Fin n`
  set p' : Fin n → α → ℝ := fun j => p (e.symm j) with hp'
  set f' : (Fin n → α) → ℝ := fun y => f (y ∘ e) with hf'
  set c' : Fin n → ℝ := fun j => c (e.symm j) with hc'
  have hbd : ∀ y j a, |f' (Function.update y j a) - f' y| ≤ c' j := by
    intro y j a
    simp only [hf', hc']
    rw [Function.update_comp_equiv y e j a]
    exact hf (y ∘ e) (e.symm j) a
  have hM := SCProb.mcdiarmid p' (fun j a => hp _ a) (fun j => hp1 _) f' c' hbd l
  -- re-indexing along `E x = x ∘ e.symm`
  set E : (ι → α) ≃ (Fin n → α) := e.arrowCongr (Equiv.refl α) with hE
  have hEapp : ∀ x : ι → α, ∀ j, E x j = x (e.symm j) := fun x j => rfl
  have hfE : ∀ x : ι → α, f' (E x) = f x := by
    intro x
    simp only [hf']
    congr 1
    funext i
    simp [Function.comp, hEapp]
  have hpE : ∀ x : ι → α, ∏ j, p' j (E x j) = ∏ i, p i (x i) := by
    intro x
    simp only [hp', hEapp]
    exact e.symm.prod_comp (fun i => p i (x i))
  have hcE : ∑ j, c' j ^ 2 = ∑ i, c i ^ 2 := by
    simp only [hc']
    exact e.symm.sum_comp (fun i => c i ^ 2)
  have hmean : ∑ y, (∏ j, p' j (y j)) * f' y = ∑ x, (∏ i, p i (x i)) * f x := by
    rw [← E.sum_comp]
    exact sum_congr rfl fun x _ => by rw [hpE, hfE]
  have hlhs : ∑ y, (∏ j, p' j (y j)) * Real.exp (l * (f' y - ∑ z, (∏ j, p' j (z j)) * f' z)) =
      ∑ x, (∏ i, p i (x i)) * Real.exp (l * (f x - ∑ y, (∏ i, p i (y i)) * f y)) := by
    rw [hmean, ← E.sum_comp]
    exact sum_congr rfl fun x _ => by rw [hpE, hfE]
  rw [hlhs, hcE] at hM
  exact hM

/-- The frozen statement `mcdiarmid_fintype`, under the name requested by the prover task. -/
theorem mcdiarmid_fintype_proof {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → α → ℝ)
    (hp : ∀ i a, 0 ≤ p i a) (hp1 : ∀ i, ∑ a, p i a = 1) (f : (ι → α) → ℝ) (c : ι → ℝ)
    (hf : ∀ x i a, |f (Function.update x i a) - f x| ≤ c i) (l : ℝ) :
    ∑ x, (∏ i, p i (x i)) * Real.exp (l * (f x - ∑ y, (∏ i, p i (y i)) * f y)) ≤
      Real.exp (l ^ 2 * (∑ i, c i ^ 2) / 2) :=
  mcdiarmid_fintype p hp hp1 f c hf l

end McDiarmidFintype

end CritFPTAS.SCProb.N
