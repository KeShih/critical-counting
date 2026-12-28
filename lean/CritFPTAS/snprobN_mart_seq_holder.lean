import CritFPTAS.SCProbMart

/-!
# SCPROB node `mart_seq_holder` (MART-CANON, MART-H on finite sequential experiments)

Design: `formalization/reports/SCPROB-design.md` §11.2 (MART-CANON, instance map for M2's
`AH.mart_holder`) and §12 (parallel proving plan; node-file convention §12.2).

Frozen statement: `CritFPTAS.SCProb.mart_seq_holder` (`lean/CritFPTAS/SCProbNodes.lean:108`).
`may_assume`: `mart_seq` (`SCProbNodes.lean:95`), taken here as the explicit hypothesis
`H_mart_seq`, its frozen type specialised to the node's alphabet `α` (universe-safe).

Source (G8 S2, `reports/simplify/spincore/G8-readout-B25-B26-D6.md`): "Hence for every V ≥ 0 and
r > 1: E[V ∏Y_j^{1/r}] ≤ (E[V^{r'} e^{(r'/r)ΣA_j}])^{1/r'}."

Proof: the Hölder argument of `CritFPTAS.AH.mart_holder` (`AHRDMart.lean:190–270`) copied with
`mart K …` replaced by `H_mart_seq κ hκ0 hκp …`, `K.law ω` by `∏ j, κ j ω (ω j)` and `K.law_nonneg`
by `Finset.prod_nonneg (hκ0 …)`: write `law · V ∏ Y_j^{1/r} = f · g` with
`f = (law ∏ Y_j e^{−A_j})^{1/r}`, `g = law^{1/r'} V e^{(1/r) Σ A_j}`, apply Hölder
(`Real.inner_le_Lp_mul_Lq_of_nonneg`) with exponents `(r, r')`, and bound the first factor by `1`
using MART (`H_mart_seq`) and `Real.rpow_le_one`.

Reuse (exact names): `Real.inner_le_Lp_mul_Lq_of_nonneg`, `Real.holderConjugate_iff_eq_conjExponent`,
`Real.mul_rpow`, `Real.rpow_add'`, `Real.rpow_mul`, `Real.finsetProd_rpow`, `Real.rpow_le_one`,
`Real.rpow_nonneg`, `Real.exp_sum`, `Real.exp_mul`, `Real.exp_add`, `Finset.prod_mul_distrib`,
`Finset.prod_nonneg`, `Finset.sum_neg_distrib`.  No new definitions.

Exports (namespace `CritFPTAS.SCProb.N`): `mart_seq_holder` (convention §12.2) and its alias
`mart_seq_holder_proof` (same type).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCProb.N

open Finset Real

variable {α : Type*} [Fintype α]

/-- node `mart_seq_holder` (`may_assume`: `mart_seq`, as the explicit hypothesis `H_mart_seq`
specialised to the node's `α`).  The conclusion is verbatim the frozen statement
`CritFPTAS.SCProb.mart_seq_holder`.  Source (G8 S2): "Hence for every V ≥ 0 and r > 1:
E[V ∏Y_j^{1/r}] ≤ (E[V^{r'} e^{(r'/r)ΣA_j}])^{1/r'}." -/
theorem mart_seq_holder
    (H_mart_seq : ∀ {n : ℕ} (κ : Fin n → (Fin n → α) → α → ℝ) (hκ0 : ∀ j ω a, 0 ≤ κ j ω a)
      (hκp : ∀ j ω ω', (∀ i, i < j → ω i = ω' i) → κ j ω = κ j ω')
      (Y A : Fin n → (Fin n → α) → ℝ) (hY0 : ∀ j ω, 0 ≤ Y j ω)
      (hYp : ∀ j ω ω', (∀ i, i ≤ j → ω i = ω' i) → Y j ω = Y j ω')
      (hAp : ∀ j ω ω', (∀ i, i < j → ω i = ω' i) → A j ω = A j ω')
      (hstep : ∀ j ω, ∑ a, κ j ω a * Y j (Function.update ω j a) ≤ Real.exp (A j ω)),
      ∑ ω, (∏ j, κ j ω (ω j)) * ∏ j, (Y j ω * Real.exp (-A j ω)) ≤ 1)
    {n : ℕ} (κ : Fin n → (Fin n → α) → α → ℝ) (hκ0 : ∀ j ω a, 0 ≤ κ j ω a)
    (hκp : ∀ j ω ω', (∀ i, i < j → ω i = ω' i) → κ j ω = κ j ω')
    (Y A : Fin n → (Fin n → α) → ℝ) (hY0 : ∀ j ω, 0 ≤ Y j ω)
    (hYp : ∀ j ω ω', (∀ i, i ≤ j → ω i = ω' i) → Y j ω = Y j ω')
    (hAp : ∀ j ω ω', (∀ i, i < j → ω i = ω' i) → A j ω = A j ω')
    (hstep : ∀ j ω, ∑ a, κ j ω a * Y j (Function.update ω j a) ≤ Real.exp (A j ω))
    (Vf : (Fin n → α) → ℝ) (hV : ∀ ω, 0 ≤ Vf ω) {r : ℝ} (hr : 1 < r) :
    ∑ ω, (∏ j, κ j ω (ω j)) * (Vf ω * ∏ j, Y j ω ^ (1 / r)) ≤
      (∑ ω, (∏ j, κ j ω (ω j)) * (Vf ω ^ (r / (r - 1)) *
        Real.exp (r / (r - 1) / r * ∑ j, A j ω))) ^ ((r - 1) / r) := by
  have hr0 : 0 < r := by linarith
  have hr1 : 0 < r - 1 := by linarith
  set q : ℝ := r / (r - 1) with hqdef
  have hrq : r.HolderConjugate q := by
    rw [Real.holderConjugate_iff_eq_conjExponent hr]
  have hq0 : 0 < q := by rw [hqdef]; positivity
  have hinv : 1 / r + 1 / q = 1 := by rw [hqdef]; field_simp; ring_nf
  have hM := H_mart_seq κ hκ0 hκp Y A hY0 hYp hAp hstep
  set law : (Fin n → α) → ℝ := fun ω => ∏ j, κ j ω (ω j) with hlawdef
  set f : (Fin n → α) → ℝ := fun ω =>
    (law ω * ∏ j, (Y j ω * Real.exp (-A j ω))) ^ (1 / r) with hf
  set g : (Fin n → α) → ℝ := fun ω =>
    law ω ^ (1 / q) * (Vf ω * Real.exp (1 / r * ∑ j, A j ω)) with hg
  have hlaw0 : ∀ ω, 0 ≤ law ω := fun ω =>
    Finset.prod_nonneg fun j _ => hκ0 j ω (ω j)
  have hZ0 : ∀ ω, 0 ≤ ∏ j, (Y j ω * Real.exp (-A j ω)) := fun ω =>
    Finset.prod_nonneg fun j _ => mul_nonneg (hY0 j ω) (Real.exp_pos _).le
  have hfg : ∀ ω, law ω * (Vf ω * ∏ j, Y j ω ^ (1 / r)) = f ω * g ω := by
    intro ω
    simp only [hf, hg]
    rw [Real.mul_rpow (hlaw0 ω) (hZ0 ω), Finset.prod_mul_distrib,
      Real.mul_rpow (Finset.prod_nonneg fun j _ => hY0 j ω)
        (Finset.prod_nonneg fun j _ => (Real.exp_pos _).le),
      ← Real.exp_sum, ← Real.exp_mul, ← Real.finsetProd_rpow _ _ (fun j _ => hY0 j ω)]
    have hlaw : law ω ^ (1 / r) * law ω ^ (1 / q) = law ω := by
      rw [← Real.rpow_add' (hlaw0 ω) (by rw [hinv]; norm_num), hinv, Real.rpow_one]
    have hexp : Real.exp ((∑ j, -A j ω) * (1 / r)) * Real.exp (1 / r * ∑ j, A j ω) = 1 := by
      rw [← Real.exp_add, Finset.sum_neg_distrib]; ring_nf; simp
    calc law ω * (Vf ω * ∏ j, Y j ω ^ (1 / r))
        = (law ω ^ (1 / r) * law ω ^ (1 / q)) *
            (Vf ω * ∏ j, Y j ω ^ (1 / r)) *
            (Real.exp ((∑ j, -A j ω) * (1 / r)) * Real.exp (1 / r * ∑ j, A j ω)) := by
          rw [hlaw, hexp, mul_one]
      _ = _ := by ring_nf
  have hf0 : ∀ ω ∈ (Finset.univ : Finset (Fin n → α)), 0 ≤ f ω := fun ω _ =>
    Real.rpow_nonneg (mul_nonneg (hlaw0 ω) (hZ0 ω)) _
  have hg0 : ∀ ω ∈ (Finset.univ : Finset (Fin n → α)), 0 ≤ g ω := fun ω _ =>
    mul_nonneg (Real.rpow_nonneg (hlaw0 ω) _) (mul_nonneg (hV ω) (Real.exp_pos _).le)
  have hH := Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ hrq hf0 hg0
  have hfr : ∑ ω, f ω ^ r = ∑ ω, law ω * ∏ j, (Y j ω * Real.exp (-A j ω)) := by
    refine Finset.sum_congr rfl fun ω _ => ?_
    simp only [hf]
    rw [← Real.rpow_mul (mul_nonneg (hlaw0 ω) (hZ0 ω)), one_div_mul_cancel hr0.ne',
      Real.rpow_one]
  have hgq : ∑ ω, g ω ^ q = ∑ ω, law ω * (Vf ω ^ (r / (r - 1)) *
      Real.exp (r / (r - 1) / r * ∑ j, A j ω)) := by
    refine Finset.sum_congr rfl fun ω _ => ?_
    simp only [hg]
    rw [Real.mul_rpow (Real.rpow_nonneg (hlaw0 ω) _) (mul_nonneg (hV ω) (Real.exp_pos _).le),
      ← Real.rpow_mul (hlaw0 ω), one_div_mul_cancel hq0.ne', Real.rpow_one,
      Real.mul_rpow (hV ω) (Real.exp_pos _).le, ← Real.exp_mul]
    congr 2
    rw [hqdef]; ring_nf
  rw [hfr, hgq] at hH
  have h1 : (∑ ω, law ω * ∏ j, (Y j ω * Real.exp (-A j ω))) ^ (1 / r) ≤ 1 :=
    Real.rpow_le_one (Finset.sum_nonneg fun ω _ => mul_nonneg (hlaw0 ω) (hZ0 ω)) hM
      (by positivity)
  have h2 : 0 ≤ (∑ ω, law ω * (Vf ω ^ (r / (r - 1)) *
      Real.exp (r / (r - 1) / r * ∑ j, A j ω))) ^ (1 / q) :=
    Real.rpow_nonneg (Finset.sum_nonneg fun ω _ => mul_nonneg (hlaw0 ω)
      (mul_nonneg (Real.rpow_nonneg (hV ω) _) (Real.exp_pos _).le)) _
  have h1q : 1 / q = (r - 1) / r := by rw [hqdef]; field_simp
  calc ∑ ω, law ω * (Vf ω * ∏ j, Y j ω ^ (1 / r)) = ∑ ω, f ω * g ω :=
        Finset.sum_congr rfl fun ω _ => hfg ω
    _ ≤ _ := hH
    _ ≤ 1 * (∑ ω, law ω * (Vf ω ^ (r / (r - 1)) *
          Real.exp (r / (r - 1) / r * ∑ j, A j ω))) ^ (1 / q) :=
        mul_le_mul_of_nonneg_right h1 h2
    _ = _ := by rw [one_mul, h1q]

/-- Alias of `mart_seq_holder` under the name requested by the proving workflow (same type:
`may_assume` hypothesis `H_mart_seq`, then verbatim the frozen statement). -/
theorem mart_seq_holder_proof
    (H_mart_seq : ∀ {n : ℕ} (κ : Fin n → (Fin n → α) → α → ℝ) (hκ0 : ∀ j ω a, 0 ≤ κ j ω a)
      (hκp : ∀ j ω ω', (∀ i, i < j → ω i = ω' i) → κ j ω = κ j ω')
      (Y A : Fin n → (Fin n → α) → ℝ) (hY0 : ∀ j ω, 0 ≤ Y j ω)
      (hYp : ∀ j ω ω', (∀ i, i ≤ j → ω i = ω' i) → Y j ω = Y j ω')
      (hAp : ∀ j ω ω', (∀ i, i < j → ω i = ω' i) → A j ω = A j ω')
      (hstep : ∀ j ω, ∑ a, κ j ω a * Y j (Function.update ω j a) ≤ Real.exp (A j ω)),
      ∑ ω, (∏ j, κ j ω (ω j)) * ∏ j, (Y j ω * Real.exp (-A j ω)) ≤ 1)
    {n : ℕ} (κ : Fin n → (Fin n → α) → α → ℝ) (hκ0 : ∀ j ω a, 0 ≤ κ j ω a)
    (hκp : ∀ j ω ω', (∀ i, i < j → ω i = ω' i) → κ j ω = κ j ω')
    (Y A : Fin n → (Fin n → α) → ℝ) (hY0 : ∀ j ω, 0 ≤ Y j ω)
    (hYp : ∀ j ω ω', (∀ i, i ≤ j → ω i = ω' i) → Y j ω = Y j ω')
    (hAp : ∀ j ω ω', (∀ i, i < j → ω i = ω' i) → A j ω = A j ω')
    (hstep : ∀ j ω, ∑ a, κ j ω a * Y j (Function.update ω j a) ≤ Real.exp (A j ω))
    (Vf : (Fin n → α) → ℝ) (hV : ∀ ω, 0 ≤ Vf ω) {r : ℝ} (hr : 1 < r) :
    ∑ ω, (∏ j, κ j ω (ω j)) * (Vf ω * ∏ j, Y j ω ^ (1 / r)) ≤
      (∑ ω, (∏ j, κ j ω (ω j)) * (Vf ω ^ (r / (r - 1)) *
        Real.exp (r / (r - 1) / r * ∑ j, A j ω))) ^ ((r - 1) / r) :=
  mart_seq_holder H_mart_seq κ hκ0 hκp Y A hY0 hYp hAp hstep Vf hV hr

end CritFPTAS.SCProb.N
