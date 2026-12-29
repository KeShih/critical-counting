import CritFPTAS.SCClkRowsDefsStmt

/-!
# scclkrows node `tlim_pot` ([TLIM-POT]): proof (sorry-free)

Frozen statement: `SCClkRowsNodes.lean` v1, line 544 (`CritFPTAS.SCClkRows.N.tlim_pot`), signature
copied verbatim from `frozen/scclkrows/plan/PlanSigs.lean:236` (node-file convention, design report
§11.2), with the one `may_assume` hypothesis `(H_c12_GT : C12GTStmt d)` appended after the frozen
binders. `tlim_pot_proof` is the theorem under the prover-task name, `tlim_pot` the same theorem
under its plan name, `tlim_pot_asStmt` the consumer form `TlimPotStmt d` (used by `covrow_le`),
from `C12GTStmt d`.

Source (clocks.md (C12): "`G T ≤ C G`", passed to the limit `j → ∞`; design log J6: "The potential
bound and approximability pass to `Wlim` by Fatou on finite sums (`e_j ≤ ε` pointwise since
`G(y,y) = 1`)").

## Proof

Let `C` be the constant of `H_c12_GT` at `(α, δ, C_q)` (fixed before the graph), and write
`u_j(x) = Σ_y 𝖳_{j+1}(x,y) f(y)` (`j + 1 > 0`, so `H_c12_GT` applies at `j + 1`).

1. **Potential of `u_j`** (`tlim_pot_green_le`): `Σ_y G(x,y) u_j(y) = Σ_z (G𝖳_{j+1})(x,z) f(z)
   ≤ C Σ_z G(x,z) f(z) ≤ C K` (swap of finite sums, `f ≥ 0`, `‖f‖_G ≤ K`, `C ≥ 0`).
2. **Pointwise bound** (`tlim_pot_le_green`): `G(x,x) = 1` (`Walks.greenFn_self`, the nil path) and
   `G ≥ 0`, `u_j ≥ 0` give `u_j(x) ≤ Σ_y G(x,y) u_j(y) ≤ C K`; `u_j ≥ 0` since `𝖳 ≥ 0`, `f ≥ 0`.
3. **`Tlim f ≥ 0`**: `Filter.le_liminf_of_le` (the sequence is bounded above by `C K`, so it is
   cobounded, `Filter.isCoboundedUnder_ge_of_le`).
4. **`‖Tlim f‖_G ≤ C K`** (Fatou on finite sums, in the `ε`-form): for `η > 0`, each
   `L_y = liminf_j u_j(y)` satisfies `L_y − η < u_j(y)` eventually
   (`Filter.eventually_lt_of_lt_liminf`, bounded below by `0`), simultaneously for all `y`
   (`Filter.eventually_all`, `V` finite); at one such `j`,
   `Σ_y G(x,y) L_y ≤ Σ_y G(x,y) u_j(y) + η Σ_y G(x,y) ≤ C K + η Σ_y G(x,y)`. With
   `η = ε / (Σ_y G(x,y) + 1)` and `ε → 0` (`le_of_forall_pos_le_add`).

## Reuse (REUSE FIRST)

`C12GTStmt` (`SCClkRowsDefsStmt`, the `may_assume` type), `Tlim`, `Tj`, `PotLe`
(`SCClkRowsDefs`/`SCClkRowsDefsStmt`), `Walks.greenFn_self`, `Walks.greenFn_nonneg` (root, Walks).
Mathlib: `Filter.le_liminf_of_le`, `Filter.isCoboundedUnder_ge_of_le`, `Filter.isBoundedUnder_of`,
`Filter.eventually_lt_of_lt_liminf`, `Filter.eventually_all`, `Filter.Eventually.exists`,
`le_of_forall_pos_le_add`, `Finset.add_sum_erase`, `Finset.sum_comm`, `Finset.mul_sum`,
`Finset.sum_mul`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace CritFPTAS
namespace SCClkRows
namespace NP

open Finset SimpleGraph

section helpers

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)

/-- Step 1: `‖𝖳 f‖_G ≤ C K` from `G𝖳 ≤ C G`, `f ≥ 0`, `‖f‖_G ≤ K`. -/
theorem tlim_pot_green_le {T : Matrix V V ℝ} {C K : ℝ} (hC : 0 ≤ C)
    (hGT : ∀ x z, ∑ y, Walks.greenFn G d x y * T y z ≤ C * Walks.greenFn G d x z)
    {f : V → ℝ} (hf : ∀ y, 0 ≤ f y) (hK : PotLe G d f K) (x : V) :
    ∑ y, Walks.greenFn G d x y * ∑ z, T y z * f z ≤ C * K := by
  calc ∑ y, Walks.greenFn G d x y * ∑ z, T y z * f z
      = ∑ z, (∑ y, Walks.greenFn G d x y * T y z) * f z := by
        simp_rw [mul_sum, sum_mul]
        rw [sum_comm]
        refine sum_congr rfl fun z _ => sum_congr rfl fun y _ => ?_
        ring
    _ ≤ ∑ z, (C * Walks.greenFn G d x z) * f z :=
        sum_le_sum fun z _ => mul_le_mul_of_nonneg_right (hGT x z) (hf z)
    _ = C * ∑ z, Walks.greenFn G d x z * f z := by
        rw [mul_sum]
        refine sum_congr rfl fun z _ => ?_
        ring
    _ ≤ C * K := mul_le_mul_of_nonneg_left (hK x) hC

/-- Step 2: a nonnegative function is bounded pointwise by its Green potential (`G(x,x) = 1`, the
nil path; `G ≥ 0`). -/
theorem tlim_pot_le_green {g : V → ℝ} (hg : ∀ y, 0 ≤ g y) (x : V) :
    g x ≤ ∑ y, Walks.greenFn G d x y * g y := by
  rw [← Finset.add_sum_erase _ _ (mem_univ x), Walks.greenFn_self, one_mul]
  exact le_add_of_nonneg_right
    (sum_nonneg fun y _ => mul_nonneg (Walks.greenFn_nonneg G d x y) (hg y))

/-- Step 4 (Fatou on finite sums, `ε`-form): if `u_j ≥ 0` pointwise and every `Σ_y G(x,y) u_j(y)` is
at most `M`, then `Σ_y G(x,y) liminf_j u_j(y) ≤ M`. -/
theorem tlim_pot_liminf_le (x : V) (u : ℕ → V → ℝ) (hu0 : ∀ j y, 0 ≤ u j y) {M : ℝ}
    (hM : ∀ j, ∑ y, Walks.greenFn G d x y * u j y ≤ M) :
    ∑ y, Walks.greenFn G d x y * Filter.liminf (fun j => u j y) Filter.atTop ≤ M := by
  set S := ∑ y, Walks.greenFn G d x y with hS
  have hS0 : 0 ≤ S := sum_nonneg fun y _ => Walks.greenFn_nonneg G d x y
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set η := ε / (S + 1) with hη
  have hη0 : 0 < η := div_pos hε (by linarith)
  have hev : ∀ᶠ j in Filter.atTop, ∀ y,
      Filter.liminf (fun j => u j y) Filter.atTop - η < u j y := by
    rw [Filter.eventually_all]
    intro y
    exact Filter.eventually_lt_of_lt_liminf (by linarith)
      (Filter.isBoundedUnder_of ⟨0, fun j => hu0 j y⟩)
  obtain ⟨j, hj⟩ := hev.exists
  have hηS : η * S ≤ ε := by
    rw [hη, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    nlinarith
  calc ∑ y, Walks.greenFn G d x y * Filter.liminf (fun j => u j y) Filter.atTop
      ≤ ∑ y, Walks.greenFn G d x y * (u j y + η) :=
        sum_le_sum fun y _ =>
          mul_le_mul_of_nonneg_left (by linarith [hj y]) (Walks.greenFn_nonneg G d x y)
    _ = ∑ y, Walks.greenFn G d x y * u j y + η * S := by
        rw [hS, mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun y _ => ?_
        ring
    _ ≤ M + ε := by linarith [hM j]

end helpers

/-- **[TLIM-POT]** under the prover-task name; signature verbatim from the frozen template
(`frozen/scclkrows/plan/PlanSigs.lean:236`), with the `may_assume` hypothesis `H_c12_GT`. -/
theorem tlim_pot_proof {d : ℕ} (hd : 2 ≤ d) {α δ Cq : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hCq : 0 ≤ Cq)
    (H_c12_GT : C12GTStmt d) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ f : V → ℝ, (∀ y, 0 ≤ f y) → ∀ K : ℝ, PotLe G d f K →
        (∀ (j : ℕ) (x : V), 0 ≤ ∑ y, Tj G d α δ Cq (j + 1) x y * f y ∧
            ∑ y, Tj G d α δ Cq (j + 1) x y * f y ≤ C * K) ∧
        (∀ x, 0 ≤ Tlim G d α δ Cq f x) ∧ PotLe G d (Tlim G d α δ Cq f) (C * K) := by
  obtain ⟨C, hC, hGT⟩ := H_c12_GT hα0 hα1 hδ0 hδ1 hCq
  refine ⟨C, hC, fun V _ _ G _ hdeg f hf K hK => ?_⟩
  have hT := fun j : ℕ => hGT V G hdeg (j + 1) (Nat.succ_pos j)
  -- `u_j(x) = Σ_y 𝖳_{j+1}(x,y) f(y)`
  have hu0 : ∀ (j : ℕ) (x : V), 0 ≤ ∑ y, Tj G d α δ Cq (j + 1) x y * f y := fun j x =>
    sum_nonneg fun y _ => mul_nonneg ((hT j).1 x y) (hf y)
  have hpot : ∀ (j : ℕ) (x : V),
      ∑ y, Walks.greenFn G d x y * ∑ z, Tj G d α δ Cq (j + 1) y z * f z ≤ C * K := fun j x =>
    tlim_pot_green_le G d hC (hT j).2 hf hK x
  have hle : ∀ (j : ℕ) (x : V), ∑ y, Tj G d α δ Cq (j + 1) x y * f y ≤ C * K := fun j x =>
    (tlim_pot_le_green G d (g := fun y => ∑ z, Tj G d α δ Cq (j + 1) y z * f z)
      (fun y => hu0 j y) x).trans (hpot j x)
  refine ⟨fun j x => ⟨hu0 j x, hle j x⟩, fun x => ?_, fun x => ?_⟩
  · exact Filter.le_liminf_of_le (Filter.isCoboundedUnder_ge_of_le Filter.atTop (fun j => hle j x))
      (Filter.Eventually.of_forall fun j => hu0 j x)
  · exact tlim_pot_liminf_le G d x (fun j y => ∑ z, Tj G d α δ Cq (j + 1) y z * f z)
      (fun j y => hu0 j y) (fun j => hpot j x)

/-- **[TLIM-POT]** under its plan name (§11.2); signature verbatim from the frozen template. -/
theorem tlim_pot {d : ℕ} (hd : 2 ≤ d) {α δ Cq : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2) (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1) (hCq : 0 ≤ Cq)
    (H_c12_GT : C12GTStmt d) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ f : V → ℝ, (∀ y, 0 ≤ f y) → ∀ K : ℝ, PotLe G d f K →
        (∀ (j : ℕ) (x : V), 0 ≤ ∑ y, Tj G d α δ Cq (j + 1) x y * f y ∧
            ∑ y, Tj G d α δ Cq (j + 1) x y * f y ≤ C * K) ∧
        (∀ x, 0 ≤ Tlim G d α δ Cq f x) ∧ PotLe G d (Tlim G d α δ Cq f) (C * K) :=
  tlim_pot_proof hd hα0 hα1 hδ0 hδ1 hCq H_c12_GT

/-- Consumer form: from `C12GTStmt d`, the node discharges the `may_assume` proposition
`TlimPotStmt d` (`SCClkRowsDefsStmt.lean`) used by `covrow_le`. -/
theorem tlim_pot_asStmt {d : ℕ} (hd : 2 ≤ d) (H_c12_GT : C12GTStmt d) : TlimPotStmt d :=
  fun hα0 hα1 hδ0 hδ1 hCq => tlim_pot hd hα0 hα1 hδ0 hδ1 hCq H_c12_GT

end NP
end SCClkRows
end CritFPTAS
