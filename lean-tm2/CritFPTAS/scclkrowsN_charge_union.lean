import CritFPTAS.SCClkRowsDefsStmt
import CritFPTAS.SCForestCharge

/-!
# scclkrows node `charge_union` (UNION; v1, review P7): proof (sorry-free)

Frozen statement: `SCClkRowsNodes.lean` v1, line 75 (`N.charge_union`), signature copied verbatim
from `frozen/scclkrows/plan/PlanSigs.lean` (node-file convention, design report §11.2). No
`may_assume` hypotheses.

Source (exterior.tex §`forecast`): "A family of at most `(2n+2)^C` nonnegative sequences with
uniformly bounded norm (predictnorm) gives a single path cost bounding all their sums through the
given time. Indeed bound the exponential of the maximum of the sums by a sum of exponentials."

Proof. For each `i`, `SCForest.isCharge_of_unifRem` makes `Z_i = 1 + cumSum (a i)` a charge at rate
`c = 1/(2M)` and exponent `C₁ = 1 + 1/(2M log 2)`. For nonempty `ι` take `Z = max_i Z_i`
(`Finset.sup'`): then `Z ≥ Z_i ≥ 1`, `e^{cZ} ≤ Σ_i e^{cZ_i}` pointwise (the maximum is attained,
`Finset.exists_mem_eq_sup'`), so `E e^{cZ} ≤ |ι| (2n+2)^{C₁} ≤ (2n+2)^{C₀+C₁}` (`Real.rpow_add`).
For empty `ι` take the charge of the zero sequence (`isCharge_of_unifRem` at `a = 0`, whose
remaining sums vanish), then raise the exponent by `C₀ ≥ 0` (`2n+2 ≥ 1`). This avoids the total
mass identity `Σ_w mass = 1`, which needs `d ≥ 1` (the statement has no bound on `d`).

Reused: `SCForest.isCharge_of_unifRem` (SCForestCharge, sorry-free), `SCForest.IsCharge`,
`remSum`, `UnifRem`, `cumSum` (ScaleDefs), `DeletionTree.avgL` (AngularMax), Mathlib
`Finset.sup'`, `Finset.le_sup'`, `Finset.exists_mem_eq_sup'`, `Finset.single_le_sum`,
`Finset.sum_comm`, `Finset.mul_sum`, `Real.rpow_add`, `Real.rpow_le_rpow_of_exponent_le`.
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace CritFPTAS
namespace SCClkRows
namespace NP

open Finset SimpleGraph

/-- The remaining sums of the zero sequence vanish (for any liveness predicate). -/
theorem charge_union_remSum_zero {d : ℕ} (live : LiveP d) :
    ∀ (k t : ℕ) (w : Word d t), remSum live (fun _ _ => (0 : ℝ)) k t w = 0 := by
  intro k
  induction k with
  | zero => intro t w; simp [remSum]
  | succ k ih =>
    intro t w
    simp only [remSum, ih]
    unfold DeletionTree.avgL
    simp

/-- The zero sequence has cost norm at most any `M ≥ 0`. -/
theorem charge_union_unifRem_zero {d : ℕ} (live : LiveP d) {M : ℝ} (hM : 0 ≤ M) :
    UnifRem live (fun _ _ => (0 : ℝ)) M := fun k t w => by
  rw [charge_union_remSum_zero live k t w]; exact hM

/-- **[UNION]** (v1, review P7; exterior.tex §`forecast`: "A family of at most `(2n+2)^C`
nonnegative sequences with uniformly bounded norm (predictnorm) gives a single path cost bounding
all their sums through the given time. Indeed bound the exponential of the maximum of the sums by a
sum of exponentials"). Proved form, under the name requested by the prover task. -/
theorem charge_union_proof {d : ℕ} {M C₀ : ℝ} (hM : 0 < M) (hC₀ : 0 ≤ C₀) :
    ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (n N : ℕ) (ι : Type)
      [Fintype ι], (Fintype.card ι : ℝ) ≤ (2 * (n : ℝ) + 2) ^ C₀ →
      ∀ a : ι → Fn d, (∀ i t w, 0 ≤ a i t w) → (∀ i, UnifRem P.bareLiveP (a i) M) →
        ∃ Z : Word d N → ℝ,
          SCForest.IsCharge d N n (1 / (2 * M)) (C₀ + (1 + 1 / (2 * M * Real.log 2))) Z ∧
          ∀ i w, 1 + cumSum P.bareLiveP (a i) N w ≤ Z w := by
  intro V _ _ P n N ι _ hcard a ha hU
  have hn1 : (1 : ℝ) ≤ 2 * (n : ℝ) + 2 := by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith
  have hn0 : (0 : ℝ) < 2 * (n : ℝ) + 2 := by linarith
  have hm : (0 : ℝ) ≤ mass d N := by unfold mass; positivity
  rcases isEmpty_or_nonempty ι with hι | hι
  · -- empty family: the charge of the zero sequence, exponent raised by `C₀ ≥ 0`
    have hc := SCForest.isCharge_of_unifRem P (fun _ _ => (0 : ℝ)) (fun _ _ => le_rfl) hM
      (charge_union_unifRem_zero P.bareLiveP hM.le) N n
    refine ⟨fun w => 1 + cumSum P.bareLiveP (fun _ _ => (0 : ℝ)) N w, ⟨hc.1, hc.2.trans ?_⟩,
      fun i => isEmptyElim i⟩
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  · -- nonempty family: the maximum of the individual charges
    have hZi : ∀ i, SCForest.IsCharge d N n (1 / (2 * M)) (1 + 1 / (2 * M * Real.log 2))
        (fun w => 1 + cumSum P.bareLiveP (a i) N w) := fun i =>
      SCForest.isCharge_of_unifRem P (a i) (ha i) hM (hU i) N n
    refine ⟨fun w => (univ : Finset ι).sup' univ_nonempty
      (fun i => 1 + cumSum P.bareLiveP (a i) N w), ⟨?_, ?_⟩, ?_⟩
    · intro w
      obtain ⟨i⟩ := hι
      exact ((hZi i).1 w).trans
        (Finset.le_sup' (fun i => 1 + cumSum P.bareLiveP (a i) N w) (mem_univ i))
    · have hpt : ∀ w : Word d N,
          Real.exp (1 / (2 * M) * (univ : Finset ι).sup' univ_nonempty
            (fun i => 1 + cumSum P.bareLiveP (a i) N w)) ≤
            ∑ i, Real.exp (1 / (2 * M) * (1 + cumSum P.bareLiveP (a i) N w)) := by
        intro w
        obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' (univ_nonempty (α := ι))
          (fun i => 1 + cumSum P.bareLiveP (a i) N w)
        rw [hi]
        exact Finset.single_le_sum
          (f := fun i => Real.exp (1 / (2 * M) * (1 + cumSum P.bareLiveP (a i) N w)))
          (fun j _ => (Real.exp_pos _).le) (mem_univ i)
      calc ∑ w : Word d N, mass d N * Real.exp (1 / (2 * M) * (univ : Finset ι).sup' univ_nonempty
            (fun i => 1 + cumSum P.bareLiveP (a i) N w))
          ≤ ∑ w : Word d N, mass d N *
              ∑ i, Real.exp (1 / (2 * M) * (1 + cumSum P.bareLiveP (a i) N w)) :=
            sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hpt w) hm
        _ = ∑ i, ∑ w : Word d N, mass d N *
              Real.exp (1 / (2 * M) * (1 + cumSum P.bareLiveP (a i) N w)) := by
            simp_rw [mul_sum]; exact sum_comm
        _ ≤ ∑ _i : ι, (2 * (n : ℝ) + 2) ^ (1 + 1 / (2 * M * Real.log 2)) :=
            sum_le_sum fun i _ => (hZi i).2
        _ = (Fintype.card ι : ℝ) * (2 * (n : ℝ) + 2) ^ (1 + 1 / (2 * M * Real.log 2)) := by
            rw [sum_const, card_univ, nsmul_eq_mul]
        _ ≤ (2 * (n : ℝ) + 2) ^ C₀ * (2 * (n : ℝ) + 2) ^ (1 + 1 / (2 * M * Real.log 2)) :=
            mul_le_mul_of_nonneg_right hcard (Real.rpow_nonneg hn0.le _)
        _ = (2 * (n : ℝ) + 2) ^ (C₀ + (1 + 1 / (2 * M * Real.log 2))) :=
            (Real.rpow_add hn0 _ _).symm
    · intro i w
      exact Finset.le_sup' (fun i => 1 + cumSum P.bareLiveP (a i) N w) (mem_univ i)

/-- **[UNION]** (v1, review P7; exterior.tex §`forecast`: "A family of at most `(2n+2)^C`
nonnegative sequences with uniformly bounded norm (predictnorm) gives a single path cost bounding
all their sums through the given time. Indeed bound the exponential of the maximum of the sums by a
sum of exponentials"). The node under its plan name (§11.2; used by `AsmDraft.lean` as
`NP.charge_union`); signature verbatim from the frozen template. -/
theorem charge_union {d : ℕ} {M C₀ : ℝ} (hM : 0 < M) (hC₀ : 0 ≤ C₀) :
    ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (n N : ℕ) (ι : Type)
      [Fintype ι], (Fintype.card ι : ℝ) ≤ (2 * (n : ℝ) + 2) ^ C₀ →
      ∀ a : ι → Fn d, (∀ i t w, 0 ≤ a i t w) → (∀ i, UnifRem P.bareLiveP (a i) M) →
        ∃ Z : Word d N → ℝ,
          SCForest.IsCharge d N n (1 / (2 * M)) (C₀ + (1 + 1 / (2 * M * Real.log 2))) Z ∧
          ∀ i w, 1 + cumSum P.bareLiveP (a i) N w ≤ Z w :=
  charge_union_proof hM hC₀

/-- Non-vacuity / consumer form: the node discharges the `may_assume` proposition
`ChargeUnionStmt d` (`SCClkRowsDefsStmt.lean`) used by `rootcost_fixed` and `covrows_of_row`. -/
theorem charge_union_asStmt {d : ℕ} : ChargeUnionStmt d :=
  fun hM hC₀ => charge_union hM hC₀

end NP
end SCClkRows
end CritFPTAS

#print axioms CritFPTAS.SCClkRows.NP.charge_union_proof
#print axioms CritFPTAS.SCClkRows.NP.charge_union
#print axioms CritFPTAS.SCClkRows.NP.charge_union_asStmt
