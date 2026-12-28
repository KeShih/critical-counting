import CritFPTAS.SCGreenDefs

/-!
# SC-GREEN node [FC-COMP] `residue_comp_ineq` (obligation `sngreen`)

Node proof of the frozen statement `CritFPTAS.SCGreen.residue_comp_ineq` (`SCGreenNodes.lean`
line 328, frozen v2, sha256 `37140638…`; design report `reports/SCGREEN-design.md` §11.5 row 13).

Proves `residue_comp_ineq_of`, the hypothesis form of the frozen statement, with signature copied
verbatim from the stub in `frozen-snapshots/sngreen/PlanCheck.lean:413` (sha256 `b36690f9…`). Its
one extra explicit hypothesis `h_class_supermart` is, verbatim, the frozen statement of the node
[FC-CLASS] `class_supermart` (the only "may assume" node). `residue_comp_ineq_proof` is the same
theorem under the name requested by the parallel proving plan. The bare name `residue_comp_ineq`
is not declared here, so this file can be imported next to `SCGreenNodes` for a type comparison.

Source (forest.md lines 76–82): "Split starting times into `ℓ+1` residue classes, … iterate along
each class and apply Hölder across classes."

Proof. (1) `compSum ℓ X A N w = Σ_{c < ℓ+1} classSum ℓ c X A N w` (`residue_comp_ineq_split`):
exchange the two sums; for each start `s` exactly one class `c = s % (ℓ+1) < ℓ+1` keeps the term.
(2) Hölder across classes in its Jensen form: `exp(Σ_c S_c/(ℓ+1)) ≤ Σ_c exp(S_c)/(ℓ+1)` pointwise
(`convexOn_exp.map_sum_le`, uniform weights `1/(ℓ+1)`; the pattern of the previous project's
`HardCore/Walk/Entropy.lean:301`). (3) `nomE` is monotone and linear (`mass ≥ 0`), and each class
has `nomE ≤ 1` by `h_class_supermart`; `Σ_{c < ℓ+1} 1/(ℓ+1) = 1`. `hd` is unused (the frozen
signature keeps it).

Reuse: `SCGreen.compSum`, `SCGreen.classSum` (SCGreenDefs), `nomE` (ScaleDefs), `mass`
(Histories); Mathlib `convexOn_exp`, `ConvexOn.map_sum_le`, `Finset.sum_comm`, `Finset.sum_ite_eq`,
`Nat.mod_lt`, `Finset.mul_sum`, `Finset.sum_div`, `Finset.sum_le_sum`. Nothing new is defined.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS
namespace SCGreen

open Finset Walks SimpleGraph DeletionTree

section forecast

variable {d : ℕ}

/-- The compensated sum is the sum of its `ℓ + 1` residue-class parts. -/
theorem residue_comp_ineq_split (ℓ : ℕ) (X A : Fn d) (N : ℕ) (w : Word d N) :
    compSum ℓ X A N w = ∑ c ∈ range (ℓ + 1), classSum ℓ c X A N w := by
  unfold compSum classSum
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hP : s + ℓ ≤ N
  · simp only [hP, and_true, if_true]
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.2 (Nat.mod_lt _ (Nat.succ_pos ℓ)))]
  · simp only [hP, and_false, if_false, Finset.sum_const_zero]

/-- `Σ_{c < ℓ+1} 1/(ℓ+1) = 1`. -/
theorem residue_comp_ineq_weights (ℓ : ℕ) :
    ∑ _c ∈ range (ℓ + 1), 1 / ((ℓ : ℝ) + 1) = 1 := by
  rw [sum_const, card_range, nsmul_eq_mul]
  push_cast
  field_simp

/-- Pointwise Jensen across the residue classes:
`exp(compSum/(ℓ+1)) ≤ Σ_c exp(classSum_c)/(ℓ+1)`. -/
theorem residue_comp_ineq_jensen (ℓ : ℕ) (X A : Fn d) (N : ℕ) (w : Word d N) :
    Real.exp (compSum ℓ X A N w / ((ℓ : ℝ) + 1)) ≤
      ∑ c ∈ range (ℓ + 1), 1 / ((ℓ : ℝ) + 1) * Real.exp (classSum ℓ c X A N w) := by
  have hJ := convexOn_exp.map_sum_le (t := range (ℓ + 1)) (w := fun _ => 1 / ((ℓ : ℝ) + 1))
    (p := fun c => classSum ℓ c X A N w) (fun _ _ => by positivity)
    (residue_comp_ineq_weights ℓ) (fun _ _ => Set.mem_univ _)
  simp only [smul_eq_mul] at hJ
  have heq : compSum ℓ X A N w / ((ℓ : ℝ) + 1) =
      ∑ c ∈ range (ℓ + 1), 1 / ((ℓ : ℝ) + 1) * classSum ℓ c X A N w := by
    rw [residue_comp_ineq_split, Finset.sum_div]
    exact Finset.sum_congr rfl fun c _ => by ring
  rw [heq]
  exact hJ

theorem residue_comp_ineq_of
    (h_class_supermart : ∀ (ℓ c : ℕ) (X A : Fn d),
      (∀ s (w : Word d s), condE (fun m w' => Real.exp (X m w')) ℓ s w ≤ Real.exp (A s w)) →
        ∀ N : ℕ, nomE (fun t w => Real.exp (classSum ℓ c X A t w)) N ≤ 1)
    (hd : 2 ≤ d) (ℓ : ℕ) (X A : Fn d)
    (hXA : ∀ s (w : Word d s), condE (fun m w' => Real.exp (X m w')) ℓ s w ≤ Real.exp (A s w))
    (N : ℕ) :
    nomE (fun t w => Real.exp (compSum ℓ X A t w / ((ℓ : ℝ) + 1))) N ≤ 1 := by
  have hmass : 0 ≤ mass d N := by unfold mass; positivity
  calc nomE (fun t w => Real.exp (compSum ℓ X A t w / ((ℓ : ℝ) + 1))) N
      ≤ ∑ w : Word d N, mass d N *
          ∑ c ∈ range (ℓ + 1), 1 / ((ℓ : ℝ) + 1) * Real.exp (classSum ℓ c X A N w) := by
        unfold nomE
        exact Finset.sum_le_sum fun w _ =>
          mul_le_mul_of_nonneg_left (residue_comp_ineq_jensen ℓ X A N w) hmass
    _ = ∑ c ∈ range (ℓ + 1),
          1 / ((ℓ : ℝ) + 1) * nomE (fun t w => Real.exp (classSum ℓ c X A t w)) N := by
        unfold nomE
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun w _ => by ring
    _ ≤ ∑ _c ∈ range (ℓ + 1), 1 / ((ℓ : ℝ) + 1) * 1 :=
        Finset.sum_le_sum fun c _ =>
          mul_le_mul_of_nonneg_left (h_class_supermart ℓ c X A hXA N) (by positivity)
    _ = 1 := by simp only [mul_one]; exact residue_comp_ineq_weights ℓ

/-- **[FC-COMP]** in the form requested by the parallel proving plan: the frozen statement of
`residue_comp_ineq`, under the frozen statement of [FC-CLASS] `class_supermart` as an explicit
hypothesis (same type as `residue_comp_ineq_of`). -/
theorem residue_comp_ineq_proof
    (h_class_supermart : ∀ (ℓ c : ℕ) (X A : Fn d),
      (∀ s (w : Word d s), condE (fun m w' => Real.exp (X m w')) ℓ s w ≤ Real.exp (A s w)) →
        ∀ N : ℕ, nomE (fun t w => Real.exp (classSum ℓ c X A t w)) N ≤ 1)
    (hd : 2 ≤ d) (ℓ : ℕ) (X A : Fn d)
    (hXA : ∀ s (w : Word d s), condE (fun m w' => Real.exp (X m w')) ℓ s w ≤ Real.exp (A s w))
    (N : ℕ) :
    nomE (fun t w => Real.exp (compSum ℓ X A t w / ((ℓ : ℝ) + 1))) N ≤ 1 :=
  residue_comp_ineq_of h_class_supermart hd ℓ X A hXA N

end forecast

end SCGreen
end CritFPTAS
