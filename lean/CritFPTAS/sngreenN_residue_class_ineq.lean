import CritFPTAS.SCGreenDefs
import CriticalCounting.Walks.Prop31.Anova.Chords

/-!
# SC-GREEN node [FC-RES] `residue_class_ineq` (obligation `sngreen`)

Frozen statement: `lean/CritFPTAS/SCGreenNodes.lean:342` (statement unchanged since v1; file sha
`37140638…`). Node with assumptions: proved here as `residue_class_ineq_of`, whose signature is
verbatim the stub in the frozen `frozen-snapshots/sngreen/PlanCheck.lean:438` (sha `b36690f9…`):
the leading explicit hypothesis `h_residue_comp_ineq` is the frozen statement of
[FC-COMP] `residue_comp_ineq` (`SCGreenNodes.lean:328`, specialised to the section variable `d`,
with `hd` discharged by the assembler). `residue_class_ineq_proof` is the same theorem under the
name requested by the workflow task.

Source (forest.md lines 76–82): "if such rewards `Y_t` of range `≤ ℓ` are bounded by `M` with
conditional means at most `p_t` at their starts, then
`E exp(Σ_{t<n}(Y_t-(e-1)p_t)/((ℓ+1)M)) ≤ 1`. Split starting times into `ℓ+1` residue classes, use
`e^x ≤ 1+(e-1)x` on `[0,1]`, iterate along each class and apply Hölder across classes."

Proof. Apply [FC-COMP] with `X := R/M` and `A := (e-1) q/M`.
* Step condition: `0 ≤ R/M ≤ 1`, so `e^{R/M} ≤ 1 + (e-1) R/M` (chord of the convex exponential,
  `exp_le_chord`); `condE` is monotone (`s1_condE_mono_at`), additive (`s1_condE_add`),
  homogeneous (`s1_condE_smul`) and fixes constants (`s1_condE_const hd`), so
  `condE e^{X} ℓ s ≤ 1 + (e-1)/M · condE R ℓ s ≤ 1 + (e-1) q_s/M ≤ e^{(e-1) q_s/M}`
  (`hq`, `e - 1 ≥ 0`, `Real.add_one_le_exp`).
* Conclusion: `preVal (R/M) w j = preVal R w j / M` and `preVal ((e-1)q/M) w s =
  (e-1) preVal q w s / M` (unfold `preVal`, `split_ifs`), hence
  `compSum ℓ X A N w = residueSum ℓ R q N w / M` (`Finset.sum_div`) and
  `compSum/(ℓ+1) = residueSum/((ℓ+1)M)`.

Reused (exact names): `CriticalCounting.Walks.Prop31.Anova.exp_le_chord` (previous project,
prebuilt package module `CriticalCounting.Walks.Prop31.Anova.Chords`),
`CritFPTAS.DeletionTree.s1_condE_mono_at`, `CritFPTAS.DeletionTree.s1_condE_add`,
`CritFPTAS.DeletionTree.s1_condE_smul`, `CritFPTAS.DeletionTree.s1_condE_const` (ScaleLemma1),
`CritFPTAS.SCGreen.preVal`, `CritFPTAS.SCGreen.compSum`, `CritFPTAS.SCGreen.residueSum`
(SCGreenDefs), Mathlib `Real.add_one_le_exp`, `Finset.sum_div`, `div_le_one`, `div_div`.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS
namespace SCGreen

open Finset Walks SimpleGraph DeletionTree

section forecast

variable {d : ℕ}

/-- `e - 1 ≥ 0`. -/
theorem residue_class_ineq_e1_nonneg : 0 ≤ Real.exp 1 - 1 := by
  linarith [Real.add_one_le_exp (1 : ℝ)]

/-- The step condition of [FC-COMP] for `X = R/M`, `A = (e-1) q/M`. -/
theorem residue_class_ineq_step (hd : 2 ≤ d) (ℓ : ℕ) {M : ℝ} (hM : 0 < M) (R q : Fn d)
    (hR0 : ∀ m (w : Word d m), 0 ≤ R m w) (hRM : ∀ m (w : Word d m), R m w ≤ M)
    (hq : ∀ s (w : Word d s), condE R ℓ s w ≤ q s w) (s : ℕ) (w : Word d s) :
    condE (fun m w' => Real.exp (R m w' / M)) ℓ s w ≤
      Real.exp ((Real.exp 1 - 1) * q s w / M) := by
  have hκ := residue_class_ineq_e1_nonneg
  have hκM : 0 ≤ (Real.exp 1 - 1) / M := div_nonneg hκ hM.le
  have h1 : condE (fun m w' => Real.exp (R m w' / M)) ℓ s w ≤
      condE (fun m w' => (fun _ _ => (1 : ℝ)) m w' +
        (fun m w' => (Real.exp 1 - 1) / M * R m w') m w') ℓ s w := by
    refine s1_condE_mono_at ℓ s w fun t' _ w' => ?_
    have hc := CriticalCounting.Walks.Prop31.Anova.exp_le_chord
      (div_nonneg (hR0 t' w') hM.le) ((div_le_one hM).2 (hRM t' w'))
    calc Real.exp (R t' w' / M) ≤ 1 + (Real.exp 1 - 1) * (R t' w' / M) := hc
      _ = 1 + (Real.exp 1 - 1) / M * R t' w' := by ring
  rw [s1_condE_add, s1_condE_const hd, s1_condE_smul] at h1
  calc condE (fun m w' => Real.exp (R m w' / M)) ℓ s w
      ≤ 1 + (Real.exp 1 - 1) / M * condE R ℓ s w := h1
    _ ≤ 1 + (Real.exp 1 - 1) / M * q s w := by
        have := mul_le_mul_of_nonneg_left (hq s w) hκM
        linarith
    _ = (Real.exp 1 - 1) * q s w / M + 1 := by ring
    _ ≤ Real.exp ((Real.exp 1 - 1) * q s w / M) := Real.add_one_le_exp _

/-- The compensated sum of `X = R/M`, `A = (e-1) q/M` is the residue-class sum divided by `M`. -/
theorem residue_class_ineq_compSum (ℓ : ℕ) (M : ℝ) (R q : Fn d) (N : ℕ) (w : Word d N) :
    compSum ℓ (fun m w' => R m w' / M) (fun s w' => (Real.exp 1 - 1) * q s w' / M) N w =
      residueSum ℓ R q N w / M := by
  unfold compSum residueSum
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun s _ => ?_
  split_ifs with h
  · simp only [preVal]
    split_ifs <;> ring
  · simp

/-- **[FC-RES] The residue-class inequality** from [FC-COMP] (verbatim stub
`residue_class_ineq_of`, frozen `PlanCheck.lean:438`). -/
theorem residue_class_ineq_of
    (h_residue_comp_ineq : ∀ (ℓ : ℕ) (X A : Fn d),
      (∀ s (w : Word d s), condE (fun m w' => Real.exp (X m w')) ℓ s w ≤ Real.exp (A s w)) →
        ∀ N : ℕ, nomE (fun t w => Real.exp (compSum ℓ X A t w / ((ℓ : ℝ) + 1))) N ≤ 1)
    (hd : 2 ≤ d) (ℓ : ℕ) {M : ℝ} (hM : 0 < M) (R q : Fn d)
    (hR0 : ∀ m (w : Word d m), 0 ≤ R m w) (hRM : ∀ m (w : Word d m), R m w ≤ M)
    (hq : ∀ s (w : Word d s), condE R ℓ s w ≤ q s w) (N : ℕ) :
    nomE (fun t w => Real.exp (residueSum ℓ R q t w / (((ℓ : ℝ) + 1) * M))) N ≤ 1 := by
  have h := h_residue_comp_ineq ℓ (fun m w' => R m w' / M)
    (fun s w' => (Real.exp 1 - 1) * q s w' / M)
    (residue_class_ineq_step hd ℓ hM R q hR0 hRM hq) N
  have hfun : (fun t (w : Word d t) => Real.exp (compSum ℓ (fun m w' => R m w' / M)
      (fun s w' => (Real.exp 1 - 1) * q s w' / M) t w / ((ℓ : ℝ) + 1))) =
      fun t w => Real.exp (residueSum ℓ R q t w / (((ℓ : ℝ) + 1) * M)) := by
    funext t w
    rw [residue_class_ineq_compSum, div_div, mul_comm M]
  rw [← hfun]
  exact h

/-- The same theorem under the name requested by the workflow task. -/
theorem residue_class_ineq_proof
    (h_residue_comp_ineq : ∀ (ℓ : ℕ) (X A : Fn d),
      (∀ s (w : Word d s), condE (fun m w' => Real.exp (X m w')) ℓ s w ≤ Real.exp (A s w)) →
        ∀ N : ℕ, nomE (fun t w => Real.exp (compSum ℓ X A t w / ((ℓ : ℝ) + 1))) N ≤ 1)
    (hd : 2 ≤ d) (ℓ : ℕ) {M : ℝ} (hM : 0 < M) (R q : Fn d)
    (hR0 : ∀ m (w : Word d m), 0 ≤ R m w) (hRM : ∀ m (w : Word d m), R m w ≤ M)
    (hq : ∀ s (w : Word d s), condE R ℓ s w ≤ q s w) (N : ℕ) :
    nomE (fun t w => Real.exp (residueSum ℓ R q t w / (((ℓ : ℝ) + 1) * M))) N ≤ 1 :=
  residue_class_ineq_of h_residue_comp_ineq hd ℓ hM R q hR0 hRM hq N

end forecast

end SCGreen
end CritFPTAS
