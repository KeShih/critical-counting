import CritFPTAS.SCGreenDefs
import CriticalCounting.Walks.Prop31.Anova.Chords

/-!
# SC-GREEN node [FC-RES-LOW] `residue_class_lower` (obligation `sngreen`)

Node proof of the frozen statement `CritFPTAS.SCGreen.residue_class_lower` (`SCGreenNodes.lean`
line 353, frozen v2, sha256 `37140638…`; design report `reports/SCGREEN-design.md` §11.5 row 15).

Proves `residue_class_lower_of`, the hypothesis form of the frozen statement, with signature copied
verbatim from the stub in `frozen-snapshots/sngreen/PlanCheck.lean:465` (sha256 `b36690f9…`). Its
one extra explicit hypothesis `h_residue_comp_ineq` is, verbatim, the frozen statement of the node
[FC-COMP] `residue_comp_ineq` (the only "may assume" node). `residue_class_lower_proof` is the same
theorem under the name requested by the parallel proving plan. The bare name `residue_class_lower`
is not declared here, so this file can be imported next to `SCGreenNodes` for a type comparison.

Source (static.md (Y1)): "For each fixed `j>0` sum by residue classes modulo `j`, using
`E[exp(cE[X|𝓕]-X)|𝓕] ≤ 1` for `0≤X≤1`, `c≤1-e^{-1}`, with the last `j` departures paid
separately."

Proof. Apply [FC-COMP] with `X m w := -R m w / M` and `A s w := -(c q s w) / M`.
(1) Chord of the convex exponential on `[0,1]`: `e^{-y} ≤ 1 - (1-e^{-1}) y` for `y = R/M ∈ [0,1]`
(`exp_neg_le_chord` of the previous project). (2) `condE` is monotone (`s1_condE_mono_at`), additive
(`s1_condE_add`), homogeneous (`s1_condE_smul`) and fixes constants (`s1_condE_const`, needs
`2 ≤ d`), so `condE(e^{-R/M}) ≤ 1 - (1-e^{-1}) condE R / M ≤ 1 - (1-e^{-1}) q/M` (by `hq`)
`≤ 1 - c q/M` (by `hc`, `hq0`) `≤ e^{-c q/M}` (`Real.add_one_le_exp`). (3) `preVal` and hence
`compSum` commute with division by `M`, so `compSum ℓ X A / (ℓ+1) = compSum ℓ (-R) (-(c q)) /
((ℓ+1) M)` and the conclusion of [FC-COMP] is the target.

Reuse: `CriticalCounting.Walks.Prop31.Anova.exp_neg_le_chord` (previous project, imported; its
closure is Mathlib only); `SCGreen.compSum`, `SCGreen.preVal` (SCGreenDefs); `condE`, `nomE`
(ScaleDefs); `DeletionTree.s1_condE_mono_at`, `.s1_condE_add`, `.s1_condE_smul`, `.s1_condE_const`
(ScaleLemma1); Mathlib `Real.add_one_le_exp`, `Real.exp_lt_one_iff`, `Finset.sum_div`. Nothing new is
defined.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS
namespace SCGreen

open Finset Walks SimpleGraph DeletionTree

section forecast

variable {d : ℕ}

/-- `preVal` commutes with division by a constant. -/
theorem residue_class_lower_preVal_div (F : Fn d) (M : ℝ) {N : ℕ} (w : Word d N) (j : ℕ) :
    preVal (fun m w' => F m w' / M) w j = preVal F w j / M := by
  unfold preVal
  split_ifs <;> simp

/-- `compSum` commutes with division of the rewards and compensators by a constant. -/
theorem residue_class_lower_compSum_div (ℓ : ℕ) (F G : Fn d) (M : ℝ) (N : ℕ) (w : Word d N) :
    compSum ℓ (fun m w' => F m w' / M) (fun s w' => G s w' / M) N w = compSum ℓ F G N w / M := by
  unfold compSum
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [residue_class_lower_preVal_div, residue_class_lower_preVal_div]
  split_ifs <;> ring

/-- The chord of `e^{-y}` on `[0, 1]`, scaled: for `0 ≤ r ≤ M`,
`e^{-r/M} ≤ 1 - ((1 - e^{-1})/M) r`. -/
theorem residue_class_lower_chord {M : ℝ} (hM : 0 < M) {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ M) :
    Real.exp (-r / M) ≤ 1 + -((1 - Real.exp (-1)) / M) * r := by
  have hy0 : 0 ≤ r / M := div_nonneg h0 hM.le
  have hy1 : r / M ≤ 1 := by rw [div_le_one hM]; exact h1
  have h := CriticalCounting.Walks.Prop31.Anova.exp_neg_le_chord hy0 hy1
  rw [neg_div]
  calc Real.exp (-(r / M)) ≤ 1 - (1 - Real.exp (-1)) * (r / M) := h
    _ = 1 + -((1 - Real.exp (-1)) / M) * r := by ring

/-- The one-step input of [FC-COMP] for the opposite direction:
`E[e^{-R_{s+ℓ}/M} | 𝓕_s] ≤ e^{-c q_s/M}`. -/
theorem residue_class_lower_step (hd : 2 ≤ d) (ℓ : ℕ) {M : ℝ} (hM : 0 < M) (R q : Fn d)
    (hR0 : ∀ m (w : Word d m), 0 ≤ R m w) (hRM : ∀ m (w : Word d m), R m w ≤ M)
    (hq0 : ∀ s (w : Word d s), 0 ≤ q s w) (hq : ∀ s (w : Word d s), q s w ≤ condE R ℓ s w)
    {c : ℝ} (hc : c ≤ 1 - Real.exp (-1)) (s : ℕ) (w : Word d s) :
    condE (fun m w' => Real.exp (-R m w' / M)) ℓ s w ≤ Real.exp (-(c * q s w) / M) := by
  set k := 1 - Real.exp (-1) with hk
  have hk0 : 0 ≤ k := by
    have : Real.exp (-1) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
    rw [hk]; linarith
  have hkM : 0 ≤ k / M := div_nonneg hk0 hM.le
  have hadd := s1_condE_add (fun _ _ => (1 : ℝ)) (fun t w' => -(k / M) * R t w') ℓ s w
  have hsmul := s1_condE_smul (-(k / M)) R ℓ s w
  have hconst := s1_condE_const hd (1 : ℝ) ℓ s w
  have hmono : condE (fun m w' => Real.exp (-R m w' / M)) ℓ s w ≤
      condE (fun t w' => (1 : ℝ) + -(k / M) * R t w') ℓ s w :=
    s1_condE_mono_at ℓ s w fun t' _ w' => residue_class_lower_chord hM (hR0 t' w') (hRM t' w')
  have h1 : condE (fun m w' => Real.exp (-R m w' / M)) ℓ s w ≤ 1 + -(k / M) * condE R ℓ s w := by
    have e : condE (fun t w' => (1 : ℝ) + -(k / M) * R t w') ℓ s w =
        1 + -(k / M) * condE R ℓ s w := by
      rw [hadd, hsmul, hconst]
    linarith
  have h2 : (k / M) * q s w ≤ (k / M) * condE R ℓ s w := mul_le_mul_of_nonneg_left (hq s w) hkM
  have h3 : c * q s w ≤ k * q s w := mul_le_mul_of_nonneg_right hc (hq0 s w)
  have h4 : c * q s w / M ≤ k * q s w / M := div_le_div_of_nonneg_right h3 hM.le
  have h5 : k * q s w / M = (k / M) * q s w := by ring
  have h6 := Real.add_one_le_exp (-(c * q s w) / M)
  rw [neg_div] at h6 ⊢
  linarith

theorem residue_class_lower_of
    (h_residue_comp_ineq : ∀ (ℓ : ℕ) (X A : Fn d),
      (∀ s (w : Word d s), condE (fun m w' => Real.exp (X m w')) ℓ s w ≤ Real.exp (A s w)) →
        ∀ N : ℕ, nomE (fun t w => Real.exp (compSum ℓ X A t w / ((ℓ : ℝ) + 1))) N ≤ 1)
    (hd : 2 ≤ d) (ℓ : ℕ) {M : ℝ} (hM : 0 < M) (R q : Fn d)
    (hR0 : ∀ m (w : Word d m), 0 ≤ R m w) (hRM : ∀ m (w : Word d m), R m w ≤ M)
    (hq0 : ∀ s (w : Word d s), 0 ≤ q s w) (hq : ∀ s (w : Word d s), q s w ≤ condE R ℓ s w)
    {c : ℝ} (hc : c ≤ 1 - Real.exp (-1)) (N : ℕ) :
    nomE (fun t w => Real.exp (compSum ℓ (fun m w' => -R m w') (fun s w' => -(c * q s w')) t w /
      (((ℓ : ℝ) + 1) * M))) N ≤ 1 := by
  have key := h_residue_comp_ineq ℓ (fun m w' => -R m w' / M) (fun s w' => -(c * q s w') / M)
    (fun s w => residue_class_lower_step hd ℓ hM R q hR0 hRM hq0 hq hc s w) N
  have hfun : (fun t w => Real.exp (compSum ℓ (fun m w' => -R m w') (fun s w' => -(c * q s w'))
      t w / (((ℓ : ℝ) + 1) * M))) =
      (fun t w => Real.exp (compSum ℓ (fun m w' => -R m w' / M) (fun s w' => -(c * q s w') / M)
        t w / ((ℓ : ℝ) + 1))) := by
    funext t w
    rw [residue_class_lower_compSum_div ℓ (fun m w' => -R m w') (fun s w' => -(c * q s w')) M t w,
      div_div, mul_comm M]
  rw [hfun]
  exact key

/-- **[FC-RES-LOW]** in the form requested by the parallel proving plan: the frozen statement of
`residue_class_lower`, under the frozen statement of [FC-COMP] `residue_comp_ineq` as an explicit
hypothesis (same type as `residue_class_lower_of`). Source (static.md (Y1)): "using
`E[exp(cE[X|𝓕]-X)|𝓕] ≤ 1` for `0≤X≤1`, `c≤1-e^{-1}`". -/
theorem residue_class_lower_proof
    (h_residue_comp_ineq : ∀ (ℓ : ℕ) (X A : Fn d),
      (∀ s (w : Word d s), condE (fun m w' => Real.exp (X m w')) ℓ s w ≤ Real.exp (A s w)) →
        ∀ N : ℕ, nomE (fun t w => Real.exp (compSum ℓ X A t w / ((ℓ : ℝ) + 1))) N ≤ 1)
    (hd : 2 ≤ d) (ℓ : ℕ) {M : ℝ} (hM : 0 < M) (R q : Fn d)
    (hR0 : ∀ m (w : Word d m), 0 ≤ R m w) (hRM : ∀ m (w : Word d m), R m w ≤ M)
    (hq0 : ∀ s (w : Word d s), 0 ≤ q s w) (hq : ∀ s (w : Word d s), q s w ≤ condE R ℓ s w)
    {c : ℝ} (hc : c ≤ 1 - Real.exp (-1)) (N : ℕ) :
    nomE (fun t w => Real.exp (compSum ℓ (fun m w' => -R m w') (fun s w' => -(c * q s w')) t w /
      (((ℓ : ℝ) + 1) * M))) N ≤ 1 :=
  residue_class_lower_of h_residue_comp_ineq hd ℓ hM R q hR0 hRM hq0 hq hc N

end forecast

end SCGreen
end CritFPTAS
