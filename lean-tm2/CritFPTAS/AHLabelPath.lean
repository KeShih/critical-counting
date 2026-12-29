import CritFPTAS.AHProduct
import CritFPTAS.AHReqTable

/-!
# Labelled tables and the pathwise layer (statement review of FT-4/5/6, item 2, option (b))

Design: `formalization/reports/APPROXHYP-design.md` §6.5.1, item 2.

The request table is `reqTable = (reqLabeled P B Q).toPublic` (`AHReqTable.lean`), and the
pathwise layer of `AHProduct.lean` (`PathFn`, `IsPathReading`, `InPathGauge`, `Counter`) sees only
the **address-level** draws of `𝔏.toPublic`.  `decode` is not injective (separators and missing
ports are not recorded), so a factor that depends on the drawn request **strings** is not a
function of the address-level path.  Since `E[XY ∣ addr] ≠ E[X ∣ addr] E[Y ∣ addr]`, such factors
must be multiplied **at the label level** (tensor first) and only then averaged over the labels
given the addresses (`condMats`).

This file records the two facts used for that pattern (proved helpers, not frozen):

* `isPathReading_condMats` — the address-level path value `⟪v, jointProd (condMats 𝔏 M) D u⟫` of a
  labelled reading is a real path reading of `𝔏.toPublic` (so it can be multiplied pathwise with
  address-level factors and counters by R1/R6), and its draw average is `⟪v, labeledAgg P 𝔏 u M⟫`;
* `LabeledMats.tensor`, `norm_labeledMats_tensor_le`, `isTableReading_of_labeled_tensor` — the
  label-level tensor of two labelled readings has contraction matrices, so the label-level product
  (the `B^q z^q` compensation, the auxiliary-degree shift by `q`, a string-dependent hit predicate
  built into one `LabeledMats`) is a reading of `𝔏.toPublic`.

A full labelled pathwise layer (path functions of the label draws, with a bridge to the
address-level layer) is left as a follow-up node (design §6.5.1).
-/

namespace CritFPTAS.AH

open Finset
open scoped InnerProductSpace RealInnerProductSpace TensorProduct

variable {V : Type*} [DecidableEq V] {d : ℕ}

/-- **The address-level path value of a labelled reading is a path reading of the pushforward**,
and its draw average is the labelled aggregate (`drawAvg_eq`, `tableAgg_condMats`). -/
theorem isPathReading_condMats (P : DirectedProblem V d) (𝔏 : LabeledTable V d) {E : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (u v : E) (M : LabeledMats 𝔏 E)
    (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) (hM : ∀ t p c ℓ x o, ‖M t p c ℓ x o‖ ≤ 1) :
    IsPathReading ℝ P 𝔏.toPublic
        (fun t w D => ⟪v, jointProd P 𝔏.toPublic (condMats 𝔏 M) t w D u⟫_ℝ) ∧
      ∀ t (w : Word d t), pathAvg P 𝔏.toPublic
          (fun t w D => ⟪v, jointProd P 𝔏.toPublic (condMats 𝔏 M) t w D u⟫_ℝ) t w =
        ⟪v, labeledAgg P 𝔏 u M t w⟫_ℝ := by
  refine ⟨⟨E, inferInstance, inferInstance, u, v, condMats 𝔏 M, hu, hv,
    fun t p c ℓ o => norm_sum_condW_le 𝔏 t p c ℓ _ _ fun x => hM t p c ℓ x o,
    fun t w D => rfl⟩, fun t w => ?_⟩
  rw [← tableAgg_condMats, ← drawAvg_eq]
  unfold pathAvg drawAvg
  simp only [smul_eq_mul]

/-- The **label-level tensor** of two labelled matrix families. -/
noncomputable def LabeledMats.tensor {𝔏 : LabeledTable V d} {E₁ E₂ : Type}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [NormedAddCommGroup E₂]
    [InnerProductSpace ℝ E₂] (M₁ : LabeledMats 𝔏 E₁) (M₂ : LabeledMats 𝔏 E₂) :
    LabeledMats 𝔏 (E₁ ⊗[ℝ] E₂) :=
  fun t p c ℓ x o => TensorProduct.mapL (M₁ t p c ℓ x o) (M₂ t p c ℓ x o)

omit [DecidableEq V] in
/-- The label-level tensor of contractions is a contraction (`TensorProduct.norm_mapL_le`). -/
theorem norm_labeledMats_tensor_le {𝔏 : LabeledTable V d} {E₁ E₂ : Type}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [NormedAddCommGroup E₂]
    [InnerProductSpace ℝ E₂] {M₁ : LabeledMats 𝔏 E₁} {M₂ : LabeledMats 𝔏 E₂}
    (h₁ : ∀ t p c ℓ x o, ‖M₁ t p c ℓ x o‖ ≤ 1) (h₂ : ∀ t p c ℓ x o, ‖M₂ t p c ℓ x o‖ ≤ 1) :
    ∀ t p c ℓ x o, ‖LabeledMats.tensor M₁ M₂ t p c ℓ x o‖ ≤ 1 := by
  intro t p c ℓ x o
  refine (TensorProduct.norm_mapL_le _ _).trans ?_
  nlinarith [h₁ t p c ℓ x o, h₂ t p c ℓ x o, norm_nonneg (M₁ t p c ℓ x o),
    norm_nonneg (M₂ t p c ℓ x o)]

/-- **Tensor first, then condition on the addresses**: the label-level product of two labelled
readings (matrices `LabeledMats.tensor M₁ M₂`, endpoints `u₁ ⊗ₜ u₂`, `v₁ ⊗ₜ v₂`) is a reading of
the pushforward `𝔏.toPublic`. -/
theorem isTableReading_of_labeled_tensor (P : DirectedProblem V d) (𝔏 : LabeledTable V d)
    {E₁ E₂ : Type} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [NormedAddCommGroup E₂]
    [InnerProductSpace ℝ E₂] (u₁ v₁ : E₁) (u₂ v₂ : E₂) (M₁ : LabeledMats 𝔏 E₁)
    (M₂ : LabeledMats 𝔏 E₂) (hu₁ : ‖u₁‖ ≤ 1) (hv₁ : ‖v₁‖ ≤ 1) (hu₂ : ‖u₂‖ ≤ 1) (hv₂ : ‖v₂‖ ≤ 1)
    (h₁ : ∀ t p c ℓ x o, ‖M₁ t p c ℓ x o‖ ≤ 1) (h₂ : ∀ t p c ℓ x o, ‖M₂ t p c ℓ x o‖ ≤ 1) :
    IsTableReading P 𝔏.toPublic
      (fun t w => ⟪v₁ ⊗ₜ v₂, labeledAgg P 𝔏 (u₁ ⊗ₜ u₂) (LabeledMats.tensor M₁ M₂) t w⟫_ℝ) := by
  refine isTableReading_of_labeled P 𝔏 _ _ _ ?_ ?_ (norm_labeledMats_tensor_le h₁ h₂)
  · rw [TensorProduct.norm_tmul]
    nlinarith [norm_nonneg u₁, norm_nonneg u₂]
  · rw [TensorProduct.norm_tmul]
    nlinarith [norm_nonneg v₁, norm_nonneg v₂]

end CritFPTAS.AH
