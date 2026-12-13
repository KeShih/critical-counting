import CriticalCounting.HardCore.Gram.Empirical
import CriticalCounting.HardCore.Product.Normalize

/-!
# Empirical piece measures matching the Gram matrix, and their merge

Paper, §2, "Finite measures instead of a semidefinite program":

> "Split by the live-slot pattern `b`. … On each piece list all current base tests, all next base
> tests pulled to live slots, and their formal pair products. For `S = 1 + (h+1) log(n+2) + L`
> and any prescribed `A > 0` we can produce finite positive subprobabilities `ν_{t,b}` on actual
> records, matching the Gram of this list under `µ_{t,b}` entrywise within `e^{−AS}` … we can
> compute the mean of the vector `Φ` of all Gram entries on a single record, set to zero off the
> piece … Retain each chosen record in the piece with mass `1/M`, dropping zeros outside it. This
> constructs the claimed measure without conditioning on a possibly rare live event."
> ("From Gram matching to a nonlinear identity": "Put `ν_t = Σ_b ν_{t,b}`.")

## Definitions

* `pieceVec χ ψ ω (a, a') = χ(ω) ψ_a(ω) ψ_{a'}(ω)`: the vector `Φ` of all Gram entries of the list
  `ψ` on one record, set to zero off the piece `χ` (`χ` an indicator, or any weight in `[0, 1]`).
* `pieceMeas … χ ψ orc M`: the greedy records (`recSeq`, `Empirical.lean`) for `Φ = pieceVec χ ψ`,
  retained in the piece with mass `1/M` (`empMeas · χ`).
* `mergedMeas`: the pieces `b : π` merged by `Product.guardedMerge` (sum over the pieces, divided
  by the known slack `1 + |π| ε`).

## Main results

* `pieceMeas_spec`: `ν_b ≥ 0` and `|gram (w χ_b) ψ a a' − gram ν_b ψ a a'| ≤ gramErr D M n η`
  (`D = |ι|²`), from `recSeq_spec`.
* `mergedMeas_spec` (**the finite measure of §2**): if the true law is `µ = Σ_b w χ_b` with mass
  `≤ 1`, the list `ψ` is bounded by one and contains the constant `1`, and each piece oracle is
  `η`-accurate, then the merged measure is nonnegative, has mass `≤ 1`, and matches the Gram matrix
  of `ψ` under `µ` entrywise within `2 |π| gramErr D M n η` (`Product.guardedMerge_correct`).

## Deviations

* The paper's pieces are subprobabilities `µ_{t,b}` on piece-specific record spaces; here all
  pieces live on one record space with a common probability law `w` (the full record law, live or
  not) and piece indicators `χ_b`, so `µ_{t,b} = w χ_b`.
* The paper's tolerance `e^{−AS}` is the explicit `2 |π| gramErr D M n η`; choosing `M` and `η` is
  left to the caller (`gramErr ≤ √((4D + 2)/M)` once `innerErr ≤ 1`).
* The merged measure is normalized by `1 + |π| ε` (`guardedMerge`) so that its mass is `≤ 1`; the
  paper's `ν_t = Σ_b ν_{t,b}` has mass `≤ µ_t(Ω) + O(εG)` (see `Product/Normalize.lean`).
-/

noncomputable section

open Finset

set_option linter.unusedSectionVars false

namespace CriticalCounting.Gram

variable {Ω β ι : Type*} [Fintype Ω] [DecidableEq Ω] [DecidableEq β] [Fintype ι]

/-- The vector of all Gram entries of the list `ψ` on one record, set to zero off the piece. -/
def pieceVec (χ : Ω → ℝ) (ψ : ι → Ω → ℝ) (ω : Ω) (ab : ι × ι) : ℝ :=
  χ ω * (ψ ab.1 ω * ψ ab.2 ω)

lemma abs_pieceVec_le {χ : Ω → ℝ} {ψ : ι → Ω → ℝ} (hχ : ∀ ω, 0 ≤ χ ω ∧ χ ω ≤ 1)
    (hψ : ∀ a ω, |ψ a ω| ≤ 1) (ω : Ω) (ab : ι × ι) : |pieceVec χ ψ ω ab| ≤ 1 := by
  unfold pieceVec
  rw [abs_mul, abs_mul, abs_of_nonneg (hχ ω).1]
  have h1 : |ψ ab.1 ω| * |ψ ab.2 ω| ≤ 1 :=
    (mul_le_mul (hψ ab.1 ω) (hψ ab.2 ω) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  calc χ ω * (|ψ ab.1 ω| * |ψ ab.2 ω|) ≤ 1 * 1 :=
        mul_le_mul (hχ ω).2 h1 (by positivity) zero_le_one
    _ = 1 := one_mul 1

lemma gram_piece_eq (w χ : Ω → ℝ) (ψ : ι → Ω → ℝ) (a a' : ι) :
    gram (fun ω => w ω * χ ω) ψ a a' = ∑ ω, w ω * pieceVec χ ψ ω (a, a') := by
  unfold gram pieceVec
  refine Finset.sum_congr rfl fun ω _ => ?_
  ring

variable [Nonempty β] [Nonempty Ω]

/-- The piece measure: the greedy records for `Φ = pieceVec χ ψ`, retained in the piece with mass
`1/M`. -/
def pieceMeas (key : ℕ → Ω → β) (n : ℕ) (w : Ω → ℝ) (χ : Ω → ℝ) (ψ : ι → Ω → ℝ)
    (orc : List β → ι × ι → ℝ) (M : ℕ) (ω : Ω) : ℝ :=
  empMeas (recSeq key n w (pieceVec χ ψ) orc) M ω * χ ω

variable {key : ℕ → Ω → β} {n : ℕ} {w : Ω → ℝ}

/-- **One piece.** The piece measure is nonnegative and matches the Gram matrix of `ψ` under the
piece law `w χ` entrywise within `gramErr`. -/
theorem pieceMeas_spec (hw0 : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) {χ : Ω → ℝ}
    (hχ : ∀ ω, 0 ≤ χ ω ∧ χ ω ≤ 1) {ψ : ι → Ω → ℝ} (hψ : ∀ a ω, |ψ a ω| ≤ 1)
    (hsep : ∀ ω ω', 0 < w ω → 0 < w ω' → (∀ i < n, key i ω = key i ω') → ω = ω')
    {orc : List β → ι × ι → ℝ} {η : ℝ} (hη : 0 ≤ η)
    (horc : OracleAccurate key w (pieceVec χ ψ) n orc η) {M : ℕ} (hM : 1 ≤ M) :
    (∀ ω, 0 ≤ pieceMeas key n w χ ψ orc M ω) ∧
    ∀ a a', |gram (fun ω => w ω * χ ω) ψ a a' - gram (pieceMeas key n w χ ψ orc M) ψ a a'|
      ≤ gramErr (Fintype.card (ι × ι)) M n η := by
  refine ⟨fun ω => mul_nonneg (empMeas_nonneg _ _ _) (hχ ω).1, fun a a' => ?_⟩
  have h := (recSeq_spec hw0 hw1 (abs_pieceVec_le hχ hψ) hsep hη horc hM).2 (a, a')
  have hemp : gram (pieceMeas key n w χ ψ orc M) ψ a a'
      = (M : ℝ)⁻¹ * ∑ i ∈ range M, pieceVec χ ψ (recSeq key n w (pieceVec χ ψ) orc i) (a, a') := by
    rw [← sum_empMeas_mul (recSeq key n w (pieceVec χ ψ) orc) M
      (fun ω => pieceVec χ ψ ω (a, a'))]
    unfold gram pieceMeas pieceVec
    refine Finset.sum_congr rfl fun ω _ => ?_
    ring
  rw [gram_piece_eq, hemp, abs_sub_comm]
  exact h

/-- The merged measure of the pieces `b : π`. -/
def mergedMeas {π : Type*} [Fintype π] (key : ℕ → Ω → β) (n : ℕ) (w : Ω → ℝ)
    (χ : π → Ω → ℝ) (ψ : ι → Ω → ℝ) (orc : π → List β → ι × ι → ℝ) (M : ℕ) (η : ℝ) :
    Ω → ℝ :=
  Product.guardedMerge (fun b => pieceMeas key n w (χ b) ψ (orc b) M)
    (gramErr (Fintype.card (ι × ι)) M n η)

/-- **The finite measure of §2** (generic form). If the true law is `µ = Σ_b w χ_b` with mass
`≤ 1`, the list `ψ` is bounded by one and contains the constant `1`, and every piece oracle is
`η`-accurate, then the merged measure is nonnegative, has mass `≤ 1`, and matches the Gram
matrix of `ψ` under `µ` entrywise within `2 |π| gramErr D M n η`, `D = |ι|²`. -/
theorem mergedMeas_spec {π : Type*} [Fintype π] (hw0 : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1)
    {χ : π → Ω → ℝ} (hχ : ∀ b ω, 0 ≤ χ b ω ∧ χ b ω ≤ 1)
    {μ : Ω → ℝ} (hμ : ∀ ω, μ ω = ∑ b, w ω * χ b ω) (hμ1 : ∑ ω, μ ω ≤ 1)
    {ψ : ι → Ω → ℝ} (hψ : ∀ a ω, |ψ a ω| ≤ 1) (u : ι) (hu : ∀ ω, ψ u ω = 1)
    (hsep : ∀ ω ω', 0 < w ω → 0 < w ω' → (∀ i < n, key i ω = key i ω') → ω = ω')
    {orc : π → List β → ι × ι → ℝ} {η : ℝ} (hη : 0 ≤ η)
    (horc : ∀ b, OracleAccurate key w (pieceVec (χ b) ψ) n (orc b) η) {M : ℕ} (hM : 1 ≤ M) :
    (∀ ω, 0 ≤ mergedMeas key n w χ ψ orc M η ω) ∧
    (∑ ω, mergedMeas key n w χ ψ orc M η ω ≤ 1) ∧
    ∀ a a', |gram μ ψ a a' - gram (mergedMeas key n w χ ψ orc M η) ψ a a'|
      ≤ 2 * (Fintype.card π * gramErr (Fintype.card (ι × ι)) M n η) := by
  have hμeq : μ = fun ω => ∑ b, (fun b ω => w ω * χ b ω) b ω := funext hμ
  have hpieces := fun b => pieceMeas_spec hw0 hw1 (hχ b) hψ hsep hη (horc b) hM
  have h := Product.guardedMerge_correct (fun b ω => w ω * χ b ω)
    (fun b => pieceMeas key n w (χ b) ψ (orc b) M) ψ
    (fun b ω => mul_nonneg (hw0 ω) (hχ b ω).1) (fun b => (hpieces b).1)
    (by rw [← hμeq]; exact hμ1) hψ u hu (gramErr_nonneg _ _ _ _) (fun b => (hpieces b).2)
  rw [← hμeq] at h
  exact h

end CriticalCounting.Gram
