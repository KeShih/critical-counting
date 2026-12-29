import CritFPTAS.SCTransportStmts
import CritFPTAS.sngreenFinal
import CritFPTAS.Walks

/-!
# SC-TRANSPORT-A node [SGR] `sop_green`: proof

The statement of `sop_green_proof` is `SGRStmt d` (`SCTransportStmts.lean`), the Prop form of the
frozen node `SCTransport.sop_green` (`SCTransportNodes.lean:176`). Source, transport.md §2: "The
charge property uses `GG_l ≤ C(1+l)G`." Hence `G𝒮h ≤ C·sup Gh`. No `may_assume` hypotheses.
Imports only the sorry-free `SCTransportStmts` (hence `SCTransportDefs`) and root modules.

Proof (`C = 2B`, `B = max(B_d, 0)` with `B_d` the bubble constant of `Walks.green_square_sum`):
* `G G_l ≤ G G_{≤ l} ≤ (l+1) B G` entrywise (`SCPos0.greenLen_le_greenLe`,
  `SCGreen.splice_green_le`);
* so `G 𝒮h = Σ_l (1+l)^{-4} (G G_l) h ≤ B (Σ_l (1+l)^{-3}) · Gh ≤ B · 2 · M`, using
  `0 ≤ Gh(x) ≤ M`;
* `Σ_{l<n} (1+l)^{-3} ≤ 2 − 2/(n+1)` by telescoping (`(1+l)^{-3} ≤ 2/((l+1)(l+2))`).

Reused: `Walks.green_square_sum`, `SCGreen.splice_green_le`, `SCPos0.greenLen_le_greenLe`,
`SCPos0.greenLen_nonneg`, `Walks.greenFn_nonneg`; the sum interchange follows the pattern of
`SCPos0.green_posE_le`.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS
namespace SCTransport

open Finset Walks

/-- Telescoping: `Σ_{l<n} (1+l)^{-4}(l+1) ≤ 2 − 2/(n+1)`. -/
lemma sop_green_coeff_sum (n : ℕ) :
    ∑ l ∈ range n, (((1 : ℝ) + l) ^ 4)⁻¹ * ((l : ℝ) + 1) ≤ 2 - 2 / ((n : ℝ) + 1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have key : (((1 : ℝ) + n) ^ 4)⁻¹ * ((n : ℝ) + 1) ≤
        2 / ((n : ℝ) + 1) - 2 / (((n + 1 : ℕ) : ℝ) + 1) := by
      push_cast
      have h1 : (0 : ℝ) < n + 1 := by linarith
      have h2 : (0 : ℝ) < n + 1 + 1 := by linarith
      have e : (((1 : ℝ) + n) ^ 4)⁻¹ * ((n : ℝ) + 1) = 1 / ((n + 1) ^ 3) := by
        field_simp
        ring
      rw [e, div_sub_div _ _ h1.ne' h2.ne', div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg (n : ℝ), mul_nonneg hn (sq_nonneg (n : ℝ)), mul_nonneg hn hn]
    linarith

/-- **[SGR]** `G𝒮h ≤ C·sup Gh` (transport.md §2: "The charge property uses `GG_l ≤ C(1+l)G`."). -/
theorem sop_green_proof {d : ℕ} (hd : 2 ≤ d) : SGRStmt d := by
  obtain ⟨B₀, hB₀⟩ := Walks.green_square_sum.{0} d hd
  set B : ℝ := max B₀ 0 with hBdef
  have hB0 : 0 ≤ B := le_max_right _ _
  refine ⟨2 * B, by positivity, fun V _ _ G _ hdeg h hh M hM x => ?_⟩
  have hB : ∀ x : V, ∑ y, greenFn G d x y ^ 2 ≤ B := fun x =>
    (hB₀ V G hdeg x).trans (le_max_left _ _)
  -- `G G_l ≤ (l+1) B G` entrywise
  have hsp : ∀ (l : ℕ) (z : V), ∑ y, greenFn G d x y * greenLen G d l y z ≤
      ((l : ℝ) + 1) * B * greenFn G d x z := fun l z =>
    le_trans (Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
      (SCPos0.greenLen_le_greenLe G d l y z) (greenFn_nonneg G d x y))
      (SCGreen.splice_green_le hB l x z)
  have hGh0 : 0 ≤ ∑ z, greenFn G d x z * h z :=
    Finset.sum_nonneg fun z _ => mul_nonneg (greenFn_nonneg G d x z) (hh z)
  have hM0 : 0 ≤ M := hGh0.trans (hM x)
  -- interchange the sums
  have e1 : ∑ y, greenFn G d x y * Sop G d h y =
      ∑ l ∈ range (Fintype.card V), (((1 : ℝ) + l) ^ 4)⁻¹ *
        ∑ z, (∑ y, greenFn G d x y * greenLen G d l y z) * h z := by
    unfold Sop
    calc ∑ y, greenFn G d x y * ∑ l ∈ range (Fintype.card V), (((1 : ℝ) + l) ^ 4)⁻¹ *
          ∑ z, greenLen G d l y z * h z
        = ∑ y, ∑ l ∈ range (Fintype.card V), ∑ z, (((1 : ℝ) + l) ^ 4)⁻¹ *
            (greenFn G d x y * greenLen G d l y z * h z) := by
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun z _ => by ring
      _ = ∑ l ∈ range (Fintype.card V), ∑ z, ∑ y, (((1 : ℝ) + l) ^ 4)⁻¹ *
            (greenFn G d x y * greenLen G d l y z * h z) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun l _ => Finset.sum_comm
      _ = ∑ l ∈ range (Fintype.card V), (((1 : ℝ) + l) ^ 4)⁻¹ *
            ∑ z, (∑ y, greenFn G d x y * greenLen G d l y z) * h z := by
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [← Finset.mul_sum, Finset.sum_mul]
  rw [e1]
  have hl : ∀ l ∈ range (Fintype.card V), (((1 : ℝ) + l) ^ 4)⁻¹ *
        ∑ z, (∑ y, greenFn G d x y * greenLen G d l y z) * h z ≤
      ((((1 : ℝ) + l) ^ 4)⁻¹ * ((l : ℝ) + 1)) * (B * M) := by
    intro l _
    have hc : 0 ≤ (((1 : ℝ) + l) ^ 4)⁻¹ := by positivity
    have step : ∑ z, (∑ y, greenFn G d x y * greenLen G d l y z) * h z ≤
        ((l : ℝ) + 1) * B * ∑ z, greenFn G d x z * h z := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun z _ => ?_
      calc (∑ y, greenFn G d x y * greenLen G d l y z) * h z
          ≤ (((l : ℝ) + 1) * B * greenFn G d x z) * h z :=
            mul_le_mul_of_nonneg_right (hsp l z) (hh z)
        _ = ((l : ℝ) + 1) * B * (greenFn G d x z * h z) := by ring
    have step2 : ((l : ℝ) + 1) * B * ∑ z, greenFn G d x z * h z ≤ ((l : ℝ) + 1) * B * M :=
      mul_le_mul_of_nonneg_left (hM x) (by positivity)
    calc (((1 : ℝ) + l) ^ 4)⁻¹ * ∑ z, (∑ y, greenFn G d x y * greenLen G d l y z) * h z
        ≤ (((1 : ℝ) + l) ^ 4)⁻¹ * (((l : ℝ) + 1) * B * M) :=
          mul_le_mul_of_nonneg_left (step.trans step2) hc
      _ = ((((1 : ℝ) + l) ^ 4)⁻¹ * ((l : ℝ) + 1)) * (B * M) := by ring
  refine (Finset.sum_le_sum hl).trans ?_
  rw [← Finset.sum_mul]
  have hs := sop_green_coeff_sum (Fintype.card V)
  have hpos : 0 ≤ 2 / ((Fintype.card V : ℝ) + 1) := by positivity
  have hBM : 0 ≤ B * M := mul_nonneg hB0 hM0
  nlinarith

/-- Statement check: `SGRStmt d` is the type of the frozen node `sop_green` (checked by `rfl` in
`StmtCheck.lean`; the frozen text is restated here for the farm check). -/
example {d : ℕ} (_hd : 2 ≤ d) : SGRStmt d =
    (∃ C : ℝ, 0 ≤ C ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (∀ v, G.degree v ≤ d + 1) → ∀ (h : V → ℝ), (∀ y, 0 ≤ h y) → ∀ M : ℝ,
          (∀ x, ∑ y, greenFn G d x y * h y ≤ M) →
            ∀ x, ∑ y, greenFn G d x y * Sop G d h y ≤ C * M) := rfl

end SCTransport
end CritFPTAS
