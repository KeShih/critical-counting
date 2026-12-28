import CritFPTAS.SCPathCountStmts
import CritFPTAS.SCPathCountBasic

/-!
# PATHCOUNT-N1, node [N1DB] `n1_det_b`: proof from [N1CB] and [N1LB]

Design report: `formalization/reports/SCTRANSPORT-design.md` §14 (parallel round 1). Source:
`proof/levels.md` (N1): "`Σ_{ij} e^{-ηh(i,j)} T_{ij} ≤ C_η Z(P)`".

The frozen statement is `N1DBStmt d` (`SCPathCountStmts.lean`, sha256 `301f4dcf…`), equal by `rfl`
to `type_of% (@n1_det_b d hd)` of `SCPathCountNodes.lean:101` (sha256 `80ab0201…`). The two
hypotheses are the frozen statements `N1CBStmt d` ([N1CB] `n1_core_disc`) and `N1LBStmt d`
([N1LB] `n1_leaf_disc`), the node's `may_assume` list.

Derivation (for fixed `η > 0`; the constants `C₁` of [N1CB] and `C₂` of [N1LB] are taken at this
`η`, before `V, G, P`):
* `Σ_j (L_{j,1} + L_{j,2}) ≤ 9 · lCharge` (`N1DBAux.sum_L12_le`): the `s = 1, 2` terms of
  `lCharge` carry the weights `1/4, 1/9`, and `1, 2 ∈ Icc 1 (n+2)`; the other terms are
  nonnegative (`Lfail_nonneg`);
* [N1LB]: `pairDisc ≤ (1+C₂)·corePairDisc + C₂(Σ_j(L_{j,1}+L_{j,2}) + Σ_P D)`;
* [N1CB]: `corePairDisc ≤ C₁ · jCharge`;
* so `pairDisc ≤ (1+C₂)C₁·jCharge + 9C₂·lCharge + C₂·Σ_P D ≤ C·(1 + lCharge + jCharge + Σ_P D)`
  with `C = C₁ + C₁C₂ + 10C₂` (`lCharge_nonneg`, `jCharge_nonneg`, `SCPos0.cycleSum_nonneg`).

This module is sorry-free. AI work, not human-reviewed.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS
namespace SCPathCount

open Finset Walks SCTransport

namespace N1DBAux

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}

/-- `Σ_j (L_{j,1} + L_{j,2}) ≤ 9 Σ_j Σ_{1 ≤ s ≤ n+2} (1+s)^{-2} L_{j,s}`: the `s ≤ 2` terms of
`lCharge` (valid since `n + 2 ≥ 2`). -/
lemma sum_L12_le (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (P : List V) :
    ∑ j ∈ range P.length, (Lfail G d (prefixAt P j) 1 + Lfail G d (prefixAt P j) 2) ≤
      9 * lCharge G d P := by
  unfold lCharge
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have hsub : ({1, 2} : Finset ℕ) ⊆ Icc 1 (Fintype.card V + 2) := by
    intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    simp only [Finset.mem_Icc]
    omega
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (f := fun s : ℕ => (((1 : ℝ) + s) ^ 2)⁻¹ * Lfail G d (prefixAt P j) s)
    (fun s _ _ => mul_nonneg (by positivity) (Lfail_nonneg hd hdeg _ s))
  rw [Finset.sum_pair (by norm_num)] at hle
  set R := ∑ s ∈ Icc 1 (Fintype.card V + 2),
    (((1 : ℝ) + s) ^ 2)⁻¹ * Lfail G d (prefixAt P j) s with hR
  have h1 := Lfail_nonneg hd hdeg (prefixAt P j) 1
  have h2 := Lfail_nonneg hd hdeg (prefixAt P j) 2
  have e1 : (((1 : ℝ) + ((1 : ℕ) : ℝ)) ^ 2)⁻¹ = 1 / 4 := by norm_num
  have e2 : (((1 : ℝ) + ((2 : ℕ) : ℝ)) ^ 2)⁻¹ = 1 / 9 := by norm_num
  rw [e1, e2] at hle
  linarith

end N1DBAux

open N1DBAux

/-- **[N1DB] (N1), second bound, pathwise**, proved from the frozen statements of [N1CB]
`n1_core_disc` and [N1LB] `n1_leaf_disc` (the node's `may_assume` list, report §14). -/
theorem n1_det_b_proof {d : ℕ} (hd : 2 ≤ d) (h_n1_core_disc : N1CBStmt d)
    (h_n1_leaf_disc : N1LBStmt d) : N1DBStmt d := by
  intro η hη
  obtain ⟨C1, hC1, h1⟩ := h_n1_core_disc η hη
  obtain ⟨C2, hC2, h2⟩ := h_n1_leaf_disc η hη
  refine ⟨C1 + C1 * C2 + 10 * C2, by positivity, ?_⟩
  intro V _ _ G _ hdeg P hP
  have hd1 : 1 ≤ d := by omega
  have hcore := h1 V G hdeg P hP
  have hleaf := h2 V G hdeg P hP
  have hL12 := sum_L12_le hd1 hdeg P
  have hΛ0 : 0 ≤ lCharge G d P := lCharge_nonneg hd1 hdeg P
  have hJ0 : 0 ≤ jCharge G d η P := jCharge_nonneg η P
  have hD0 : 0 ≤ ∑ x ∈ P.toFinset, cycleSum G d x :=
    Finset.sum_nonneg fun x _ => SCPos0.cycleSum_nonneg G d x
  set Λ : ℝ := lCharge G d P with hΛ_def
  set J : ℝ := jCharge G d η P with hJ_def
  set D : ℝ := ∑ x ∈ P.toFinset, cycleSum G d x with hD_def
  set L12 : ℝ := ∑ j ∈ range P.length,
    (Lfail G d (prefixAt P j) 1 + Lfail G d (prefixAt P j) 2) with hL12_def
  set K : ℝ := corePairDisc G d η P with hK_def
  have e1 : C2 * L12 ≤ C2 * (9 * Λ) := mul_le_mul_of_nonneg_left hL12 hC2
  have e2 : (1 + C2) * K ≤ (1 + C2) * (C1 * J) :=
    mul_le_mul_of_nonneg_left hcore (by linarith)
  have hmid : pairDisc G d η P ≤ (1 + C2) * (C1 * J) + C2 * (9 * Λ) + C2 * D := by
    nlinarith
  have f1 : 0 ≤ C1 + C1 * C2 + 10 * C2 := by positivity
  have f2 : 0 ≤ (C1 + C1 * C2 + C2) * Λ := by positivity
  have f3 : 0 ≤ (10 * C2) * J := by positivity
  have f4 : 0 ≤ (C1 + C1 * C2 + 9 * C2) * D := by positivity
  calc pairDisc G d η P ≤ (1 + C2) * (C1 * J) + C2 * (9 * Λ) + C2 * D := hmid
    _ ≤ (C1 + C1 * C2 + 10 * C2) * (1 + Λ + J + D) := by nlinarith

end SCPathCount
end CritFPTAS

/-! Statement check (report §14, acceptance): `N1DBStmt d` is the frozen statement of
`n1_det_b` (checked by `rfl` against the skeleton in a separate check file; the skeleton is not
imported here, so this file only checks the proof's type). -/
example {d : ℕ} (hd : 2 ≤ d) (h1 : CritFPTAS.SCPathCount.N1CBStmt d)
    (h2 : CritFPTAS.SCPathCount.N1LBStmt d) : CritFPTAS.SCPathCount.N1DBStmt d :=
  CritFPTAS.SCPathCount.n1_det_b_proof hd h1 h2

#print axioms CritFPTAS.SCPathCount.n1_det_b_proof
