import CritFPTAS.SCPathCountStmts
import CritFPTAS.SCPathCountBasic

/-!
# PATHCOUNT-N1, node [N1DA] `n1_det_a`: proof from [N1CA] and [N1LA]

Design report: `formalization/reports/SCTRANSPORT-design.md` §14 (parallel round 1). Source:
`proof/levels.md` (N1): "`Σ_{ij} T_{ij,l} ≤ C(1+l)² Z(P)`".

The frozen statement is `N1DAStmt d` (`SCPathCountStmts.lean`, sha256 `301f4dcf…`), equal by `rfl`
to `type_of% (@n1_det_a d hd)` of `SCPathCountNodes.lean:64` (sha256 `80ab0201…`). The two
hypotheses are the frozen statements `N1CAStmt d` ([N1CA] `n1_core_len`) and `N1LAStmt d`
([N1LA] `n1_leaf_len`), the node's `may_assume` list.

Derivation (the review's fix C1 of report §13.1):
* for `l' ≤ n + 2`: `Σ_j Σ_{1 ≤ s ≤ l'} L_{j,s} ≤ (1+l')² · lCharge` (`sum_Lfail_le`), because
  `1 ≤ (1+l')²(1+s)^{-2}` for `s ≤ l'` and `Icc 1 l' ⊆ Icc 1 (n+2)` (`Lfail_nonneg`);
* `Σ_j (L_{j,1} + L_{j,2}) ≤ 9 · lCharge` (`sum_L12_le`, the case `l' = 2`);
* for `l' ≤ l + 2`, `(1+l')² ≤ 9(1+l)²`, so [N1CA] gives `corePairLen l' ≤ 9 C₁ (1+l)² lCharge`;
* `Icc (l-2) (l+2)` has at most 5 elements; [N1LA] then gives the bound with
  `C = 9C₁ + 9C₂ + 45C₁C₂ + C₂`.

This module is sorry-free. AI work, not human-reviewed.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS
namespace SCPathCount

open Finset Walks SCTransport

namespace N1DAAux

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}

/-- `Σ_j Σ_{1 ≤ s ≤ l'} L_{j,s} ≤ (1+l')² Σ_j Σ_{1 ≤ s ≤ n+2} (1+s)^{-2} L_{j,s}` for
`l' ≤ n + 2`. -/
lemma sum_Lfail_le (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (P : List V) {l' : ℕ}
    (hl' : l' ≤ Fintype.card V + 2) :
    ∑ j ∈ range P.length, ∑ s ∈ Icc 1 l', Lfail G d (prefixAt P j) s ≤
      ((1 : ℝ) + l') ^ 2 * lCharge G d P := by
  unfold lCharge
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [Finset.mul_sum]
  calc ∑ s ∈ Icc 1 l', Lfail G d (prefixAt P j) s
      ≤ ∑ s ∈ Icc 1 l', ((1 : ℝ) + l') ^ 2 *
          ((((1 : ℝ) + s) ^ 2)⁻¹ * Lfail G d (prefixAt P j) s) := by
        refine Finset.sum_le_sum fun s hs => ?_
        have hs' := Finset.mem_Icc.1 hs
        have hL := Lfail_nonneg hd hdeg (prefixAt P j) s
        have h1 : (0 : ℝ) < ((1 : ℝ) + s) ^ 2 := by positivity
        have hsl : (s : ℝ) ≤ l' := by exact_mod_cast hs'.2
        have h2 : ((1 : ℝ) + s) ^ 2 ≤ ((1 : ℝ) + l') ^ 2 :=
          pow_le_pow_left₀ (by positivity) (by linarith) 2
        have h3 : (1 : ℝ) ≤ ((1 : ℝ) + l') ^ 2 * (((1 : ℝ) + s) ^ 2)⁻¹ := by
          rw [le_mul_inv_iff₀ h1, one_mul]
          exact h2
        rw [← mul_assoc]
        calc Lfail G d (prefixAt P j) s = 1 * Lfail G d (prefixAt P j) s := (one_mul _).symm
          _ ≤ _ := mul_le_mul_of_nonneg_right h3 hL
    _ ≤ ∑ s ∈ Icc 1 (Fintype.card V + 2), ((1 : ℝ) + l') ^ 2 *
          ((((1 : ℝ) + s) ^ 2)⁻¹ * Lfail G d (prefixAt P j) s) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
        · intro s hs
          simp only [Finset.mem_Icc] at hs ⊢
          omega
        · intro s _ _
          exact mul_nonneg (by positivity)
            (mul_nonneg (by positivity) (Lfail_nonneg hd hdeg (prefixAt P j) s))

/-- `Σ_j (L_{j,1} + L_{j,2}) ≤ 9 Σ_j Σ_{1 ≤ s ≤ n+2} (1+s)^{-2} L_{j,s}`. -/
lemma sum_L12_le (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (P : List V) :
    ∑ j ∈ range P.length, (Lfail G d (prefixAt P j) 1 + Lfail G d (prefixAt P j) 2) ≤
      9 * lCharge G d P := by
  have h := sum_Lfail_le hd hdeg P (l' := 2) (by omega)
  have hI : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
  simp only [hI, Finset.sum_pair (show (1 : ℕ) ≠ 2 by omega)] at h
  norm_num at h
  exact h

end N1DAAux

open N1DAAux

/-- **[N1DA] (N1), first bound, pathwise**, proved from the frozen statements of [N1CA]
`n1_core_len` and [N1LA] `n1_leaf_len` (the node's `may_assume` list, report §14). -/
theorem n1_det_a_proof {d : ℕ} (hd : 2 ≤ d) (h_n1_core_len : N1CAStmt d)
    (h_n1_leaf_len : N1LAStmt d) : N1DAStmt d := by
  obtain ⟨C1, hC1, h1⟩ := h_n1_core_len
  obtain ⟨C2, hC2, h2⟩ := h_n1_leaf_len
  refine ⟨9 * C1 + 9 * C2 + 45 * C1 * C2 + C2, by positivity, ?_⟩
  intro V _ _ G _ hdeg P hP l hl
  have hd1 : 1 ≤ d := by omega
  have hΛ : 0 ≤ lCharge G d P := lCharge_nonneg hd1 hdeg P
  have hD : 0 ≤ ∑ x ∈ P.toFinset, cycleSum G d x :=
    Finset.sum_nonneg fun x _ => SCPos0.cycleSum_nonneg G d x
  have hl0 : (0 : ℝ) ≤ l := by positivity
  have hq : (1 : ℝ) ≤ (1 + (l : ℝ)) ^ 2 := by nlinarith
  -- core pairs at lengths `l' ≤ l + 2`
  have hcore : ∀ l' : ℕ, l' ≤ l + 2 →
      corePairLen G d P l' ≤ C1 * (9 * (1 + (l : ℝ)) ^ 2 * lCharge G d P) := by
    intro l' hl'
    have hsl : (l' : ℝ) ≤ l + 2 := by exact_mod_cast hl'
    have hl'0 : (0 : ℝ) ≤ l' := by positivity
    have h9 : ((1 : ℝ) + l') ^ 2 ≤ 9 * (1 + (l : ℝ)) ^ 2 := by nlinarith
    calc corePairLen G d P l'
        ≤ C1 * ∑ j ∈ range P.length, ∑ s ∈ Icc 1 l', Lfail G d (prefixAt P j) s :=
          h1 V G hdeg P hP l'
      _ ≤ C1 * (((1 : ℝ) + l') ^ 2 * lCharge G d P) :=
          mul_le_mul_of_nonneg_left (sum_Lfail_le hd1 hdeg P (by omega)) hC1
      _ ≤ C1 * (9 * (1 + (l : ℝ)) ^ 2 * lCharge G d P) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h9 hΛ) hC1
  -- the five core lengths `l' ∈ [l-2, l+2]`
  have hsum : ∑ l' ∈ Icc (l - 2) (l + 2), corePairLen G d P l' ≤
      5 * (C1 * (9 * (1 + (l : ℝ)) ^ 2 * lCharge G d P)) := by
    have hK : 0 ≤ C1 * (9 * (1 + (l : ℝ)) ^ 2 * lCharge G d P) := by positivity
    calc ∑ l' ∈ Icc (l - 2) (l + 2), corePairLen G d P l'
        ≤ ∑ _l' ∈ Icc (l - 2) (l + 2), C1 * (9 * (1 + (l : ℝ)) ^ 2 * lCharge G d P) :=
          Finset.sum_le_sum fun l' hl' => hcore l' (Finset.mem_Icc.1 hl').2
      _ = ((Icc (l - 2) (l + 2)).card : ℝ) * (C1 * (9 * (1 + (l : ℝ)) ^ 2 * lCharge G d P)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 5 * (C1 * (9 * (1 + (l : ℝ)) ^ 2 * lCharge G d P)) := by
          refine mul_le_mul_of_nonneg_right ?_ hK
          have hc : (Icc (l - 2) (l + 2)).card ≤ 5 := by
            rw [Nat.card_Icc]
            omega
          exact_mod_cast hc
  have hL12 := sum_L12_le hd1 hdeg P
  have hcl := hcore l (by omega)
  have hmain := h2 V G hdeg P hP l
  have hinner := mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add hL12 hsum) (le_refl (∑ x ∈ P.toFinset, cycleSum G d x))) hC2
  -- collect the terms against `q · K`, `q = (1+l)² ≥ 1`, `K = 1 + lCharge + Σ_P D`
  set q : ℝ := (1 + (l : ℝ)) ^ 2 with hq_def
  set Λ : ℝ := lCharge G d P with hΛ_def
  set D : ℝ := ∑ x ∈ P.toFinset, cycleSum G d x with hD_def
  have hK1 : Λ ≤ 1 + Λ + D := by linarith
  have hK2 : D ≤ 1 + Λ + D := by linarith
  have hK0 : 0 ≤ 1 + Λ + D := by linarith
  have hqK : 1 + Λ + D ≤ q * (1 + Λ + D) := by nlinarith
  have t1 : 9 * C1 * q * Λ ≤ 9 * C1 * q * (1 + Λ + D) :=
    mul_le_mul_of_nonneg_left hK1 (by positivity)
  have t2 : 9 * C2 * Λ ≤ 9 * C2 * (q * (1 + Λ + D)) :=
    mul_le_mul_of_nonneg_left (hK1.trans hqK) (by positivity)
  have t3 : 45 * C1 * C2 * q * Λ ≤ 45 * C1 * C2 * q * (1 + Λ + D) :=
    mul_le_mul_of_nonneg_left hK1 (by positivity)
  have t4 : C2 * D ≤ C2 * (q * (1 + Λ + D)) :=
    mul_le_mul_of_nonneg_left (hK2.trans hqK) hC2
  calc pairLen G d P l
      ≤ C1 * (9 * q * Λ) + C2 * (9 * Λ + 5 * (C1 * (9 * q * Λ)) + D) := by linarith
    _ ≤ (9 * C1 + 9 * C2 + 45 * C1 * C2 + C2) * q * (1 + Λ + D) := by
        linarith

end SCPathCount
end CritFPTAS

/-! Statement check (report §14, acceptance): `N1DAStmt d` is the frozen statement of
`n1_det_a` (checked by `rfl` against the skeleton in `StmtCheck.lean`; the skeleton is not imported
here, so this file only checks the proof's type). -/
example {d : ℕ} (hd : 2 ≤ d) (h1 : CritFPTAS.SCPathCount.N1CAStmt d)
    (h2 : CritFPTAS.SCPathCount.N1LAStmt d) : CritFPTAS.SCPathCount.N1DAStmt d :=
  CritFPTAS.SCPathCount.n1_det_a_proof hd h1 h2

#print axioms CritFPTAS.SCPathCount.n1_det_a_proof
