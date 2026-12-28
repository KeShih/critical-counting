import CritFPTAS.SCClkRowsDefsStmt
import CritFPTAS.sngreenFinal

/-!
# scclkrows node `gPs_le` ([GPS]): proof (sorry-free)

Frozen statement: `SCClkRowsNodes.lean:353` (`CritFPTAS.SCClkRows.N.gPs_le`, v1, unchanged from
round 0); signature copied verbatim from `frozen/scclkrows/plan/PlanSigs.lean` (node-file
convention, design report §11.2); proposition form `GPsStmt` (`SCClkRowsDefsStmt.lean`).
`may_assume`: none.

Source (clocks.md §3): "Now `G P_s ≤ C G`"; by the splice `G G_{≤h} ≤ C(h+1) G` (clocks.md line 14).

## Proof (constant `3 C_splice`)

Write `s = 2^k ≥ 1`, so `P_s = G_{[s/2, 2s)}/s`.
* `G_{[a,b)} ≤ G_{≤b}` entrywise (`gPs_le_greenIco_le`: both are sums of `d^{-|p|}` over simple
  paths, the first over `a ≤ |p| < b`, the second over `|p| ≤ b`).
* `G = G_{≤|V|}` (`SCGreen.greenLe_of_card_le`) and the splice with cutoffs
  (`SCGreen.splice_bound`, root, `sngreenFinal`):
  `Σ_y G_{≤|V|}(x,y) G_{≤2s}(y,z) ≤ C (min(|V|,2s)+1) G_{≤|V|+2s}(x,z) = C (min(|V|,2s)+1) G(x,z)`.
* `(min(|V|,2s)+1)/s ≤ (2s+1)/s ≤ 3` for `s ≥ 1`.

Reused: `SCGreen.splice_bound` (sngreenFinal, root), `SCGreen.greenLe_of_card_le`,
`SCGreen.greenLe_nonneg` (SCGreenDefs, root), `Walks.greenFn_nonneg` (WalksDefs, root); the proof
of `gPs_le_greenIco_le` is adapted from `SCTransport.SPLAux.greenLe_eq_sum_greenLen`
(`SCTransportN_sop_splice.lean`) and `SCPos0.sum_greenLen` (`SCPos0.lean`), neither of which is in
the root build (so they are not imported).
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace CritFPTAS
namespace SCClkRows
namespace NP

open Finset SimpleGraph

section gps

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)

/-- `G_{[a,b)} ≤ G_{≤b}` entrywise: both are sums of `d^{-|p|}` over simple paths `x → y`, the
first over `a ≤ |p| < b`, the second over `|p| ≤ b`. -/
theorem gPs_le_greenIco_le (a b : ℕ) (x y : V) :
    greenIco G d a b x y ≤ SCGreen.greenLe G d b x y := by
  unfold greenIco SCGreen.greenLe Walks.greenLen
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun p _ => ?_
  rw [Finset.sum_ite_eq (Ico a b) p.1.length]
  have hw : 0 ≤ ((d : ℝ)⁻¹) ^ p.1.length := pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) _
  by_cases h1 : p.1.length ∈ Ico a b
  · rw [if_pos h1, if_pos (le_of_lt (Finset.mem_Ico.1 h1).2)]
  · rw [if_neg h1]
    split_ifs <;> linarith

/-- The main estimate for one graph, given the splice bound with constant `C`. -/
theorem gPs_le_main {C : ℝ} (hC : 0 ≤ C)
    (hS : ∀ (w h : ℕ) (x y : V), ∑ v, SCGreen.greenLe G d w x v * SCGreen.greenLe G d h v y ≤
      C * (((min w h : ℕ) : ℝ) + 1) * SCGreen.greenLe G d (w + h) x y)
    (k : ℕ) (x z : V) :
    ∑ y, Walks.greenFn G d x y * Ps G d (2 ^ k) y z ≤ 3 * C * Walks.greenFn G d x z := by
  set s : ℕ := 2 ^ k with hs_def
  have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast Nat.one_le_two_pow
  have hs0 : (0 : ℝ) < (s : ℝ) := by linarith
  have h1 : ∑ y, Walks.greenFn G d x y * Ps G d s y z ≤
      (∑ y, SCGreen.greenLe G d (Fintype.card V) x y * SCGreen.greenLe G d (2 * s) y z) / s := by
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun y _ => ?_
    unfold Ps
    rw [SCGreen.greenLe_of_card_le G d le_rfl x y, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (gPs_le_greenIco_le G d _ _ y z) hs0.le)
      (Walks.greenFn_nonneg G d x y)
  have h2 := hS (Fintype.card V) (2 * s) x z
  rw [SCGreen.greenLe_of_card_le G d (Nat.le_add_right _ _) x z] at h2
  have hmin : ((min (Fintype.card V) (2 * s) : ℕ) : ℝ) + 1 ≤ 3 * (s : ℝ) := by
    have : ((min (Fintype.card V) (2 * s) : ℕ) : ℝ) ≤ 2 * (s : ℝ) := by
      exact_mod_cast min_le_right (Fintype.card V) (2 * s)
    linarith
  have hG := Walks.greenFn_nonneg G d x z
  have h3 : C * (((min (Fintype.card V) (2 * s) : ℕ) : ℝ) + 1) * Walks.greenFn G d x z ≤
      C * (3 * (s : ℝ)) * Walks.greenFn G d x z :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmin hC) hG
  calc ∑ y, Walks.greenFn G d x y * Ps G d s y z
      ≤ (∑ y, SCGreen.greenLe G d (Fintype.card V) x y * SCGreen.greenLe G d (2 * s) y z) / s := h1
    _ ≤ (C * (3 * (s : ℝ)) * Walks.greenFn G d x z) / s :=
        div_le_div_of_nonneg_right (h2.trans h3) hs0.le
    _ = 3 * C * Walks.greenFn G d x z := by
        field_simp

end gps

/-- **[GPS]** (clocks.md §3: "Now `G P_s ≤ C G`"; by the splice `G G_{≤h} ≤ C(h+1) G`). Proved
form, under the name requested by the prover task; signature verbatim from the frozen template
(`SCClkRowsNodes.lean:353`). `C = 3 C_splice`. -/
theorem gPs_le_proof {d : ℕ} (hd : 2 ≤ d) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ (k : ℕ) (x z : V),
        ∑ y, Walks.greenFn G d x y * Ps G d (2 ^ k) y z ≤ C * Walks.greenFn G d x z := by
  obtain ⟨C, hC, hS⟩ := SCGreen.splice_bound.{0} hd
  exact ⟨3 * C, by positivity, fun V _ _ G _ hdeg k x z =>
    gPs_le_main G d hC (hS V G hdeg) k x z⟩

/-- **[GPS]** (clocks.md §3: "Now `G P_s ≤ C G`"; by the splice `G G_{≤h} ≤ C(h+1) G`). The node
under its plan name (§11.2); signature verbatim from the frozen template. -/
theorem gPs_le {d : ℕ} (hd : 2 ≤ d) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ (k : ℕ) (x z : V),
        ∑ y, Walks.greenFn G d x y * Ps G d (2 ^ k) y z ≤ C * Walks.greenFn G d x z :=
  gPs_le_proof hd

/-- Consumer form: the node discharges the `may_assume` proposition `GPsStmt d`
(`SCClkRowsDefsStmt.lean`) used by `c6`. -/
theorem gPs_le_asStmt {d : ℕ} (hd : 2 ≤ d) : GPsStmt d := gPs_le hd

end NP
end SCClkRows
end CritFPTAS

#print axioms CritFPTAS.SCClkRows.NP.gPs_le_proof
#print axioms CritFPTAS.SCClkRows.NP.gPs_le
#print axioms CritFPTAS.SCClkRows.NP.gPs_le_asStmt
