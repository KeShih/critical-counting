import CritFPTAS.SCTransportStmts
import CritFPTAS.SCTransportN_res

/-!
# SC-TRANSPORT-A node [Q5D] `q5_dom`: proof from [GN] and [Q5S]

`q5_dom_proof hd h_greenLen_le_nbMat h_q5_square : Q5DStmt d`, where `Q5DStmt d` is the Prop form
of the frozen node `SCTransport.q5_dom` (`SCTransportStmts`; identity checked by `rfl` in
`StmtCheck.lean`). The two `may_assume` statements of report §14 are explicit hypotheses:
`GNStmt.{0} d` (`G_j ≤ ((d+1)/d) N_j` entrywise) and `Q5SStmt d` (of which only the per-vertex
summability clause of the square function is used). Source: transport.md (Q5), first part:
"`sup_j G_j f ≤ C Mf + E_f`".

Proof, with `C = (d+1)/d`: for `f ≥ 0`,
`G_j f ≤ C N_j f = C (P₀^{m_j} f + (N_j − P₀^{m_j}) f) ≤ C (Mf + E_f)`, because
`P₀^{m_j} f ≤ Mf` (`le_ciSup`; the range is bounded above since `P₀^k f ≤ max f` by the row sums
and nonnegativity of `P₀^k`), and one term of the square function is at most `E_f`
(`Summable.le_tsum`, `Real.le_sqrt_of_sq_le`).

Imports only the sorry-free `SCTransportStmts` and `SCTransportN_res` (`holdP0_pow_nonneg`,
`holdP0_pow_rowsum`). AI work, not human-reviewed.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS
namespace SCTransport

open Finset Walks Matrix

/-- **[Q5D]** from [GN] and [Q5S] (transport.md (Q5), first part: "`sup_j G_j f ≤ C Mf + E_f`";
here with `C = (d+1)/d`). -/
theorem q5_dom_proof {d : ℕ} (hd : 2 ≤ d) (h_greenLen_le_nbMat : GNStmt.{0} d)
    (h_q5_square : Q5SStmt d) : Q5DStmt d := by
  obtain ⟨C₅, -, hQ5S⟩ := h_q5_square
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hC : (0 : ℝ) ≤ ((d : ℝ) + 1) / d := by positivity
  refine ⟨((d : ℝ) + 1) / d, hC, fun V _ _ G _ hdeg f hf j x => ?_⟩
  set P := SCGen.holdP0 G d with hP
  set m := mIdx d j with hm
  -- `G_j f ≤ ((d+1)/d) N_j f` (entrywise [GN], `f ≥ 0`)
  have h1 : ∑ y, greenLen G d j x y * f y ≤ ((d : ℝ) + 1) / d * (nbMat G d j *ᵥ f) x := by
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h_greenLen_le_nbMat G hdeg j x y) (hf y)
  -- `N_j f = P₀^{m_j} f + (N_j − P₀^{m_j}) f`
  have h2 : (nbMat G d j *ᵥ f) x = ((P ^ m) *ᵥ f) x + ((nbMat G d j - P ^ m) *ᵥ f) x := by
    rw [Matrix.sub_mulVec]
    simp
  -- `P₀^{m_j} f ≤ M f`
  obtain ⟨Mx, hMx⟩ : ∃ Mx : ℝ, ∀ y, f y ≤ Mx := ⟨∑ y, |f y|, fun y =>
    (le_abs_self (f y)).trans (Finset.single_le_sum (fun z _ => abs_nonneg (f z)) (mem_univ y))⟩
  have hpow_le : ∀ k, ((P ^ k) *ᵥ f) x ≤ Mx := by
    intro k
    simp only [Matrix.mulVec, dotProduct]
    calc ∑ y, (P ^ k) x y * f y ≤ ∑ y, (P ^ k) x y * Mx :=
          Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hMx y)
            (holdP0_pow_nonneg G hdeg k x y)
      _ = Mx := by rw [← Finset.sum_mul, hP, holdP0_pow_rowsum G k x, one_mul]
  have hbdd : BddAbove (Set.range fun k : ℕ => ((P ^ k) *ᵥ f) x) :=
    ⟨Mx, by rintro _ ⟨k, rfl⟩; exact hpow_le k⟩
  have h3 : ((P ^ m) *ᵥ f) x ≤ maxFn G d f x := le_ciSup hbdd m
  -- one term of the square function is at most `E_f`
  have hsum := (hQ5S V G hdeg f).1 x
  have h4 : ((nbMat G d j - P ^ m) *ᵥ f) x ≤ errFn G d f x := by
    unfold errFn
    refine Real.le_sqrt_of_sq_le ?_
    exact hsum.le_tsum j (fun i _ => sq_nonneg _)
  calc ∑ y, greenLen G d j x y * f y ≤ ((d : ℝ) + 1) / d * (nbMat G d j *ᵥ f) x := h1
    _ ≤ ((d : ℝ) + 1) / d * (maxFn G d f x + errFn G d f x) := by
      rw [h2]
      exact mul_le_mul_of_nonneg_left (add_le_add h3 h4) hC

end SCTransport
end CritFPTAS
