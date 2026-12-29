import CritFPTAS.LOPercLemmas

/-!
# loperc node A4′ `reg_frob_bound` (Frobenius bound of a symmetric feasible point)

Frozen statement: `LOPercNodes.lean:103` (`CritFPTAS.LOPerc.reg_frob_bound`, v1, unchanged from v0);
design report `formalization/reports/LOPERC-design.md` §3–§4.  `may_assume`: none.

Source: learner.md Lemma 5, "`tr H_j = Σ_i tr H_j[i,i] ≤ m_j(tr G_j + εr)`; `‖H_j‖_F ≤ tr H_j`".

## Proof

* **Entries of a symmetric QPSD matrix** (`qpsd_entry_sq_le`): the quadratic form at
  `x = s·e_a + e_b` is `S_aa s² + 2 S_ab s + S_bb ≥ 0` for all `s`, so its discriminant is `≤ 0`
  (Mathlib `discrim_le_zero`): `S_ab² ≤ S_aa S_bb`.  Summing, `Σ_ab S_ab² ≤ (tr S)²`
  (`Finset.sum_mul_sum`).
* **Diagonal domination** (`blk_diag_le`): QPSD of `S_{j,i}(H) = G_j + εI − H_j[i,i]` at the unit
  vector `e_q` gives `H_j[(i,q),(i,q)] ≤ G_j[q,q] + ε`.  Reindexing `Fin (m·r)` by
  `finProdFinEquiv`, `tr H_j = Σ_i Σ_q H_j[(i,q),(i,q)] ≤ m (tr G_j + εr)`.
* `tr H_j ≥ 0` (QPSD diagonal), so squaring is monotone.

No hypothesis beyond the frozen statement; no source input.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.LOPerc.N

open Matrix

/-- The quadratic form at two unit vectors reads off an entry. -/
theorem frobB_single_quad {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (a b : Fin n) :
    Pi.single a (1 : ℝ) ⬝ᵥ (S *ᵥ Pi.single b 1) = S a b := by
  rw [Matrix.mulVec_single_one, single_one_dotProduct]
  rfl

/-- **Diagonal entries of a QPSD matrix are nonnegative.** -/
theorem frobB_diag_nonneg {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : QPSD S) (a : Fin n) :
    0 ≤ S a a := by
  have h := hS (Pi.single a 1)
  rwa [frobB_single_quad] at h

/-- **2×2 minors of a symmetric QPSD matrix**: `S_ab² ≤ S_aa S_bb` (discriminant of the quadratic
form along `s·e_a + e_b`). -/
theorem frobB_entry_sq_le {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : QPSD S)
    (hsym : ∀ a b, S a b = S b a) (a b : Fin n) : S a b ^ 2 ≤ S a a * S b b := by
  have key : ∀ s : ℝ, 0 ≤ S a a * (s * s) + (2 * S a b) * s + S b b := by
    intro s
    have h := hS (s • Pi.single a (1 : ℝ) + Pi.single b 1)
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct, add_dotProduct,
      smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul, frobB_single_quad,
      frobB_single_quad, frobB_single_quad, frobB_single_quad, hsym b a] at h
    simp only [smul_eq_mul] at h
    nlinarith [h]
  have hd := discrim_le_zero key
  unfold discrim at hd
  nlinarith [hd]

/-- **Frobenius norm of a symmetric QPSD matrix is at most its trace**: `Σ_ab S_ab² ≤ (tr S)²`. -/
theorem frobB_sum_sq_le_trace_sq {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : QPSD S)
    (hsym : ∀ a b, S a b = S b a) : ∑ a, ∑ b, S a b ^ 2 ≤ S.trace ^ 2 := by
  have h1 : ∑ a, ∑ b, S a b ^ 2 ≤ ∑ a, ∑ b, S a a * S b b :=
    Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => frobB_entry_sq_le hS hsym a b
  have h2 : ∑ a, ∑ b, S a a * S b b = S.trace ^ 2 := by
    rw [sq, Matrix.trace, Finset.sum_mul_sum]
    rfl
  linarith

/-- The trace of a QPSD matrix is nonnegative. -/
theorem frobB_trace_nonneg {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : QPSD S) :
    0 ≤ S.trace :=
  Finset.sum_nonneg fun a _ => frobB_diag_nonneg hS a

variable {V : Type} [DecidableEq V] {d : ℕ}

/-- **Diagonal domination of a block** (QPSD of `S_{j,i}(H)` at `e_q`):
`H_j[(i,q),(i,q)] ≤ G_j[q,q] + ε`. -/
theorem frobB_blk_diag_le (o : ObjRepT V d) (t : ℕ) {ε : ℝ} (H : PtR o t) (j : Fin t)
    (i : Fin o.ent.length) (hS : QPSD (sR o t ε H j i)) (q : Fin o.r) :
    H j (finProdFinEquiv (i, q)) (finProdFinEquiv (i, q)) ≤ gR o t H j q q + ε := by
  have h := frobB_diag_nonneg hS q
  simp only [sR, blkR, if_true] at h
  linarith

/-- **Trace of a feasible layer** (learner.md Lemma 5: "`tr H_j = Σ_i tr H_j[i,i] ≤
m_j(tr G_j + εr)`"). -/
theorem frobB_trace_le (o : ObjRepT V d) (t : ℕ) {ε : ℝ} (H : PtR o t) (j : Fin t)
    (hS : ∀ i, QPSD (sR o t ε H j i)) :
    (H j).trace ≤ (o.ent.length : ℝ) * ((gR o t H j).trace + ε * o.r) := by
  have hre : (H j).trace =
      ∑ i : Fin o.ent.length, ∑ q : Fin o.r,
        H j (finProdFinEquiv (i, q)) (finProdFinEquiv (i, q)) := by
    rw [Matrix.trace, ← Fintype.sum_prod_type']
    exact (Equiv.sum_comp finProdFinEquiv (fun a => H j a a)).symm
  have hblk : ∀ i : Fin o.ent.length,
      ∑ q : Fin o.r, H j (finProdFinEquiv (i, q)) (finProdFinEquiv (i, q)) ≤
        (gR o t H j).trace + ε * o.r := by
    intro i
    calc ∑ q : Fin o.r, H j (finProdFinEquiv (i, q)) (finProdFinEquiv (i, q))
        ≤ ∑ q : Fin o.r, (gR o t H j q q + ε) :=
          Finset.sum_le_sum fun q _ => frobB_blk_diag_le o t H j i (hS i) q
      _ = (gR o t H j).trace + ε * o.r := by
          rw [Finset.sum_add_distrib, Matrix.trace]
          simp [mul_comm]
  rw [hre]
  calc ∑ i : Fin o.ent.length, ∑ q : Fin o.r,
        H j (finProdFinEquiv (i, q)) (finProdFinEquiv (i, q))
      ≤ ∑ _i : Fin o.ent.length, ((gR o t H j).trace + ε * o.r) :=
        Finset.sum_le_sum fun i _ => hblk i
    _ = (o.ent.length : ℝ) * ((gR o t H j).trace + ε * o.r) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **[PROVED] A4′.** (Statement verbatim from `LOPercNodes.lean:103`, `CritFPTAS.LOPerc.reg_frob_bound`.)
learner.md Lemma 5: "`tr H_j = Σ_i tr H_j[i,i] ≤ m_j(tr G_j + εr)`; `‖H_j‖_F ≤ tr H_j`". -/
theorem reg_frob_bound_proof (o : ObjRepT V d) (t : ℕ) {ε θ' : ℝ} (hε : 0 ≤ ε) (H : PtR o t)
    (hsym : SymPt H) (hF : RegFeas o t ε θ' H) (j : Fin t) :
    ∑ a, ∑ b, H j a b ^ 2 ≤ ((o.ent.length : ℝ) * ((gR o t H j).trace + ε * o.r)) ^ 2 := by
  have hP : QPSD (H j) := hF.1 j
  have h1 := frobB_sum_sq_le_trace_sq hP (hsym j)
  have h0 := frobB_trace_nonneg hP
  have h2 := frobB_trace_le o t H j (hF.2.1 j)
  exact h1.trans (pow_le_pow_left₀ h0 h2 2)

end CritFPTAS.LOPerc.N
