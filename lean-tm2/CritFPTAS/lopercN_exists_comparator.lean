import CritFPTAS.LOPercLemmas

/-!
# loperc node A12 `exists_comparator` (a symmetric comparator)

Frozen statement: `LOPercNodes.lean` (`CritFPTAS.LOPerc.exists_comparator`, v1, line 187); design
report `formalization/reports/LOPERC-design.md` §3–§4.  `may_assume`: none.

Source: learner.md Lemma 4, first claim: "`optT(o)² ≤ OPT_ε`. … Actual data give an `SDPFeasible`
point (`mpObjective_le_sqrt_sdp`) with `G_0 = ‖u‖² ff^T ⪯ ff^T`. Raising `G_0` keeps it feasible".

## Proof

* `optT = sSup unitVals` (`bddAbove_unitVals`, `zero_mem_unitVals`): `exists_lt_of_lt_csSup` gives a
  unit datum of value `x > optT − δ`.
* `ObjRepT.exists_gram_ge` (AlgTSDP) gives `SDPFeasible o.cores o.fR t G H` with
  `x ≤ √(eᵀ G_t e)`.
* The comparator is `H` reindexed by `finProdFinEquiv` (`finProdFinEquiv.symm a = (a.divNat,
  a.modNat)`, the indexing of `vmat`): `Hp j a b := H j (e.symm a) (e.symm b)`.
* `gR` recomputes the Gram matrices from `Hp` with `G_0 = f fᵀ`: `gR_{k+1}(Hp) = G_{k+1}` exactly
  (`cmp_gR_succ_eq_src`, reindexing the double sum), and `f fᵀ − G_0 ⪰ 0` (the first `SDPFeasible`
  conjunct), so `xᵀ G_j x ≤ xᵀ gR_j(Hp) x` for every `j ≤ t` (`cmp_quad_le`).  Hence
  `S_{j,i}(Hp) = (gR_j − G_j) + (G_j − H_j[i,i])` is PSD as a quadratic form, and
  `√(eᵀ G_t e) ≤ √(valR Hp)`.
* `valR Hp ≥ 0` since every `gR_j(Hp)` is PSD (`cmp_gR_psd`: `f fᵀ`, resp. `V Hp Vᵀ`).
* Symmetry: `H_j` is PSD, hence Hermitian.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS.LOPerc.N

open Matrix
open CritFPTAS.KLA

section ExistsComparator

variable {V : Type} [DecidableEq V] {d : ℕ}

/-- A Mathlib-PSD matrix is `QPSD`. -/
theorem cmp_qpsd_of_psd {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosSemidef) : QPSD M :=
  fun x => by simpa using hM.dotProduct_mulVec_nonneg x

/-- The real stacked cores in the product indexing of `finProdFinEquiv`. -/
theorem cmp_vmatR_eq (o : ObjRepT V d) (j : ℕ) (p : Fin o.r) (a : Fin (nH o)) :
    vmatR o j p a = o.cores j (finProdFinEquiv.symm a).1 p (finProdFinEquiv.symm a).2 := by
  simp only [vmatR, vmat, finProdFinEquiv_symm_apply]
  unfold ObjRepT.cores coreQ
  split_ifs <;> simp

/-- `G_0 = f fᵀ`. -/
theorem cmp_gR_zero (o : ObjRepT V d) (t : ℕ) (H : PtR o t) :
    gR o t H 0 = vecMulVec o.fR o.fR := by
  ext p p'
  simp [gR, vecMulVec, ObjRepT.fR]

/-- `G_{k+1}`, entrywise (the equation lemma of `gR` with the branch decided). -/
theorem cmp_gR_succ_apply (o : ObjRepT V d) (t : ℕ) (H : PtR o t) {k : ℕ} (hk : k < t)
    (p p' : Fin o.r) :
    gR o t H (k + 1) p p' = ∑ a, vmatR o k p a * ∑ b, H ⟨k, hk⟩ a b * vmatR o k p' b := by
  have e : gR o t H (k + 1) = (fun p p' => ∑ a, vmatR o k p a * ∑ b, H ⟨k, hk⟩ a b *
      vmatR o k p' b : Matrix (Fin o.r) (Fin o.r) ℝ) := by
    rw [gR.eq_2]; exact dif_pos hk
  rw [e]

/-- `G_{k+1} = 0` beyond the horizon. -/
theorem cmp_gR_succ_of_not (o : ObjRepT V d) (t : ℕ) (H : PtR o t) {k : ℕ} (hk : ¬ k < t) :
    gR o t H (k + 1) = 0 := by
  rw [gR.eq_2]; exact dif_neg hk

/-- `G_{k+1} = V_k H_k V_kᵀ`. -/
theorem cmp_gR_succ (o : ObjRepT V d) (t : ℕ) (H : PtR o t) {k : ℕ} (hk : k < t) :
    gR o t H (k + 1) = vmatR o k * H ⟨k, hk⟩ * (vmatR o k)ᴴ := by
  ext p p'
  rw [cmp_gR_succ_apply o t H hk]
  simp only [Matrix.mul_apply, conjTranspose_apply, star_trivial, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

/-- Every `G_j(H)` of a PSD point is PSD. -/
theorem cmp_gR_psd (o : ObjRepT V d) (t : ℕ) (H : PtR o t) (hH : ∀ j, (H j).PosSemidef) :
    ∀ j, (gR o t H j).PosSemidef
  | 0 => by
      rw [cmp_gR_zero]
      simpa using posSemidef_vecMulVec_self_star o.fR
  | k + 1 => by
      by_cases hk : k < t
      · rw [cmp_gR_succ o t H hk]
        exact (hH _).mul_mul_conjTranspose_same _
      · rw [cmp_gR_succ_of_not o t H hk]
        exact Matrix.PosSemidef.zero

/-- The source's `H_j`, reindexed by `finProdFinEquiv`, recomputes the source's `G_{k+1}` exactly. -/
theorem cmp_gR_succ_eq_src (o : ObjRepT V d) (t : ℕ)
    (Hs : ℕ → Matrix (Fin o.ent.length × Fin o.r) (Fin o.ent.length × Fin o.r) ℝ) {k : ℕ}
    (hk : k < t) :
    gR o t (fun j : Fin t => (Hs j).submatrix finProdFinEquiv.symm finProdFinEquiv.symm)
        (k + 1) =
      Matrix.of fun p p' => ∑ a : Fin o.ent.length × Fin o.r, ∑ b : Fin o.ent.length × Fin o.r,
        o.cores k a.1 p a.2 * Hs k a b * o.cores k b.1 p' b.2 := by
  ext p p'
  rw [cmp_gR_succ_apply o t _ hk]
  simp only [of_apply, submatrix_apply, cmp_vmatR_eq, Finset.mul_sum]
  refine Fintype.sum_equiv finProdFinEquiv.symm _ _ (fun a => ?_)
  refine Fintype.sum_equiv finProdFinEquiv.symm _ _ (fun b => ?_)
  ring

/-- The diagonal blocks of the reindexed point are the source's blocks `H_j[i,i]`. -/
theorem cmp_blkR (o : ObjRepT V d)
    (Hs : Matrix (Fin o.ent.length × Fin o.r) (Fin o.ent.length × Fin o.r) ℝ)
    (i : Fin o.ent.length) :
    blkR o (Hs.submatrix finProdFinEquiv.symm finProdFinEquiv.symm) i =
      Matrix.of fun q q' => Hs (i, q) (i, q') := by
  ext q q'
  simp only [blkR, of_apply, submatrix_apply, Equiv.symm_apply_apply]

/-- **Raising `G_0` only loosens**: the source's `G_j` is dominated by the recomputed `gR_j`. -/
theorem cmp_quad_le (o : ObjRepT V d) (t : ℕ) (G : ℕ → Matrix (Fin o.r) (Fin o.r) ℝ)
    (Hs : ℕ → Matrix (Fin o.ent.length × Fin o.r) (Fin o.ent.length × Fin o.r) ℝ)
    (hF : SDPFeasible o.cores o.fR t G Hs) :
    ∀ j ≤ t, ∀ x : Fin o.r → ℝ, x ⬝ᵥ (G j *ᵥ x) ≤
      x ⬝ᵥ (gR o t (fun j : Fin t => (Hs j).submatrix finProdFinEquiv.symm
        finProdFinEquiv.symm) j *ᵥ x)
  | 0, _, x => by
      have h := hF.1.dotProduct_mulVec_nonneg x
      rw [star_trivial, sub_mulVec, dotProduct_sub] at h
      rw [cmp_gR_zero]
      linarith
  | k + 1, hk, x => by
      have hk' : k < t := by omega
      rw [cmp_gR_succ_eq_src o t Hs hk', ← (hF.2 k hk').2.2]

/-- `Val = eᵀ G_t e` as a dot product. -/
theorem cmp_valR_eq (o : ObjRepT V d) (t : ℕ) (H : PtR o t) :
    valR o t H = o.eR ⬝ᵥ (gR o t H t *ᵥ o.eR) := by
  simp only [valR, dotProduct, mulVec, ObjRepT.eR]

/-- **[PROVED] A12.** (Statement verbatim from `LOPercNodes.lean`,
`CritFPTAS.LOPerc.exists_comparator`.) -/
theorem exists_comparator_proof (o : ObjRepT V d) (t : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ H : PtR o t, SymPt H ∧ RegFeas o t 0 0 H ∧ o.optT t - δ ≤ Real.sqrt (valR o t H) := by
  -- a unit datum of value `> optT − δ`
  have hlt : o.optT t - δ < o.optT t := by linarith
  obtain ⟨x, hx, hxlt⟩ := exists_lt_of_lt_csSup ⟨0, o.zero_mem_unitVals t⟩ hlt
  -- a Gram-program point dominating it
  obtain ⟨y, ⟨G, Hs, hF, rfl⟩, hxy⟩ := o.exists_gram_ge t hx
  have hpsd : ∀ j : Fin t,
      ((Hs j).submatrix finProdFinEquiv.symm finProdFinEquiv.symm).PosSemidef :=
    fun j => (hF.2 j j.2).1.submatrix _
  -- the comparator: reindex by `finProdFinEquiv`
  refine ⟨fun j : Fin t => (Hs j).submatrix finProdFinEquiv.symm finProdFinEquiv.symm,
    ?_, ⟨?_, ?_, ?_⟩, ?_⟩
  · -- symmetry
    intro j a b
    have h := (hF.2 j j.2).1.1.apply (finProdFinEquiv.symm a) (finProdFinEquiv.symm b)
    rw [star_trivial] at h
    simp only [submatrix_apply]
    exact h.symm
  · -- `H_j ⪰ 0`
    intro j
    exact cmp_qpsd_of_psd (hpsd j)
  · -- `S_{j,i}(H) ⪰ 0`
    intro j i z
    have hsplit : sR o t 0 (fun j : Fin t => (Hs j).submatrix finProdFinEquiv.symm
        finProdFinEquiv.symm) j i =
        (gR o t (fun j : Fin t => (Hs j).submatrix finProdFinEquiv.symm finProdFinEquiv.symm) j
          - G j) + (G j - Matrix.of fun q q' => Hs j (i, q) (i, q')) := by
      rw [← cmp_blkR o (Hs j) i]
      ext q q'
      simp only [sR, Matrix.add_apply, Matrix.sub_apply, ite_self, add_zero]
      ring
    have h1 := cmp_quad_le o t G Hs hF j j.2.le z
    have h2 := ((hF.2 j j.2).2.1 i).dotProduct_mulVec_nonneg z
    rw [star_trivial] at h2
    rw [hsplit, add_mulVec, dotProduct_add, sub_mulVec, dotProduct_sub]
    linarith
  · -- `Val ≥ 0`
    have h := (cmp_gR_psd o t _ hpsd t).dotProduct_mulVec_nonneg o.eR
    rw [star_trivial] at h
    rw [cmp_valR_eq]
    exact h
  · -- the value
    have h := cmp_quad_le o t G Hs hF t le_rfl o.eR
    rw [← cmp_valR_eq] at h
    exact (le_of_lt hxlt).trans (hxy.trans (Real.sqrt_le_sqrt h))

end ExistsComparator

end CritFPTAS.LOPerc.N
