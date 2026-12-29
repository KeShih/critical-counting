import CritFPTAS.BinMatDefs

/-! # Basic rank facts for matrices over a field -/

namespace CritFPTAS.BinMat

open Matrix Finset

section Rank

variable {m n : Type*} [Fintype m] [Fintype n] {F : Type*} [Field F]

set_option linter.unusedSectionVars false in
theorem rank_add_le (A B : Matrix m n F) : (A + B).rank ≤ A.rank + B.rank := by
  simp only [← Matrix.finrank_range_mulVecLin]
  rw [Matrix.mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

set_option linter.unusedSectionVars false in
theorem rank_neg (A : Matrix m n F) : (-A).rank = A.rank := by
  simp only [← Matrix.finrank_range_mulVecLin]
  have : (-A).mulVecLin = -A.mulVecLin := by
    ext v : 1
    simp
  rw [this, LinearMap.range_neg]

theorem rank_sub_le (A B : Matrix m n F) : (A - B).rank ≤ A.rank + B.rank := by
  rw [sub_eq_add_neg, ← rank_neg B]
  exact rank_add_le A (-B)

theorem rank_sub_comm (A B : Matrix m n F) : (A - B).rank = (B - A).rank := by
  rw [← neg_sub, rank_neg]

/-- Independent vectors in the row span of `A` number at most `rank A`. -/
theorem card_le_rank_of_mem_span {κ : Type*} [Fintype κ] (A : Matrix m n F) (v : κ → n → F)
    (hv : LinearIndependent F v) (hspan : ∀ t, v t ∈ Submodule.span F (Set.range A.row)) :
    Fintype.card κ ≤ A.rank := by
  rw [← Matrix.finrank_span_range_row, ← finrank_span_eq_card hv]
  apply Submodule.finrank_mono
  rw [Submodule.span_le]
  rintro _ ⟨t, rfl⟩
  exact hspan t

/-- A square family of independent rows spans. -/
theorem indep_square_span (A : Matrix m n F) (hA : LinearIndependent F (fun i => A i))
    (hc : Fintype.card m = Fintype.card n) (w : n → F) :
    ∃ c : m → F, ∑ i, c i • A i = w := by
  have htop := hA.span_eq_top_of_card_eq_finrank'
    (by rw [Module.finrank_fintype_fun_eq_card]; exact hc)
  have hw : w ∈ Submodule.span F (Set.range fun i => A i) := by rw [htop]; trivial
  exact (Submodule.mem_span_range_iff_exists_fun F).1 hw

/-- If `X - Y = 1` then `rank X + rank Y ≥ size`. -/
theorem card_le_rank_add_rank_of_sub_eq_one [DecidableEq m] (X Y : Matrix m m F) (h : X - Y = 1) :
    Fintype.card m ≤ X.rank + Y.rank := by
  rw [← Matrix.rank_one (R := F), ← h]
  exact rank_sub_le X Y

end Rank

end CritFPTAS.BinMat
