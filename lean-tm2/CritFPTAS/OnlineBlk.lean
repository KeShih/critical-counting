import CritFPTAS.BinMatBasic

/-!
# Block-ones matrices

`IsBlk J blk`: `J i j = 1` iff `i, j` carry the same block label (`blk i = blk j ≠ none`).
Blocks are represented by their first members: `allFirsts blk` (all blocks) and `firsts blk`
(blocks with at least two members).

* `rank_blk_le`: `rank J[X, Y]` is at most the number of blocks meeting both `X` and `Y` (column
  `y` of `J[X, Y]` is the indicator of the block of `y` within `X`);
* `bc_blk_le`: `b(J) ≤ #(blocks of size ≥ 2)` (a block meeting two disjoint sets has two members);
* `card_allFirsts_le_rank`: `J` restricted to the first members is the identity;
* `rank_blk_cut_le`: if `rank (D − J) ≤ h` and `D[I, I]` is nonsingular, then for disjoint
  `B, R ⊆ I`, `rank J[B, R] ≤ h`. Indeed `|I| = rank D[I, I] ≤ #(blocks meeting I) + h`, while
  `#(blocks meeting I) + #(blocks meeting B and R) ≤ |I|` (such a block has two members in `I`).
-/

namespace CritFPTAS.Online

open Matrix Finset CritFPTAS.BinMat

variable {k : ℕ}

/-- `J` is the block-ones matrix of the labelling `blk`. -/
def IsBlk (J : Matrix (Fin k) (Fin k) (ZMod 2)) (blk : Fin k → Option (Fin k)) : Prop :=
  ∀ i j, J i j = if (blk i).isSome ∧ blk i = blk j then 1 else 0

/-- First members of all blocks. -/
def allFirsts (blk : Fin k → Option (Fin k)) : Finset (Fin k) :=
  univ.filter (fun f => (blk f).isSome ∧ ∀ i, blk i = blk f → f ≤ i)

/-- First members of the blocks with at least two members. -/
def firsts (blk : Fin k → Option (Fin k)) : Finset (Fin k) :=
  (allFirsts blk).filter (fun f => ∃ i, i ≠ f ∧ blk i = blk f)

/-- Every labelled index has a first member of its block. -/
private theorem exists_first (blk : Fin k → Option (Fin k)) (i : Fin k)
    (hi : (blk i).isSome) : ∃ f ∈ allFirsts blk, blk f = blk i := by
  classical
  set S := univ.filter (fun i' => blk i' = blk i) with hSdef
  have hS : S.Nonempty := ⟨i, by simp [S]⟩
  have hf : S.min' hS ∈ S := S.min'_mem hS
  have hfb : blk (S.min' hS) = blk i := (mem_filter.1 hf).2
  refine ⟨S.min' hS, ?_, hfb⟩
  simp only [allFirsts, mem_filter, mem_univ, true_and]
  refine ⟨by rw [hfb]; exact hi, fun j hj => S.min'_le j ?_⟩
  simp [S, hj, hfb]

/-- Distinct first members carry distinct labels. -/
private theorem allFirsts_inj {blk : Fin k → Option (Fin k)} {f g : Fin k}
    (hf : f ∈ allFirsts blk) (hg : g ∈ allFirsts blk) (h : blk f = blk g) : f = g := by
  simp only [allFirsts, mem_filter, mem_univ, true_and] at hf hg
  exact le_antisymm (hf.2 g h.symm) (hg.2 f h)

theorem rank_blk_le {J : Matrix (Fin k) (Fin k) (ZMod 2)} {blk : Fin k → Option (Fin k)}
    (hJ : IsBlk J blk) (X Y : Finset (Fin k)) :
    (J.submatrix (Subtype.val : X → Fin k) (Subtype.val : Y → Fin k)).rank ≤
      ((allFirsts blk).filter (fun f => (∃ x ∈ X, blk x = blk f) ∧ ∃ y ∈ Y, blk y = blk f)).card := by
  classical
  set S := (allFirsts blk).filter
    (fun f => (∃ x ∈ X, blk x = blk f) ∧ ∃ y ∈ Y, blk y = blk f) with hSdef
  let P : Matrix X S (ZMod 2) := fun x f => if blk x.1 = blk f.1 then 1 else 0
  let Q : Matrix S Y (ZMod 2) := fun f y => if blk y.1 = blk f.1 then 1 else 0
  have hPQ : J.submatrix (Subtype.val : X → Fin k) (Subtype.val : Y → Fin k) = P * Q := by
    ext x y
    rw [submatrix_apply, Matrix.mul_apply, hJ x.1 y.1]
    simp only [P, Q]
    rw [Finset.sum_coe_sort S (fun f => (if blk x.1 = blk f then (1 : ZMod 2) else 0) *
      if blk y.1 = blk f then 1 else 0)]
    by_cases hxy : (blk x.1).isSome ∧ blk x.1 = blk y.1
    · obtain ⟨f, hfa, hfb⟩ := exists_first blk y.1 (hxy.2 ▸ hxy.1)
      have hfS : f ∈ S := mem_filter.2 ⟨hfa, ⟨x.1, x.2, hxy.2.trans hfb.symm⟩, ⟨y.1, y.2, hfb.symm⟩⟩
      rw [if_pos hxy, Finset.sum_eq_single f]
      · simp [hfb, hxy.2]
      · intro b hb hbf
        have hbb : blk y.1 ≠ blk b := fun h =>
          hbf (allFirsts_inj (mem_filter.1 hb).1 hfa (h.symm.trans hfb.symm))
        simp [hbb]
      · intro h; exact absurd hfS h
    · rw [if_neg hxy]
      symm
      apply Finset.sum_eq_zero
      intro b hb
      by_cases h1 : blk x.1 = blk b
      · by_cases h2 : blk y.1 = blk b
        · exfalso
          have hbs := (mem_filter.1 (mem_filter.1 hb).1).2.1
          exact hxy ⟨h1 ▸ hbs, h1.trans h2.symm⟩
        · simp [h2]
      · simp [h1]
  rw [hPQ]
  calc (P * Q).rank ≤ P.rank := rank_mul_le_left P Q
    _ ≤ Fintype.card S := rank_le_card_width P
    _ = S.card := Fintype.card_coe S

theorem bc_blk_le {J : Matrix (Fin k) (Fin k) (ZMod 2)} {blk : Fin k → Option (Fin k)}
    (hJ : IsBlk J blk) : bc J ≤ (firsts blk).card := by
  unfold bc
  apply Finset.sup_le
  rintro ⟨L, R⟩ hLR
  have hd : Disjoint L R := (mem_filter.1 hLR).2
  refine (rank_blk_le hJ L R).trans (card_le_card ?_)
  intro f hf
  obtain ⟨hfa, ⟨x, hx, hxf⟩, ⟨y, hy, hyf⟩⟩ := mem_filter.1 hf
  refine mem_filter.2 ⟨hfa, ?_⟩
  have hxy : x ≠ y := fun h => Finset.disjoint_left.1 hd hx (h ▸ hy)
  by_cases hxf' : x = f
  · exact ⟨y, fun h => hxy (hxf'.trans h.symm), hyf⟩
  · exact ⟨x, hxf', hxf⟩

theorem card_allFirsts_le_rank {J : Matrix (Fin k) (Fin k) (ZMod 2)}
    {blk : Fin k → Option (Fin k)} (hJ : IsBlk J blk) : (allFirsts blk).card ≤ J.rank := by
  have h1 : J.submatrix (Subtype.val : allFirsts blk → Fin k)
      (Subtype.val : allFirsts blk → Fin k) = 1 := by
    ext f g
    rw [submatrix_apply, hJ, Matrix.one_apply]
    by_cases hfg : f = g
    · subst hfg
      have hf := f.2
      simp only [allFirsts, mem_filter, mem_univ, true_and] at hf
      simp [hf.1]
    · rw [if_neg hfg, if_neg]
      rintro ⟨_, h⟩
      exact hfg (Subtype.ext (allFirsts_inj f.2 g.2 h))
  calc (allFirsts blk).card = Fintype.card (allFirsts blk) := (Fintype.card_coe _).symm
    _ = (1 : Matrix (allFirsts blk) (allFirsts blk) (ZMod 2)).rank := rank_one.symm
    _ = _ := by rw [← h1]
    _ ≤ J.rank := rank_submatrix_le _ _ _

theorem rank_blk_cut_le {J : Matrix (Fin k) (Fin k) (ZMod 2)} {blk : Fin k → Option (Fin k)}
    (hJ : IsBlk J blk) (D : Matrix (Fin k) (Fin k) (ZMod 2)) (h : ℕ) (hrank : (D - J).rank ≤ h)
    (I : Finset (Fin k))
    (hI : (D.submatrix (Subtype.val : I → Fin k) (Subtype.val : I → Fin k)).det ≠ 0)
    (B R : Finset (Fin k)) (hB : B ⊆ I) (hR : R ⊆ I) (hBR : Disjoint B R) :
    (J.submatrix (Subtype.val : B → Fin k) (Subtype.val : R → Fin k)).rank ≤ h := by
  classical
  set P := (allFirsts blk).filter
    (fun f => (∃ x ∈ I, blk x = blk f) ∧ ∃ y ∈ I, blk y = blk f) with hP
  set Q := P.filter (fun f => (∃ x ∈ B, blk x = blk f) ∧ ∃ y ∈ R, blk y = blk f) with hQ
  -- `|I| = rank D[I, I] ≤ rank J[I, I] + rank (D - J)[I, I] ≤ #P + h`
  have h1 : I.card ≤ P.card + h := by
    have hu : IsUnit (D.submatrix (Subtype.val : I → Fin k) (Subtype.val : I → Fin k)) :=
      (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hI)
    have hr := Matrix.rank_of_isUnit _ hu
    rw [Fintype.card_coe] at hr
    have hsplit : D.submatrix (Subtype.val : I → Fin k) (Subtype.val : I → Fin k) =
        J.submatrix (Subtype.val : I → Fin k) (Subtype.val : I → Fin k) +
        (D - J).submatrix (Subtype.val : I → Fin k) (Subtype.val : I → Fin k) := by
      ext a b; simp
    rw [← hr, hsplit]
    exact (rank_add_le _ _).trans
      (add_le_add (rank_blk_le hJ I I) ((rank_submatrix_le _ _ _).trans hrank))
  -- `#P + #Q ≤ |I|`: the blocks partition the labelled part of `I`
  have h2 : P.card + Q.card ≤ I.card := by
    let T : Fin k → Finset (Fin k) := fun f => I.filter (fun i => blk i = blk f)
    have hdisj : (P : Set (Fin k)).PairwiseDisjoint T := by
      intro f hf g hg hfg
      rw [Function.onFun, Finset.disjoint_left]
      intro i hi hi'
      simp only [T, mem_filter] at hi hi'
      exact hfg (allFirsts_inj (mem_filter.1 hf).1 (mem_filter.1 hg).1 (hi.2.symm.trans hi'.2))
    have hsub : P.biUnion T ⊆ I := by
      intro i hi
      simp only [mem_biUnion, T, mem_filter] at hi
      obtain ⟨_, _, h, _⟩ := hi
      exact h
    have hcard := card_le_card hsub
    rw [card_biUnion hdisj] at hcard
    have hterm : ∀ f ∈ P, 1 + (if f ∈ Q then 1 else 0) ≤ (T f).card := by
      intro f hf
      split_ifs with hfQ
      · obtain ⟨_, ⟨x, hx, hxf⟩, ⟨y, hy, hyf⟩⟩ := mem_filter.1 hfQ
        have : 1 < (T f).card := Finset.one_lt_card.2
          ⟨x, by simp [T, hB hx, hxf], y, by simp [T, hR hy, hyf],
            fun h => disjoint_left.1 hBR hx (h ▸ hy)⟩
        omega
      · obtain ⟨_, ⟨x, hx, hxf⟩, _⟩ := mem_filter.1 hf
        have : 0 < (T f).card := card_pos.2 ⟨x, by simp [T, hx, hxf]⟩
        omega
    calc P.card + Q.card = ∑ f ∈ P, (1 + if f ∈ Q then 1 else 0) := by
          rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one, sum_ite_mem,
            inter_eq_right.2 (filter_subset _ _), sum_const, smul_eq_mul, mul_one]
      _ ≤ ∑ f ∈ P, (T f).card := sum_le_sum hterm
      _ ≤ I.card := hcard
  have h3 := rank_blk_le hJ B R
  have h4 : ((allFirsts blk).filter
      (fun f => (∃ x ∈ B, blk x = blk f) ∧ ∃ y ∈ R, blk y = blk f)).card ≤ Q.card := by
    apply card_le_card
    intro f hf
    obtain ⟨hfa, ⟨x, hx, hxf⟩, ⟨y, hy, hyf⟩⟩ := mem_filter.1 hf
    exact mem_filter.2 ⟨mem_filter.2 ⟨hfa, ⟨x, hB hx, hxf⟩, ⟨y, hR hy, hyf⟩⟩,
      ⟨x, hx, hxf⟩, ⟨y, hy, hyf⟩⟩
  omega

end CritFPTAS.Online

#print axioms CritFPTAS.Online.rank_blk_le
#print axioms CritFPTAS.Online.bc_blk_le
#print axioms CritFPTAS.Online.card_allFirsts_le_rank
#print axioms CritFPTAS.Online.rank_blk_cut_le
