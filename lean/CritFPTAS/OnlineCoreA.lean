import CritFPTAS.OnlineRank
import CritFPTAS.OnlineBlk

/-!
# Lemma 2, block count: `b(D) ≤ m + 3h + r₂`

`intersection.md` §2, last two paragraphs. `D` symmetric, `J` block-ones (`IsBlk J blk`),
`rank (D − J) ≤ h`.

* `card_nonfirst_inc_le`: at most `h` rank-increasing steps `j` are not first members of a block.
  For such `j` put `u_j = e_j` (outside the blocks) or `u_j = e_j + e_f` (`f < j` the first member
  of the block of `j`); `J u_j = 0`, so `D u_j = (D − J) u_j` lies in the column space of `D − J`.
  The `D u_j` are independent: in a relation, the largest `j` with a nonzero coefficient would make
  column `j` (on the rows `≤ j`) a combination of earlier columns, contradicting `inc_pos_col`.
* `bc_le_firsts`: `b(D) ≤ b(J) + h ≤ #firsts + h`, and the first members `f` with `inc D f = 0`
  number at most `2h + r₂`: `Σ_j inc D j = rank D ≥ rank J − h ≥ #allFirsts − h` and
  `Σ_j inc D j = #{j : inc ≥ 1} + r₂`, with `r₂ = #{j : inc D j = 2}`.
-/

namespace CritFPTAS.Online

open Matrix Finset CritFPTAS.BinMat

variable {k : ℕ}

private lemma exists_kill {J : Matrix (Fin k) (Fin k) (ZMod 2)} {blk : Fin k → Option (Fin k)}
    (hJ : IsBlk J blk) (j : Fin k) (hj : j ∉ allFirsts blk) :
    ∃ w : Fin k → ZMod 2, (∀ i, j ≤ i → w i = 0) ∧ J *ᵥ (Pi.single j 1 + w) = 0 := by
  classical
  by_cases hs : (blk j).isSome
  · have : ∃ i, blk i = blk j ∧ i < j := by
      simp only [allFirsts, mem_filter, mem_univ, true_and, not_and, not_forall,
        not_le] at hj
      obtain ⟨i, hi, hij⟩ := hj hs
      exact ⟨i, hi, hij⟩
    obtain ⟨i, hi, hij⟩ := this
    refine ⟨Pi.single i 1, fun l hl => ?_, ?_⟩
    · rw [Pi.single_apply, if_neg]
      rintro rfl
      exact absurd (lt_of_lt_of_le hij hl) (lt_irrefl _)
    · ext a
      rw [mulVec_add, Pi.add_apply, mulVec_single_one, mulVec_single_one]
      simp only [col_apply, Pi.zero_apply, hJ a j, hJ a i, hi]
      split_ifs <;> decide
  · refine ⟨0, fun _ _ => rfl, ?_⟩
    ext a
    rw [add_zero, mulVec_single_one]
    simp only [col_apply, Pi.zero_apply, hJ a j]
    rw [if_neg]
    rintro ⟨h1, h2⟩
    rw [h2] at h1
    exact hs h1

theorem card_nonfirst_inc_le {D J : Matrix (Fin k) (Fin k) (ZMod 2)}
    {blk : Fin k → Option (Fin k)} {h : ℕ} (hD : D.IsSymm) (hJ : IsBlk J blk)
    (hrank : (D - J).rank ≤ h) :
    (univ.filter (fun j : Fin k => j ∉ allFirsts blk ∧ 1 ≤ inc D j)).card ≤ h := by
  classical
  set T := univ.filter (fun j : Fin k => j ∉ allFirsts blk ∧ 1 ≤ inc D j) with hT
  have hex : ∀ t : T, ∃ w : Fin k → ZMod 2, (∀ i, t.1 ≤ i → w i = 0) ∧
      J *ᵥ (Pi.single t.1 1 + w) = 0 := fun t =>
    exists_kill hJ t.1 (mem_filter.1 t.2).2.1
  choose W hW0 hWJ using hex
  let v : T → Fin k → ZMod 2 := fun t => D *ᵥ (Pi.single t.1 1 + W t)
  have hspan : ∀ t, v t ∈ Submodule.span (ZMod 2) (Set.range (D - J)ᵀ.row) := by
    intro t
    have h1 : v t = (D - J) *ᵥ (Pi.single t.1 1 + W t) := by
      simp only [v, sub_mulVec, hWJ t, sub_zero]
    have h2 : (D - J)ᵀ.row = (D - J).col := rfl
    rw [h1, h2, ← Matrix.range_mulVecLin]
    exact ⟨_, rfl⟩
  have hli : LinearIndependent (ZMod 2) v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    by_contra hne
    push Not at hne
    obtain ⟨t1, ht1⟩ := hne
    set S := univ.filter (fun t : T => g t ≠ 0) with hSdef
    have hS : S.Nonempty := ⟨t1, by simp [S, ht1]⟩
    set t0 := S.max' hS with ht0def
    have ht0S : t0 ∈ S := S.max'_mem hS
    have hg0 : g t0 = 1 := by
      have h01 : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
      exact h01 _ (mem_filter.1 ht0S).2
    have hle : ∀ t, g t ≠ 0 → t ≤ t0 := fun t ht => S.le_max' t (by simp [S, ht])
    have hinc : 1 ≤ inc D t0.1 := (mem_filter.1 t0.2).2.2
    apply inc_pos_col D hD t0.1 hinc (Pi.single t0.1 1 - ∑ t, g t • (Pi.single t.1 1 + W t))
    · intro i hi
      simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      rw [Finset.sum_eq_single t0]
      · rw [hW0 t0 i hi, hg0]
        simp
      · intro t _ htne
        by_cases hgt : g t = 0
        · simp [hgt]
        have hlt : t < t0 := lt_of_le_of_ne (hle t hgt) htne
        have hti : t.1 < i := lt_of_lt_of_le (Subtype.coe_lt_coe.2 hlt) hi
        rw [hW0 t i hti.le, Pi.single_apply, if_neg (ne_of_gt hti)]
        simp
      · intro hn
        exact absurd (mem_univ _) hn
    · intro a _
      have hsum : D *ᵥ ∑ t, g t • (Pi.single t.1 1 + W t) = 0 := by
        rw [mulVec_sum]
        simp only [mulVec_smul]
        exact hg
      rw [mulVec_sub, hsum, sub_zero, mulVec_single_one]
      rfl
  have := card_le_rank_of_mem_span (D - J)ᵀ v hli hspan
  rw [Fintype.card_coe, rank_transpose] at this
  exact this.trans hrank

theorem bc_le_firsts {D J : Matrix (Fin k) (Fin k) (ZMod 2)} {blk : Fin k → Option (Fin k)}
    {h : ℕ} (hD : D.IsSymm) (hJ : IsBlk J blk) (hrank : (D - J).rank ≤ h) :
    bc D ≤ ((firsts blk).filter (fun f : Fin k => 1 ≤ inc D f)).card + 3 * h +
      (univ.filter (fun j : Fin k => inc D j = 2)).card := by
  classical
  set F := allFirsts blk with hF
  -- b(D) ≤ b(J) + h ≤ #firsts + h
  have h1 : bc D ≤ (firsts blk).card + h := by
    have := bc_add_le J (D - J)
    rw [add_sub_cancel] at this
    exact this.trans (add_le_add (bc_blk_le hJ) hrank)
  -- #firsts split
  have h2 := card_filter_add_card_filter_not (s := firsts blk) (fun f : Fin k => 1 ≤ inc D f)
  have h3 : ((firsts blk).filter (fun f : Fin k => ¬ 1 ≤ inc D f)).card ≤
      (F.filter (fun f : Fin k => ¬ 1 ≤ inc D f)).card :=
    card_le_card (filter_subset_filter _ (filter_subset _ _))
  have h4 := card_filter_add_card_filter_not (s := F) (fun f : Fin k => 1 ≤ inc D f)
  -- #F ≤ rank J ≤ rank D + h
  have h5 : F.card ≤ D.rank + h := by
    have hJr : F.card ≤ J.rank := card_allFirsts_le_rank hJ
    have := rank_sub_le D (D - J)
    rw [sub_sub_cancel] at this
    omega
  -- rank D = #{inc ≥ 1} + #{inc = 2}
  have h6 : D.rank = (univ.filter (fun j : Fin k => 1 ≤ inc D j)).card +
      (univ.filter (fun j : Fin k => inc D j = 2)).card := by
    rw [← sum_inc, card_filter, card_filter, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    have := inc_le_two D j
    split_ifs <;> omega
  -- #{inc ≥ 1} ≤ #{f ∈ F : inc ≥ 1} + h
  have h7 : (univ.filter (fun j : Fin k => 1 ≤ inc D j)).card ≤
      (F.filter (fun f : Fin k => 1 ≤ inc D f)).card + h := by
    have hc := card_nonfirst_inc_le hD hJ hrank
    have hsplit := card_filter_add_card_filter_not
      (s := univ.filter (fun j : Fin k => 1 ≤ inc D j)) (fun j => j ∈ F)
    have e1 : (univ.filter (fun j : Fin k => 1 ≤ inc D j)).filter (fun j => j ∈ F) =
        F.filter (fun f : Fin k => 1 ≤ inc D f) := by
      ext j; simp [and_comm]
    have e2 : (univ.filter (fun j : Fin k => 1 ≤ inc D j)).filter (fun j => ¬ j ∈ F) =
        univ.filter (fun j : Fin k => j ∉ allFirsts blk ∧ 1 ≤ inc D j) := by
      ext j; simp [F, and_comm]
    rw [e1, e2] at hsplit
    omega
  omega

end CritFPTAS.Online
