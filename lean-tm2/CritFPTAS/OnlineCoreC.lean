import CritFPTAS.OnlineAcc
import CritFPTAS.OnlineBlk

/-!
# Lemma 2, successes: at most `2h`

`intersection.md` §2. A success at `j` adds `j` to the blue set with `D[j, R] ∉ row span D[B, R]`,
so `rank D[B, R]` (blue × red accepted indices, both growing) increases by one; hence the number of
successes is at most `rank D[B_k, R_k] ≤ rank J[B_k, R_k] + h ≤ 2h` (`rank_blk_cut_le` with the
nonsingular `D[acc D k, acc D k]`, `acc_spec`).
-/

namespace CritFPTAS.Online

open Matrix Finset CritFPTAS.BinMat

variable {k : ℕ}

/-- Rank of `D[B, R]` is monotone in `B` and `R`. -/
private lemma rank_sub_mono (D : Matrix (Fin k) (Fin k) (ZMod 2)) {B B' R R' : Finset (Fin k)}
    (hB : B ⊆ B') (hR : R ⊆ R') :
    (D.submatrix (Subtype.val : B → Fin k) (Subtype.val : R → Fin k)).rank ≤
      (D.submatrix (Subtype.val : B' → Fin k) (Subtype.val : R' → Fin k)).rank := by
  have : D.submatrix (Subtype.val : B → Fin k) (Subtype.val : R → Fin k) =
      (D.submatrix (Subtype.val : B' → Fin k) (Subtype.val : R' → Fin k)).submatrix
        (fun b : B => (⟨b.1, hB b.2⟩ : B')) (fun r : R => (⟨r.1, hR r.2⟩ : R')) := by
    ext; rfl
  rw [this]
  exact rank_submatrix_le _ _ _

/-- A success at `j` strictly increases the rank of the blue × red block. -/
private lemma rank_lt_of_succ (D : Matrix (Fin k) (Fin k) (ZMod 2)) (c : Fin k → Bool)
    (j : Fin k) (hj : IsSucc D c j) :
    (D.submatrix (Subtype.val : blueB D c j → Fin k) (Subtype.val : redB D c j → Fin k)).rank <
      (D.submatrix (Subtype.val : blueB D c (j.val + 1) → Fin k)
        (Subtype.val : redB D c j → Fin k)).rank := by
  have hB : blueB D c j ⊆ blueB D c (j.val + 1) := Finset.filter_subset_filter _ (acc_mono D j)
  have hjB : j ∈ blueB D c (j.val + 1) := Finset.mem_filter.2 ⟨hj.2.1, hj.2.2⟩
  rw [rank_eq_finrank_span_row, rank_eq_finrank_span_row]
  apply Submodule.finrank_lt_finrank_of_lt
  rw [SetLike.lt_iff_le_and_exists]
  refine ⟨?_, fun r => D j r, Submodule.subset_span ⟨⟨j, hjB⟩, rfl⟩, hj.1⟩
  apply Submodule.span_mono
  rintro _ ⟨b, rfl⟩
  exact ⟨⟨b.1, hB b.2⟩, rfl⟩

open Classical in
theorem card_succ_le {D J : Matrix (Fin k) (Fin k) (ZMod 2)} {blk : Fin k → Option (Fin k)}
    {h : ℕ} (hD : D.IsSymm) (hJ : IsBlk J blk) (hrank : (D - J).rank ≤ h) (c : Fin k → Bool) :
    (univ.filter (fun j : Fin k => IsSucc D c j)).card ≤ 2 * h := by
  set Q : ℕ → ℕ := fun n => (D.submatrix (Subtype.val : blueB D c n → Fin k)
    (Subtype.val : redB D c n → Fin k)).rank with hQ
  have hmono : ∀ n, Q n ≤ Q (n + 1) := fun n =>
    rank_sub_mono D (Finset.filter_subset_filter _ (acc_mono D n))
      (Finset.filter_subset_filter _ (acc_mono D n))
  have key : ∀ n, n ≤ k →
      (univ.filter (fun j : Fin k => j.val < n ∧ IsSucc D c j)).card ≤ Q n := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      have ih := ih (by omega)
      set j : Fin k := ⟨n, by omega⟩ with hjdef
      by_cases hs : IsSucc D c j
      · have hsub : univ.filter (fun j : Fin k => j.val < n + 1 ∧ IsSucc D c j) ⊆
            insert j (univ.filter (fun j : Fin k => j.val < n ∧ IsSucc D c j)) := by
          intro x hx
          simp only [mem_filter, mem_univ, true_and, mem_insert] at hx ⊢
          by_cases hxn : x.val < n
          · exact Or.inr ⟨hxn, hx.2⟩
          · exact Or.inl (Fin.ext (by simp [hjdef]; omega))
        have hlt := rank_lt_of_succ D c j hs
        have hle : (D.submatrix (Subtype.val : blueB D c (j.val + 1) → Fin k)
            (Subtype.val : redB D c j → Fin k)).rank ≤ Q (n + 1) :=
          rank_sub_mono D (subset_refl _) (Finset.filter_subset_filter _ (acc_mono D n))
        calc _ ≤ _ := card_le_card hsub
          _ ≤ _ := card_insert_le _ _
          _ ≤ Q n + 1 := by omega
          _ ≤ Q (n + 1) := by simp only [hQ] at hlt hle ⊢; exact hlt.trans_le hle
      · have hsub : univ.filter (fun j : Fin k => j.val < n + 1 ∧ IsSucc D c j) ⊆
            univ.filter (fun j : Fin k => j.val < n ∧ IsSucc D c j) := by
          intro x hx
          simp only [mem_filter, mem_univ, true_and] at hx ⊢
          refine ⟨?_, hx.2⟩
          by_contra hxn
          have : x = j := Fin.ext (by simp [hjdef]; omega)
          exact hs (this ▸ hx.2)
        exact (card_le_card hsub).trans (ih.trans (hmono n))
  have hk := key k le_rfl
  have heq : univ.filter (fun j : Fin k => IsSucc D c j) =
      univ.filter (fun j : Fin k => j.val < k ∧ IsSucc D c j) := by
    ext x; simp
  have hBI : blueB D c k ⊆ acc D k := Finset.filter_subset _ _
  have hRI : redB D c k ⊆ acc D k := Finset.filter_subset _ _
  have hBR : Disjoint (blueB D c k) (redB D c k) := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    simp only [blueB, redB, mem_filter] at h1 h2
    rw [h1.2] at h2
    exact Bool.false_ne_true h2.2
  have hQk : Q k ≤ h + h := by
    simp only [hQ]
    calc _ = (J.submatrix (Subtype.val : blueB D c k → Fin k) (Subtype.val : redB D c k → Fin k) +
          (D - J).submatrix (Subtype.val : blueB D c k → Fin k)
            (Subtype.val : redB D c k → Fin k)).rank := by
          congr 1; ext; simp
      _ ≤ _ := rank_add_le _ _
      _ ≤ h + h := add_le_add
          (rank_blk_cut_le hJ D h hrank _ (acc_spec hD k).2.2 _ _ hBI hRI hBR)
          ((rank_submatrix_le _ _ _).trans hrank)
  rw [heq]
  omega

end CritFPTAS.Online
