import CritFPTAS.SCWordsCat

/-!
# SC-WORDS node proof: W4-OSC (`w4_osc`)

Obligation `scwords`. Node proof file: imports the sorry-free module `SCWordsCat` only (never the
skeleton). `N.w4_osc` has the frozen statement of `SCWordsNodes.lean` verbatim.

Proof: a block has at most `L·d + 2` sites (`blk_card_le`); two configurations agreeing off the block
are joined by at most that many single flips, removing occupations before adding them (`lip_path`,
`lip_two`; `words.md:43`: "The graph of feasible flips has Hamming distance as its metric by removing
occupations before adding them"); `P_B f` is a weighted average over the class.

Reused (exact names): `CritFPTAS.SCAn.Poisson.{mem_indepSets_iff, condExp_apply, mem_cls, cls}`;
Mathlib `Finset.card_union_of_disjoint`, `Finset.erase_sdiff_comm`, `Finset.abs_sum_le_sum_abs`.
-/

namespace CritFPTAS.SC.Words.N

open Finset CritFPTAS.SCAn.Poisson CritFPTAS.SC.Words.Cat

/-- A block has at most `L·d + 2` sites. -/
theorem blk_card_le (d m L a : ℕ) : (blkSites d m L a).card ≤ L * d + 2 := by
  have hsub : blkSites d m L a ⊆
      (Ico (a + 1 - L) (a + 1) ×ˢ range d) ∪ ({(0, d), (m - 1, d + 1)} : Finset (ℕ × ℕ)) := by
    intro v hv
    simp only [blkSites, mem_filter] at hv
    obtain ⟨hv, h1, h2⟩ := hv
    unfold catSites at hv
    rw [mem_union] at hv ⊢
    rcases hv with hv | hv
    · left
      rw [mem_product] at hv ⊢
      exact ⟨mem_Ico.mpr ⟨by omega, by omega⟩, hv.2⟩
    · right
      split_ifs at hv
      · exact hv
      · simp at hv
  calc (blkSites d m L a).card ≤ _ := card_le_card hsub
    _ ≤ (Ico (a + 1 - L) (a + 1) ×ˢ range d).card +
        ({(0, d), (m - 1, d + 1)} : Finset (ℕ × ℕ)).card := card_union_le _ _
    _ ≤ L * d + 2 := by
        rw [card_product, card_range, Nat.card_Ico]
        have h2 : ({(0, d), (m - 1, d + 1)} : Finset (ℕ × ℕ)).card ≤ 2 := card_le_two
        have h3 : a + 1 - (a + 1 - L) ≤ L := by omega
        have h4 : (a + 1 - (a + 1 - L)) * d ≤ L * d := Nat.mul_le_mul_right d h3
        omega

/-- A subset of a configuration is a configuration. -/
theorem sub_mem {d m : ℕ} {D : Finset (ℕ × ℕ)} (I : CatΩ d m D) {J : Finset (ℕ × ℕ)}
    (h : J ⊆ I.1) : J ∈ CritFPTAS.indepSets (catGraph d m) (catFree d m D) := by
  obtain ⟨hIS, hII⟩ := (mem_indepSets_iff (catGraph d m)).1 I.2
  exact (mem_indepSets_iff (catGraph d m)).2
    ⟨h.trans hIS, fun x hx y hy => hII x (h hx) y (h hy)⟩

/-- Removing occupations one at a time: `|f I − f J| ≤ |I \ J|·K` for `J ⊆ I`. -/
theorem lip_path {d m : ℕ} {D : Finset (ℕ × ℕ)} (f : CatΩ d m D → ℝ) {K : ℝ}
    (hf : LipLe f K) :
    ∀ n : ℕ, ∀ I J : CatΩ d m D, J.1 ⊆ I.1 → (I.1 \ J.1).card = n → |f I - f J| ≤ n * K := by
  intro n
  induction n with
  | zero =>
    intro I J hJI hn
    have hIJ : I.1 = J.1 := by
      apply le_antisymm _ hJI
      intro x hx
      by_contra hxJ
      have : x ∈ I.1 \ J.1 := mem_sdiff.mpr ⟨hx, hxJ⟩
      rw [card_eq_zero] at hn
      rw [hn] at this
      exact absurd this (notMem_empty x)
    have : I = J := Subtype.ext hIJ
    subst this
    simp
  | succ n ih =>
    intro I J hJI hn
    obtain ⟨x, hx⟩ : (I.1 \ J.1).Nonempty := card_pos.mp (by omega)
    obtain ⟨hxI, hxJ⟩ := mem_sdiff.mp hx
    set I' : CatΩ d m D := ⟨I.1.erase x, sub_mem I (erase_subset x I.1)⟩ with hI'
    have hJI' : J.1 ⊆ I'.1 := fun z hz =>
      mem_erase.mpr ⟨fun h => hxJ (h ▸ hz), hJI hz⟩
    have hn' : (I'.1 \ J.1).card = n := by
      show (I.1.erase x \ J.1).card = n
      rw [erase_sdiff_comm, card_erase_of_mem hx]
      omega
    have hflip : (I.1 \ I'.1 ∪ I'.1 \ I.1).card ≤ 1 := by
      have hsub : I.1 \ I'.1 ∪ I'.1 \ I.1 ⊆ {x} := by
        intro z hz
        rw [mem_union] at hz
        rcases hz with hz | hz
        · obtain ⟨hzI, hzI'⟩ := mem_sdiff.mp hz
          rw [mem_singleton]
          by_contra hzx
          exact hzI' (mem_erase.mpr ⟨hzx, hzI⟩)
        · obtain ⟨hzI', hzI⟩ := mem_sdiff.mp hz
          exact absurd (mem_of_mem_erase hzI') hzI
      calc _ ≤ ({x} : Finset (ℕ × ℕ)).card := card_le_card hsub
        _ = 1 := card_singleton x
    have h1 := hf I I' hflip
    have h2 := ih I' J hJI' hn'
    calc |f I - f J| = |(f I - f I') + (f I' - f J)| := by ring_nf
      _ ≤ |f I - f I'| + |f I' - f J| := abs_add_le _ _
      _ ≤ K + n * K := add_le_add h1 h2
      _ = ((n + 1 : ℕ) : ℝ) * K := by push_cast; ring

/-- Removing then adding: `|f I − f J| ≤ (|I \ J| + |J \ I|)·K`. -/
theorem lip_two {d m : ℕ} {D : Finset (ℕ × ℕ)} (f : CatΩ d m D → ℝ) {K : ℝ}
    (hf : LipLe f K) (I J : CatΩ d m D) :
    |f I - f J| ≤ ((I.1 \ J.1).card + (J.1 \ I.1).card : ℕ) * K := by
  set M : CatΩ d m D := ⟨I.1 ∩ J.1, sub_mem I inter_subset_left⟩ with hM
  have h1 := lip_path f hf _ I M inter_subset_left rfl
  have h2 := lip_path f hf _ J M inter_subset_right rfl
  have e1 : (I.1 \ M.1) = I.1 \ J.1 := by
    show I.1 \ (I.1 ∩ J.1) = I.1 \ J.1
    exact sdiff_inter_self_left I.1 J.1
  have e2 : (J.1 \ M.1) = J.1 \ I.1 := by
    show J.1 \ (I.1 ∩ J.1) = J.1 \ I.1
    rw [inter_comm]; exact sdiff_inter_self_left J.1 I.1
  rw [e1] at h1
  rw [e2] at h2
  calc |f I - f J| = |(f I - f M) - (f J - f M)| := by ring_nf
    _ ≤ |f I - f M| + |f J - f M| := abs_sub _ _
    _ ≤ (I.1 \ J.1).card * K + (J.1 \ I.1).card * K := add_le_add h1 h2
    _ = ((I.1 \ J.1).card + (J.1 \ I.1).card : ℕ) * K := by push_cast; ring

/-- **W4-OSC** (frozen statement of `SCWordsNodes.lean`, verbatim). -/
theorem w4_osc {d m : ℕ} {D : Finset (ℕ × ℕ)} (L a : ℕ) (f : CatΩ d m D → ℝ) {K : ℝ}
    (hK : 0 ≤ K) (hf : LipLe f K) (hd : 2 ≤ d) (I : CatΩ d m D) :
    |f I - catPB d m D L a f I| ≤ ((L : ℝ) * d + 2) * K := by
  set B := blkSites d m L a with hB
  have hμ : ∀ J : CatΩ d m D, 0 < catWt d m D J := fun J =>
    hcWt_pos (catGraph d m) (fun v _ => catLam_pos hd v) J
  -- the bound on one class member
  have hbound : ∀ J ∈ cls (blkAgree d m D L) a I, |f I - f J| ≤ ((L : ℝ) * d + 2) * K := by
    intro J hJ
    rw [mem_cls] at hJ
    have hJ' : I.1 \ B = J.1 \ B := hJ
    have hs1 : I.1 \ J.1 ⊆ B := by
      intro z hz
      obtain ⟨hzI, hzJ⟩ := mem_sdiff.mp hz
      by_contra hzB
      have : z ∈ I.1 \ B := mem_sdiff.mpr ⟨hzI, hzB⟩
      rw [hJ'] at this
      exact hzJ (mem_sdiff.mp this).1
    have hs2 : J.1 \ I.1 ⊆ B := by
      intro z hz
      obtain ⟨hzJ, hzI⟩ := mem_sdiff.mp hz
      by_contra hzB
      have : z ∈ J.1 \ B := mem_sdiff.mpr ⟨hzJ, hzB⟩
      rw [← hJ'] at this
      exact hzI (mem_sdiff.mp this).1
    have hdisj : Disjoint (I.1 \ J.1) (J.1 \ I.1) := by
      rw [disjoint_left]
      intro z hz hz'
      exact (mem_sdiff.mp hz').2 (mem_sdiff.mp hz).1
    have hcard : (I.1 \ J.1).card + (J.1 \ I.1).card ≤ L * d + 2 := by
      rw [← card_union_of_disjoint hdisj]
      exact le_trans (card_le_card (union_subset hs1 hs2)) (blk_card_le d m L a)
    have hcard' : (((I.1 \ J.1).card + (J.1 \ I.1).card : ℕ) : ℝ) ≤ (L : ℝ) * d + 2 := by
      exact_mod_cast hcard
    exact le_trans (lip_two f hf I J) (mul_le_mul_of_nonneg_right hcard' hK)
  -- the average
  have hmem : I ∈ cls (blkAgree d m D L) a I := mem_cls.mpr rfl
  have hS : 0 < ∑ J ∈ cls (blkAgree d m D L) a I, catWt d m D J :=
    sum_pos (fun J _ => hμ J) ⟨I, hmem⟩
  have e : f I - catPB d m D L a f I =
      (∑ J ∈ cls (blkAgree d m D L) a I, catWt d m D J * (f I - f J)) /
        ∑ J ∈ cls (blkAgree d m D L) a I, catWt d m D J := by
    unfold catPB
    rw [condExp_apply]
    simp only [RCLike.ofReal_real_eq_id, id]
    rw [eq_div_iff hS.ne']
    simp only [mul_sub, sum_sub_distrib, ← sum_mul]
    field_simp
  rw [e, abs_div, abs_of_pos hS, div_le_iff₀ hS]
  have hM : 0 ≤ ((L : ℝ) * d + 2) * K := by positivity
  calc |∑ J ∈ cls (blkAgree d m D L) a I, catWt d m D J * (f I - f J)|
      ≤ ∑ J ∈ cls (blkAgree d m D L) a I, |catWt d m D J * (f I - f J)| := abs_sum_le_sum_abs _ _
    _ = ∑ J ∈ cls (blkAgree d m D L) a I, catWt d m D J * |f I - f J| := by
        refine sum_congr rfl (fun J _ => ?_)
        rw [abs_mul, abs_of_pos (hμ J)]
    _ ≤ ∑ J ∈ cls (blkAgree d m D L) a I, catWt d m D J * (((L : ℝ) * d + 2) * K) :=
        sum_le_sum (fun J hJ => mul_le_mul_of_nonneg_left (hbound J hJ) (hμ J).le)
    _ = ((L : ℝ) * d + 2) * K * ∑ J ∈ cls (blkAgree d m D L) a I, catWt d m D J := by
        rw [← sum_mul]; ring

end CritFPTAS.SC.Words.N
