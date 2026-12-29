import CritFPTAS.SCCutsPreStmts
import CritFPTAS.WalksPaths

/-!
# CUTS-PRE node [P6-ORIG] `p6_orig`: proof of `P6OrigStmt` (cuts.md:66)
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CritFPTAS.SCCutsPre.N

open CritFPTAS.SCCutsPre

section aux

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- `bPlus G d ∅ a x 0 = 0` when `G.Adj a x` (cuts.md:66). -/
private lemma bPlus_zero_of_adj {d : ℕ} {a x : V} (hadj : G.Adj a x) :
    bPlus G d ∅ a x 0 = 0 := by
  unfold bPlus
  have hfilt : (Walks.pfrom G x).filter
      (fun l => l.length = 0 + 1 ∧ a ∉ l ∧ ∀ v ∈ l.tail, v ∉ (∅ : Finset V)) = {[x]} := by
    ext l
    simp only [Finset.mem_filter, Walks.mem_pfrom, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hh, -, -⟩, hlen, -, -⟩
      match l, hh, hlen with
      | [y], hh, _ => simpa using hh
    · rintro rfl
      exact ⟨⟨rfl, List.nodup_singleton x, List.isChain_singleton x⟩, rfl,
        by simp [hadj.ne], by simp⟩
  rw [hfilt, Finset.sum_singleton, pow_zero, sub_self]

/-- Reversing a live prefix of length `J + 1` avoiding `a` matches `bPlus` (cuts.md:66). -/
private lemma sum_live_notMem_eq {d : ℕ} (hd : 1 ≤ d) {a x : V} {J : ℕ} (hJ : 1 ≤ J) :
    ∑ τ ∈ (Walks.liveSet G x).filter (fun τ => τ.length = J + 1 ∧ a ∉ τ), Walks.liveWt d τ =
      ((d : ℝ) / ((d : ℝ) + 1)) * (1 - bPlus G d ∅ a x J) := by
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
  unfold bPlus
  rw [sub_sub_cancel, Finset.mul_sum]
  refine Finset.sum_nbij' List.reverse List.reverse ?_ ?_ ?_ ?_ ?_
  · intro τ hτ
    simp only [Finset.mem_filter, Walks.mem_liveSet, Walks.IsLive, Walks.mem_pfrom] at hτ ⊢
    obtain ⟨⟨hlast, hnd, hch⟩, hlen, hna⟩ := hτ
    exact ⟨⟨by rwa [List.head?_reverse], List.nodup_reverse.2 hnd,
      List.isChain_reverse.2 (hch.imp fun _ _ h => h.symm)⟩,
      by simpa using hlen, by simpa using hna, fun _ _ => notMem_empty _⟩
  · intro l hl
    simp only [Finset.mem_filter, Walks.mem_liveSet, Walks.IsLive, Walks.mem_pfrom] at hl ⊢
    obtain ⟨⟨hh, hnd, hch⟩, hlen, hna, -⟩ := hl
    exact ⟨⟨by rwa [List.getLast?_reverse], List.nodup_reverse.2 hnd,
      List.isChain_reverse.2 (hch.imp fun _ _ h => h.symm)⟩,
      by simpa using hlen, by simpa using hna⟩
  · intro τ _; exact List.reverse_reverse τ
  · intro l _; exact List.reverse_reverse l
  · intro τ hτ
    have hlen : τ.length = J + 1 := (Finset.mem_filter.1 hτ).2.1
    unfold Walks.liveWt
    rw [if_neg (by omega), hlen]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : J ≠ 0)
    rw [show k + 1 + 1 - 2 = k by omega, pow_succ]
    field_simp

/-- Any live prefix from `x` of length `≥ 3` with head `a ∼ x` has `x ∈ backs` (cuts.md:66). -/
private lemma liveWt_le_mul_disp_of_head_adj {d : ℕ} (hd : 1 ≤ d)
    (hdeg : ∀ v, G.degree v ≤ d + 1) {a x : V} (hadj : G.Adj a x) {σ : List V}
    (hσ : Walks.IsLive G x σ) (hhead : σ.head? = some a) (h3 : 3 ≤ σ.length) :
    Walks.liveWt d σ ≤ (d : ℝ) * Walks.disp G d σ := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hmem : x ∈ Walks.backs G σ := by
    match σ, hσ, hhead, h3 with
    | u :: y :: z :: rest, hσ, hhead, _ =>
      have hu : u = a := by simpa using hhead
      subst hu
      have hlast : (z :: rest).getLast? = some x := by
        have := hσ.1
        rwa [List.getLast?_cons_cons, List.getLast?_cons_cons] at this
      have hx : x ∈ z :: rest := List.mem_of_getLast? hlast
      simp only [Walks.backs, Finset.mem_filter, SimpleGraph.mem_neighborFinset]
      exact ⟨hadj, hx⟩
  have hcard : (1 : ℝ) ≤ (Walks.backs G σ).card := by
    exact_mod_cast Finset.one_le_card.2 ⟨x, hmem⟩
  have hge := Walks.disp_ge_backs hd hdeg hσ
  have h1 : Walks.liveWt d σ ≤ Walks.liveWt d σ * (Walks.backs G σ).card := by
    nlinarith [Walks.liveWt_nonneg d σ]
  have h2 : Walks.liveWt d σ * (Walks.backs G σ).card ≤ (d : ℝ) * Walks.disp G d σ := by
    rw [div_le_iff₀ hd0] at hge
    linarith
  exact h1.trans h2

/-- Live prefixes of length `J + 1` hitting `a` after step 1 have total weight `≤ d · failProb` (cuts.md:66). -/
private lemma sum_live_hit_late_le {d : ℕ} (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    {a x : V} (hadj : G.Adj a x) (J : ℕ) :
    ∑ τ ∈ (Walks.liveSet G x).filter
        (fun τ => τ.length = J + 1 ∧ a ∈ τ ∧ ¬ [a, x] <:+ τ), Walks.liveWt d τ ≤
      (d : ℝ) * Walks.failProb G d (J + 1) x := by
  set S := (Walks.liveSet G x).filter
      (fun σ => σ.head? = some a ∧ 3 ≤ σ.length ∧ σ.length ≤ J + 1) with hS_def
  have hsub : (Walks.liveSet G x).filter
        (fun τ => τ.length = J + 1 ∧ a ∈ τ ∧ ¬ [a, x] <:+ τ) ⊆
      S.biUnion (fun σ => (Walks.liveSet G x).filter
        (fun τ => σ <:+ τ ∧ τ.length = J + 1)) := by
    intro τ hτ
    simp only [Finset.mem_filter, Walks.mem_liveSet] at hτ
    obtain ⟨hτl, hlen, ha, hna⟩ := hτ
    obtain ⟨s, t, rfl⟩ := List.append_of_mem ha
    have hsuf : a :: t <:+ s ++ a :: t := ⟨s, rfl⟩
    have hσl : Walks.IsLive G x (a :: t) := by
      refine ⟨?_, (List.nodup_append.1 hτl.2.1).2.1, (List.isChain_append.1 hτl.2.2).2.1⟩
      have := hτl.1
      rwa [List.getLast?_append_of_ne_nil s (List.cons_ne_nil a t)] at this
    have h3 : 3 ≤ (a :: t).length := by
      rcases t with _ | ⟨y, _ | ⟨z, rest⟩⟩
      · exact absurd (by simpa using hσl.1 : a = x) hadj.ne
      · have hy : y = x := by simpa using hσl.1
        subst hy
        exact absurd hsuf hna
      · simp only [List.length_cons]; omega
    have hσle : (a :: t).length ≤ J + 1 := hsuf.length_le.trans hlen.le
    refine Finset.mem_biUnion.2 ⟨a :: t, ?_, ?_⟩
    · simp only [S, Finset.mem_filter, Walks.mem_liveSet]
      exact ⟨hσl, rfl, h3, hσle⟩
    · simp only [Finset.mem_filter, Walks.mem_liveSet]
      exact ⟨hτl, hsuf, hlen⟩
  have h1 : ∑ τ ∈ (Walks.liveSet G x).filter
        (fun τ => τ.length = J + 1 ∧ a ∈ τ ∧ ¬ [a, x] <:+ τ), Walks.liveWt d τ ≤
      ∑ σ ∈ S, ∑ τ ∈ (Walks.liveSet G x).filter
        (fun τ => σ <:+ τ ∧ τ.length = J + 1), Walks.liveWt d τ :=
    (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Walks.liveWt_nonneg d _).trans
      (Walks.sum_biUnion_le_of_nonneg _ _ _ fun _ => Walks.liveWt_nonneg d _)
  have h2 : ∑ σ ∈ S, ∑ τ ∈ (Walks.liveSet G x).filter
        (fun τ => σ <:+ τ ∧ τ.length = J + 1), Walks.liveWt d τ ≤
      ∑ σ ∈ S, Walks.liveWt d σ :=
    Finset.sum_le_sum fun σ hσ =>
      Walks.sum_ext_len_le hd hdeg x (J + 1) σ ((Walks.mem_liveSet G).1 (Finset.mem_filter.1 hσ).1)
  have h3 : ∑ σ ∈ S, Walks.liveWt d σ ≤ ∑ σ ∈ S, (d : ℝ) * Walks.disp G d σ := by
    refine Finset.sum_le_sum fun σ hσ => ?_
    simp only [S, Finset.mem_filter, Walks.mem_liveSet] at hσ
    exact liveWt_le_mul_disp_of_head_adj hd hdeg hadj hσ.1 hσ.2.1 hσ.2.2.1
  have h4 : ∑ σ ∈ S, Walks.disp G d σ ≤ Walks.failProb G d (J + 1) x := by
    rw [← Walks.sum_disp_len d x (J + 1)]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun σ hσ _ =>
      Walks.disp_nonneg x hd hdeg (Finset.mem_filter.1 hσ).1
    intro σ hσ
    simp only [S, Finset.mem_filter] at hσ ⊢
    exact ⟨hσ.1, hσ.2.2.2⟩
  calc ∑ τ ∈ (Walks.liveSet G x).filter
        (fun τ => τ.length = J + 1 ∧ a ∈ τ ∧ ¬ [a, x] <:+ τ), Walks.liveWt d τ
      ≤ ∑ σ ∈ S, Walks.liveWt d σ := h1.trans h2
    _ ≤ ∑ σ ∈ S, (d : ℝ) * Walks.disp G d σ := h3
    _ = (d : ℝ) * ∑ σ ∈ S, Walks.disp G d σ := by rw [Finset.mul_sum]
    _ ≤ (d : ℝ) * Walks.failProb G d (J + 1) x :=
        mul_le_mul_of_nonneg_left h4 (by positivity)

end aux

/-- **[P6-ORIG]** (cuts.md:66). -/
theorem p6_orig_proof {d : ℕ} (hd : 2 ≤ d) : P6OrigStmt d := by
  have hd1 : 1 ≤ d := by omega
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
  have hd1p : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  refine ⟨((d : ℝ) + 1) ^ 2 / d, by positivity, fun V _ _ G _ hdeg a x J hadj => ?_⟩
  rcases Nat.eq_zero_or_pos J with rfl | hJ
  · rw [bPlus_zero_of_adj hadj]
    exact mul_nonneg (by positivity) (Walks.failProb_nonneg hd1 hdeg 1 x)
  · -- Split `survLen G d x (J + 1)` into three parts: avoiding `a`, first step `a`, later hit of `a`
    set L := (Walks.liveSet G x).filter (fun τ => τ.length = J + 1) with hL_def
    have hsplit1 : Walks.survLen G d x (J + 1) =
        ∑ τ ∈ L.filter (fun τ => a ∉ τ), Walks.liveWt d τ +
          ∑ τ ∈ L.filter (fun τ => a ∈ τ), Walks.liveWt d τ := by
      unfold Walks.survLen
      simpa [L, not_not] using (Finset.sum_filter_add_sum_filter_not L (fun τ => a ∉ τ)
        (Walks.liveWt d)).symm
    have hsplit2 : ∑ τ ∈ L.filter (fun τ => a ∈ τ), Walks.liveWt d τ =
        ∑ τ ∈ (L.filter (fun τ => a ∈ τ)).filter (fun τ => [a, x] <:+ τ), Walks.liveWt d τ +
          ∑ τ ∈ (L.filter (fun τ => a ∈ τ)).filter (fun τ => ¬ [a, x] <:+ τ), Walks.liveWt d τ :=
      (Finset.sum_filter_add_sum_filter_not _ (fun τ => [a, x] <:+ τ) (Walks.liveWt d)).symm
    have hpart1 : ∑ τ ∈ L.filter (fun τ => a ∉ τ), Walks.liveWt d τ =
        ((d : ℝ) / ((d : ℝ) + 1)) * (1 - bPlus G d ∅ a x J) := by
      rw [hL_def, Finset.filter_filter]
      exact sum_live_notMem_eq hd1 hJ
    have hax_live : Walks.IsLive G x [a, x] :=
      ⟨rfl, by simp [hadj.ne], List.isChain_cons_cons.2 ⟨hadj, List.isChain_singleton x⟩⟩
    have hpart2 : ∑ τ ∈ (L.filter (fun τ => a ∈ τ)).filter (fun τ => [a, x] <:+ τ),
          Walks.liveWt d τ ≤ ((d : ℝ) + 1)⁻¹ := by
      have hsub : (L.filter (fun τ => a ∈ τ)).filter (fun τ => [a, x] <:+ τ) ⊆
          (Walks.liveSet G x).filter (fun τ => [a, x] <:+ τ ∧ τ.length = J + 1) := by
        intro τ hτ
        simp only [L, Finset.mem_filter] at hτ ⊢
        exact ⟨hτ.1.1.1, hτ.2, hτ.1.1.2⟩
      have hle := (Finset.sum_le_sum_of_subset_of_nonneg hsub
          fun _ _ _ => Walks.liveWt_nonneg d _).trans
        (Walks.sum_ext_len_le hd1 hdeg x (J + 1) [a, x] hax_live)
      simpa [Walks.liveWt] using hle
    have hpart3 : ∑ τ ∈ (L.filter (fun τ => a ∈ τ)).filter (fun τ => ¬ [a, x] <:+ τ),
          Walks.liveWt d τ ≤ (d : ℝ) * Walks.failProb G d (J + 1) x := by
      have heq : (L.filter (fun τ => a ∈ τ)).filter (fun τ => ¬ [a, x] <:+ τ) =
          (Walks.liveSet G x).filter
            (fun τ => τ.length = J + 1 ∧ a ∈ τ ∧ ¬ [a, x] <:+ τ) := by
        ext τ; simp only [L, Finset.mem_filter]; tauto
      rw [heq]
      exact sum_live_hit_late_le hd1 hdeg hadj J
    have hsurv : Walks.survLen G d x (J + 1) ≤
        ((d : ℝ) / ((d : ℝ) + 1)) * (1 - bPlus G d ∅ a x J) +
          ((d : ℝ) + 1)⁻¹ + (d : ℝ) * Walks.failProb G d (J + 1) x := by
      linarith [hsplit1, hsplit2, hpart1, hpart2, hpart3]
    have hmono : Walks.failProb G d J x ≤ Walks.failProb G d (J + 1) x :=
      Walks.failProb_mono hd1 hdeg x (Nat.le_succ J)
    have hfp : Walks.failProb G d J x = 1 - Walks.survLen G d x (J + 1) :=
      Walks.failProb_eq d J x
    have hkey : ((d : ℝ) / ((d : ℝ) + 1)) * bPlus G d ∅ a x J ≤
        ((d : ℝ) + 1) * Walks.failProb G d (J + 1) x := by
      have hid : ((d : ℝ) / ((d : ℝ) + 1)) * (1 - bPlus G d ∅ a x J) + ((d : ℝ) + 1)⁻¹ =
          1 - ((d : ℝ) / ((d : ℝ) + 1)) * bPlus G d ∅ a x J := by
        field_simp; ring
      linarith
    have hmul := mul_le_mul_of_nonneg_left hkey (show (0 : ℝ) ≤ ((d : ℝ) + 1) / d by positivity)
    have hlhs : ((d : ℝ) + 1) / d * ((d : ℝ) / ((d : ℝ) + 1) * bPlus G d ∅ a x J) =
        bPlus G d ∅ a x J := by field_simp
    have hrhs : ((d : ℝ) + 1) / d * (((d : ℝ) + 1) * Walks.failProb G d (J + 1) x) =
        ((d : ℝ) + 1) ^ 2 / d * Walks.failProb G d (J + 1) x := by ring
    linarith

end CritFPTAS.SCCutsPre.N

#print axioms CritFPTAS.SCCutsPre.N.p6_orig_proof
