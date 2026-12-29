import CritFPTAS.SCClkSibMajDefs

/-!
# SIB-MAJ node [ARM-RET] `arm_ret`: proof of `ArmRetStmt d`

Source: `paper/parts/pathpairs.tex:144-154` (retained); `proof/clocks.md:400-405` ((C29)).
Frozen statement: `SCClkSibMajNodes.lean:70` (`SCClkSibMajDefs.lean:1866`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace CritFPTAS
namespace SCClkSib
namespace SM
namespace N

open Finset SimpleGraph SCClkRows SCClkRows.NP

section helpers

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Regularity is preserved under reversing a vertex list. -/
private lemma armRegular_reverse {G : SimpleGraph V} {pass : V → Prop} {R : ℕ} {l : List V}
    (h : ArmRegular G pass R l) : ArmRegular G pass R l.reverse := by
  obtain ⟨hnd, hpass, hsep⟩ := h
  refine ⟨List.nodup_reverse.mpr hnd, fun y hy => hpass y (List.mem_reverse.mp hy), ?_⟩
  intro a b ha hb hab q
  have hl : l.reverse.length = l.length := List.length_reverse
  have ha' : l.length - 1 - b < l.length := by omega
  have hb' : l.length - 1 - a < l.length := by omega
  have hab' : l.length - 1 - b < l.length - 1 - a := by omega
  have ea : l.reverse[b] = l[l.length - 1 - b] := List.getElem_reverse hb
  have eb : l.reverse[a] = l[l.length - 1 - a] := List.getElem_reverse ha
  have hq := hsep (l.length - 1 - b) (l.length - 1 - a) ha' hb' hab' (q.reverse.copy ea eb)
  have hdiff : l.length - 1 - a - (l.length - 1 - b) = b - a := by omega
  simpa [hdiff] using hq

/-- Reversing an adjacency chain preserves `IsChain` for any `SimpleGraph`. -/
private lemma isChain_adj_reverse {H : SimpleGraph V} {l : List V} (h : l.IsChain H.Adj) :
    l.reverse.IsChain H.Adj :=
  List.isChain_reverse.mpr (h.imp fun _ _ hadj => hadj.symm)

/-- `retPos i ρT` is strictly increasing. -/
private lemma retPos_pairwise_lt (i : V) (ρT : List (V × ℕ)) :
    (retPos i ρT).Pairwise (· < ·) := by
  unfold retPos
  exact List.Pairwise.filter _ List.pairwise_lt_range

/-- Membership characterization for `retPos i ρT`. -/
private lemma mem_retPos_iff (i : V) (ρT : List (V × ℕ)) (q : ℕ) :
    q ∈ retPos i ρT ↔
      q + 1 < ρT.length ∧
        (ρT.reverse.getD q (i, 0)).2 = (ρT.reverse.getD (q + 1) (i, 0)).2 ∧
        (ρT.reverse.getD q (i, 0)).1 ≠ i := by
  unfold retPos
  simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨-, h1, h2, h3⟩; exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨by omega, h1, h2, h3⟩

/-- The `n`-th element of `retPos` belongs to `retPos` when `n < (retPos i ρT).length`. -/
private lemma retPos_getD_mem (i : V) (ρT : List (V × ℕ)) {n : ℕ}
    (hn : n < (retPos i ρT).length) : (retPos i ρT).getD n 0 ∈ retPos i ρT := by
  rw [List.getD_eq_getElem _ _ hn]
  exact List.getElem_mem hn

/-- The `n`-th element of `retPos` is strictly less than the `(n+1)`-th. -/
private lemma retPos_strictMono (i : V) (ρT : List (V × ℕ)) {a b : ℕ}
    (hb : b < (retPos i ρT).length) (hab : a < b) :
    (retPos i ρT).getD a 0 < (retPos i ρT).getD b 0 := by
  have ha : a < (retPos i ρT).length := hab.trans hb
  rw [List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ hb]
  exact (List.pairwise_iff_getElem.mp (retPos_pairwise_lt i ρT)) a b ha hb hab

/-- Monotonicity of `retPos` indexing for `a ≤ b`. -/
private lemma retPos_mono (i : V) (ρT : List (V × ℕ)) {a b : ℕ}
    (hb : b < (retPos i ρT).length) (hab : a ≤ b) :
    (retPos i ρT).getD a 0 ≤ (retPos i ρT).getD b 0 := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · exact (retPos_strictMono i ρT hb hlt).le

/-- Splitting `ρT.reverse` as `(x, 0) :: ρT.dropLast.reverse` from `RetOK`. -/
private lemma retOK_reverse_eq {G : SimpleGraph V} [DecidableRel G.Adj] {T : Finset V} {d : ℕ}
    {i : V} {S D D' C₁ : ℕ} {σ : List (ℕ × ℕ)} {x : V} {ρT : List (V × ℕ)}
    (hOK : RetOK G T d i S D D' C₁ σ x ρT) :
    ρT.reverse = (x, 0) :: ρT.dropLast.reverse := by
  have hne : ρT ≠ [] := by
    intro h
    have := hOK.1
    simp [h] at this
  have hgl : ρT.getLast hne = (x, 0) := by
    have := hOK.1
    rw [List.getLast?_eq_some_getLast hne, Option.some.injEq] at this
    exact this
  have happ : ρT = ρT.dropLast ++ [(x, 0)] := by
    rw [← hgl, List.dropLast_append_getLast hne]
  conv_lhs => rw [happ]
  simp

/-- Tag at position `0` of `ρT.reverse` is `0`. -/
private lemma retOK_tag_zero {G : SimpleGraph V} [DecidableRel G.Adj] {T : Finset V} {d : ℕ}
    {i : V} {S D D' C₁ : ℕ} {σ : List (ℕ × ℕ)} {x : V} {ρT : List (V × ℕ)}
    (hOK : RetOK G T d i S D D' C₁ σ x ρT) :
    (ρT.reverse.getD 0 (i, 0)).2 = 0 := by
  rw [retOK_reverse_eq hOK]
  rfl

/-- Tags at positive positions of `ρT.reverse` lie in `[1, σ.length + 1]`. -/
private lemma retOK_tag_pos_bounds {G : SimpleGraph V} [DecidableRel G.Adj] {T : Finset V} {d : ℕ}
    {i : V} {S D D' C₁ : ℕ} {σ : List (ℕ × ℕ)} {x : V} {ρT : List (V × ℕ)}
    (hOK : RetOK G T d i S D D' C₁ σ x ρT) {q : ℕ} (hq1 : 1 ≤ q) (hq2 : q < ρT.length) :
    1 ≤ (ρT.reverse.getD q (i, 0)).2 ∧ (ρT.reverse.getD q (i, 0)).2 ≤ σ.length + 1 := by
  have hrev := retOK_reverse_eq hOK
  have hlen : ρT.dropLast.reverse.length + 1 = ρT.length := by
    have := congrArg List.length hrev
    simpa using this.symm
  cases q with
  | zero => omega
  | succ q' =>
    have hq' : q' < ρT.dropLast.reverse.length := by omega
    have hget : ρT.reverse.getD (q' + 1) (i, 0) = ρT.dropLast.reverse[q'] := by
      rw [hrev, List.getD_cons_succ, List.getD_eq_getElem _ _ hq']
    rw [hget]
    exact hOK.2.1 _ (List.mem_reverse.mp (List.getElem_mem hq'))

/-- Tags along `ρT.reverse` are nondecreasing. -/
private lemma retOK_tag_mono {G : SimpleGraph V} [DecidableRel G.Adj] {T : Finset V} {d : ℕ}
    {i : V} {S D D' C₁ : ℕ} {σ : List (ℕ × ℕ)} {x : V} {ρT : List (V × ℕ)}
    (hOK : RetOK G T d i S D D' C₁ σ x ρT) {a b : ℕ} (hb : b < ρT.length) (hab : a ≤ b) :
    (ρT.reverse.getD a (i, 0)).2 ≤ (ρT.reverse.getD b (i, 0)).2 := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · have hpair : (ρT.reverse.map Prod.snd).Pairwise (· ≤ ·) := by
      rw [List.map_reverse]
      exact List.pairwise_reverse.mpr hOK.2.2.1
    have ha : a < (ρT.reverse.map Prod.snd).length := by simp; omega
    have hb' : b < (ρT.reverse.map Prod.snd).length := by simp; omega
    have hle := (List.pairwise_iff_getElem.mp hpair) a b ha hb' hlt
    have ha0 : a < ρT.reverse.length := by simp; omega
    have hb0 : b < ρT.reverse.length := by simp; omega
    rw [List.getD_eq_getElem _ _ ha0, List.getD_eq_getElem _ _ hb0]
    simpa using hle

/-- Every position in `retPos i ρT` is at least `1` and strictly less than `ρT.length - 1`. -/
private lemma retOK_pos_bounds {G : SimpleGraph V} [DecidableRel G.Adj] {T : Finset V} {d : ℕ}
    {i : V} {S D D' C₁ : ℕ} {σ : List (ℕ × ℕ)} {x : V} {ρT : List (V × ℕ)}
    (hOK : RetOK G T d i S D D' C₁ σ x ρT) {q : ℕ} (hq : q ∈ retPos i ρT) :
    1 ≤ q ∧ q + 1 < ρT.length := by
  rw [mem_retPos_iff] at hq
  refine ⟨?_, hq.1⟩
  by_contra h0
  have hq0 : q = 0 := by omega
  subst hq0
  have hz := retOK_tag_zero hOK
  have h1 := (retOK_tag_pos_bounds hOK le_rfl hq.1).1
  have hq_eq : (ρT.reverse.getD 0 (i, 0)).2 = (ρT.reverse.getD 1 (i, 0)).2 := hq.2.1
  omega

/-- Consecutive vertices along `ρT.reverse` are adjacent in `restr G T`. -/
private lemma retOK_rev_adj {G : SimpleGraph V} [DecidableRel G.Adj] {T : Finset V} {d : ℕ}
    {i : V} {S D D' C₁ : ℕ} {σ : List (ℕ × ℕ)} {x : V} {ρT : List (V × ℕ)}
    (hOK : RetOK G T d i S D D' C₁ σ x ρT) {q : ℕ} (hq : q + 1 < ρT.length) :
    (restr G T).Adj (ρT.reverse.getD q (i, 0)).1 (ρT.reverse.getD (q + 1) (i, 0)).1 := by
  have hch : (ρT.reverse.map Prod.fst).IsChain (restr G T).Adj := by
    rw [List.map_reverse]
    exact isChain_adj_reverse hOK.2.2.2.2.1
  have hget := List.isChain_iff_getElem.mp hch q (by simp; omega)
  have hq0 : q < ρT.reverse.length := by simp; omega
  have hq1 : q + 1 < ρT.reverse.length := by simp; omega
  rw [List.getD_eq_getElem _ _ hq0, List.getD_eq_getElem _ _ hq1]
  simpa using hget

/-- `retList 2 i ρT` satisfies `PrescSeg G T`. -/
private lemma retList_prescSeg {G : SimpleGraph V} [DecidableRel G.Adj] {T : Finset V} {d : ℕ}
    {i : V} {S D D' C₁ : ℕ} {σ : List (ℕ × ℕ)} {x : V} {ρT : List (V × ℕ)}
    (hOK : RetOK G T d i S D D' C₁ σ x ρT) :
    PrescSeg G T (retList 2 i ρT) := by
  refine ⟨fun _ => by simp [retList], fun n hn => ⟨rfl, ?_, ?_⟩⟩
  · intro hst
    simp only [retList, decide_eq_false_iff_not, not_or, not_ne_iff] at hst
    have hpos_mem : (retPos i ρT).getD n 0 ∈ retPos i ρT := by
      rw [List.getD_eq_getElem _ _ hn]
      exact List.getElem_mem hn
    have hb := retOK_pos_bounds hOK hpos_mem
    have hsub : (retPos i ρT).getD n 0 - 1 = (retPos i ρT).getD (n - 1) 0 := by omega
    refine ⟨by omega, ?_, ?_⟩
    · simp only [retList, hsub]
    · simp only [retList]
      have hadj := retOK_rev_adj hOK (q := (retPos i ρT).getD (n - 1) 0) (by omega)
      rwa [hst.2] at hadj
  · intro _
    have hpos_mem : (retPos i ρT).getD n 0 ∈ retPos i ρT := by
      rw [List.getD_eq_getElem _ _ hn]
      exact List.getElem_mem hn
    have hb := retOK_pos_bounds hOK hpos_mem
    refine ⟨(ρT.reverse.getD ((retPos i ρT).getD n 0 - 1) (i, 0)).1, rfl, ?_⟩
    have hadj := retOK_rev_adj hOK (q := (retPos i ρT).getD n 0 - 1) (by omega)
    have heq : (retPos i ρT).getD n 0 - 1 + 1 = (retPos i ρT).getD n 0 := by omega
    simpa only [retList, heq] using hadj

/-- `retKt` is constant on every segment of `retList`. -/
private lemma retKt_ktSeg (σ : List (ℕ × ℕ)) (k : ℕ) (i : V) (ρT : List (V × ℕ)) :
    KtSeg (retList 2 i ρT) (retKt σ k i ρT) := by
  intro n hn hst
  change n < (retPos i ρT).length at hn
  simp only [retList, decide_eq_false_iff_not, not_or, not_ne_iff] at hst
  have hprev : n - 1 < (retPos i ρT).length := by omega
  have hmem : (retPos i ρT).getD (n - 1) 0 ∈ retPos i ρT := retPos_getD_mem i ρT hprev
  have htag := ((mem_retPos_iff i ρT _).mp hmem).2.1
  rw [hst.2] at htag
  unfold retKt
  rw [htag]

/-- Every observation step of `retKt` is at most `k` under `ShapeOK k σ`. -/
private lemma retKt_le {σ : List (ℕ × ℕ)} {k : ℕ} (hσ : ShapeOK k σ) (i : V)
    (ρT : List (V × ℕ)) (n : ℕ) :
    retKt σ k i ρT n ≤ k := by
  unfold retKt
  split_ifs with h
  · have hlt : (ρT.reverse.getD ((retPos i ρT).getD n 0) (i, 0)).2 - 1 < σ.length := by omega
    rw [List.getD_eq_getElem _ _ hlt]
    exact (hσ.1 _ (List.getElem_mem hlt)).le
  · exact le_rfl

/-- An index strictly between consecutive elements of `retPos` is not in `retPos`. -/
private lemma not_mem_retPos_between (i : V) (ρT : List (V × ℕ)) {n r : ℕ}
    (hn1 : 1 ≤ n) (hn : n < (retPos i ρT).length)
    (hlo : (retPos i ρT).getD (n - 1) 0 < r) (hhi : r < (retPos i ρT).getD n 0) :
    r ∉ retPos i ρT := by
  intro hr
  obtain ⟨m, hm, hmr⟩ := List.getElem_of_mem hr
  have hmr' : (retPos i ρT).getD m 0 = r := by rw [List.getD_eq_getElem _ _ hm, hmr]
  have h1 : n - 1 < m := by
    by_contra hle
    have hmono := retPos_mono i ρT (by omega : n - 1 < (retPos i ρT).length) (Nat.le_of_not_lt hle)
    omega
  have h2 : m < n := by
    by_contra hle
    have hmono := retPos_mono i ρT hm (Nat.le_of_not_lt hle)
    omega
  omega

/-- Distinct indices in `ρT.reverse` carry distinct vertices (from `Nodup` in `ArmRegular`). -/
private lemma retOK_vtx_inj {G : SimpleGraph V} [DecidableRel G.Adj] {T : Finset V} {d : ℕ}
    {i : V} {S D D' C₁ : ℕ} {σ : List (ℕ × ℕ)} {x : V} {ρT : List (V × ℕ)}
    (hOK : RetOK G T d i S D D' C₁ σ x ρT) {a b : ℕ} (ha : a < ρT.length) (hb : b < ρT.length)
    (heq : (ρT.reverse.getD a (i, 0)).1 = (ρT.reverse.getD b (i, 0)).1) : a = b := by
  have hnd : (ρT.reverse.map Prod.fst).Nodup := by
    rw [List.map_reverse]
    exact List.nodup_reverse.mpr hOK.2.2.2.1.1
  have ha' : a < (ρT.reverse.map Prod.fst).length := by simp; omega
  have hb' : b < (ρT.reverse.map Prod.fst).length := by simp; omega
  have ha0 : a < ρT.reverse.length := by simp; omega
  have hb0 : b < ρT.reverse.length := by simp; omega
  rw [List.getD_eq_getElem _ _ ha0, List.getD_eq_getElem _ _ hb0] at heq
  have hget : (fun k : Fin (ρT.reverse.map Prod.fst).length => (ρT.reverse.map Prod.fst)[k.1]) ⟨a, ha'⟩ =
      (fun k : Fin (ρT.reverse.map Prod.fst).length => (ρT.reverse.map Prod.fst)[k.1]) ⟨b, hb'⟩ := by
    simpa [List.getElem_map] using heq
  exact congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnd) hget)

/-- The number of segments of `retList 2 i ρT` is at most `σ.length + 2`. -/
private lemma segCount_retList_le {G : SimpleGraph V} [DecidableRel G.Adj] {T : Finset V} {d : ℕ}
    {i : V} {S D D' C₁ : ℕ} {σ : List (ℕ × ℕ)} {x : V} {ρT : List (V × ℕ)}
    (hOK : RetOK G T d i S D D' C₁ σ x ρT) :
    segCount (retList 2 i ρT) ≤ σ.length + 2 := by
  let L := retList 2 i ρT
  let pos : ℕ → ℕ := fun n => (retPos i ρT).getD n 0
  let tag : ℕ → ℕ := fun q => (ρT.reverse.getD q (i, 0)).2
  let S0 : Finset ℕ := {0}
  let S1 : Finset ℕ := (range L.N).filter (fun n => 1 ≤ n ∧ tag (pos (n - 1)) < tag (pos n))
  let S2 : Finset ℕ := (range L.N).filter (fun n =>
    1 ≤ n ∧ pos (n - 1) + 1 ≠ pos n ∧ tag (pos (n - 1)) = tag (pos n))
  have hsub : (range L.N).filter (fun n => L.start n = true) ⊆ S0 ∪ (S1 ∪ S2) := by
    intro n hn
    rw [mem_filter] at hn
    obtain ⟨hnr, hst⟩ := hn
    have hnL : n < (retPos i ρT).length := mem_range.mp hnr
    by_cases h0 : n = 0
    · subst h0; exact mem_union_left _ (mem_singleton_self 0)
    · have hn1 : 1 ≤ n := by omega
      simp only [L, retList, decide_eq_true_eq, h0, false_or] at hst
      have hpos_lt : pos (n - 1) < pos n := retPos_strictMono i ρT hnL (by omega)
      have hpos_mem : pos n ∈ retPos i ρT := retPos_getD_mem i ρT hnL
      have hpos_lt_len : pos n < ρT.length := by
        have := (retOK_pos_bounds hOK hpos_mem).2; omega
      have htag_le : tag (pos (n - 1)) ≤ tag (pos n) := retOK_tag_mono hOK hpos_lt_len hpos_lt.le
      rcases lt_or_eq_of_le htag_le with hlt | heq
      · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hnr, hn1, hlt⟩))
      · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hnr, hn1, hst, heq⟩))
  have hcard1 : S1.card ≤ σ.length := by
    have himg : S1.card ≤ (Finset.Icc 2 (σ.length + 1)).card := by
      refine Finset.card_le_card_of_injOn (fun n => tag (pos n)) ?_ ?_
      · intro n hn
        obtain ⟨hnr, hn1, hlt⟩ := mem_filter.mp hn
        have hnL : n < (retPos i ρT).length := mem_range.mp hnr
        have hpm1 : pos (n - 1) ∈ retPos i ρT := retPos_getD_mem i ρT (by omega)
        have hpm2 : pos n ∈ retPos i ρT := retPos_getD_mem i ρT hnL
        have hb1 := retOK_pos_bounds hOK hpm1
        have hb2 := retOK_pos_bounds hOK hpm2
        have ht1 : 1 ≤ tag (pos (n - 1)) := (retOK_tag_pos_bounds hOK hb1.1 (by omega)).1
        have ht2 : tag (pos n) ≤ σ.length + 1 := (retOK_tag_pos_bounds hOK hb2.1 (by omega)).2
        exact Finset.mem_Icc.mpr ⟨by dsimp only; omega, ht2⟩
      · intro a ha b hb hab
        by_contra hne
        have hlt_case : ∀ x y, x ∈ S1 → y ∈ S1 → x < y → tag (pos x) < tag (pos y) := by
          intro x y hx hy hxy
          have hyL : y < (retPos i ρT).length := mem_range.mp (mem_filter.mp hy).1
          have hy_lt : tag (pos (y - 1)) < tag (pos y) := (mem_filter.mp hy).2.2
          have hpos_le : pos x ≤ pos (y - 1) := retPos_mono i ρT (by omega) (by omega)
          have hpm : pos (y - 1) ∈ retPos i ρT := retPos_getD_mem i ρT (by omega)
          have hplen : pos (y - 1) < ρT.length := by
            have := (retOK_pos_bounds hOK hpm).2; omega
          exact lt_of_le_of_lt (retOK_tag_mono hOK hplen hpos_le) hy_lt
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact (hlt_case a b ha hb hlt).ne hab
        · exact (hlt_case b a hb ha hgt).ne hab.symm
    have hIcc : (Finset.Icc 2 (σ.length + 1)).card = σ.length := by
      rw [Nat.card_Icc]; omega
    omega
  have hcard2 : S2.card ≤ 1 := by
    refine Finset.card_le_one.mpr fun a ha b hb => ?_
    have hhit : ∀ n ∈ S2, pos (n - 1) + 1 < ρT.length ∧
        (ρT.reverse.getD (pos (n - 1) + 1) (i, 0)).1 = i := by
      intro n hn
      obtain ⟨hnr, hn1, hne, hteq⟩ := mem_filter.mp hn
      have hnL : n < (retPos i ρT).length := mem_range.mp hnr
      have hpos_lt : pos (n - 1) < pos n := retPos_strictMono i ρT hnL (by omega)
      have hpm : pos n ∈ retPos i ρT := retPos_getD_mem i ρT hnL
      have hpn_len : pos n < ρT.length := by
        have := (retOK_pos_bounds hOK hpm).2; omega
      have hr_lt : pos (n - 1) + 1 < pos n := by omega
      have hnot : pos (n - 1) + 1 ∉ retPos i ρT :=
        not_mem_retPos_between i ρT hn1 hnL (Nat.lt_succ_self _) hr_lt
      have ht1 : tag (pos (n - 1)) ≤ tag (pos (n - 1) + 1) :=
        retOK_tag_mono hOK (by omega) (by omega)
      have ht2 : tag (pos (n - 1) + 1) ≤ tag (pos (n - 1) + 2) :=
        retOK_tag_mono hOK (by omega) (by omega)
      have ht3 : tag (pos (n - 1) + 2) ≤ tag (pos n) :=
        retOK_tag_mono hOK hpn_len (by omega)
      have hteq' : tag (pos (n - 1) + 1) = tag (pos (n - 1) + 2) := by omega
      refine ⟨by omega, ?_⟩
      by_contra hne_i
      exact hnot ((mem_retPos_iff i ρT _).mpr ⟨by omega, hteq', hne_i⟩)
    obtain ⟨ha_lt, ha_eq⟩ := hhit a ha
    obtain ⟨hb_lt, hb_eq⟩ := hhit b hb
    have hidx : pos (a - 1) + 1 = pos (b - 1) + 1 :=
      retOK_vtx_inj hOK ha_lt hb_lt (ha_eq.trans hb_eq.symm)
    by_contra hne
    have haL : a < (retPos i ρT).length := mem_range.mp (mem_filter.mp ha).1
    have hbL : b < (retPos i ρT).length := mem_range.mp (mem_filter.mp hb).1
    have ha1 : 1 ≤ a := (mem_filter.mp ha).2.1
    have hb1 : 1 ≤ b := (mem_filter.mp hb).2.1
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : pos (a - 1) < pos a := retPos_strictMono i ρT haL (by omega)
      have h2 : pos a ≤ pos (b - 1) := retPos_mono i ρT (by omega) (by omega)
      omega
    · have h1 : pos (b - 1) < pos b := retPos_strictMono i ρT hbL (by omega)
      have h2 : pos b ≤ pos (a - 1) := retPos_mono i ρT (by omega) (by omega)
      omega
  unfold segCount
  calc ((range L.N).filter (fun n => L.start n = true)).card
      ≤ (S0 ∪ (S1 ∪ S2)).card := Finset.card_le_card hsub
    _ ≤ S0.card + (S1 ∪ S2).card := Finset.card_union_le _ _
    _ ≤ S0.card + (S1.card + S2.card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
    _ ≤ 1 + (σ.length + 1) := by simp [S0]; omega
    _ = σ.length + 2 := by omega

/-- Expressing the length of a filtered list via a filtered `Finset.range`. -/
private lemma length_filter_eq_card_range {α : Type*} (l : List α) (d₀ : α) (P : α → Bool) :
    (l.filter P).length = ((range l.length).filter (fun q => P (l.getD q d₀) = true)).card := by
  have hl : l = (List.range l.length).map (fun q => l.getD q d₀) := by
    apply List.ext_getElem (by simp)
    intro q h1 h2
    rw [List.getElem_map, List.getElem_range, List.getD_eq_getElem _ _ h1]
  have hlen : (l.filter P).length =
      ((List.range l.length).filter (fun q => P (l.getD q d₀))).length := by
    conv_lhs => rw [hl]
    rw [List.filter_map, List.length_map]
    rfl
  rw [hlen]
  have hnd : ((List.range l.length).filter (fun q => P (l.getD q d₀))).Nodup :=
    List.Nodup.filter _ List.nodup_range
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1
  ext q
  simp

/-- At least `retMain σ ρT - 2` retained pivots belong to the main piece (and thus use step `k`). -/
private lemma retMain_le_card_main {G : SimpleGraph V} [DecidableRel G.Adj] {T : Finset V} {d : ℕ}
    {i : V} {S D D' C₁ : ℕ} {σ : List (ℕ × ℕ)} {x : V} {ρT : List (V × ℕ)}
    (hOK : RetOK G T d i S D D' C₁ σ x ρT) :
    retMain σ ρT ≤
      ((range (retList 2 i ρT).N).filter (fun n =>
        (ρT.reverse.getD ((retPos i ρT).getD n 0) (i, 0)).2 = σ.length + 1)).card + 2 := by
  set M_idx := (range ρT.length).filter (fun q => (ρT.reverse.getD q (i, 0)).2 = σ.length + 1)
  set M_ret := M_idx.filter (fun q => q + 1 < ρT.length ∧ (ρT.reverse.getD q (i, 0)).1 ≠ i)
  set M_i := (range ρT.length).filter (fun q => (ρT.reverse.getD q (i, 0)).1 = i)
  set N_main := (range (retList 2 i ρT).N).filter (fun n =>
    (ρT.reverse.getD ((retPos i ρT).getD n 0) (i, 0)).2 = σ.length + 1)
  have hretMain : retMain σ ρT = M_idx.card := by
    unfold retMain
    rw [← List.length_reverse, ← List.filter_reverse]
    rw [length_filter_eq_card_range ρT.reverse (i, 0)]
    simp [M_idx]
  have hsub : M_idx ⊆ M_ret ∪ ({ρT.length - 1} ∪ M_i) := by
    intro q hq
    obtain ⟨hqr, htag⟩ := mem_filter.mp hq
    have hq_lt : q < ρT.length := mem_range.mp hqr
    by_cases hlast : q + 1 < ρT.length
    · by_cases hi : (ρT.reverse.getD q (i, 0)).1 = i
      · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hqr, hi⟩))
      · exact mem_union_left _ (mem_filter.mpr ⟨hq, hlast, hi⟩)
    · exact mem_union_right _ (mem_union_left _ (mem_singleton.mpr (by omega)))
  have hcard_i : M_i.card ≤ 1 := by
    refine Finset.card_le_one.mpr fun a ha b hb => ?_
    obtain ⟨har, hae⟩ := mem_filter.mp ha
    obtain ⟨hbr, hbe⟩ := mem_filter.mp hb
    exact retOK_vtx_inj hOK (mem_range.mp har) (mem_range.mp hbr) (hae.trans hbe.symm)
  have hcard_ret : M_ret.card ≤ N_main.card := by
    have hmem_retPos : ∀ q ∈ M_ret, q ∈ retPos i ρT := by
      intro q hq
      obtain ⟨hqM, hq1, hqi⟩ := mem_filter.mp hq
      obtain ⟨_, htag⟩ := mem_filter.mp hqM
      have htag1_ge : σ.length + 1 ≤ (ρT.reverse.getD (q + 1) (i, 0)).2 := by
        rw [← htag]
        exact retOK_tag_mono hOK hq1 (Nat.le_succ q)
      have htag1_le : (ρT.reverse.getD (q + 1) (i, 0)).2 ≤ σ.length + 1 :=
        (retOK_tag_pos_bounds hOK (by omega) hq1).2
      exact (mem_retPos_iff i ρT q).mpr ⟨hq1, by omega, hqi⟩
    have himg : M_ret ⊆ N_main.image (fun n => (retPos i ρT).getD n 0) := by
      intro q hq
      obtain ⟨n, hn, hnq⟩ := List.getElem_of_mem (hmem_retPos q hq)
      have hnq' : (retPos i ρT).getD n 0 = q := by rw [List.getD_eq_getElem _ _ hn, hnq]
      have htag : (ρT.reverse.getD q (i, 0)).2 = σ.length + 1 :=
        (mem_filter.mp (mem_filter.mp hq).1).2
      exact mem_image.mpr ⟨n, mem_filter.mpr ⟨mem_range.mpr hn, by rw [hnq', htag]⟩, hnq'⟩
    exact (Finset.card_le_card himg).trans Finset.card_image_le
  rw [hretMain]
  calc M_idx.card
      ≤ (M_ret ∪ ({ρT.length - 1} ∪ M_i)).card := Finset.card_le_card hsub
    _ ≤ M_ret.card + ({ρT.length - 1} ∪ M_i).card := Finset.card_union_le _ _
    _ ≤ M_ret.card + (({ρT.length - 1} : Finset ℕ).card + M_i.card) :=
        Nat.add_le_add_left (Finset.card_union_le _ _) _
    _ ≤ N_main.card + 2 := by simp only [card_singleton]; omega

/-- Lower bound on the sum of observation times over the retained pivots in terms of `retMain`. -/
private lemma sum_gridT_retKt_ge {G : SimpleGraph V} [DecidableRel G.Adj] {T : Finset V} {d : ℕ}
    {i : V} {S D D' C₁ : ℕ} {σ : List (ℕ × ℕ)} {x : V} {ρT : List (V × ℕ)}
    (hOK : RetOK G T d i S D D' C₁ σ x ρT) {δ : ℝ} (hδ : 0 ≤ δ) (j k : ℕ) :
    ((retMain σ ρT : ℝ) - 2) * SCClock.gridT (epsJ δ (j + 1)) k ≤
      ∑ n ∈ range (retList 2 i ρT).N, SCClock.gridT (epsJ δ (j + 1)) (retKt σ k i ρT n) := by
  set L := retList 2 i ρT
  set N_main := (range L.N).filter (fun n =>
    (ρT.reverse.getD ((retPos i ρT).getD n 0) (i, 0)).2 = σ.length + 1)
  have hkt : ∀ n ∈ N_main, retKt σ k i ρT n = k := by
    intro n hn
    have htag := (mem_filter.mp hn).2
    unfold retKt
    rw [htag]
    simp
  have hsub : ∑ n ∈ N_main, SCClock.gridT (epsJ δ (j + 1)) (retKt σ k i ρT n) ≤
      ∑ n ∈ range L.N, SCClock.gridT (epsJ δ (j + 1)) (retKt σ k i ρT n) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun n _ _ => rd_gridT_nonneg hδ j _)
  have heq : ∑ n ∈ N_main, SCClock.gridT (epsJ δ (j + 1)) (retKt σ k i ρT n) =
      (N_main.card : ℝ) * SCClock.gridT (epsJ δ (j + 1)) k := by
    rw [Finset.sum_congr rfl fun n hn => by rw [hkt n hn], Finset.sum_const, nsmul_eq_mul]
  have hcard : (retMain σ ρT : ℝ) - 2 ≤ (N_main.card : ℝ) := by
    have hnat := retMain_le_card_main hOK
    have hR : (retMain σ ρT : ℝ) ≤ (N_main.card : ℝ) + 2 := by exact_mod_cast hnat
    linarith
  have hmul : ((retMain σ ρT : ℝ) - 2) * SCClock.gridT (epsJ δ (j + 1)) k ≤
      (N_main.card : ℝ) * SCClock.gridT (epsJ δ (j + 1)) k :=
    mul_le_mul_of_nonneg_right hcard (rd_gridT_nonneg hδ j k)
  linarith

end helpers

/-- **[ARM-RET]** `pathpairs.tex:144-154` (retained); `clocks.md:400-405` ((C29)). -/
theorem arm_ret_proof {d : ℕ} (hd : 2 ≤ d) (H_presc : PrescStmt d) (H_neut : ArmNeutralStmt d) :
    ArmRetStmt d := by
  obtain ⟨C₀, hC₀, C₁₀, hC₁₀⟩ := H_neut
  obtain ⟨s₀, c, Cp, hs₀, hc, hCp, hPresc⟩ := H_presc C₀ 1
  set C1 : ℝ := max Cp 1
  have hC1_ge1 : (1 : ℝ) ≤ C1 := le_max_right Cp 1
  have hC1_geCp : Cp ≤ C1 := le_max_left Cp 1
  set C : ℝ := C1 ^ 3 * Real.exp (2 * c * s₀)
  have hExp_ge1 : (1 : ℝ) ≤ Real.exp (2 * c * s₀) := by
    rw [Real.one_le_exp_iff]
    positivity
  have hC_geC1 : C1 ≤ C := by
    have h1 : (1 : ℝ) ≤ C1 ^ 2 * Real.exp (2 * c * s₀) := by
      have hsq : (1 : ℝ) ≤ C1 ^ 2 := by nlinarith
      nlinarith
    have e : C = C1 * (C1 ^ 2 * Real.exp (2 * c * s₀)) := by simp only [C]; ring
    rw [e]
    nlinarith
  have hC_nonneg : 0 ≤ C := by linarith
  refine ⟨c, hc, C₁₀, fun C₁ hC₁ => ?_⟩
  obtain ⟨D₀, hD₀⟩ := hC₁₀ C₁ hC₁
  refine ⟨D₀, fun D hD => ?_⟩
  obtain ⟨D'₀, hD'₀⟩ := hD₀ D hD
  refine ⟨D'₀, fun D' hD' => ?_⟩
  have hNeut := hD'₀ D' hD'
  refine ⟨s₀, C, hs₀, hC_nonneg, fun δ hδ0 hδs => ?_⟩
  intro V _ _ G _ hdeg T b hadm hb_pos i
  have hb_T : ∀ x ∈ T, 0 < b x ∧ b x ≤ lamc d := fun x hx => ⟨hb_pos x hx, (hadm.1 x).2⟩
  obtain ⟨ε₀, hε₀, hP⟩ := hPresc V G hdeg T b hb_T
  refine ⟨Nat.ceil (δ / ε₀), fun j hj k hk σ hσ S hS x ρT hOK => ?_⟩
  let p := ρT.reverse.map Prod.fst
  let L := retList 2 i ρT
  let pos : ℕ → ℕ := fun n => (retPos i ρT).getD n 0
  have hp_len : p.length ≤ S := by
    simpa [p] using hOK.2.2.2.2.2.1
  have hp_mem : ∀ y ∈ p, y ∈ T := by
    intro y hy
    apply hOK.2.2.2.2.2.2
    simpa [p] using hy
  have hp_chain : p.IsChain (restr G T).Adj := by
    have : p = (ρT.map Prod.fst).reverse := by simp [p]
    rw [this]
    exact isChain_adj_reverse hOK.2.2.2.2.1
  have hp_reg : ArmRegular G (armPass G T d i S D D') (armR C₁ S) p := by
    have : p = (ρT.map Prod.fst).reverse := by simp [p]
    rw [this]
    exact armRegular_reverse hOK.2.2.2.1
  have hpos_spec : ∀ n < L.N, pos n < p.length ∧ p[pos n]? = some (L.x n) ∧ L.x n ≠ i := by
    intro n hn
    have hmem : pos n ∈ retPos i ρT := retPos_getD_mem i ρT hn
    have hmp := (mem_retPos_iff i ρT (pos n)).mp hmem
    have hlt : pos n < ρT.length := by omega
    have hlt_p : pos n < p.length := by simpa [p] using hlt
    refine ⟨hlt_p, ?_, hmp.2.2⟩
    rw [List.getElem?_eq_getElem hlt_p]
    congr 1
    have hlt_r : pos n < ρT.reverse.length := by simpa using hlt
    simp only [p, L, retList, List.getElem_map]
    exact (congrArg Prod.fst (List.getD_eq_getElem ρT.reverse (i, 0) hlt_r)).symm
  have hpos_inc : ∀ n, n + 1 < L.N → pos n < pos (n + 1) :=
    fun n hn => retPos_strictMono i ρT hn (Nat.lt_succ_self n)
  have hpos_step : ∀ n < L.N, L.start n = false → pos n = pos (n - 1) + 1 := by
    intro n _ hst
    simp only [L, retList, decide_eq_false_iff_not, not_or, not_ne_iff] at hst
    exact hst.2.symm
  have hHyp : PrescHyp d G T b S 1 C₀ L {i} :=
    hNeut V G hdeg T b hadm hb_pos i S hS p hp_len hp_mem hp_chain hp_reg L pos
      hpos_spec hpos_inc hpos_step (retList_prescSeg hOK)
  set ε := epsJ δ (j + 1)
  have hε_pos : 0 < ε := rd_eps_pos hδ0 j
  have hε_le : ε ≤ ε₀ := by
    have h1 := (rd_eps_facts hδ0.le j).2.2.1
    have hceil : δ / ε₀ ≤ (j : ℝ) := (Nat.le_ceil (δ / ε₀)).trans (by exact_mod_cast hj)
    have hj1 : 0 < (j : ℝ) + 1 := by positivity
    have h2 : δ / ((j : ℝ) + 1) ≤ ε₀ := by
      rw [div_le_iff₀ hj1]
      have h3 : δ ≤ (j : ℝ) * ε₀ := (div_le_iff₀ hε₀).mp hceil
      nlinarith
    exact h1.trans h2
  have hkt_ok : ∀ n < L.N, retKt σ k i ρT n ≤ k ∧ SCClock.gridT ε (retKt σ k i ρT n) ≤ s₀ := by
    intro n _
    have hle : retKt σ k i ρT n ≤ k := retKt_le hσ i ρT n
    exact ⟨hle, (rd_gridT_le hδ0.le j _ (hle.trans hk)).trans hδs⟩
  have hMain := hP S L {i} hHyp ε hε_pos hε_le (retKt σ k i ρT) k
    (retKt_ktSeg σ k i ρT) hkt_ok
  have hseg : segCount L + 1 ≤ σ.length + 3 :=
    Nat.add_le_add_right (segCount_retList_le hOK) 1
  have hpow : Cp ^ (segCount L + 1) ≤ C1 ^ (σ.length + 3) :=
    (pow_le_pow_left₀ hCp hC1_geCp _).trans (pow_le_pow_right₀ hC1_ge1 hseg)
  have hsum := sum_gridT_retKt_ge hOK hδ0.le j k
  have htk_le : SCClock.gridT ε k ≤ s₀ := (rd_gridT_le hδ0.le j k hk).trans hδs
  have hexp : Real.exp (-(c * ∑ n ∈ range L.N, SCClock.gridT ε (retKt σ k i ρT n))) ≤
      Real.exp (2 * c * s₀) * Real.exp (-(c * SCClock.gridT ε k * (retMain σ ρT : ℝ))) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hc_sum : c * (((retMain σ ρT : ℝ) - 2) * SCClock.gridT ε k) ≤
        c * ∑ n ∈ range L.N, SCClock.gridT ε (retKt σ k i ρT n) :=
      mul_le_mul_of_nonneg_left hsum hc.le
    have h2cs : 2 * c * SCClock.gridT ε k ≤ 2 * c * s₀ := by nlinarith
    linarith
  have hfac : C1 ^ (σ.length + 3) * Real.exp (2 * c * s₀) ≤ C ^ (σ.length + 1) := by
    have e1 : C1 ^ (σ.length + 3) * Real.exp (2 * c * s₀) = C * C1 ^ σ.length := by
      simp only [C]; ring
    have e2 : C ^ (σ.length + 1) = C * C ^ σ.length := by ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hC_geC1 _) hC_nonneg
  calc ∑ r ∈ (rdM G T b δ j).recs k, (rdM G T b δ j).recordProb r *
          presY d (rdM G T b δ j) L (retKt σ k i ρT) r
      ≤ Cp ^ (segCount L + 1) *
          Real.exp (-(c * ∑ n ∈ range L.N, SCClock.gridT ε (retKt σ k i ρT n))) := hMain
    _ ≤ C1 ^ (σ.length + 3) *
          (Real.exp (2 * c * s₀) * Real.exp (-(c * SCClock.gridT ε k * (retMain σ ρT : ℝ)))) :=
        mul_le_mul hpow hexp (Real.exp_pos _).le (pow_nonneg (by linarith) _)
    _ = (C1 ^ (σ.length + 3) * Real.exp (2 * c * s₀)) *
          Real.exp (-(c * SCClock.gridT ε k * (retMain σ ρT : ℝ))) := by ring
    _ ≤ C ^ (σ.length + 1) *
          Real.exp (-(c * SCClock.gridT ε k * (retMain σ ρT : ℝ))) :=
        mul_le_mul_of_nonneg_right hfac (Real.exp_pos _).le

end N
end SM
end SCClkSib
end CritFPTAS
