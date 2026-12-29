import CritFPTAS.SCPathCountStmts
import CritFPTAS.SCPathCountBasic

/-!
# [N1LA] `n1_leaf_len`: leaf labels of (N1) at fixed length (W-M Lemma N1L)

Design report: `formalization/reports/SCTRANSPORT-design.md` §14 (node [N1LA]). Frozen statement:
`N1LAStmt` (`SCPathCountStmts.lean`, the Prop form of `n1_leaf_len` in `SCPathCountNodes.lean:50`).
Source: `proof/levels.md` §1 (N1), leaf paragraph; `reports/WM-prescribed.md` §6.2 (Lemma N1L).

`theorem n1_leaf_len_proof {d : ℕ} (hd : 2 ≤ d) : N1LAStmt d` (no `may_assume` hypotheses), with
the explicit constant `C = 50 (d+2)^4`.

## Proof (all labels are those of `labels G P`; `X_j = P[j]`)

1. **Rows** (`row_le`). `Σ_b T_{ab,l} ≤ 2(d+2)`: an image carries at most `d+2` labels
   (`sum_labels_img_le`) and simple paths of length `l` from a vertex have mass `≤ (d+1)/d ≤ 2`
   (`mass_le`, from `Walks.survLen_le_one`).
2. **Degenerate leaves** (`dgL`): a leaf `(i, y)` whose image lies on `P` (a chord) or has a
   second attachment. Their number is at most `2 Σ_j |backs P_j| + 2 Σ_j Σ_{u fresh} |backs(u::P_j)|`
   (`card_dgL_le`, four surjections), hence `≤ 2d Σ_j L_{j,1} + 2d² Σ_j L_{j,2}` (`Walks.disp_ge_backs`).
   Pairs with a degenerate member cost `|Deg| · 2(d+2)` each way (rows and symmetry `Tlen_symm`).
3. **Reduction of one leaf end** (`step1`). For a non-degenerate leaf `b = (j, y)` and `a ≠ b`,
   a path `σ` from `y` either (i) meets `X_j` at position `≥ 2` (`cycS`, a cycle at `X_j`), or
   (ii) starts `y, X_j, …` (cancel the reversal: a path from `X_j` of length `l-1`), or (iii) avoids
   `X_j` (prepend `X_j`: a path of length `l+1`). The new path is not the natural route of
   `((j, none), a)` unless `σ` was the natural route of `(b, a)`.
4. **Cycle terms** (`cyc_total`). A path `σ` from `y` meeting `X_j` at position `≥ 2` splits as an
   oriented cycle at `X_j` and a simple path from `X_j`: `Σ ≤ 4d(d+2) Σ_{x ∈ P} D(x)`
   (`Walks.cycD_eq`).
5. **Assembly** (`main`). `pairLen ≤ corePairLen l + 2 S_CN(l) + S_NN + 4 |Deg| R`, where `S_CN` sums
   non-degenerate leaf–core pairs and `S_NN` non-degenerate leaf–leaf pairs; `step1` reduces
   `S_NN` to `S_CN` at lengths `l ± 1` and `S_CN` to `corePairLen` at lengths `l' ± 1`, all in
   `[l-2, l+2]`.

**Deviation from W-M (simpler, same statement).** The two ends are reduced one at a time (`step1`
and `Tlen_symm`), and the cycle case is split on the simple path itself (oriented cycle at the
attachment, then a simple path). This needs neither the bound `D_max` of W-M's factor `4 + 4D_max`
nor a count of non-backtracking walks.

## Reused

`Walks.pl`, `mem_pl`, `pfrom`, `mem_pfrom`, `sum_pfrom`, `pl_reverse`, `wd`, `wd_nonneg`,
`ne_nil_of_head`, `sum_le_of_inj`, `sum_le_of_surj`, `dp`, `mem_dp`, `sum_dp`, `OC`, `mem_OC`, `cw`,
`cw_nonneg`, `cycD_eq` (`cycD = cycleSum` by `rfl`), `headD_eq_iff`, `liveSet`, `mem_liveSet`,
`liveWt_nonneg`, `liveWt_cons_cons_cons`, `survLen_le_one`, `disp_nonneg`, `disp_ge_backs`, `backs`,
`freshNbrs`, `live_cons_fresh`, `mem_sufCls`; `SCPathCountBasic.Tlen_nonneg`, `Lfail_nonneg`;
`SCPos0.cycleSum_nonneg`. All helpers are in the node-private namespace `N1LAAux`.

All of this is AI work; nothing here is human-reviewed.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS
namespace SCPathCount
namespace N1LAAux

open Finset Walks SCTransport

/-! ### Lists, segments, natural routes -/

section lists

variable {V : Type*}

lemma seg_subset {P : List V} {i j : ℕ} {z : V} (h : z ∈ seg P i j) : z ∈ P := by
  unfold seg at h
  split_ifs at h
  · exact List.mem_of_mem_drop (List.mem_of_mem_take h)
  · exact List.mem_of_mem_drop (List.mem_of_mem_take (List.mem_reverse.1 h))

lemma seg_rev (P : List V) (i j : ℕ) : seg P j i = (seg P i j).reverse := by
  unfold seg
  rcases lt_trichotomy i j with h | rfl | h
  · rw [if_neg (by omega), if_pos h.le]
  · simp only [le_refl, if_true, Nat.add_sub_cancel_left]
    cases P.drop i with
    | nil => simp
    | cons x t => simp
  · rw [if_pos h.le, if_neg (by omega), List.reverse_reverse]

lemma seg_length {P : List V} {i j : ℕ} (hi : i < P.length) (hj : j < P.length) :
    (seg P i j).length = (if i ≤ j then j - i else i - j) + 1 := by
  unfold seg
  split_ifs with h
  · simp only [List.length_take, List.length_drop]; omega
  · simp only [List.length_reverse, List.length_take, List.length_drop]; omega

lemma eq_of_seg_length_one {P : List V} {i j : ℕ} (hi : i < P.length) (hj : j < P.length)
    (h : (seg P i j).length = 1) : i = j := by
  rw [seg_length hi hj] at h
  split_ifs at h <;> omega

lemma seg_self {P : List V} {i : ℕ} {x : V} (h : P[i]? = some x) : seg P i i = [x] := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 h
  unfold seg
  rw [if_pos le_rfl, Nat.add_sub_cancel_left, List.drop_eq_getElem_cons hi]
  rfl

lemma natRoute_rev (P : List V) (a b : Label V) :
    natRoute P b a = (natRoute P a b).reverse := by
  unfold natRoute
  rw [seg_rev P a.1 b.1]
  rcases a with ⟨i, _ | y⟩ <;> rcases b with ⟨j, _ | z⟩ <;> simp

lemma natRoute_cons (P : List V) (a : Label V) (j : ℕ) (y : V) :
    natRoute P (j, some y) a = y :: natRoute P (j, none) a := by
  simp [natRoute]

lemma eq_singleton_of_head_last {π : List V} {y : V} (hnd : π.Nodup) (hh : π.head? = some y)
    (hl : π.getLast? = some y) : π = [y] := by
  match π, hh, hnd, hl with
  | [_], hh, _, _ => simpa using hh
  | x :: z :: t, hh, hnd, hl =>
    exfalso
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    rw [List.getLast?_cons_cons] at hl
    exact (List.nodup_cons.1 hnd).1 (List.mem_of_getLast? hl)

lemma getElem_mem_take {P : List V} (hP : P.Nodup) {k m : ℕ} (hk : k < P.length) :
    P[k] ∈ P.take m ↔ k < m := by
  constructor
  · intro h
    obtain ⟨k', hk', he⟩ := List.mem_take_iff_getElem.1 h
    have : k' = k := (hP.getElem_inj_iff (hi := by omega) (hj := hk)).1 he
    omega
  · intro h
    exact List.mem_take_iff_getElem.2 ⟨k, by omega, rfl⟩

end lists

/-! ### Labels -/

section labels

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}

lemma mem_coreLabels {P : List V} {a : Label V} :
    a ∈ coreLabels P ↔ a.2 = none ∧ a.1 < P.length := by
  unfold coreLabels
  simp only [mem_image, mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩; exact ⟨rfl, hi⟩
  · rintro ⟨h2, h1⟩; exact ⟨a.1, h1, Prod.ext rfl h2.symm⟩

lemma mem_leafLabels {P : List V} {a : Label V} : a ∈ leafLabels G P ↔
    ∃ y, a.2 = some y ∧ a.1 < P.length ∧ (∃ x, P[a.1]? = some x ∧ G.Adj x y) ∧
      ¬ IsPathNbr P a.1 y := by
  unfold leafLabels
  simp only [mem_image, mem_filter, mem_product, mem_range, mem_univ, and_true]
  constructor
  · rintro ⟨⟨i, y⟩, ⟨hi, hx, hn⟩, rfl⟩; exact ⟨y, rfl, hi, hx, hn⟩
  · rintro ⟨y, h2, h1, hx, hn⟩; exact ⟨(a.1, y), ⟨h1, hx, hn⟩, Prod.ext rfl h2.symm⟩

lemma disjoint_core_leaf (P : List V) : Disjoint (coreLabels P) (leafLabels G P) := by
  rw [Finset.disjoint_left]
  intro a ha ha'
  obtain ⟨h2, -⟩ := mem_coreLabels.1 ha
  obtain ⟨y, hy, -⟩ := mem_leafLabels.1 ha'
  rw [h2] at hy; cases hy

lemma img_of_mem_labels {P : List V} {a : Label V} (ha : a ∈ labels G P) :
    a.1 < P.length ∧ ∃ x, img P a = some x := by
  unfold labels at ha
  rcases mem_union.1 ha with h | h
  · obtain ⟨h2, h1⟩ := mem_coreLabels.1 h
    refine ⟨h1, P[a.1], ?_⟩
    unfold img; rw [h2]; exact List.getElem?_eq_getElem h1
  · obtain ⟨y, hy, h1, -⟩ := mem_leafLabels.1 h
    refine ⟨h1, y, ?_⟩
    unfold img; rw [hy]

lemma sum_range_getElem {P : List V} (hP : P.Nodup) (f : V → ℝ) :
    ∑ j ∈ range P.length, (P[j]?).elim 0 f = ∑ x ∈ P.toFinset, f x := by
  induction P with
  | nil => simp
  | cons x P ih =>
    rw [List.nodup_cons] at hP
    rw [List.length_cons, Finset.sum_range_succ', List.toFinset_cons,
      Finset.sum_insert (by simpa using hP.1)]
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero]
    rw [ih hP.2, add_comm]
    rfl

lemma sum_coreLabels (P : List V) (g : Label V → ℝ) :
    ∑ c ∈ coreLabels P, g c = ∑ j ∈ range P.length, g (j, none) := by
  unfold coreLabels
  rw [Finset.sum_image (fun i _ j _ h => by simpa using h)]

lemma sum_filter_prod_snd {α β : Type*} (A : Finset α) (B : Finset β) (q : α × β → Prop)
    [DecidablePred q] (f : β → ℝ) :
    ∑ p ∈ (A ×ˢ B).filter q, f p.2 = ∑ b ∈ B, ((A.filter (fun a => q (a, b))).card : ℝ) * f b := by
  rw [Finset.sum_filter, Finset.sum_product_right]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul]

lemma sum_filter_prod_fst {α β : Type*} (A : Finset α) (B : Finset β) (q : α × β → Prop)
    [DecidablePred q] (f : α → ℝ) :
    ∑ p ∈ (A ×ˢ B).filter q, f p.1 = ∑ a ∈ A, ((B.filter (fun b => q (a, b))).card : ℝ) * f a := by
  rw [Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul]

/-- At most `d+1` attachments of a vertex `y` (`P` has no repeated vertex). -/
lemma card_att_le {P : List V} (hP : P.Nodup) (hdeg : ∀ v, G.degree v ≤ d + 1) (y : V)
    (S : Finset ℕ) (hS : ∀ i ∈ S, i < P.length ∧ ∃ x, P[i]? = some x ∧ G.Adj x y) :
    S.card ≤ d + 1 := by
  refine (card_le_card_of_injOn (fun i => (P[i]?).getD y) ?_ ?_).trans
    ((G.card_neighborFinset_eq_degree y).le.trans (hdeg y))
  · intro i hi
    obtain ⟨-, x, hx, hxy⟩ := hS i (Finset.mem_coe.1 hi)
    simp only [hx, Option.getD_some, Finset.mem_coe]
    exact (G.mem_neighborFinset y x).2 hxy.symm
  · intro i hi i' hi' h
    obtain ⟨hi1, x, hx, -⟩ := hS i (Finset.mem_coe.1 hi)
    obtain ⟨-, x', hx', -⟩ := hS i' (Finset.mem_coe.1 hi')
    simp only [hx, hx', Option.getD_some] at h
    subst h
    exact (List.getElem?_inj hi1 hP).1 (hx.trans hx'.symm)

/-- At most `d+1` leaves at a given attachment. -/
lemma card_leafAt_le {P : List V} (hdeg : ∀ v, G.degree v ≤ d + 1) (i : ℕ) (S : Finset V)
    (hS : ∀ y ∈ S, ∃ x, P[i]? = some x ∧ G.Adj x y) : S.card ≤ d + 1 := by
  rcases h : P[i]? with _ | x
  · rw [Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem fun y hy => by
      obtain ⟨x, hx, -⟩ := hS y hy; rw [h] at hx; cases hx)]
    omega
  · refine (card_le_card ?_).trans ((G.card_neighborFinset_eq_degree x).le.trans (hdeg x))
    intro y hy
    obtain ⟨x', hx', hxy⟩ := hS y hy
    rw [h] at hx'; cases hx'
    exact (G.mem_neighborFinset x y).2 hxy

lemma sum_leaf_le {P : List V} (g : Label V → ℝ) (hg : ∀ b, 0 ≤ g b) :
    ∑ b ∈ leafLabels G P, g b ≤
      ∑ p ∈ ((range P.length) ×ˢ (univ : Finset V)).filter
        (fun p => ∃ x, P[p.1]? = some x ∧ G.Adj x p.2), g (p.1, some p.2) := by
  unfold leafLabels
  rw [Finset.sum_image (fun p _ q _ h => by
    simp only [Prod.mk.injEq, Option.some.injEq] at h; exact Prod.ext h.1 h.2)]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => hg _
  intro p hp
  rw [mem_filter] at hp ⊢
  exact ⟨hp.1, hp.2.1⟩

/-- **Label multiplicity**: an image carries at most `d+2` labels. -/
lemma sum_labels_img_le {P : List V} (hP : P.Nodup) (hdeg : ∀ v, G.degree v ≤ d + 1)
    (f : V → ℝ) (hf : ∀ w, 0 ≤ f w) :
    ∑ b ∈ labels G P, (img P b).elim 0 f ≤ ((d : ℝ) + 2) * ∑ w, f w := by
  unfold labels
  rw [Finset.sum_union (disjoint_core_leaf P)]
  have hsum : 0 ≤ ∑ w, f w := Finset.sum_nonneg fun w _ => hf w
  have h1 : ∑ b ∈ coreLabels P, (img P b).elim 0 f ≤ ∑ w, f w := by
    rw [sum_coreLabels]
    change ∑ i ∈ range P.length, (P[i]?).elim 0 f ≤ _
    rw [sum_range_getElem hP]
    exact Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun w _ _ => hf w
  have h2 : ∑ b ∈ leafLabels G P, (img P b).elim 0 f ≤ ((d : ℝ) + 1) * ∑ w, f w := by
    refine (sum_leaf_le _ fun b => ?_).trans ?_
    · rcases img P b with _ | w
      · exact le_rfl
      · exact hf w
    · change ∑ p ∈ ((range P.length) ×ˢ (univ : Finset V)).filter
        (fun p => ∃ x, P[p.1]? = some x ∧ G.Adj x p.2), f p.2 ≤ _
      rw [sum_filter_prod_snd, Finset.mul_sum]
      refine Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_right ?_ (hf y)
      exact_mod_cast card_att_le hP hdeg y _ fun i hi => by
        rw [mem_filter] at hi; exact ⟨mem_range.1 hi.1, hi.2⟩
  linarith

/-- Sums over leaves of a function of the attachment index. -/
lemma sum_leaf_fst_le {P : List V} (hdeg : ∀ v, G.degree v ≤ d + 1) {S : Finset (Label V)}
    (hS : S ⊆ leafLabels G P) (g : ℕ → ℝ) (hg : ∀ j, 0 ≤ g j) :
    ∑ b ∈ S, g b.1 ≤ ((d : ℝ) + 1) * ∑ j ∈ range P.length, g j := by
  refine (Finset.sum_le_sum_of_subset_of_nonneg hS fun _ _ _ => hg _).trans ?_
  refine (sum_leaf_le (fun b => g b.1) fun b => hg _).trans ?_
  change ∑ p ∈ ((range P.length) ×ˢ (univ : Finset V)).filter
    (fun p => ∃ x, P[p.1]? = some x ∧ G.Adj x p.2), g p.1 ≤ _
  rw [sum_filter_prod_fst, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (hg i)
  exact_mod_cast card_leafAt_le hdeg i _ fun y hy => by rw [mem_filter] at hy; exact hy.2

end labels

/-! ### `T_{ab,l}`: evaluation, symmetry, rows -/

section tlen

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}

lemma Tlen_eq {P : List V} {a b : Label V} {x y : V} (ha : img P a = some x)
    (hb : img P b = some y) (l : ℕ) :
    Tlen G d P a b l =
      ∑ π ∈ (pl G x y).filter (fun π => π.length = l + 1 ∧ π ≠ natRoute P a b), wd d π := by
  unfold Tlen; rw [ha, hb]

lemma Tlen_symm (P : List V) (a b : Label V) (l : ℕ) : Tlen G d P a b l = Tlen G d P b a l := by
  rcases ha : img P a with _ | x
  · unfold Tlen; rw [ha]; rcases img P b <;> rfl
  rcases hb : img P b with _ | y
  · unfold Tlen; rw [ha, hb]
  rw [Tlen_eq ha hb, Tlen_eq hb ha]
  refine Finset.sum_nbij' List.reverse List.reverse ?_ ?_ ?_ ?_ ?_
  · intro π hπ
    rw [mem_filter] at hπ ⊢
    refine ⟨pl_reverse hπ.1, by rw [List.length_reverse]; exact hπ.2.1, ?_⟩
    rw [natRoute_rev]
    exact fun h => hπ.2.2 (List.reverse_injective h)
  · intro π hπ
    rw [mem_filter] at hπ ⊢
    refine ⟨pl_reverse hπ.1, by rw [List.length_reverse]; exact hπ.2.1, ?_⟩
    rw [natRoute_rev P b a]
    exact fun h => hπ.2.2 (List.reverse_injective h)
  · intro π _; simp
  · intro π _; simp
  · intro π _; simp [wd]

lemma Tlen_core_self {P : List V} {i : ℕ} (hi : i < P.length) (l : ℕ) :
    Tlen G d P (i, none) (i, none) l = 0 := by
  have h : img P ((i, none) : Label V) = some P[i] := List.getElem?_eq_getElem hi
  rw [Tlen_eq h h]
  refine Finset.sum_eq_zero fun π hπ => ?_
  exfalso
  obtain ⟨hπ1, -, hπ3⟩ := mem_filter.1 hπ
  obtain ⟨h1, h2, h3, -⟩ := mem_pl.1 hπ1
  apply hπ3
  rw [eq_singleton_of_head_last h3 h1 h2]
  simp [natRoute, seg_self (List.getElem?_eq_getElem hi)]

lemma Tlen_le_img {P : List V} {a : Label V} {x : V} (ha : img P a = some x) (b : Label V)
    (l : ℕ) : Tlen G d P a b l ≤ (img P b).elim 0
      (fun w => ∑ π ∈ (pl G x w).filter (fun π => π.length = l + 1), wd d π) := by
  rcases hb : img P b with _ | y
  · unfold Tlen; rw [ha, hb]; rfl
  · rw [Tlen_eq ha hb]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun π hπ => ?_) fun _ _ _ => wd_nonneg d _
    exact mem_filter.2 ⟨(mem_filter.1 hπ).1, (mem_filter.1 hπ).2.1⟩

lemma sum_pl_eq (x : V) (q : List V → Prop) [DecidablePred q] :
    ∑ w, ∑ π ∈ (pl G x w).filter q, wd d π = ∑ π ∈ (pfrom G x).filter q, wd d π := by
  rw [Finset.sum_filter, sum_pfrom]
  exact Finset.sum_congr rfl fun w _ => (Finset.sum_filter _ _)

/-- Simple paths of a fixed vertex count from `x` have mass `≤ (d+1)/d ≤ 2`. -/
lemma mass_le (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (x : V) (n : ℕ) :
    ∑ π ∈ (pfrom G x).filter (fun π => π.length = n), wd d π ≤ 2 := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  calc ∑ π ∈ (pfrom G x).filter (fun π => π.length = n), wd d π
      ≤ ∑ l ∈ (liveSet G x).filter (fun l => l.length = n), 2 * liveWt d l := by
        refine sum_le_of_inj List.reverse (fun l _ => by have := liveWt_nonneg d l; positivity)
          ?_ ?_ ?_
        · intro π hπ
          obtain ⟨hπ1, hπ2⟩ := mem_filter.1 hπ
          obtain ⟨h1, h2, h3⟩ := mem_pfrom.1 hπ1
          refine mem_filter.2 ⟨(mem_liveSet G).2 ⟨?_, List.nodup_reverse.2 h2, ?_⟩,
            by rw [List.length_reverse]; exact hπ2⟩
          · rw [List.getLast?_reverse]; exact h1
          · exact List.isChain_reverse.2 (h3.imp fun _ _ h => h.symm)
        · intro π _ π' _ h; exact List.reverse_injective h
        · intro π hπ
          have hne : π ≠ [] := ne_nil_of_head (mem_pfrom.1 (mem_filter.1 hπ).1).1
          have hlen : 1 ≤ π.length := List.length_pos_iff.2 hne
          unfold wd liveWt
          rw [List.length_reverse]
          split_ifs with h
          · rw [show π.length - 1 = 0 by omega]; norm_num
          · rw [show π.length - 1 = (π.length - 2) + 1 by omega, pow_succ]
            have h1 : (0 : ℝ) ≤ ((d : ℝ)⁻¹) ^ (π.length - 2) := by positivity
            have h2 : (d : ℝ)⁻¹ ≤ 2 * ((d : ℝ) + 1)⁻¹ := by
              rw [inv_eq_one_div, inv_eq_one_div, ← mul_div_assoc, mul_one,
                div_le_div_iff₀ hd0 (by positivity)]
              have : (1 : ℝ) ≤ d := by exact_mod_cast hd
              linarith
            nlinarith
    _ = 2 * survLen G d x n := by rw [← Finset.mul_sum]; rfl
    _ ≤ 2 := by have := survLen_le_one hd hdeg x n; linarith

/-- **Rows**: `Σ_b T_{ab,l} ≤ 2(d+2)`. -/
lemma row_le (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {P : List V} (hP : P.Nodup)
    (a : Label V) (l : ℕ) : ∑ b ∈ labels G P, Tlen G d P a b l ≤ 2 * ((d : ℝ) + 2) := by
  rcases ha : img P a with _ | x
  · have h0 : ∀ b, Tlen G d P a b l = 0 := fun b => by unfold Tlen; rw [ha]
    simp only [h0, Finset.sum_const_zero]; positivity
  calc ∑ b ∈ labels G P, Tlen G d P a b l
      ≤ ∑ b ∈ labels G P, (img P b).elim 0
          (fun w => ∑ π ∈ (pl G x w).filter (fun π => π.length = l + 1), wd d π) :=
        Finset.sum_le_sum fun b _ => Tlen_le_img ha b l
    _ ≤ ((d : ℝ) + 2) * ∑ w, ∑ π ∈ (pl G x w).filter (fun π => π.length = l + 1), wd d π :=
        sum_labels_img_le hP hdeg _ fun w => Finset.sum_nonneg fun _ _ => wd_nonneg d _
    _ = ((d : ℝ) + 2) * ∑ π ∈ (pfrom G x).filter (fun π => π.length = l + 1), wd d π := by
        rw [sum_pl_eq]
    _ ≤ ((d : ℝ) + 2) * 2 := mul_le_mul_of_nonneg_left (mass_le hd hdeg x _) (by positivity)
    _ = 2 * ((d : ℝ) + 2) := by ring

end tlen

/-! ### One leaf end: cancellation, attachment, cycle (W-M N1L (3)–(4)) -/

section step

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}

omit [Fintype V] [DecidableEq V] in
lemma wd_cons (u : V) {σ : List V} (h : σ ≠ []) : wd d (u :: σ) = (d : ℝ)⁻¹ * wd d σ := by
  have := List.length_pos_iff.2 h
  unfold wd
  rw [List.length_cons, Nat.add_sub_cancel, ← pow_succ', Nat.sub_add_cancel this]

/-- `cycS b a l`: the part of `T_{ba,l}` (paths from `img b`) that meets the attachment
`X_{b.1}` at position `≥ 2`, i.e. an oriented cycle at `X_{b.1}` followed by a simple path. -/
noncomputable def cycS (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (P : List V)
    (b a : Label V) (l : ℕ) : ℝ :=
  match img P b, img P a, P[b.1]? with
  | some y, some x, some z =>
      ∑ σ ∈ ((pl G y x).filter (fun σ => σ.length = l + 1 ∧ σ ≠ natRoute P b a)).filter
        (fun σ => z ∈ σ.drop 2), wd d σ
  | _, _, _ => 0

lemma cycS_nonneg (P : List V) (b a : Label V) (l : ℕ) : 0 ≤ cycS G d P b a l := by
  unfold cycS
  split
  · exact Finset.sum_nonneg fun _ _ => wd_nonneg d _
  · exact le_rfl

lemma cycS_eq {P : List V} {b a : Label V} {y x z : V} (hb : img P b = some y)
    (ha : img P a = some x) (hz : P[b.1]? = some z) (l : ℕ) :
    cycS G d P b a l = ∑ σ ∈ ((pl G y x).filter (fun σ => σ.length = l + 1 ∧
      σ ≠ natRoute P b a)).filter (fun σ => z ∈ σ.drop 2), wd d σ := by
  unfold cycS; rw [hb, ha, hz]

/-- The attached path `z :: σ` is never the natural route of `((j, none), a)` (levels.md: "the
image is the backbone segment only if the original was the natural route"). -/
lemma route_ne {P : List V} {a : Label V} {j : ℕ} {x y z : V} (ha1 : a.1 < P.length)
    (hj : j < P.length) (hax : img P a = some x) (hyP : y ∉ P)
    (hab : ((j, some y) : Label V) ≠ a) {σ : List V} (hσ : σ ∈ pl G y x) :
    z :: σ ≠ natRoute P (j, none) a := by
  intro h
  obtain ⟨h1, h2, h3, -⟩ := mem_pl.1 hσ
  have hyσ : y ∈ σ := List.mem_of_mem_head? h1
  have hy : y ∈ natRoute P (j, none) a := h ▸ List.mem_cons_of_mem z hyσ
  simp only [natRoute, Option.toList_none, List.nil_append, List.mem_append,
    Option.mem_toList] at hy
  rcases hy with hy | hy
  · exact hyP (seg_subset hy)
  · have hxy : x = y := by
      have hi : img P a = some y := by unfold img; rw [hy]
      rw [hax] at hi; exact Option.some.inj hi
    rw [hxy] at h2
    have hσ1 := eq_singleton_of_head_last h3 h1 h2
    rw [hσ1] at h
    have h' : [z] ++ [y] = seg P j a.1 ++ [y] := by
      simpa [natRoute, hy] using h
    have hseg := (List.append_cancel_right h').symm
    have hja := eq_of_seg_length_one hj ha1 (by rw [hseg]; rfl)
    exact hab (Prod.ext hja hy.symm)

/-- **One leaf end** (W-M Lemma N1L (3)): for a leaf `b = (j, y)` with `y ∉ P` and any label
`a ≠ b`: either the path meets `X_j` again (`cycS`), or it starts `y, X_j` (cancel: length
`l-1`), or it avoids `X_j` (attach `X_j`: length `l+1`). -/
lemma step1 (hd : 1 ≤ d) {P : List V} {a : Label V} {j : ℕ} {x y z : V}
    (ha1 : a.1 < P.length) (hax : img P a = some x) (hz : P[j]? = some z) (hzy : G.Adj z y)
    (hyP : y ∉ P) (hab : ((j, some y) : Label V) ≠ a) (l : ℕ) :
    Tlen G d P (j, some y) a l ≤ cycS G d P (j, some y) a l +
      (d : ℝ)⁻¹ * Tlen G d P (j, none) a (l - 1) + d * Tlen G d P (j, none) a (l + 1) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hj : j < P.length := (List.getElem?_eq_some_iff.1 hz).1
  have hzP : z ∈ P := List.mem_of_getElem? hz
  have hzy' : z ≠ y := fun h => hyP (h ▸ hzP)
  have hb : img P ((j, some y) : Label V) = some y := rfl
  have hc : img P ((j, none) : Label V) = some z := hz
  rw [Tlen_eq hb hax, Tlen_eq hc hax, Tlen_eq hc hax, cycS_eq hb hax hz]
  rw [natRoute_cons]
  set S := (pl G y x).filter (fun σ => σ.length = l + 1 ∧ σ ≠ y :: natRoute P (j, none) a)
    with hS
  rw [← Finset.sum_filter_add_sum_filter_not S (fun σ => z ∈ σ.drop 2),
    ← Finset.sum_filter_add_sum_filter_not (S.filter (fun σ => z ∉ σ.drop 2))
      (fun σ => σ.tail.head? = some z)]
  have hcan : ∑ σ ∈ (S.filter (fun σ => z ∉ σ.drop 2)).filter
      (fun σ => σ.tail.head? = some z), wd d σ ≤ (d : ℝ)⁻¹ * ∑ σ ∈ (pl G z x).filter
        (fun σ => σ.length = l - 1 + 1 ∧ σ ≠ natRoute P (j, none) a), wd d σ := by
    rw [Finset.mul_sum]
    refine sum_le_of_inj List.tail (fun _ _ => mul_nonneg (inv_nonneg.2 hd0.le) (wd_nonneg d _))
      ?_ ?_ ?_
    · intro σ hσ
      simp only [hS, mem_filter] at hσ
      obtain ⟨⟨⟨hσ1, hlen, hne⟩, -⟩, hc1⟩ := hσ
      obtain ⟨h1, h2, h3, h4⟩ := mem_pl.1 hσ1
      obtain ⟨σ', rfl⟩ := List.head?_eq_some_iff.1 h1
      simp only [List.tail_cons] at hc1 ⊢
      obtain ⟨w, t, rfl⟩ : ∃ w t, σ' = w :: t := by
        rcases σ' with _ | ⟨w, t⟩
        · simp at hc1
        · exact ⟨w, t, rfl⟩
      rw [List.getLast?_cons_cons] at h2
      refine mem_filter.2 ⟨mem_pl.2 ⟨hc1, h2, (List.nodup_cons.1 h3).2, h4.tail⟩, ?_, ?_⟩
      · simp only [List.length_cons] at hlen ⊢; omega
      · intro h; exact hne (by rw [h])
    · intro σ hσ σ' hσ' h
      have h1 := (mem_pl.1 (mem_filter.1 (mem_filter.1 (mem_filter.1 hσ).1).1).1).1
      have h1' := (mem_pl.1 (mem_filter.1 (mem_filter.1 (mem_filter.1 hσ').1).1).1).1
      rw [List.eq_cons_of_mem_head? h1, List.eq_cons_of_mem_head? h1', h]
    · intro σ hσ
      have h1 := (mem_pl.1 (mem_filter.1 (mem_filter.1 (mem_filter.1 hσ).1).1).1).1
      have hc1 := (mem_filter.1 hσ).2
      have htl : σ.tail ≠ [] := by intro h; rw [h] at hc1; simp at hc1
      rw [List.eq_cons_of_mem_head? h1, wd_cons y htl, List.tail_cons]
  have hunc : ∑ σ ∈ (S.filter (fun σ => z ∉ σ.drop 2)).filter
      (fun σ => ¬ σ.tail.head? = some z), wd d σ ≤ (d : ℝ) * ∑ σ ∈ (pl G z x).filter
        (fun σ => σ.length = l + 1 + 1 ∧ σ ≠ natRoute P (j, none) a), wd d σ := by
    rw [Finset.mul_sum]
    refine sum_le_of_inj (fun σ => z :: σ) (fun _ _ => mul_nonneg hd0.le (wd_nonneg d _))
      ?_ ?_ ?_
    · intro σ hσ
      simp only [hS, mem_filter] at hσ
      obtain ⟨⟨⟨hσ1, hlen, -⟩, hcyc⟩, hc1⟩ := hσ
      obtain ⟨h1, h2, h3, h4⟩ := mem_pl.1 hσ1
      have hzσ : z ∉ σ := by
        obtain ⟨σ', rfl⟩ := List.head?_eq_some_iff.1 h1
        simp only [List.tail_cons] at hc1
        intro hm
        rcases List.mem_cons.1 hm with h | h
        · exact hzy' h
        · rcases σ' with _ | ⟨w, t⟩
          · simp at h
          · rcases List.mem_cons.1 h with h' | h'
            · exact hc1 (by rw [h']; rfl)
            · exact hcyc (by simpa using h')
      obtain ⟨σ', rfl⟩ := List.head?_eq_some_iff.1 h1
      refine mem_filter.2 ⟨mem_pl.2 ⟨rfl, ?_, List.nodup_cons.2 ⟨hzσ, h3⟩,
        List.isChain_cons_cons.2 ⟨hzy, h4⟩⟩, by simp only [List.length_cons] at hlen ⊢; omega,
        route_ne ha1 hj hax hyP hab hσ1⟩
      rw [List.getLast?_cons_cons]; exact h2
    · intro σ _ σ' _ h; exact (List.cons.inj h).2
    · intro σ hσ
      have h1 := (mem_pl.1 (mem_filter.1 (mem_filter.1 (mem_filter.1 hσ).1).1).1).1
      rw [wd_cons z (ne_nil_of_head h1), ← mul_assoc, mul_inv_cancel₀ hd0.ne', one_mul]
  linarith

end step

/-! ### Cycle terms (W-M N1L (5)) -/

section cyc

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}

lemma cycS_le_img {P : List V} {b : Label V} {y z : V} (hb : img P b = some y)
    (hz : P[b.1]? = some z) (a : Label V) (l : ℕ) :
    cycS G d P b a l ≤ (img P a).elim 0
      (fun w => ∑ σ ∈ (pl G y w).filter (fun σ => σ.length = l + 1 ∧ z ∈ σ.drop 2), wd d σ) := by
  rcases ha : img P a with _ | x
  · have h0 : cycS G d P b a l = 0 := by unfold cycS; rw [hb, ha, hz]
    rw [h0]; exact le_rfl
  · rw [cycS_eq hb ha hz]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun σ hσ => ?_) fun _ _ _ => wd_nonneg d _
    simp only [mem_filter] at hσ ⊢
    exact ⟨hσ.1.1, hσ.1.2.1, hσ.2⟩

/-- A simple path from `y` meeting `z ∼ y` at position `≥ 2` is an oriented cycle at `z` with
first vertex `y`, followed by a simple path from `z`. -/
lemma decomp_le (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {y z : V} (hzy : G.Adj z y)
    (n : ℕ) :
    ∑ σ ∈ (pfrom G y).filter (fun σ => σ.length = n ∧ z ∈ σ.drop 2), wd d σ ≤
      2 * d * ∑ C ∈ (OC G z).filter (fun C => C.head? = some y), cw d C := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  calc ∑ σ ∈ (pfrom G y).filter (fun σ => σ.length = n ∧ z ∈ σ.drop 2), wd d σ
      ≤ ∑ p ∈ dp ((OC G z).filter (fun C => C.head? = some y))
          (fun C => (pfrom G z).filter (fun R => R.length = n - C.length)),
          (d : ℝ) * cw d p.1 * wd d p.2 := by
        refine sum_le_of_surj (fun p => p.1 ++ p.2) (fun σ => wd_nonneg d σ) ?_ ?_
        · intro σ hσ
          rw [mem_filter] at hσ
          obtain ⟨hσ1, hlen, hz2⟩ := hσ
          obtain ⟨h1, h2, h3⟩ := mem_pfrom.1 hσ1
          obtain ⟨s, t, hst⟩ := List.append_of_mem hz2
          have hsplit : σ = (σ.take 2 ++ s) ++ (z :: t) := by
            rw [List.append_assoc, ← hst, List.take_append_drop]
          have hlen3 : 2 < σ.length := by
            have := congrArg List.length hst
            simp only [List.length_drop, List.length_append, List.length_cons] at this
            omega
          have hlen2 : (σ.take 2).length = 2 := by rw [List.length_take]; omega
          have hnd : ((σ.take 2 ++ s) ++ z :: t).Nodup := hsplit ▸ h2
          have hch : ((σ.take 2 ++ s) ++ z :: t).IsChain G.Adj := hsplit ▸ h3
          obtain ⟨hC1, hC2, hC3⟩ := List.nodup_append.1 hnd
          obtain ⟨hch1, hch2, hch3⟩ := List.isChain_append.1 hch
          have hCne : σ.take 2 ++ s ≠ [] := by
            intro h; have := congrArg List.length h
            simp only [List.length_append, hlen2, List.length_nil] at this; omega
          have hCh : (σ.take 2 ++ s).head? = some y := by
            rw [← List.head?_append_of_ne_nil _ (l₂ := z :: t) hCne, ← hsplit]; exact h1
          refine ⟨(σ.take 2 ++ s, z :: t), mem_dp.2 ⟨mem_filter.2 ⟨mem_OC.2 ⟨?_, ?_, hch1, ?_, ?_⟩,
            hCh⟩, mem_filter.2 ⟨mem_pfrom.2 ⟨rfl, hC2, hch2⟩, ?_⟩⟩, hsplit.symm⟩
          · rw [List.length_append, hlen2]; omega
          · exact List.nodup_cons.2 ⟨fun hzC => hC3 z hzC z List.mem_cons_self rfl, hC1⟩
          · intro u hu
            rw [hCh] at hu
            rw [← Option.some.inj hu]; exact hzy
          · intro u hu; exact hch3 u hu z rfl
          · have := congrArg List.length hsplit
            simp only [List.length_append] at this
            simp only [List.length_append]; omega
        · intro p hp
          obtain ⟨-, hp2⟩ := mem_dp.1 hp
          have hne : p.2 ≠ [] := ne_nil_of_head (mem_pfrom.1 (mem_filter.1 hp2).1).1
          obtain ⟨b', hb'⟩ : ∃ b', p.2.length = b' + 1 :=
            ⟨p.2.length - 1, by have := List.length_pos_iff.2 hne; omega⟩
          unfold wd cw
          rw [List.length_append, hb', show p.1.length + (b' + 1) - 1 = p.1.length + b' by omega,
            show b' + 1 - 1 = b' by omega, pow_add, pow_succ]
          apply le_of_eq
          rw [show (d : ℝ) * ((d : ℝ)⁻¹ ^ p.1.length * (d : ℝ)⁻¹) * (d : ℝ)⁻¹ ^ b' =
            ((d : ℝ) * (d : ℝ)⁻¹) * ((d : ℝ)⁻¹ ^ p.1.length * (d : ℝ)⁻¹ ^ b') by ring,
            mul_inv_cancel₀ hd0.ne', one_mul]
    _ = ∑ C ∈ (OC G z).filter (fun C => C.head? = some y), (d : ℝ) * cw d C *
          ∑ R ∈ (pfrom G z).filter (fun R => R.length = n - C.length), wd d R := by
        rw [sum_dp]; exact Finset.sum_congr rfl fun C _ => by rw [Finset.mul_sum]
    _ ≤ ∑ C ∈ (OC G z).filter (fun C => C.head? = some y), (d : ℝ) * cw d C * 2 :=
        Finset.sum_le_sum fun C _ => mul_le_mul_of_nonneg_left (mass_le hd hdeg z _)
          (mul_nonneg hd0.le (cw_nonneg d C))
    _ = 2 * d * ∑ C ∈ (OC G z).filter (fun C => C.head? = some y), cw d C := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun C _ => by ring

lemma sum_OC_head (z : V) (f : List V → ℝ) :
    ∑ y, ∑ C ∈ (OC G z).filter (fun C => C.head? = some y), f C = ∑ C ∈ OC G z, f C := by
  rw [← Finset.sum_fiberwise (OC G z) (fun C => C.headD z) f]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr ?_ fun _ _ => rfl
  ext C
  simp only [mem_filter]
  constructor
  · rintro ⟨hC, h⟩; exact ⟨hC, (headD_eq_iff (ne_nil_of_head h)).2 h⟩
  · rintro ⟨hC, h⟩
    have hne : C ≠ [] := by
      rintro rfl; have := (mem_OC.1 hC).1; simp at this
    exact ⟨hC, (headD_eq_iff hne).1 h⟩

lemma sum_OC_eq (d : ℕ) (z : V) : ∑ C ∈ OC G z, cw d C = 2 * cycleSum G d z := by
  have h := cycD_eq (G := G) d z
  change cycleSum G d z = _ at h
  linarith

/-- **Cycle terms**: `Σ_{b ∈ B} Σ_a cycS b a l ≤ 4d(d+2) Σ_{x ∈ P} D(x)` for leaves `B`. -/
lemma cyc_total (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {P : List V} (hP : P.Nodup)
    {B : Finset (Label V)} (hB : B ⊆ leafLabels G P) (l : ℕ) :
    ∑ b ∈ B, ∑ a ∈ labels G P, cycS G d P b a l ≤
      4 * d * ((d : ℝ) + 2) * ∑ x ∈ P.toFinset, cycleSum G d x := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  let H : Label V → ℝ := fun b => (P[b.1]?).elim 0 (fun z => (b.2).elim 0
    (fun y => ∑ C ∈ (OC G z).filter (fun C => C.head? = some y), cw d C))
  have hH : ∀ b, 0 ≤ H b := fun b => by
    simp only [H]
    rcases P[b.1]? with _ | z
    · exact le_rfl
    · rcases b.2 with _ | y
      · exact le_rfl
      · exact Finset.sum_nonneg fun C _ => cw_nonneg d C
  have hrow : ∀ b ∈ leafLabels G P,
      ∑ a ∈ labels G P, cycS G d P b a l ≤ 2 * d * ((d : ℝ) + 2) * H b := by
    intro b hb
    obtain ⟨y, hy, -, ⟨z, hz, hzy⟩, -⟩ := mem_leafLabels.1 hb
    have hbi : img P b = some y := by unfold img; rw [hy]
    have hHb : H b = ∑ C ∈ (OC G z).filter (fun C => C.head? = some y), cw d C := by
      simp only [H, hz, hy, Option.elim]
    calc ∑ a ∈ labels G P, cycS G d P b a l
        ≤ ∑ a ∈ labels G P, (img P a).elim 0 (fun w => ∑ σ ∈ (pl G y w).filter
            (fun σ => σ.length = l + 1 ∧ z ∈ σ.drop 2), wd d σ) :=
          Finset.sum_le_sum fun a _ => cycS_le_img hbi hz a l
      _ ≤ ((d : ℝ) + 2) * ∑ w, ∑ σ ∈ (pl G y w).filter
            (fun σ => σ.length = l + 1 ∧ z ∈ σ.drop 2), wd d σ :=
          sum_labels_img_le hP hdeg _ fun w => Finset.sum_nonneg fun _ _ => wd_nonneg d _
      _ = ((d : ℝ) + 2) * ∑ σ ∈ (pfrom G y).filter
            (fun σ => σ.length = l + 1 ∧ z ∈ σ.drop 2), wd d σ := by rw [sum_pl_eq]
      _ ≤ ((d : ℝ) + 2) * (2 * d * ∑ C ∈ (OC G z).filter (fun C => C.head? = some y), cw d C) :=
          mul_le_mul_of_nonneg_left (decomp_le hd hdeg hzy _) (by positivity)
      _ = 2 * d * ((d : ℝ) + 2) * H b := by rw [hHb]; ring
  calc ∑ b ∈ B, ∑ a ∈ labels G P, cycS G d P b a l
      ≤ ∑ b ∈ B, 2 * d * ((d : ℝ) + 2) * H b := Finset.sum_le_sum fun b hb => hrow b (hB hb)
    _ ≤ ∑ b ∈ leafLabels G P, 2 * d * ((d : ℝ) + 2) * H b :=
        Finset.sum_le_sum_of_subset_of_nonneg hB fun b _ _ => mul_nonneg (by positivity) (hH b)
    _ ≤ ∑ p ∈ ((range P.length) ×ˢ (univ : Finset V)).filter
          (fun p => ∃ x, P[p.1]? = some x ∧ G.Adj x p.2),
          2 * d * ((d : ℝ) + 2) * H (p.1, some p.2) :=
        sum_leaf_le _ fun b => mul_nonneg (by positivity) (hH b)
    _ ≤ ∑ p ∈ (range P.length) ×ˢ (univ : Finset V), 2 * d * ((d : ℝ) + 2) * H (p.1, some p.2) :=
        Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          fun p _ _ => mul_nonneg (by positivity) (hH _)
    _ = 2 * d * ((d : ℝ) + 2) * ∑ j ∈ range P.length, (P[j]?).elim 0
          (fun z => ∑ C ∈ OC G z, cw d C) := by
        rw [Finset.sum_product, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.mul_sum]
        congr 1
        simp only [H]
        rcases P[j]? with _ | z
        · simp
        · simp only [Option.elim]
          exact sum_OC_head z (cw d)
    _ = 2 * d * ((d : ℝ) + 2) * ∑ j ∈ range P.length, (P[j]?).elim 0
          (fun z => 2 * cycleSum G d z) := by
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        rcases P[j]? with _ | z
        · rfl
        · exact sum_OC_eq d z
    _ = 4 * d * ((d : ℝ) + 2) * ∑ x ∈ P.toFinset, cycleSum G d x := by
        rw [sum_range_getElem hP, ← Finset.mul_sum]; ring

end cyc

/-! ### Degenerate leaves (W-M N1L (1)) -/

section deg

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}

/-- A label is **non-degenerate** if it is core, or a leaf whose image `y` is off `P` and has no
attachment other than its own. -/
def IsND (G : SimpleGraph V) (P : List V) (a : Label V) : Prop :=
  ∀ y, a.2 = some y → y ∉ P ∧ ∀ x ∈ P, G.Adj x y → P[a.1]? = some x

instance instDecIsND (P : List V) : DecidablePred (IsND G P) := fun a => by
  unfold IsND; infer_instance

/-- Non-degenerate leaves. -/
noncomputable def ndL (G : SimpleGraph V) [DecidableRel G.Adj] (P : List V) :
    Finset (Label V) := (leafLabels G P).filter (IsND G P)

/-- Degenerate leaves (`Deg` of W-M N1L): chords and shared images. -/
noncomputable def dgL (G : SimpleGraph V) [DecidableRel G.Adj] (P : List V) :
    Finset (Label V) := (leafLabels G P).filter (fun a => ¬ IsND G P a)

lemma prefixAt_eq {P : List V} {j : ℕ} (hj : j < P.length) :
    prefixAt P j = P[j] :: (P.take j).reverse := by
  unfold prefixAt
  rw [List.take_add_one, List.getElem?_eq_getElem hj]
  simp

lemma prefixAt_live {P : List V} (hP : IsSimplePath G P) {j : ℕ} (hj : j < P.length) :
    IsLive G (P[0]'(by omega)) (prefixAt P j) := by
  unfold prefixAt
  refine ⟨?_, List.nodup_reverse.2 (hP.1.sublist (List.take_sublist _ _)),
    List.isChain_reverse.2 ((hP.2.take (j + 1)).imp fun _ _ h => h.symm)⟩
  rw [List.getLast?_reverse, List.head?_take, if_neg (by omega), List.head?_eq_getElem?,
    List.getElem?_eq_getElem]

lemma mem_backs_prefixAt {P : List V} {j : ℕ} (hj : j < P.length) {w : V}
    (hadj : G.Adj P[j] w) (hw : w ∈ P.take (j - 1)) : w ∈ backs G (prefixAt P j) := by
  rcases j with _ | j
  · simp at hw
  · rw [prefixAt_eq hj, List.take_add_one, List.getElem?_eq_getElem (by omega : j < P.length)]
    simp only [Option.toList_some, List.reverse_append, List.reverse_singleton,
      List.singleton_append, backs, mem_filter, SimpleGraph.mem_neighborFinset, List.mem_reverse]
    exact ⟨hadj, by simpa using hw⟩

lemma mem_fresh_prefixAt {P : List V} {j : ℕ} (hj : j < P.length) {u : V}
    (hadj : G.Adj P[j] u) (hu : u ∉ P) : u ∈ freshNbrs G (prefixAt P j) := by
  rw [prefixAt_eq hj]
  simp only [freshNbrs, mem_filter, SimpleGraph.mem_neighborFinset]
  refine ⟨hadj, fun h => hu ?_⟩
  rcases List.mem_cons.1 h with h | h
  · exact h ▸ List.getElem_mem hj
  · exact List.mem_of_mem_take (List.mem_reverse.1 h)

lemma mem_backs_cons_prefixAt {P : List V} {j : ℕ} (hj : j < P.length) {u w : V}
    (hadj : G.Adj u w) (hw : w ∈ P.take j) : w ∈ backs G (u :: prefixAt P j) := by
  rw [prefixAt_eq hj]
  simp only [backs, mem_filter, SimpleGraph.mem_neighborFinset, List.mem_reverse]
  exact ⟨hadj, hw⟩

omit [Fintype V] [DecidableEq V] in
lemma liveWt_pos (hd : 1 ≤ d) (l : List V) : 0 < liveWt d l := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  unfold liveWt; split_ifs <;> positivity

/-- A chord at the head of a live prefix is a one-step failure: `|backs τ| ≤ d L_{τ,1}`. -/
lemma Lfail_one_ge (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {a : V} {τ : List V}
    (hτ : IsLive G a τ) : ((backs G τ).card : ℝ) ≤ d * Lfail G d τ 1 := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hw := liveWt_pos hd τ
  have h1 : disp G d τ / liveWt d τ ≤ Lfail G d τ 1 := by
    unfold Lfail; rw [hτ.1]
    have hmem : τ ∈ (sufCls G a τ).filter (fun l => l.length = τ.length + 1 - 1) :=
      mem_filter.2 ⟨mem_sufCls.2 ⟨(mem_liveSet G).2 hτ, List.suffix_refl _⟩, by omega⟩
    exact Finset.single_le_sum (f := fun l => disp G d l / liveWt d τ)
      (fun l hl => div_nonneg (disp_nonneg a hd hdeg (mem_sufCls.1 (mem_filter.1 hl).1).1)
        hw.le) hmem
  have h2 := disp_ge_backs hd hdeg hτ
  have h3 : ((backs G τ).card : ℝ) / d ≤ disp G d τ / liveWt d τ := by
    rw [le_div_iff₀ hw]
    calc ((backs G τ).card : ℝ) / d * liveWt d τ = liveWt d τ * (backs G τ).card / d := by ring
      _ ≤ _ := h2
  rw [div_le_iff₀ hd0] at h3
  nlinarith

/-- A shared image is a two-step failure: `Σ_{u fresh} |backs (u :: τ)| ≤ d² L_{τ,2}`. -/
lemma Lfail_two_ge (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {a : V} {τ : List V}
    (hτ : IsLive G a τ) :
    ∑ u ∈ freshNbrs G τ, ((backs G (u :: τ)).card : ℝ) ≤ (d : ℝ) ^ 2 * Lfail G d τ 2 := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hw := liveWt_pos hd τ
  have hL : ∑ u ∈ freshNbrs G τ, disp G d (u :: τ) / liveWt d τ ≤ Lfail G d τ 2 := by
    unfold Lfail; rw [hτ.1]
    refine sum_le_of_inj (fun u => u :: τ) (fun l hl => div_nonneg (disp_nonneg a hd hdeg
      (mem_sufCls.1 (mem_filter.1 hl).1).1) hw.le) ?_ ?_ (fun _ _ => le_rfl)
    · intro u hu
      exact mem_filter.2 ⟨mem_sufCls.2 ⟨(mem_liveSet G).2 (live_cons_fresh hτ hu),
        List.suffix_cons u τ⟩, by simp⟩
    · intro u _ u' _ h; exact (List.cons.inj h).1
  rcases τ with _ | ⟨x, _ | ⟨x', t⟩⟩
  · exact absurd hτ.1 (by simp)
  · have h0 : ∀ u, backs G [u, x] = ∅ := fun u => by simp [backs]
    simp only [h0, card_empty, Nat.cast_zero, Finset.sum_const_zero]
    exact mul_nonneg (by positivity) (Lfail_nonneg hd hdeg _ 2)
  · have key : ∀ u ∈ freshNbrs G (x :: x' :: t), ((backs G (u :: x :: x' :: t)).card : ℝ) ≤
        (d : ℝ) ^ 2 * (disp G d (u :: x :: x' :: t) / liveWt d (x :: x' :: t)) := by
      intro u hu
      have h2 := disp_ge_backs hd hdeg (live_cons_fresh hτ hu)
      rw [liveWt_cons_cons_cons] at h2
      rw [show (d : ℝ) ^ 2 * (disp G d (u :: x :: x' :: t) / liveWt d (x :: x' :: t)) =
        disp G d (u :: x :: x' :: t) * d ^ 2 / liveWt d (x :: x' :: t) by ring, le_div_iff₀ hw]
      have h4 := mul_le_mul_of_nonneg_right h2 (sq_nonneg (d : ℝ))
      have e : liveWt d (x :: x' :: t) / d * ((backs G (u :: x :: x' :: t)).card : ℝ) / d *
          (d : ℝ) ^ 2 = ((backs G (u :: x :: x' :: t)).card : ℝ) * liveWt d (x :: x' :: t) := by
        field_simp
      linarith
    calc _ ≤ ∑ u ∈ freshNbrs G (x :: x' :: t), (d : ℝ) ^ 2 *
            (disp G d (u :: x :: x' :: t) / liveWt d (x :: x' :: t)) := Finset.sum_le_sum key
      _ = (d : ℝ) ^ 2 * ∑ u ∈ freshNbrs G (x :: x' :: t),
            disp G d (u :: x :: x' :: t) / liveWt d (x :: x' :: t) := by rw [Finset.mul_sum]
      _ ≤ (d : ℝ) ^ 2 * Lfail G d (x :: x' :: t) 2 :=
          mul_le_mul_of_nonneg_left hL (by positivity)

/-- **Degenerate count** (W-M N1L (1)): `|Deg| ≤ 2d Σ_j L_{j,1} + 2d² Σ_j L_{j,2}`. A chord is
charged to its later endpoint, a shared image to a later attachment; each witness is used at most
twice. -/
lemma card_dgL_le (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {P : List V}
    (hP : IsSimplePath G P) :
    ((dgL G P).card : ℝ) ≤ 2 * d * ∑ j ∈ range P.length, Lfail G d (prefixAt P j) 1 +
      2 * (d : ℝ) ^ 2 * ∑ j ∈ range P.length, Lfail G d (prefixAt P j) 2 := by
  set T1 := (range P.length).sigma (fun j => backs G (prefixAt P j)) with hT1
  set T2 := (range P.length).sigma (fun j => (freshNbrs G (prefixAt P j)).sigma
    (fun u => backs G (u :: prefixAt P j))) with hT2
  let R1 : (Σ _ : ℕ, V) → Label V := fun p => (p.1, some p.2)
  let R2 : (Σ _ : ℕ, V) → Label V := fun p => (P.idxOf p.2, P[p.1]?)
  let R3 : (Σ _ : ℕ, Σ _ : V, V) → Label V := fun p => (p.1, some p.2.1)
  let R4 : (Σ _ : ℕ, Σ _ : V, V) → Label V := fun p => (P.idxOf p.2.2, some p.2.1)
  have hsub : dgL G P ⊆ (T1.image R1 ∪ T1.image R2) ∪ (T2.image R3 ∪ T2.image R4) := by
    intro a ha
    unfold dgL at ha
    rw [mem_filter] at ha
    obtain ⟨hleaf, hnd⟩ := ha
    obtain ⟨y, hay, hi, ⟨x, hx, hxy⟩, hpn⟩ := mem_leafLabels.1 hleaf
    obtain ⟨hi', hxe⟩ := List.getElem?_eq_some_iff.1 hx
    have ha_eq : a = (a.1, some y) := Prod.ext rfl hay
    unfold IsND at hnd
    push Not at hnd
    obtain ⟨y', hay', hnd⟩ := hnd
    rw [hay] at hay'
    obtain rfl := Option.some.inj hay'
    have hxy' : x ≠ y := G.ne_of_adj hxy
    by_cases hyP : y ∈ P
    · have hk : P.idxOf y < P.length := List.idxOf_lt_length_iff.2 hyP
      have hPk : P[P.idxOf y] = y := List.getElem_idxOf hk
      have hPk' : P[P.idxOf y]? = some y := by rw [List.getElem?_eq_getElem hk, hPk]
      have hki : P.idxOf y ≠ a.1 := fun h => by
        rw [h, hx] at hPk'; exact hxy' (Option.some.inj hPk')
      have hk1 : P.idxOf y ≠ a.1 + 1 := fun h => hpn (Or.inr (by rw [← h]; exact hPk'))
      have hk2 : a.1 ≠ 0 → P.idxOf y ≠ a.1 - 1 := fun h0 h =>
        hpn (Or.inl ⟨h0, by rw [← h]; exact hPk'⟩)
      rcases (by omega : P.idxOf y + 2 ≤ a.1 ∨ a.1 + 2 ≤ P.idxOf y) with h | h
      · refine mem_union_left _ (mem_union_left _ (mem_image.2 ⟨⟨a.1, y⟩,
          mem_sigma.2 ⟨mem_range.2 hi, mem_backs_prefixAt hi (by rw [hxe]; exact hxy) ?_⟩,
          ha_eq.symm⟩))
        rw [← hPk]; exact (getElem_mem_take hP.1 hk).2 (by omega)
      · refine mem_union_left _ (mem_union_right _ (mem_image.2 ⟨⟨P.idxOf y, x⟩,
          mem_sigma.2 ⟨mem_range.2 hk, mem_backs_prefixAt hk (by rw [hPk]; exact hxy.symm) ?_⟩,
          ?_⟩))
        · rw [← hxe]; exact (getElem_mem_take hP.1 hi').2 (by omega)
        · show (P.idxOf x, P[P.idxOf y]?) = a
          rw [hPk', ← hxe, hP.1.idxOf_getElem]; exact ha_eq.symm
    · obtain ⟨x', hx'P, hx'y, hne⟩ := hnd hyP
      have hk : P.idxOf x' < P.length := List.idxOf_lt_length_iff.2 hx'P
      have hPk : P[P.idxOf x'] = x' := List.getElem_idxOf hk
      have hki : P.idxOf x' ≠ a.1 := fun h => hne (by
        rw [← h, List.getElem?_eq_getElem hk, hPk])
      rcases Nat.lt_or_gt_of_ne hki with h | h
      · refine mem_union_right _ (mem_union_left _ (mem_image.2 ⟨⟨a.1, y, x'⟩,
          mem_sigma.2 ⟨mem_range.2 hi, mem_sigma.2 ⟨mem_fresh_prefixAt hi
            (by rw [hxe]; exact hxy) hyP, mem_backs_cons_prefixAt hi hx'y.symm ?_⟩⟩,
          ha_eq.symm⟩))
        rw [← hPk]; exact (getElem_mem_take hP.1 hk).2 h
      · refine mem_union_right _ (mem_union_right _ (mem_image.2 ⟨⟨P.idxOf x', y, x⟩,
          mem_sigma.2 ⟨mem_range.2 hk, mem_sigma.2 ⟨mem_fresh_prefixAt hk
            (by rw [hPk]; exact hx'y) hyP, mem_backs_cons_prefixAt hk hxy.symm ?_⟩⟩, ?_⟩))
        · rw [← hxe]; exact (getElem_mem_take hP.1 hi').2 h
        · show (P.idxOf x, some y) = a
          rw [← hxe, hP.1.idxOf_getElem]; exact ha_eq.symm
  have hcard : (dgL G P).card ≤ 2 * T1.card + 2 * T2.card := by
    refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
    have e1 := (card_union_le (T1.image R1) (T1.image R2)).trans
      (add_le_add card_image_le card_image_le)
    have e2 := (card_union_le (T2.image R3) (T2.image R4)).trans
      (add_le_add card_image_le card_image_le)
    omega
  have hT1c : (T1.card : ℝ) ≤ d * ∑ j ∈ range P.length, Lfail G d (prefixAt P j) 1 := by
    rw [hT1, card_sigma, Nat.cast_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun j hj => Lfail_one_ge hd hdeg (prefixAt_live hP (mem_range.1 hj))
  have hT2c : (T2.card : ℝ) ≤ (d : ℝ) ^ 2 * ∑ j ∈ range P.length, Lfail G d (prefixAt P j) 2 := by
    rw [hT2, card_sigma, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    rw [card_sigma, Nat.cast_sum]
    exact Lfail_two_ge hd hdeg (prefixAt_live hP (mem_range.1 hj))
  have h : ((dgL G P).card : ℝ) ≤ 2 * T1.card + 2 * T2.card := by exact_mod_cast hcard
  linarith

end deg

/-! ### Assembly -/

section main

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}

lemma corePairLen_nonneg (P : List V) (k : ℕ) : 0 ≤ corePairLen G d P k := by
  unfold corePairLen pairLenOn
  exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => Tlen_nonneg P a b k

lemma dgL_sub_labels (P : List V) : dgL G P ⊆ labels G P :=
  (filter_subset _ _).trans subset_union_right

lemma ndL_sub_labels (P : List V) : ndL G P ⊆ labels G P :=
  (filter_subset _ _).trans subset_union_right

/-- Pairs whose first label is degenerate: `≤ |Deg| · 2(d+2)` (rows). -/
lemma dg_rows_le (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {P : List V} (hP : P.Nodup)
    {B : Finset (Label V)} (hB : B ⊆ labels G P) (l : ℕ) :
    ∑ a ∈ dgL G P, ∑ b ∈ B, Tlen G d P a b l ≤ (dgL G P).card * (2 * ((d : ℝ) + 2)) := by
  calc ∑ a ∈ dgL G P, ∑ b ∈ B, Tlen G d P a b l
      ≤ ∑ a ∈ dgL G P, ∑ b ∈ labels G P, Tlen G d P a b l :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum_of_subset_of_nonneg hB
          fun _ _ _ => Tlen_nonneg _ _ _ _
    _ ≤ ∑ a ∈ dgL G P, 2 * ((d : ℝ) + 2) := Finset.sum_le_sum fun a _ => row_le hd hdeg hP a l
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

/-- Pairs whose second label is degenerate: `≤ |Deg| · 2(d+2)` (symmetry and rows). -/
lemma dg_cols_le (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {P : List V} (hP : P.Nodup)
    {A : Finset (Label V)} (hA : A ⊆ labels G P) (l : ℕ) :
    ∑ a ∈ A, ∑ b ∈ dgL G P, Tlen G d P a b l ≤ (dgL G P).card * (2 * ((d : ℝ) + 2)) := by
  rw [Finset.sum_comm]
  calc ∑ b ∈ dgL G P, ∑ a ∈ A, Tlen G d P a b l
      = ∑ b ∈ dgL G P, ∑ a ∈ A, Tlen G d P b a l :=
        Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => Tlen_symm P a b l
    _ ≤ _ := dg_rows_le hd hdeg hP hA l

/-- Core columns: `Σ_c Σ_{c'} T_{c'c,k} = corePairLen k` (`T_{cc,k} = 0`, symmetry). -/
lemma core_col_sum (P : List V) (k : ℕ) :
    ∑ c ∈ coreLabels P, ∑ c' ∈ coreLabels P, Tlen G d P c' c k = corePairLen G d P k := by
  unfold corePairLen pairLenOn
  refine Finset.sum_congr rfl fun c hc => ?_
  rw [← Finset.add_sum_erase _ _ hc]
  obtain ⟨h2, h1⟩ := mem_coreLabels.1 hc
  have hce : c = (c.1, none) := Prod.ext rfl h2
  rw [show Tlen G d P c c k = 0 by rw [hce]; exact Tlen_core_self h1 k, zero_add]
  exact Finset.sum_congr rfl fun c' _ => Tlen_symm P c' c k

/-- Attachment multiplicity: `Σ_{b ∈ S} T_{(b.1,·) a,k} ≤ (d+1) Σ_c T_{ca,k}` for leaves `S`. -/
lemma leaf_core_sum (hdeg : ∀ v, G.degree v ≤ d + 1) {P : List V} {S : Finset (Label V)}
    (hS : S ⊆ leafLabels G P) (a : Label V) (k : ℕ) :
    ∑ b ∈ S, Tlen G d P (b.1, none) a k ≤
      ((d : ℝ) + 1) * ∑ c ∈ coreLabels P, Tlen G d P c a k := by
  rw [sum_coreLabels]
  exact sum_leaf_fst_le hdeg hS (fun j => Tlen G d P (j, none) a k)
    fun j => Tlen_nonneg _ _ _ _

/-- `step1` for a non-degenerate leaf `b` and any label `a ≠ b`. -/
lemma step1' (hd : 1 ≤ d) {P : List V} {a b : Label V} (ha : a ∈ labels G P)
    (hb : b ∈ ndL G P) (hab : b ≠ a) (l : ℕ) :
    Tlen G d P b a l ≤ cycS G d P b a l + (d : ℝ)⁻¹ * Tlen G d P (b.1, none) a (l - 1) +
      d * Tlen G d P (b.1, none) a (l + 1) := by
  obtain ⟨hbl, hnd⟩ := mem_filter.1 hb
  obtain ⟨y, hy, -, ⟨z, hz, hzy⟩, -⟩ := mem_leafLabels.1 hbl
  obtain ⟨ha1, x, hax⟩ := img_of_mem_labels ha
  have hyP := (hnd y hy).1
  rcases b with ⟨j, o⟩
  simp only at hy hz
  subst hy
  exact step1 hd ha1 hax hz hzy hyP hab l

/-- **Leaf–core pairs** (`S_CN`), reduced to core pairs at lengths `m ± 1`. -/
lemma scn_le (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {P : List V} (m : ℕ) :
    ∑ c ∈ coreLabels P, ∑ b ∈ ndL G P, Tlen G d P b c m ≤
      ∑ b ∈ ndL G P, ∑ a ∈ labels G P, cycS G d P b a m +
      ((d : ℝ) + 1) * ((d : ℝ)⁻¹ * corePairLen G d P (m - 1) + d * corePairLen G d P (m + 1)) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hCL : coreLabels P ⊆ labels G P := subset_union_left
  have hNF : ndL G P ⊆ leafLabels G P := filter_subset _ _
  calc ∑ c ∈ coreLabels P, ∑ b ∈ ndL G P, Tlen G d P b c m
      ≤ ∑ c ∈ coreLabels P, ∑ b ∈ ndL G P, (cycS G d P b c m +
          (d : ℝ)⁻¹ * Tlen G d P (b.1, none) c (m - 1) + d * Tlen G d P (b.1, none) c (m + 1)) :=
        Finset.sum_le_sum fun c hc => Finset.sum_le_sum fun b hb => step1' hd (hCL hc) hb
          (fun h => by
            rw [h] at hb
            obtain ⟨y, hy, -⟩ := mem_leafLabels.1 (hNF hb)
            rw [(mem_coreLabels.1 hc).1] at hy; cases hy) m
    _ = ∑ c ∈ coreLabels P, ∑ b ∈ ndL G P, cycS G d P b c m +
          (d : ℝ)⁻¹ * ∑ c ∈ coreLabels P, ∑ b ∈ ndL G P, Tlen G d P (b.1, none) c (m - 1) +
          d * ∑ c ∈ coreLabels P, ∑ b ∈ ndL G P, Tlen G d P (b.1, none) c (m + 1) := by
        simp only [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ ∑ b ∈ ndL G P, ∑ a ∈ labels G P, cycS G d P b a m +
          (d : ℝ)⁻¹ * (((d : ℝ) + 1) * corePairLen G d P (m - 1)) +
          d * (((d : ℝ) + 1) * corePairLen G d P (m + 1)) := by
        have h1 : ∑ c ∈ coreLabels P, ∑ b ∈ ndL G P, cycS G d P b c m ≤
            ∑ b ∈ ndL G P, ∑ a ∈ labels G P, cycS G d P b a m := by
          rw [Finset.sum_comm]
          exact Finset.sum_le_sum fun b _ => Finset.sum_le_sum_of_subset_of_nonneg hCL
            fun _ _ _ => cycS_nonneg _ _ _ _
        have h2 : ∀ k, ∑ c ∈ coreLabels P, ∑ b ∈ ndL G P, Tlen G d P (b.1, none) c k ≤
            ((d : ℝ) + 1) * corePairLen G d P k := fun k => by
          rw [← core_col_sum, Finset.mul_sum]
          exact Finset.sum_le_sum fun c _ => leaf_core_sum hdeg hNF c k
        have h3 := mul_le_mul_of_nonneg_left (h2 (m - 1)) (inv_nonneg.2 hd0.le)
        have h4 := mul_le_mul_of_nonneg_left (h2 (m + 1)) hd0.le
        linarith
    _ = _ := by ring

/-- **Leaf–leaf pairs** (`S_NN`), reduced to leaf–core pairs at lengths `l ± 1`. -/
lemma snn_le (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {P : List V} (l : ℕ) :
    ∑ a ∈ ndL G P, ∑ b ∈ (ndL G P).erase a, Tlen G d P b a l ≤
      ∑ b ∈ ndL G P, ∑ a ∈ labels G P, cycS G d P b a l +
      ((d : ℝ) + 1) * ((d : ℝ)⁻¹ * ∑ c ∈ coreLabels P, ∑ b ∈ ndL G P, Tlen G d P b c (l - 1) +
        d * ∑ c ∈ coreLabels P, ∑ b ∈ ndL G P, Tlen G d P b c (l + 1)) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hNL := ndL_sub_labels (G := G) P
  have hNF : ndL G P ⊆ leafLabels G P := filter_subset _ _
  calc ∑ a ∈ ndL G P, ∑ b ∈ (ndL G P).erase a, Tlen G d P b a l
      ≤ ∑ a ∈ ndL G P, ∑ b ∈ (ndL G P).erase a, (cycS G d P b a l +
          (d : ℝ)⁻¹ * Tlen G d P (b.1, none) a (l - 1) + d * Tlen G d P (b.1, none) a (l + 1)) :=
        Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb =>
          step1' hd (hNL ha) (mem_of_mem_erase hb) (ne_of_mem_erase hb) l
    _ = ∑ a ∈ ndL G P, ∑ b ∈ (ndL G P).erase a, cycS G d P b a l +
          (d : ℝ)⁻¹ * ∑ a ∈ ndL G P, ∑ b ∈ (ndL G P).erase a, Tlen G d P (b.1, none) a (l - 1) +
          d * ∑ a ∈ ndL G P, ∑ b ∈ (ndL G P).erase a, Tlen G d P (b.1, none) a (l + 1) := by
        simp only [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ ∑ b ∈ ndL G P, ∑ a ∈ labels G P, cycS G d P b a l +
          (d : ℝ)⁻¹ * (((d : ℝ) + 1) * ∑ c ∈ coreLabels P, ∑ b ∈ ndL G P, Tlen G d P b c (l - 1)) +
          d * (((d : ℝ) + 1) * ∑ c ∈ coreLabels P, ∑ b ∈ ndL G P, Tlen G d P b c (l + 1)) := by
        have h1 : ∑ a ∈ ndL G P, ∑ b ∈ (ndL G P).erase a, cycS G d P b a l ≤
            ∑ b ∈ ndL G P, ∑ a ∈ labels G P, cycS G d P b a l := by
          calc ∑ a ∈ ndL G P, ∑ b ∈ (ndL G P).erase a, cycS G d P b a l
              ≤ ∑ a ∈ labels G P, ∑ b ∈ ndL G P, cycS G d P b a l := by
                refine (Finset.sum_le_sum fun a _ => Finset.sum_le_sum_of_subset_of_nonneg
                  (erase_subset _ _) fun _ _ _ => cycS_nonneg _ _ _ _).trans ?_
                exact Finset.sum_le_sum_of_subset_of_nonneg hNL fun _ _ _ =>
                  Finset.sum_nonneg fun _ _ => cycS_nonneg _ _ _ _
            _ = _ := Finset.sum_comm
        have h2 : ∀ k, ∑ a ∈ ndL G P, ∑ b ∈ (ndL G P).erase a, Tlen G d P (b.1, none) a k ≤
            ((d : ℝ) + 1) * ∑ c ∈ coreLabels P, ∑ b ∈ ndL G P, Tlen G d P b c k := fun k => by
          calc ∑ a ∈ ndL G P, ∑ b ∈ (ndL G P).erase a, Tlen G d P (b.1, none) a k
              ≤ ∑ a ∈ ndL G P, ((d : ℝ) + 1) * ∑ c ∈ coreLabels P, Tlen G d P c a k :=
                Finset.sum_le_sum fun a _ => leaf_core_sum hdeg ((erase_subset _ _).trans hNF) a k
            _ = ((d : ℝ) + 1) * ∑ c ∈ coreLabels P, ∑ b ∈ ndL G P, Tlen G d P b c k := by
                rw [← Finset.mul_sum, Finset.sum_comm]
                congr 1
                exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ =>
                  Tlen_symm P c b k
        have h3 := mul_le_mul_of_nonneg_left (h2 (l - 1)) (inv_nonneg.2 hd0.le)
        have h4 := mul_le_mul_of_nonneg_left (h2 (l + 1)) hd0.le
        linarith
    _ = _ := by ring

/-- **Decomposition** of `pairLen` into core–core, leaf–core (twice, by symmetry),
non-degenerate leaf–leaf and degenerate parts. -/
lemma decomp (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {P : List V} (hP : P.Nodup)
    (l : ℕ) :
    pairLen G d P l ≤ corePairLen G d P l +
      2 * ∑ c ∈ coreLabels P, ∑ b ∈ ndL G P, Tlen G d P b c l +
      ∑ a ∈ ndL G P, ∑ b ∈ (ndL G P).erase a, Tlen G d P b a l +
      4 * ((dgL G P).card * (2 * ((d : ℝ) + 2))) := by
  have hdisj : Disjoint (coreLabels P) (leafLabels G P) := disjoint_core_leaf P
  have hCL : coreLabels P ⊆ labels G P := subset_union_left
  have hNL := ndL_sub_labels (G := G) P
  have hFsplit : ∀ f : Label V → ℝ,
      ∑ b ∈ leafLabels G P, f b = ∑ b ∈ ndL G P, f b + ∑ b ∈ dgL G P, f b := fun f =>
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  set R := ((dgL G P).card : ℝ) * (2 * ((d : ℝ) + 2)) with hR
  have hsplit : ∀ a, ∑ b ∈ (coreLabels P ∪ leafLabels G P).erase a, Tlen G d P a b l =
      ∑ b ∈ (coreLabels P).erase a, Tlen G d P a b l +
        ∑ b ∈ (leafLabels G P).erase a, Tlen G d P a b l := fun a => by
    rw [Finset.erase_union_distrib, Finset.sum_union (Finset.disjoint_of_subset_left
      (erase_subset _ _) (Finset.disjoint_of_subset_right (erase_subset _ _) hdisj))]
  have hcore : ∑ a ∈ coreLabels P, ∑ b ∈ (coreLabels P).erase a, Tlen G d P a b l =
      corePairLen G d P l := rfl
  have hXD : ∑ c ∈ coreLabels P, ∑ b ∈ dgL G P, Tlen G d P b c l ≤ R := by
    rw [Finset.sum_comm]; exact dg_rows_le hd hdeg hP hCL l
  have hLC : ∑ c ∈ coreLabels P, ∑ b ∈ leafLabels G P, Tlen G d P b c l ≤
      ∑ c ∈ coreLabels P, ∑ b ∈ ndL G P, Tlen G d P b c l + R := by
    rw [show ∑ c ∈ coreLabels P, ∑ b ∈ leafLabels G P, Tlen G d P b c l =
      ∑ c ∈ coreLabels P, ∑ b ∈ ndL G P, Tlen G d P b c l +
        ∑ c ∈ coreLabels P, ∑ b ∈ dgL G P, Tlen G d P b c l by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun c _ => hFsplit _]
    linarith
  have h2 : ∑ a ∈ coreLabels P, ∑ b ∈ (leafLabels G P).erase a, Tlen G d P a b l ≤
      ∑ c ∈ coreLabels P, ∑ b ∈ ndL G P, Tlen G d P b c l + R := by
    refine le_trans (Finset.sum_le_sum fun a _ => ?_) hLC
    calc ∑ b ∈ (leafLabels G P).erase a, Tlen G d P a b l
        = ∑ b ∈ (leafLabels G P).erase a, Tlen G d P b a l :=
          Finset.sum_congr rfl fun b _ => Tlen_symm P a b l
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (erase_subset _ _)
          fun _ _ _ => Tlen_nonneg _ _ _ _
  have h3 : ∑ a ∈ leafLabels G P, ∑ b ∈ (coreLabels P).erase a, Tlen G d P a b l ≤
      ∑ c ∈ coreLabels P, ∑ b ∈ ndL G P, Tlen G d P b c l + R := by
    refine le_trans ?_ hLC
    calc ∑ a ∈ leafLabels G P, ∑ b ∈ (coreLabels P).erase a, Tlen G d P a b l
        ≤ ∑ a ∈ leafLabels G P, ∑ b ∈ coreLabels P, Tlen G d P a b l :=
          Finset.sum_le_sum fun a _ => Finset.sum_le_sum_of_subset_of_nonneg (erase_subset _ _)
            fun _ _ _ => Tlen_nonneg _ _ _ _
      _ = _ := Finset.sum_comm
  have h4 : ∑ a ∈ leafLabels G P, ∑ b ∈ (leafLabels G P).erase a, Tlen G d P a b l ≤
      ∑ a ∈ ndL G P, ∑ b ∈ (ndL G P).erase a, Tlen G d P b a l + 2 * R := by
    rw [hFsplit]
    have hA : ∑ a ∈ dgL G P, ∑ b ∈ (leafLabels G P).erase a, Tlen G d P a b l ≤ R := by
      refine le_trans (Finset.sum_le_sum fun a _ => Finset.sum_le_sum_of_subset_of_nonneg
        ((erase_subset _ _).trans (show leafLabels G P ⊆ labels G P from subset_union_right))
        fun _ _ _ => Tlen_nonneg _ _ _ _) ?_
      exact dg_rows_le hd hdeg hP subset_rfl l
    have hB : ∑ a ∈ ndL G P, ∑ b ∈ (leafLabels G P).erase a, Tlen G d P a b l ≤
        ∑ a ∈ ndL G P, ∑ b ∈ (ndL G P).erase a, Tlen G d P b a l + R := by
      have hrow : ∀ a ∈ ndL G P, ∑ b ∈ (leafLabels G P).erase a, Tlen G d P a b l ≤
          ∑ b ∈ (ndL G P).erase a, Tlen G d P b a l + ∑ b ∈ dgL G P, Tlen G d P a b l := by
        intro a _
        rw [← Finset.sum_filter_add_sum_filter_not ((leafLabels G P).erase a) (IsND G P)]
        have e1 : ((leafLabels G P).erase a).filter (IsND G P) = (ndL G P).erase a :=
          Finset.filter_erase _ _ _
        rw [e1]
        refine add_le_add (le_of_eq (Finset.sum_congr rfl fun b _ => Tlen_symm P a b l)) ?_
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.filter_subset_filter _ (erase_subset _ _)) fun _ _ _ => Tlen_nonneg _ _ _ _
      refine (Finset.sum_le_sum hrow).trans ?_
      rw [Finset.sum_add_distrib]
      have := dg_cols_le hd hdeg hP hNL l
      linarith
    linarith
  unfold pairLen pairLenOn labels
  rw [Finset.sum_union hdisj]
  simp only [hsplit, Finset.sum_add_distrib]
  rw [hcore]
  linarith

/-- Coefficient bookkeeping: `(d+1)(d⁻¹ x + d y) ≤ (d+2)² X` for `0 ≤ x, y ≤ X`. -/
lemma comb {e : ℝ} (he : 1 ≤ e) {x y X : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ X)
    (hy : y ≤ X) : (e + 1) * (e⁻¹ * x + e * y) ≤ (e + 2) ^ 2 * X := by
  have hX : 0 ≤ X := hx0.trans hx
  have hinv : e⁻¹ ≤ 1 := inv_le_one_of_one_le₀ he
  have hinv0 : 0 ≤ e⁻¹ := inv_nonneg.2 (zero_le_one.trans he)
  have h1 : e⁻¹ * x ≤ X := (mul_le_of_le_one_left hx0 hinv).trans hx
  have h2 : e * y ≤ e * X := mul_le_mul_of_nonneg_left hy (by linarith)
  calc (e + 1) * (e⁻¹ * x + e * y) ≤ (e + 1) * (X + e * X) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    _ = (e + 1) ^ 2 * X := by ring
    _ ≤ (e + 2) ^ 2 * X := mul_le_mul_of_nonneg_right (by nlinarith) hX

/-- **[N1LA]** with the explicit constant `50 (d+2)^4`. -/
theorem main (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {P : List V}
    (hP : IsSimplePath G P) (l : ℕ) :
    pairLen G d P l ≤ corePairLen G d P l + 50 * ((d : ℝ) + 2) ^ 4 *
      (∑ j ∈ range P.length, (Lfail G d (prefixAt P j) 1 + Lfail G d (prefixAt P j) 2) +
        ∑ l' ∈ Icc (l - 2) (l + 2), corePairLen G d P l' +
        ∑ x ∈ P.toFinset, cycleSum G d x) := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  set e : ℝ := (d : ℝ) with he
  set M : ℝ := e + 2 with hM
  set L1 := ∑ j ∈ range P.length, Lfail G d (prefixAt P j) 1 with hL1
  set L2 := ∑ j ∈ range P.length, Lfail G d (prefixAt P j) 2 with hL2
  set A := ∑ l' ∈ Icc (l - 2) (l + 2), corePairLen G d P l' with hA
  set D := ∑ x ∈ P.toFinset, cycleSum G d x with hD
  have hLsum : ∑ j ∈ range P.length, (Lfail G d (prefixAt P j) 1 + Lfail G d (prefixAt P j) 2) =
      L1 + L2 := Finset.sum_add_distrib
  rw [hLsum]
  have hL10 : 0 ≤ L1 := Finset.sum_nonneg fun j _ => Lfail_nonneg hd hdeg _ 1
  have hL20 : 0 ≤ L2 := Finset.sum_nonneg fun j _ => Lfail_nonneg hd hdeg _ 2
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun _ _ => corePairLen_nonneg P _
  have hD0 : 0 ≤ D := Finset.sum_nonneg fun x _ => SCPos0.cycleSum_nonneg G d x
  have hcpl : ∀ m, l - 2 ≤ m → m ≤ l + 2 → corePairLen G d P m ≤ A := fun m h1 h2 =>
    Finset.single_le_sum (f := fun l' => corePairLen G d P l')
      (fun _ _ => corePairLen_nonneg P _) (mem_Icc.2 ⟨h1, h2⟩)
  -- cycle terms
  have hcyc : ∀ m, ∑ b ∈ ndL G P, ∑ a ∈ labels G P, cycS G d P b a m ≤ 4 * M ^ 2 * D := by
    intro m
    refine (cyc_total hd hdeg hP.1 (filter_subset _ _) m).trans ?_
    have : 4 * e * M ≤ 4 * M ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_right this hD0
  -- leaf–core pairs
  set SCN := fun m => ∑ c ∈ coreLabels P, ∑ b ∈ ndL G P, Tlen G d P b c m with hSCN
  have hSCN0 : ∀ m, 0 ≤ SCN m := fun m =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Tlen_nonneg _ _ _ _
  have hscn : ∀ m, l - 1 ≤ m → m ≤ l + 1 → SCN m ≤ 4 * M ^ 2 * D + M ^ 2 * A := by
    intro m h1 h2
    have h := scn_le hd hdeg (P := P) m
    have hc := comb hd1 (corePairLen_nonneg P (m - 1))
      (hcpl (m - 1) (by omega) (by omega)) (hcpl (m + 1) (by omega) (by omega))
    have := hcyc m
    simp only [hSCN]
    linarith
  -- leaf–leaf pairs
  have hsnn : ∑ a ∈ ndL G P, ∑ b ∈ (ndL G P).erase a, Tlen G d P b a l ≤
      4 * M ^ 2 * D + M ^ 2 * (4 * M ^ 2 * D + M ^ 2 * A) := by
    have h := snn_le hd hdeg (P := P) l
    have hc := comb hd1 (hSCN0 (l - 1)) (hscn (l - 1) (by omega) (by omega))
      (hscn (l + 1) (by omega) (by omega))
    have := hcyc l
    simp only [hSCN] at hc
    linarith
  -- degenerate leaves
  have hdg := card_dgL_le hd hdeg hP
  have hdec := decomp hd hdeg hP.1 l
  have hscnl := hscn l (by omega) (by omega)
  simp only [hSCN] at hscnl
  -- final arithmetic
  have hM1 : 3 ≤ M := by linarith
  have hM2 : 0 ≤ M ^ 2 := sq_nonneg M
  have hM4 : M ^ 2 ≤ M ^ 4 := by nlinarith
  have hDg : ((dgL G P).card : ℝ) * (2 * M) ≤ 4 * M ^ 4 * (L1 + L2) := by
    have h1 : 2 * e * L1 + 2 * e ^ 2 * L2 ≤ 2 * M ^ 2 * (L1 + L2) := by
      have : e ≤ M ^ 2 := by nlinarith
      have : e ^ 2 ≤ M ^ 2 := by nlinarith
      nlinarith
    have h2 : ((dgL G P).card : ℝ) ≤ 2 * M ^ 2 * (L1 + L2) := hdg.trans h1
    have h3 := mul_le_mul_of_nonneg_right h2 (by linarith : (0 : ℝ) ≤ 2 * M)
    have h4 : 2 * M ^ 2 * (L1 + L2) * (2 * M) ≤ 4 * M ^ 4 * (L1 + L2) := by
      have : M ^ 3 ≤ M ^ 4 := by nlinarith
      nlinarith
    linarith
  have hfin1 : M ^ 2 * (4 * M ^ 2 * D + M ^ 2 * A) = 4 * M ^ 4 * D + M ^ 4 * A := by ring
  have hD4 : 4 * M ^ 2 * D ≤ 4 * M ^ 4 * D := mul_le_mul_of_nonneg_right (by linarith) hD0
  have hA4 : M ^ 2 * A ≤ M ^ 4 * A := mul_le_mul_of_nonneg_right hM4 hA0
  have hZ : 0 ≤ L1 + L2 + A + D := by linarith
  have hM40 : 0 ≤ M ^ 4 := by positivity
  nlinarith

end main

end N1LAAux

open N1LAAux in
/-- **[N1LA] `n1_leaf_len`** (W-M Lemma N1L, second display; levels.md §1 leaf paragraph). The
type is the frozen `N1LAStmt d` (`SCPathCountStmts.lean`); the constant is `C = 50 (d+2)^4`
(`N1LAAux.main`), fixed before `V, G, P, l`. No `may_assume` hypotheses. -/
theorem n1_leaf_len_proof {d : ℕ} (hd : 2 ≤ d) : N1LAStmt d :=
  ⟨50 * ((d : ℝ) + 2) ^ 4, by positivity, fun _ _ _ G _ hdeg P hP l =>
    main (G := G) (by omega) hdeg hP l⟩

end SCPathCount
end CritFPTAS
