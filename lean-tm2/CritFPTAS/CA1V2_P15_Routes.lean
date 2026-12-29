import CritFPTAS.CA1V2_P15_Window
import CritFPTAS.SCBatchesN_t43

/-!
# CA-1 v2, P15. Distinct short routes in a full ball

The backbone segment with either or both side edges is nonreversing.
Consequently a full ball precludes an early comparison with a side
or a protected core vertex (levels.md §4.3).
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P15.Contact
open Finset ConcreteD SCPathCount SCLevels SCCutsPre Walks ReadoutAsm N1LBAux
set_option maxHeartbeats 1200000

section
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {P : List V} {i : ℕ} {x : V} {b : Label V}

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private lemma nr_rev {u : List V} (h : IsNRWalk G u) : IsNRWalk G u.reverse := by
  refine ⟨List.isChain_reverse.mpr (h.1.imp fun _ _ h => h.symm),?_⟩
  intro k hk
  rw [List.length_reverse] at hk
  rw [List.getElem_reverse,List.getElem_reverse]
  have e := h.2 (u.length - 1 - (k + 2)) (by omega)
  simp only [show u.length - 1 - (k + 2) + 2 = u.length - 1 - k by omega] at e
  exact e.symm

private lemma seg_walk (hp : SCTransport.IsSimplePath G P) (i j : ℕ) :
    IsNRWalk G (seg P i j) := by
  have h (a b : ℕ) : IsNRWalk G ((P.drop a).take b) :=
    SCCutsPre.N.cut_raw_geom_aux.isNRWalk_of_chain_nodup ((hp.2.drop _).take _)
      (hp.1.sublist ((List.take_sublist _ _).trans (List.drop_sublist _ _)))
  unfold seg
  split
  · exact h _ _
  · exact nr_rev (h _ _)

private lemma extend (ha : (i,some x) ∈ SCPathCount.labels G P)
    (hb : b.1 < P.length) (hne : b ≠ (i,some x))
    (h : IsNRWalk G (natRoute P (i,none) b)) :
    IsNRWalk G (natRoute P (i,some x) b) := by
  rcases mem_union.mp ha with h₀|h₀
  · obtain ⟨_,_,e⟩ := core_cases h₀
    simp at e
  obtain ⟨j,y,z,e,hz,hzy,hn⟩ := leaf_cases h₀
  cases (Prod.mk.inj e).1
  cases Option.some.inj (Prod.mk.inj e).2
  have he : (natRoute P (i,none) b).head? = some z := by
    rw [natRoute_core,List.head?_append,seg_head (List.getElem?_eq_some_iff.mp hz).1 hb,hz]
    rfl
  rw [natRoute_leaf]
  constructor
  · exact List.isChain_cons.mpr ⟨fun a ha => (Option.some.inj (he.symm.trans ha)) ▸ hzy.symm,h.1⟩
  · intro k hk
    cases k with
    | succ k => exact h.2 k (by simp only [List.length_cons] at hk; omega)
    | zero =>
      intro e
      have hh := cons_ne_natRoute hz hn hb hne (π := (natRoute P (i,none) b).tail)
      cases hw : natRoute P (i,none) b with
      | nil => simp [hw] at he
      | cons a w =>
        rw [hw] at he
        cases Option.some.inj he
        rw [hw] at hh
        cases w with
        | nil => simp [hw] at hk
        | cons t u =>
          simp [hw] at e
          exact hh (by simpa using e) rfl

private theorem nr_path (hp : SCTransport.IsSimplePath G P) (ha : (i,some x) ∈ SCPathCount.labels G P)
    (hb : b ∈ SCPathCount.labels G P) (hne : b ≠ (i,some x)) :
    IsNRWalk G (natRoute P (i,some x) b) := by
  apply extend ha (labels_fst_lt hb) hne
  rcases b with ⟨j,_|y⟩
  · simpa [natRoute] using seg_walk hp i j
  · rw [natRoute_swap]
    apply nr_rev
    have hi : i < P.length := labels_fst_lt ha
    refine extend hb (b := (i,none)) hi (by simp) ?_
    simpa [natRoute] using seg_walk hp j i

private theorem unique {d r : ℕ} (hp : SCTransport.IsSimplePath G P) (hfb : FullBall G d x r)
    (ha : (i,some x) ∈ SCPathCount.labels G P) (hb : b ∈ SCPathCount.labels G P)
    (hne : b ≠ (i,some x)) {y : V} (hy : img P b = some y)
    (hl : i + 2 ≤ b.1 + r) (hr : b.1 + 2 ≤ i + r)
    {π : List V} (hπ : π ∈ pl G x y) (hlen : π.length ≤ r+1) :
    π = natRoute P (i,some x) b := by
  let N := natRoute P (i,some x) b
  have hn := nr_path hp ha hb hne
  have h1 : N.head? = some x := by rw [show N = _ from natRoute_leaf P i x b]; rfl
  have h2 : N.getLast? = some y := by
    rw [← List.head?_reverse]
    unfold N
    rw [← natRoute_swap]
    rcases b with ⟨j,_|v⟩
    · rw [natRoute_core,List.head?_append,seg_head (labels_fst_lt hb) (labels_fst_lt ha)]
      change P[j]? = some y at hy
      rw [hy]
      rfl
    · rw [natRoute_leaf]; exact hy
  have hL : N.length ≤ r+1 := by
    have hj : i < P.length := labels_fst_lt ha
    have hk := labels_fst_lt hb
    have h : b.2.toList.length ≤ 1 := by cases b.2 <;> simp
    simp only [N,natRoute,List.length_append,Option.toList_some,List.length_cons,
      List.length_nil,N1LAAux.seg_length hj hk]
    split <;> omega
  have hN := SCBatches.N.T43Aux.fullBall_nbw_nodup G hfb N h1 hn.1 hn.2 hL
  obtain ⟨h₁,h₂,h₃,h₄⟩ := mem_pl.mp hπ
  exact hfb.2 π (mem_pfrom.mpr ⟨h₁,h₃,h₄⟩) N (mem_pfrom.mpr ⟨h1,hN,hn.1⟩) hlen hL
    (by simp [List.getLastD_eq_getLast?,h₂,h2])
end

variable {d : ℕ} (hd : 2 ≤ d) (X : Instc d) (w : Word d X.t) (hw : (X.P.bareRun w).isSome)

include hd hw in
theorem no_early (ht : 1 ≤ X.t) (i : D6.Index d X.t) {a : D6.Label d}
    (ha : a.2 ∈ D6.sides X w a.1) (hl : i.st ≤ a.1) (hr : a.1 ≤ i.st+i.len)
    {v : X.V} (hv : D4.slotRoot X w a.1 a.2 = some v)
    {l r : ℕ} (hf : FullBall X.P.GS d v r) (hrl : 2*l+2 ≤ r) (hin : i.len+3 ≤ r) :
    ∀ γ ∈ (D6.tree X w a).S, γ.length ≤ l → (D6.tree X w a).lab γ ∉ D6.marked X w i a := by
  classical
  let bb := bbOf X.P w
  let L := bbList bb X.t
  let T := D6.tree X w a
  have hp : SCTransport.IsSimplePath X.P.GS L := by
    obtain ⟨bs,hbs⟩ := Option.isSome_iff_exists.mp hw
    obtain ⟨⟨_,hnd,hch⟩,_⟩ := SCGreen.bare_path_mass_spec X.P w bs hbs
    unfold L bb
    rw [(ConcreteD.N.bb_backbone_proof X.P w hw).2]
    exact ⟨List.nodup_reverse.mpr hnd,List.isChain_reverse.mpr (hch.imp fun _ _ h => h.symm)⟩
  have hT := side_tree X w hw ht ha hv hd
  have hL := label X w hw ht ha hv
  intro γ hγ hg he
  obtain ⟨δ,hδ,he⟩ := mem_image.mp he
  obtain ⟨hδ,hcmp⟩ := mem_filter.mp hδ
  cases hT.1.inj hδ hγ he
  obtain ⟨hA,hout⟩ := arm (P := X.P) hT.1 hγ
  unfold D6.comparisons at hcmp
  dsimp only at hcmp
  by_cases hcore : T.lab γ ∈ D6.protect X w i
  · obtain ⟨k,hk,he⟩ := mem_image.mp hcore
    obtain ⟨hk,hk'⟩ := mem_filter.mp hk
    obtain ⟨hl',hr'⟩ := mem_Icc.mp hk
    rw [D6.vertex_eq X w hw] at he
    have hkl : k < L.length := by simp [L,bbList]; omega
    have hb : (k,none) ∈ SCPathCount.labels X.P.GS L := mem_union_left _ (core_mem hkl)
    have hy : img L (k,none) = some (T.lab γ) := by
      change (bbList (bbOf X.P w) X.t)[k]? = _
      rw [bbList,List.getElem?_map,List.getElem?_range (by omega)]
      exact congrArg some he
    have h₁ := first (x := v) (leaf hL).2 (labels_fst_lt hb)
    have e := unique hp hf hL hb (by simp) hy (by dsimp; omega) (by dsimp; omega)
      hA (by rw [length_route]; omega)
    exact hout (e.symm ▸ List.mem_of_getElem? h₁)
  · change (0 : ℕ) < (∑ c ∈ D6.counterparts X w i a, (hits X.P T (D6.tree X w c) γ).card) +
        if T.lab γ ∈ D6.protect X w i then 1 else 0 at hcmp
    rw [if_neg hcore,add_zero] at hcmp
    obtain ⟨c,hc,hpos⟩ := exists_ne_zero_of_sum_ne_zero hcmp.ne'
    obtain ⟨hne,hc⟩ := mem_erase.mp hc
    obtain ⟨hpos',hc⟩ := mem_filter.mp hc
    obtain ⟨hl',hr'⟩ := mem_Ico.mp (mem_product.mp hpos').1
    obtain ⟨_,_,y,hy,_⟩ := (mem_filter.mp hc).2
    have hb := label X w hw ht hc hy
    have hU := (side_tree X w hw ht hc hy hd).1
    obtain ⟨δ,hδ⟩ := card_pos.mp (Nat.pos_of_ne_zero hpos)
    obtain ⟨hh,hle,hmeet⟩ := mem_filter.mp hδ
    rw [insert_eq_of_mem hU.root_mem] at hh
    obtain ⟨hB,hout'⟩ := arm (P := X.P) hU hh
    have h₁ := first (x := v) (leaf hL).2 (labels_fst_lt hb)
    have h₂ := first (x := y) (leaf hb).2 (labels_fst_lt hL)
    rw [natRoute_swap] at h₂
    have hlen : 3 ≤ (natRoute L (a.1,some v) (c.1,some y)).length := by
      have hpos := List.length_pos_iff.mpr
        (ne_nil_of_head ((seg_head (List.getElem?_eq_some_iff.mp (leaf hL).2).1
          (List.getElem?_eq_some_iff.mp (leaf hb).2).1).trans (leaf hL).2))
      change 3 ≤ ([v] ++ seg (bbList (bbOf X.P w) X.t) a.1 c.1 ++ [y]).length
      simp only [List.length_append,List.length_cons,List.length_nil]
      omega
    obtain ⟨π,hπ,hne',hm,_⟩ := Contact.join hA (pl_reverse hB)
      ((hT.2 γ (mem_union_left _ hγ)).trans (by simp [length_route]))
      (by rw [List.length_reverse,length_route,length_route]; omega) hmeet hout
      (fun h => hout' (List.mem_reverse.mp h)) h₁
      (List.mem_reverse.mp (List.mem_of_getElem? h₂)) hlen
    apply hne'
    apply unique hp hf hL hb _ rfl _ _ hπ
    · unfold mid at hm
      rw [length_route] at hm
      omega
    · intro he
      exact hne (slot_inj X w c a hy (hv.trans (congrArg Prod.snd he).symm) (Prod.mk.inj he).1)
    · dsimp; omega
    · dsimp; omega

end CritFPTAS.CA1V2J.P15.Contact
end
