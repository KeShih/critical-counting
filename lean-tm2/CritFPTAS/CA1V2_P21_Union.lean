import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P21_Insert
import CritFPTAS.d6phi3Defs

/-!
# P21. Inserting one static record into a feasible placement

The arrows and their receivers remain on the old positions. We permute
the blocks of incident rows, preserving the order inside each word.
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P21.Extraction
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words D4
open private SC.KID.implicit_tgts_kid4 SC.KID.implicit_static_kid4 SC.KID.implicit_forb_kid4
  SC.KID.implicit_out_kid4 SC.KID.convRows_append_inert_kid4 SC.KID.arrowView_perm_blocks_kid4
  from CritFPTAS.KID4N_valid4_split_rd

set_option maxHeartbeats 400000
set_option maxRecDepth 4096

variable {d : ℕ} {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
  {I : Part d x.t} {c b : List (Part d x.t)} {n : Name L p x}

private theorem perm_insert {α β : Type} [Fintype α] [Fintype β]
    (e : α ↪ β) (j : β) (hne : ∀ i, e i ≠ j)
    (hcard : Fintype.card β = Fintype.card α + 1) :
    (univ : Finset β).toList.Perm ((univ.toList.map e) ++ [j]) := by
  classical
  have hn : (univ.toList.map e ++ [j]).Nodup := by
    refine List.nodup_append.mpr ⟨(nodup_toList _).map e.injective,by simp,?_⟩
    intro u hu v hv
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hu
    obtain rfl := List.mem_singleton.mp hv
    exact hne i
  have hs := hn.subperm (l₂ := (univ : Finset β).toList) (fun i _ => mem_toList.mpr (mem_univ i))
  obtain ⟨l,hl,hsub⟩ := List.subperm_iff.mp hs
  have he := hsub.eq_of_length (by rw [hl.length_eq]; simp [hcard])
  rw [he]
  exact hl.symm

private theorem insert_indices (hsub : c.Sublist b) (hlen : b.length = c.length + 1)
    (hi : I ∈ b) (hne : ∀ J ∈ c, J.recd.base.tmark ≠ I.recd.base.tmark) :
    ∃ (e : Fin c.length ↪ Fin b.length) (j : Fin b.length),
      (∀ i, placed b (e i) = placed c i) ∧ placed b j = I.recd ∧
      (univ : Finset (Fin b.length)).toList.Perm (univ.toList.map e ++ [j]) := by
  obtain ⟨e,he⟩ := List.sublist_iff_exists_fin_orderEmbedding_get_eq.mp hsub
  obtain ⟨j,hj⟩ := List.mem_iff_get.mp hi
  refine ⟨e.toEmbedding,j,fun i => congrArg Part.recd (he i).symm,congrArg Part.recd hj,
    perm_insert _ _ ?_ (by simpa using hlen)⟩
  intro i hij
  apply hne _ (List.get_mem c i)
  rw [he i,show e i = j from hij,hj]

private theorem conv_insert {α β : Type} [Fintype α] [Fintype β]
    (π : α → IRec2 d) (τ : β → IRec2 d) (J : IRec2 d)
    (e : α ↪ β) (j : β) (he : ∀ i, τ (e i) = π i) (hj : τ j = J)
    (hp : (univ : Finset β).toList.Perm (univ.toList.map e ++ [j]))
    (hnd : ∀ i ∈ univ, (τ i).rids.Nodup)
    (hrd : ∀ i ∈ univ, ∀ k ∈ univ, i ≠ k →
      Disjoint (τ i).rids.toFinset (τ k).rids.toFinset)
    (hwd : ∀ i k, i ≠ k → Disjoint (τ i).words (τ k).words)
    (hcross : ∀ i, Disjoint (π i).words J.words)
    (hout : ∀ y ∈ J.rx, y.out = OutK.none)
    (hrecv : ∀ y ∈ rowsOf π univ, ∀ r, y.rcv = some r → ∃ z ∈ rowsOf π univ, z.rid = r)
    (hv : ConvRows (rowsOf π univ)) :
    ConvRows (rowsOf τ univ) := by
  let f := fun i => (τ i).rx
  have hf : (univ.toList.map e ++ [j]).flatMap f = rowsOf π univ ++ J.rx := by
    simp [List.flatMap_map,f,he,hj,rowsOf]
  have hn := rowsOf_nodup hnd hrd
  have hview := SC.KID.arrowView_perm_blocks_kid4 f hp (nodup_toList _) hn (by
    intro i _ k _ hik x hx y hy hxy
    exact disjoint_left.mp (hwd _ _ hik)
      (List.mem_toFinset.mpr (List.mem_map.mpr ⟨x,hx,hxy⟩))
      (List.mem_toFinset.mpr (List.mem_map_of_mem hy)))
  rw [hf] at hview
  have hp' := hp.flatMap (f := f) (g := f) (fun _ _ => List.Perm.refl _)
  rw [hf] at hp'
  have hc : ConvRows (rowsOf π univ ++ J.rx) := by
    refine (SC.KID.convRows_append_inert_kid4 ((hp'.map RowX.rid).nodup_iff.mp hn)
      hout ?_ hrecv).mpr hv
    intro a ha b hb hab
    obtain ⟨i,_,hi⟩ := mem_rowsOf.mp ha
    exact disjoint_left.mp (hcross i)
      (List.mem_toFinset.mpr (List.mem_map.mpr ⟨a,hi,hab⟩))
      (List.mem_toFinset.mpr (List.mem_map_of_mem hb))
  unfold ConvRows at hc ⊢
  change arrowView (rowsOf τ univ) = _ at hview
  rwa [hview]

theorem empty_valid (L : Plan d) (x : Instc d) (w : Word d x.t) :
    D4.valid L x w [] := by
  refine ⟨by simp,fun i => Fin.elim0 i,?_⟩
  refine ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun i => Fin.elim0 i,
    fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun i => Fin.elim0 i,
    fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun i => Fin.elim0 i,?_⟩
  apply convRows_of_noOut
  intro q hq
  obtain ⟨i,_,_⟩ := mem_rowsOf.mp hq
  exact Fin.elim0 i

structure Incidences (L : Plan d) (x : Instc d) (c : List (Part d x.t)) (I : Part d x.t) : Prop where
  wf : WF4 L.block x.t I.recd
  distinct : I.recd.rids.Nodup
  none : ∀ y ∈ I.recd.rx, y.rcv = none
  apart : ∀ J ∈ c, J.recd.base.tmark ≠ I.recd.base.tmark ∧
    Disjoint J.recd.rids.toFinset I.recd.rids.toFinset ∧ Disjoint J.recd.words I.recd.words


private theorem cross (hi : D9.fits L p x n I) (hb : ¬ ban L p x w c n)
    (hw : WF4 L.block x.t I.recd) :
    obstacles L.block (permanents x.P w) I.recd ∧
    ∀ J ∈ c, Disjoint J.recd.base.marks I.recd.base.forb ∧
      Disjoint I.recd.base.marks J.recd.base.forb ∧
      Disjoint (J.recd.base.pad L.block.toV1) (I.recd.base.pad L.block.toV1) ∧
      I.recd.base.tmark ∉ J.recd.base.tgts := by
  have hk := ne_wall_of_implicitShape hi.1
  have hf : 1 ≤ I.recd.base.first := hw.2.1.resolve_right hk
  have hp : n.val.key.padPos = I.recd.base.pad L.block.toV1 := by
    rw [← hi.2.2.1]
    exact (IRec2.pad_eq_key (D6.Grid L p x) I.recd hf).symm
  have he := SC.KID.implicit_forb_kid4 hi.1
  constructor
  · unfold obstacles
    rw [he,if_neg hk,← hp]
    exact ⟨by simp,not_not.mp fun h => hb (Or.inl h)⟩
  intro J hJ
  have ht : ¬ ForbidsKey (D6.Grid L p x) J.recd.base n.val.key :=
    fun h => hb (Or.inr ⟨J,hJ,h⟩)
  unfold ForbidsKey at ht
  rw [hp,← hi.2.2.1] at ht
  obtain ⟨h₁,h₂⟩ := not_or.mp ht
  obtain ⟨h₂,h₃⟩ := not_or.mp h₂
  exact ⟨by simp [he],not_not.mp h₂,(not_not.mp h₁).symm,h₃⟩

/-- Transport pairwise disjointness along the old index embedding. -/
private theorem disjoint_insert {α β : Type} {π : α → IRec2 d} {τ : β → IRec2 d}
    {e : α ↪ β} {j : β} {J : IRec2 d}
    (he : ∀ i, τ (e i) = π i) (hj : τ j = J)
    (hcases : ∀ i, (∃ k, e k = i) ∨ i = j) (A : IRec2 d → Finset ℕ)
    (h : ∀ i k, i ≠ k → Disjoint (A (π i)) (A (π k)))
    (hc : ∀ i, Disjoint (A (π i)) (A J)) :
    ∀ i k, i ≠ k → Disjoint (A (τ i)) (A (τ k)) := by
  intro i k hik
  rcases hcases i with ⟨u,rfl⟩ | rfl <;> rcases hcases k with ⟨v,rfl⟩ | rfl
  · rw [he,he]; exact h _ _ (fun h => hik (congrArg e h))
  · rw [he,hj]; exact hc _
  · rw [he,hj]; exact (hc _).symm
  · exact (hik rfl).elim


theorem valid_insert (hc : D4.valid L x w c)
    (hi : D9.fits L p x n I) (hb : ¬ ban L p x w c n) (hs : Incidences L x c I)
    (l r : List (Part d x.t)) (h : c = l ++ r) :
    D4.valid L x w (l ++ I :: r) := by
  classical
  let b := l ++ I :: r
  have hsub : c.Sublist b := by
    rw [h]
    exact ((List.Sublist.refl r).cons I).append_left l
  obtain ⟨e,j,he,hj,hp⟩ := insert_indices (I := I) hsub (by simp [h,b,Nat.add_assoc])
    (by simp [b]) (fun _ h => (hs.apart _ h).1)
  have hcases (i : Fin b.length) : (∃ k, e k = i) ∨ i = j := by
    have := hp.mem_iff.mp (mem_toList.mpr (mem_univ i))
    simpa using this
  obtain ⟨ho,hc'⟩ := cross hi hb hs.wf
  obtain ⟨hw,hn,hd,hf,ha,ht,hpair,hr,hrd,hwd,hu,hrc,hout,hconv⟩ := hc
  have hcross (i) := hc' _ (List.get_mem c i)
  have hap (i) := hs.apart _ (List.get_mem c i)
  have hnd : ∀ i ∈ univ, (placed b i).rids.Nodup := by
    intro i _
    rcases hcases i with ⟨k,rfl⟩|rfl
    · rw [he]; exact hr k (mem_univ _)
    · rw [hj]; exact hs.distinct
  have hds := disjoint_insert he hj hcases (fun J => J.rids.toFinset)
    (fun i k => hrd i (mem_univ _) k (mem_univ _)) (fun i => (hap i).2.1)
  have hdw := disjoint_insert he hj hcases IRec2.words
    (fun i k => hwd i (mem_univ _) k (mem_univ _)) (fun i => (hap i).2.2)
  have hdn := disjoint_insert he hj hcases (fun J => J.base.pad L.block.toV1)
    (fun i k => hd i (mem_univ _) k (mem_univ _)) (fun i => (hcross i).2.2.1)
  have heq : ∀ i k, (placed b i).base.tmark = (placed b k).base.tmark → i = k := by
    intro i k
    rcases hcases i with ⟨u,rfl⟩ | rfl <;> rcases hcases k with ⟨v,rfl⟩ | rfl
    · rw [he,he]
      exact fun h => congrArg e (hu _ (mem_univ _) _ (mem_univ _) h)
    · rw [he,hj]; exact fun h => ((hap u).1 h).elim
    · rw [he,hj]; exact fun h => ((hap v).1 h.symm).elim
    · exact fun _ => rfl
  have hz := SC.KID.implicit_tgts_kid4 hi.1
  have hz' (q) (hq : q ∈ D4.rows I.recd) (a : ℕ) : q.1.tgt ≠ some a := by
    intro hq'
    exact notMem_empty a (hz ▸ (show a ∈ I.recd.base.tgts from
      List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨q.1,(List.of_mem_zip hq).1,hq'⟩)))
  have hh (i) (q) (hq : q ∈ D4.rows (placed c i)) :
      q.1.tgt ≠ some I.recd.base.tmark := by
    intro ht
    exact (hcross i).2.2.2 (List.mem_toFinset.mpr
      (List.mem_filterMap.mpr ⟨q.1,(List.of_mem_zip hq).1,ht⟩))
  refine ⟨?_,?_,fun i _ k _ => hdn i k,?_,?_,?_,?_,hnd,fun i _ k _ => hds i k,
    fun i _ k _ => hdw i k,fun i _ k _ => heq i k,?_,?_,?_⟩
  · intro J hJ
    have hm : J ∈ c ∨ J = I := by
      rw [h,List.mem_append]
      simp only [List.mem_append,List.mem_cons] at hJ
      tauto
    exact hm.elim (hw J) (fun h => h.symm ▸ And.intro hs.wf ho)
  · intro i _
    rcases hcases i with ⟨k,rfl⟩|rfl
    · rw [he]; exact hn _ (mem_univ _)
    · rw [hj]; exact fun q hq h => (hz' q hq _ h).elim
  · intro i _ k _
    rcases hcases i with ⟨u,rfl⟩ | rfl
    · rw [he]
      rcases hcases k with ⟨v,rfl⟩ | rfl
      · rw [he]; exact hf _ (mem_univ _) _ (mem_univ _)
      · rw [hj]; exact (hcross u).2.1
    · rw [hj,SC.KID.implicit_forb_kid4 hi.1]; simp
  · intro i _
    rcases hcases i with ⟨k,rfl⟩|rfl
    · rw [he]; exact ha _ (mem_univ _)
    · rw [hj]
      intro u hu hch
      rcases ((SC.KID.implicit_static_kid4 hi.1).2 _ hu).2.2.2 with h|h <;>
        simp [h] at hch
  · intro i _ a
    rcases hcases i with ⟨k,rfl⟩|rfl
    · rw [he]; intro h
      obtain ⟨k',_,hk'⟩ := ht _ (mem_univ _) _ h
      exact ⟨e k',mem_univ _,by rw [he]; exact hk'⟩
    · rw [hj,hz]; simp
  · intro i _ k _ _
    rcases hcases i with ⟨u,rfl⟩ | rfl
    · rw [he]
      rcases hcases k with ⟨v,rfl⟩ | rfl
      · rw [he]
        intro q hq hq'
        exact hpair u (mem_univ _) v (mem_univ _) (Or.inr (List.mem_toFinset.mpr
          (List.mem_filterMap.mpr ⟨q.1,(List.of_mem_zip hq).1,hq'⟩))) q hq hq'
      · rw [hj]; exact fun q hq h => (hh u q hq h).elim
    · rw [hj]; exact fun q hq h => (hz' q hq _ h).elim
  · intro i _
    rcases hcases i with ⟨k,rfl⟩|rfl
    · rw [he]; intro q hq a h
      obtain ⟨k',_,hk'⟩ := hrc _ (mem_univ _) _ hq _ h
      exact ⟨e k',mem_univ _,by rw [he]; exact hk'⟩
    · rw [hj]
      intro q hq a h
      rw [hs.none _ (List.of_mem_zip hq).2] at h
      contradiction
  · intro i _
    rcases hcases i with ⟨u,rfl⟩|rfl
    · rw [he]; intro q hq k _
      rcases hcases k with ⟨v,rfl⟩ | rfl
      · rw [he]; exact hout _ (mem_univ _) _ hq _ (mem_univ _)
      · rw [hj]; exact fun h => (hh u q hq h).elim
    · rw [hj]; exact fun q hq _ _ h => (hz' q hq _ h).elim
  · refine conv_insert _ _ _ e j he hj hp hnd (fun i _ k _ => hds i k)
      hdw (fun i => (hap i).2.2) (SC.KID.implicit_out_kid4 hs.wf hi.1) ?_ hconv
    intro y hy a ha
    obtain ⟨i,_,hy⟩ := mem_rowsOf.mp hy
    have hlen : (placed c i).rx.length = (placed c i).base.rows.length :=
      (hw _ (List.get_mem _ _)).1.1
    obtain ⟨u,_,hu⟩ := SC.Phi.N2.ArrView.exists_row_of_rx hlen hy
    obtain ⟨k,hk,hrk,_⟩ := hrc _ (mem_univ _) (u,y) hu _ ha
    obtain ⟨z,hz,hza⟩ := List.mem_map.mp hrk
    exact ⟨z,mem_rowsOf.mpr ⟨k,hk,hz⟩,hza⟩

end CritFPTAS.CA1V2J.P21.Extraction
end
