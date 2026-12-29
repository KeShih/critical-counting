import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P21_Inject
import CritFPTAS.KID4N_valid4_split_rd

/-!
# P21. Inserting an admissible fibre position

The permanent and pairwise exclusion tests determine a geometric gap
for the isolated block. It remains to check the actual word and the
validity of the assembled record list at that gap.
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P21.Extraction
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words D4 Transport Transport.Triple
open CritFPTAS.CA1V2J.P21.Path Slice
open private P4.grouped_slices P4.accounts P4.Slices.sep P4.grouped_gaps P4.Apart
  from CritFPTAS.CA1V2_P4
open private Gap.single_region from CritFPTAS.CA1V2_P21_Gap
open private SC.KID.implicit_tgts_kid4 from CritFPTAS.KID4N_valid4_split_rd

set_option maxHeartbeats 400000
set_option maxRecDepth 4096
variable {d t g : ℕ} {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
  {bs U V : List (Block d)} {B : Block d} {a b : Replay d x.t}
  {s : Triple d x.t} {I : Part d x.t} {c : List (Part d x.t)} {n : Name L p x}

private theorem order (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (i : Grouped L p x (permanents x.P w) bs) :
    bs.Pairwise (fun u v => u.span.2 + L.block.g < v.span.1) := by
  let P := permanents x.P w
  have ha : replayAt L p x P i.val ∈ P3.layer L p x w (rounds L p x P) :=
    final_mem i.property.1
  have hv := (P3.layer_valid p x L w hr hg ha).1
  obtain ⟨hs,_⟩ := P4.grouped_slices (by omega : 1 ≤ L.block.g) hv
    (Gap.bounded hr hg ha) (P4.accounts hd p x L w hr hg ha)
    (ws := []) (xs := (replayAt L p x P i.val).work) (by simp) (by simp)
    (P3.separated hv.gap hv.lohi) i.property.2
  exact List.pairwise_map.mp (P4.grouped_gaps (P4.Slices.sep hs))

private theorem partition (ho : bs.Pairwise (fun u v => u.span.2 + g < v.span.1))
    (ht : ∀ C ∈ bs, C.span.1 ≤ C.span.2)
    (hs : ∀ C ∈ bs, C.span.2 + g < B.span.1 ∨ B.span.2 + g < C.span.1) :
    ∃ U V, bs = U ++ V ∧ (∀ C ∈ U, C.span.2 + g < B.span.1) ∧
      ∀ C ∈ V, B.span.2 + g < C.span.1 := by
  induction bs with
  | nil => exact ⟨[],[],by simp⟩
  | cons C bs ih =>
    obtain ⟨h₁,h₂⟩ := List.pairwise_cons.mp ho
    obtain ⟨ho,ht⟩ := List.forall_mem_cons.mp ht
    obtain ⟨hc,hs⟩ := List.forall_mem_cons.mp hs
    rcases hc with hc|hc
    · obtain ⟨U,V,rfl,hU,hV⟩ := ih h₂ ht hs
      exact ⟨C :: U,V,rfl,List.forall_mem_cons.mpr ⟨hc,hU⟩,hV⟩
    · exact ⟨[],C :: bs,rfl,by simp,List.forall_mem_cons.mpr ⟨hc,fun D hD => by
        have := h₁ _ hD
        omega⟩⟩

theorem avoid (hg : 2 ≤ g) {u v i j : ℕ} (ho : u ≤ v) (ht : i ≤ j)
    (hd : Disjoint (padIv g u v) (padIv g i j)) : j + g < u ∨ v + g < i := by
  by_contra! hn
  apply disjoint_left.mp hd (show max (u - 1) (i - 1) ∈ padIv g u v from ?_)
  all_goals simp only [padIv,mem_Icc,ell0]; omega

theorem slot (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (i : Grouped L p x (permanents x.P w) bs) (k : Grouped L p x ∅ [B])
    (hl : Occurrence.Layout L p (replayAt L p x (permanents x.P w) i.val) bs c)
    (hm : I.hist = restrictTo L.block.g p.R (replayAt L p x ∅ k.val) B)
    (hc : compatible L p x w c) (hi : D9.fits L p x n I)
    (hs : [I] ∈ D4.decorate L p x w [I.hist]) (hb : ¬ ban L p x w c n) :
    D4.kind B.terminal ≠ .wall ∧
    ∃ U V, bs = U ++ V ∧ Gap.Fits L.block.g (permanents x.P w) U B V := by
  obtain ⟨hf,he,hk,_⟩ := shape (c := [I]) hs List.mem_cons_self hm
  have hkind : D4.kind B.terminal ≠ .wall := hk ▸ ne_wall_of_implicitShape hi.1
  have hz := (Gap.single_region hd hr hg hkind k).zone
  have ht := hz.middle
  have hw := hz.west
  have hp : n.val.key.padPos = padIv L.block.g B.span.1 B.span.2 := by
    rw [← hi.2.2.1,← hf,← he]
    exact (IRec2.pad_eq_key (D6.Grid L p x) I.recd (by omega)).symm
  have hpair (C) (hC : C ∈ bs) :
      C.span.1 ≤ C.span.2 ∧ (C.span.2 + L.block.g < B.span.1 ∨ B.span.2 + L.block.g < C.span.1) := by
    have hc' := List.mem_map_of_mem (f := restrictTo L.block.g p.R
      (replayAt L p x (permanents x.P w) i.val)) hC
    unfold Occurrence.Layout at hl
    rw [← hl] at hc'
    obtain ⟨J,hJ,hj⟩ := List.mem_map.mp hc'
    obtain ⟨hd,hv⟩ := hc.resolve_left (List.ne_nil_of_mem hJ)
    obtain ⟨hl',hr',_⟩ := shape hd hJ hj
    have ht' := (hv.1 _ hJ).1.2.2.1
    rw [hl',hr'] at ht'
    have hd' : Disjoint n.val.key.padPos (J.recd.base.pad (D6.Grid L p x).toV1) := by
      by_contra hn
      exact hb (Or.inr ⟨J,hJ,Or.inl hn⟩)
    rw [hp,IRec.pad,hl',hr'] at hd'
    exact ⟨ht',avoid hg ht ht' hd'⟩
  obtain ⟨U,V,hUV,hU,hV⟩ := partition (order hd hr hg i)
    (fun _ h => (hpair _ h).1) (fun _ h => (hpair _ h).2)
  refine ⟨hkind,U,V,hUV,?_,hU,hV⟩
  intro j hj
  refine avoid hg ht le_rfl ?_
  rw [← hp]
  have hd' : Disjoint n.val.key.padPos (obsOf L.block.g (permanents x.P w)) :=
    not_not.mp (fun h => hb (Or.inl h))
  refine Disjoint.mono_right ?_ hd'
  intro _ hu
  exact mem_biUnion.mpr ⟨j,hj,hu⟩

theorem insert_of_valid (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (u : Admissible L p x w n)
    (hs : [u.val.2.2] ∈ D4.decorate L p x w [u.val.2.2.hist])
    (hv : ∀ l r, u.val.1.2 = l ++ r → D4.valid L x w (l ++ u.val.2.2 :: r)) :
    ∃ o : Output L p x w, erase o = u.val := by
  rcases u with ⟨⟨⟨i,c⟩,⟨k,I⟩⟩,hc,hI,hb,_⟩
  obtain ⟨⟨hi,hi'⟩,hc⟩ := (Occurrence.placed_mem L p x w).mp hc
  obtain ⟨⟨hk,hk'⟩,hI⟩ := (Occurrence.local_mem L p x n).mp hI
  obtain ⟨bs,hbs,hl⟩ := Occurrence.layout_of_split (P3.perm_bound x w) hi hi'
  obtain ⟨zs,hzs,hm⟩ := Occurrence.layout_of_split (by simp) hk hk'
  change [I.hist] = zs.map _ at hm
  rcases zs with _|⟨B,_|⟨_,_⟩⟩
  · contradiction
  case cons.cons => simp at hm
  have hm' := (List.cons.inj hm).1
  let j : Grouped L p x (permanents x.P w) bs := ⟨i,hi,hbs⟩
  let v : Grouped L p x ∅ [B] := ⟨k,hk,hzs⟩
  obtain ⟨hf,U,V,rfl,hgap⟩ := slot hd hr hg j v hl hm' hc hI hs hb
  change c.map Part.hist = (U ++ V).map _ at hl
  rw [List.map_append] at hl
  obtain ⟨l,r,he,hl,hr'⟩ := List.map_eq_append_iff.mp hl
  let s : Triple d x.t := ⟨l,I,r⟩
  have hdec : c ∈ D4.decorate L p x w (c.map Part.hist) := by
    rcases hc with hc|⟨h,_⟩
    · change c = [] at hc
      simp [hc,D4.decorate,D4.product,D4.cyclesOK,D4.matrix]
    · exact h
  have ht : ∀ J ∈ s.all, I.recd.base.tmark ∉ J.recd.base.tgts := by
    intro J hJ h
    have hJ' : J ∈ c ∨ J = I := by
      simp only [s,Triple.all,List.mem_append,List.mem_cons] at hJ
      rw [he,List.mem_append]
      tauto
    rcases hJ' with hj|rfl
    · apply hb
      refine Or.inr ⟨J,hj,Or.inr (Or.inr ?_)⟩
      rw [← hI.2.2.1]
      exact h
    · rw [SC.KID.implicit_tgts_kid4 hI.1] at h
      exact notMem_empty _ h
  have hgood : Pair L p x w (replayAt L p x (permanents x.P w) i)
      (replayAt L p x ∅ k) U B V s :=
    ⟨⟨hl,hm',hr'⟩,⟨hv l r he,hI.1,ht⟩,by rw [he] at hdec; exact hdec,hs⟩
  refine ⟨⟨⟨U,B,V,hf,hgap⟩,⟨⟨j,v⟩,⟨s,hgood⟩⟩⟩,?_⟩
  exact Prod.ext (Prod.ext rfl he.symm) rfl

end CritFPTAS.CA1V2J.P21.Extraction
end
