import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P7_Reduction
import CritFPTAS.CA1V2_P21_Transport
import CritFPTAS.CA1V2_P21_Occurrence

/-!
# P21. Cutting an actual unhit interval

Recover the block list and its unique decomposition at a marked position.
The permanent obstacles clear the interval by D4 validity. The other
blocks clear it by the chronological order of the final slices.
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P21.Extraction
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words D4 P3 Transport Transport.Triple
open CritFPTAS.CA1V2J.P21.Path Slice
open private P5.in_product P5.shape_of_frame P5.Shape P5.Shape.cost P5.Shape.intrinsic
  P5.Shape.first P5.Shape.last P5.Shape.kind P5.Shape.mark from CritFPTAS.CA1V2_P5
open private P4.grouped_slices P4.accounts P4.Slices.sep P4.grouped_gaps P4.Apart
  from CritFPTAS.CA1V2_P4
open private P12.restrict_inj from CritFPTAS.CA1V2_P12_Group
set_option maxHeartbeats 400000
set_option maxRecDepth 4096
variable {d t : ℕ} {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
  {P : Finset ℕ} {i : Path.Index d x.t} {bs : List (Block d)}
  {U V : List (Block d)} {B : Block d} {a : Replay d x.t}
  {s : Triple d x.t} {I : Part d x.t}

theorem layout_all (h : Aligned L p a a U B V s) :
    Occurrence.Layout L p a (U ++ B :: V) s.all := by
  simp only [Occurrence.Layout,Triple.all,List.map_append,List.map_cons,h.1,h.2.1,h.2.2]

theorem layout_rest {u : Replay d x.t} (h : Aligned L p a u U B V s) :
    Occurrence.Layout L p a (U ++ V) s.rest := by
  simp only [Occurrence.Layout,Triple.rest,List.map_append,h.1,h.2.2]

theorem align (h : Occurrence.Layout L p a bs s.all) :
    ∃ U B V, bs = U ++ B :: V ∧ Aligned L p a a U B V s := by
  unfold Occurrence.Layout Triple.all at h
  rw [List.map_append,List.map_cons] at h
  obtain ⟨U,r,rfl,h₁,h₂⟩ := List.map_eq_append_iff.mp h.symm
  cases r with
  | nil => contradiction
  | cons B V =>
    obtain ⟨hB,hV⟩ := List.cons.inj h₂
    exact ⟨U,B,V,rfl,h₁.symm,hB.symm,hV.symm⟩

theorem unique {U' V' : List (Block d)} {B' : Block d}
    (h : Aligned L p a a U B V s) (h' : Aligned L p a a U' B' V' s) :
    U = U' ∧ B = B' ∧ V = V' := by
  have hi := P12.restrict_inj L.block.g p.R a
  exact ⟨List.map_injective_iff.mpr hi (h.1.symm.trans h'.1),
    hi (h.2.1.symm.trans h'.2.1),List.map_injective_iff.mpr hi (h.2.2.symm.trans h'.2.2)⟩

theorem shape {c : List (Part d x.t)}
    (hc : c ∈ D4.decorate L p x w (c.map Part.hist)) (hi : I ∈ c)
    (he : I.hist = restrictTo L.block.g p.R a B) :
    I.recd.base.first = B.span.1 ∧ I.recd.base.last = B.span.2 ∧
    I.recd.base.tkind = D4.kind B.terminal ∧ I.recd.base.tmark = D4.mark B.terminal ∧
    I.cost = I.recd.base.cost L.block.toV1 ∧ I.intrinsic = I.recd.base.udeg := by
  obtain ⟨fs,hfs,hw⟩ := List.mem_flatMap.mp hc
  obtain ⟨wired,hwire,hm⟩ := List.mem_filterMap.mp hw
  dsimp only at hm
  split at hm
  · cases hm
    obtain ⟨G,hG,rfl⟩ := List.mem_map.mp hi
    obtain ⟨F,hF,hG⟩ := P5.in_product hwire hG
    obtain ⟨r,_,hF⟩ := P5.in_product hfs hF
    obtain ⟨qs,_,rfl⟩ := List.mem_map.mp hG
    change F.hist = _ at he
    have hf : F.hist = r := by
      obtain ⟨slot,_,h⟩ := List.mem_flatMap.mp hF
      obtain ⟨front,_,h⟩ := List.mem_flatMap.mp h
      obtain ⟨back,_,rfl⟩ := List.mem_map.mp h
      rfl
    rw [← hf,he] at hF
    have hh := P5.shape_of_frame p x L w a B qs (matrix wired) hF
    exact ⟨P5.Shape.first hh,P5.Shape.last hh,P5.Shape.kind hh,P5.Shape.mark hh,
      P5.Shape.cost hh,P5.Shape.intrinsic hh⟩
  · contradiction

theorem clear (hg : 2 ≤ L.block.g) (hf : I.recd.base.first = B.span.1)
    (hl : I.recd.base.last = B.span.2) (hI : I.recd.base.implicitShape = true)
    (hw : WF4 L.block x.t I.recd) (ho : obstacles L.block (permanents x.P w) I.recd) :
    ∀ n ∈ permanents x.P w, n + L.block.g < B.span.1 ∨ B.span.2 + L.block.g < n := by
  have h := ho.2
  rw [if_neg (ne_wall_of_implicitShape hI)] at h
  have he := hw.2.2.1
  intro n hn
  by_contra! hc
  let j := max (I.recd.base.first - 1) (n - 1)
  refine disjoint_left.mp h (show j ∈ I.recd.base.pad L.block.toV1 from ?_) ?_
  · change j ∈ padIv L.block.g _ _
    simp only [padIv,mem_Icc,ell0,j]
    omega
  · apply mem_biUnion.mpr
    refine ⟨n,hn,?_⟩
    simp only [padIv,mem_Icc,ell0,j]
    omega

theorem fits (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (i : Joint L p x w U B V) :
    D4.kind B.terminal ≠ .wall ∧ Gap.Fits L.block.g (permanents x.P w) U B V := by
  have h := i.2.property
  have hi : i.2.val.mid ∈ i.2.val.all := by simp [Triple.all]
  obtain ⟨hf,hl,hk,_⟩ := shape h.2.2 hi h.1.2.1
  obtain ⟨hw,ho⟩ := h.2.1.1.1 _ hi
  have hI := h.2.1.2.1
  refine ⟨hk ▸ ne_wall_of_implicitShape hI,clear hg hf hl hI hw ho,?_⟩
  let P := permanents x.P w
  let a := replayAt L p x P i.1.val
  have ha : a ∈ layer L p x w (rounds L p x P) := final_mem i.1.property.1
  have hv := (layer_valid p x L w hr hg ha).1
  obtain ⟨hs,_⟩ := P4.grouped_slices (by omega : 1 ≤ L.block.g) hv
    (Gap.bounded hr hg ha) (P4.accounts hd p x L w hr hg ha)
    (ws := []) (xs := a.work) (by simp) (by simp)
    (P3.separated hv.gap hv.lohi) i.1.property.2
  have ho := List.pairwise_map.mp (P4.grouped_gaps (P4.Slices.sep hs))
  obtain ⟨_,hv,hu⟩ := List.pairwise_append.mp ho
  exact ⟨fun _ hb => hu _ hb _ List.mem_cons_self,(List.pairwise_cons.mp hv).1⟩

theorem locate (h : (i,s.all) ∈ Occurrence.placed L p x w)
    (hi : s.mid.recd.base.implicitShape = true) (ht : ∀ I ∈ s.all,
      s.mid.recd.base.tmark ∉ I.recd.base.tgts) :
    ∃ U B V, ∃ j : Joint L p x w U B V, j.1.val = i ∧ j.2.val = s := by
  obtain ⟨⟨hj,hc⟩,ha⟩ := (Occurrence.placed_mem L p x w).mp h
  obtain ⟨bs,hbs,hl⟩ := Occurrence.layout_of_split (P3.perm_bound x w) hj hc
  obtain ⟨U,B,V,rfl,he⟩ := align hl
  have hn : s.all ≠ [] := by simp [Triple.all]
  obtain ⟨hd,hv⟩ := ha.resolve_left hn
  exact ⟨U,B,V,⟨⟨i,hj,hbs⟩,⟨s,he,⟨hv,hi,ht⟩,hd⟩⟩,rfl,rfl⟩

theorem joint_placed (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (i : Joint L p x w U B V) :
    (i.1.val,i.2.val.all) ∈ Occurrence.placed L p x w := by
  have h := i.2.property
  have hc : compatible L p x w i.2.val.all := Or.inr ⟨h.2.2,h.2.1.1⟩
  exact (Occurrence.placed_mem L p x w).mpr ⟨⟨i.1.property.1,
    Occurrence.split_of_compatible hd hr hg i.1 (layout_all h.1) hc⟩,hc⟩

theorem local_single (u : Separate L p x w U B V) :
    (u.1.2.val,u.2.val.mid) ∈ Occurrence.isolated L p x := by
  classical
  have h := u.2.property
  have hl : Occurrence.Layout L p (replayAt L p x ∅ u.1.2.val) [B] [u.2.val.mid] := by
    simp only [Occurrence.Layout,List.map_singleton,h.1.2.1]
  exact (Occurrence.isolated_mem L p x).mpr ⟨u.1.2.property.1,Occurrence.split_of_nonempty
    (by simp) u.1.2 hl (by simp) (mem_biUnion.mpr ⟨w,mem_univ _,List.mem_toFinset.mpr h.2.2.2⟩)⟩

end CritFPTAS.CA1V2J.P21.Extraction
end
