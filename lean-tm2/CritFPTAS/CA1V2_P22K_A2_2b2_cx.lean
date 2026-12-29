import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P22K_A2_2b2_cx_Focus
import CritFPTAS.CA1V2_P22K_A2_2b1_cx_Group

/-!
# CA-1 v2, P22K A2.2c. Recovering a joint occurrence

For two nonempty lists of wall blocks, `Back.wallPath_proof` interleaves
the D3 routes by the rightmost unfinished word and then recovers the
merged grouping. The injections below retain the D3 branch index.
The induction is over the set of physical supports of the connected
components, including components consisting only of corrections. These
supports are intrinsic to the final occurrence.

Sources: words.md:142, packets.md:46,110, P22K-A2-plan.md §4.
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P22.K.A22.Back
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words P21 P21.Path P3.Cut
open SC.Phi.N.lemmaB_inj_aux P7.Shuffle P16.altAgy.W2
set_option maxHeartbeats 650000
set_option maxRecDepth 4096
variable {d m t g R : ℕ} {P : Finset ℕ} {L : Plan d} {p : Par} {x : Instc d}
  {w : Word d x.t} {bs cs : List (D4.Block d)}

/-! The terminal description used for deletion also characterizes the combined list.
Separation preserves the first pin after each stopped word. -/
section Grouping

open CX
open private CX.View CX.View.mk CX.Tile.mk CX.View.tiles CX.View.words CX.View.cover CX.View.unique
  CX.Tile CX.Tile.obs CX.Tile.bounds CX.Tile.loc CX.Tile.sorted CX.Tile.done CX.Tile.link
  CX.Tile.fill CX.Tile.records CX.Tile.order CX.Seed CX.view_of_group CX.grouping CX.att_mem
  from CritFPTAS.CA1V2_P22K_A2_2b1_cx_Group

variable {a b c : CA2.Replay d t} {B : D4.Block d}

private theorem tile_joint (ha : CX.View g P a bs) (hb : Good g P b)
    (hc : Joint a b c) (hs : Remote g bs cs) (hcov : Covers cs b) (hB : B ∈ bs) :
    CX.Tile g P c B := by
  have h := CX.View.tiles ha _ hB
  have no_paid (i) (hl : B.span.1 ≤ i) (hr : i ≤ B.span.2) (hp : Paid b i) : False := by
    have hi : InBlocks bs i := ⟨B.span,List.mem_map_of_mem hB,mem_Icc.mpr ⟨hl,hr⟩⟩
    have := hs hi (hcov.paid _ hp)
    omega
  have lift (i) (hi : Paid a i) := (hc.2.1 i).mpr (.inl hi)
  refine CX.Tile.mk (CX.Tile.obs h) (CX.Tile.bounds h) (CX.Tile.loc h)
    (CX.Tile.sorted h) (CX.Tile.done h) ?_ ?_ ?_ (CX.Tile.order h)
  · intro v hv
    obtain ⟨hle,hpin,hnext⟩ := CX.Tile.link h _ hv
    refine ⟨hle,hpin.imp_right (lift _),?_⟩
    intro i hi hil
    rcases hi with hp|hp
    · exact hnext i (.inl hp) hil
    rcases (hc.2.1 i).mp hp with hp|hp
    · exact hnext i (.inr hp) hil
    by_contra! hx
    have hl := CX.Tile.loc h _ hv
    exact no_paid _ (hl.1.trans (hl.2.1.trans hil.le)) (hx.le.trans (CX.Tile.bounds h).2) hp
  · intro n hn
    obtain ⟨i,hi,j,hj,hi',hj',hk⟩ := CX.Tile.fill h _ hn
    exact ⟨_,hi,_,hj,hi'.imp_left (lift i),hj'.imp_left (lift j),hk⟩
  · intro r
    rw [CX.Tile.records h,hc.2.2]
    constructor
    · exact fun ⟨hr,hh⟩ => ⟨.inl hr,hh⟩
    rintro ⟨hr|hr,hl,ho,hu⟩
    · exact ⟨hr,hl,ho,hu⟩
    obtain ⟨l,u,rs,hy,hr⟩ := CX.att_mem.mp hr
    exact (no_paid _ ((CX.Tile.bounds h).1.trans hl) (ho.trans hu) ((hb.atts _ _ _ hy).1 _ hr).2.2.2).elim

theorem group_joint {a b c : CA2.Replay d x.t}
    (ha : Reachable L p x w a) (hb : Reachable L p x w b) (hc : Reachable L p x w c)
    (hwa : OnlyWalls bs) (hwb : OnlyWalls cs)
    (hga : bs ∈ D4.group L.block.g a a.work []) (hgb : cs ∈ D4.group L.block.g b b.work [])
    (hs : Separated L bs cs) (hca : Covers bs a) (hcb : Covers cs b) (h : Joint a b c) :
    mergeBlocks bs cs ∈ D4.group L.block.g c c.work [] := by
  have va := CX.view_of_group ha hwa hga
  have vb := CX.view_of_group hb hwb hgb
  have vc : CX.View L.block.g (permanents x.P w) c (mergeBlocks bs cs) := by
    refine CX.View.mk ?_ (List.pairwise_map.mpr hs.1) ?_ ?_
    · intro B hm
      rcases (mergeBlocks_mem_iff bs cs B).mp hm with hm|hm
      · exact tile_joint va hb.good h (remote hs) hcb hm
      · exact tile_joint vb ha.good h.swap (remote hs).symm hca hm
    · intro v
      rw [h.1,CX.View.words va,CX.View.words vb]
      constructor
      · rintro (⟨B,hm,hi⟩|⟨B,hm,hi⟩)
        · exact ⟨_,(mergeBlocks_mem_iff bs cs B).mpr (.inl hm),hi⟩
        · exact ⟨_,(mergeBlocks_mem_iff bs cs B).mpr (.inr hm),hi⟩
      rintro ⟨B,hm,hi⟩
      exact ((mergeBlocks_mem_iff bs cs B).mp hm).imp
        (fun hB => ⟨_,hB,hi⟩) (fun hB => ⟨_,hB,hi⟩)
    · intro i hi
      rcases (h.2.1 i).mp hi with hi|hi
      · obtain ⟨B,hm,hB⟩ := CX.View.cover va _ hi
        exact ⟨_,(mergeBlocks_mem_iff bs cs B).mpr (.inl hm),hB⟩
      · obtain ⟨B,hm,hB⟩ := CX.View.cover vb _ hi
        exact ⟨_,(mergeBlocks_mem_iff bs cs B).mpr (.inr hm),hB⟩
  obtain ⟨ds,hd,hw⟩ := CX.grouping (g := L.block.g) (a := c) [] (.inr hc.good.last)
    (fun v hv => by
      obtain ⟨B,hm,hv'⟩ := (CX.View.words vc v).mp hv
      exact CX.Tile.done (CX.View.tiles vc _ hm) _ hv')
  rw [CX.View.unique (le_trans (by decide) hc.hg) vc (CX.view_of_group hc hw hd)]
  exact hd

end Grouping

open private P22.K.m_pos from CritFPTAS.CA1V2_P22K_T

private theorem first_reachable (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    {r : Recipe d x.t} (hv : r.Valid) :
    Reachable L p x w (CA1V2J.start L p x (permanents x.P w) r.src) := by
  refine ⟨hd,hr,hg,0,?_⟩
  simp only [P3.layer, Function.iterate_zero_apply]
  exact List.mem_map.mpr ⟨_,hv.mem,rfl⟩

private theorem tracked (hd : 2 ≤ d) (Q : Quadrature d m)
    (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) (i : Gp L p x w bs) :
    Track L p x w bs (CA1V2J.start L p x (permanents x.P w) i.val.1.src) i.val.2 ∧
      Reachable L p x w (runAt L p x w i.val) := by
  let θ : Fin x.t → Fin m := fun _ => ⟨0,P22.K.m_pos Q⟩
  let P := permanents x.P w
  have ha : runAt L p x w i.val ∈ P3.layer L p x w (CA1V2J.rounds L p x P) :=
    Slice.final_mem i.property.1
  obtain ⟨l,hl,_⟩ := P3.layer_replay Q L p x w θ _ ha
  have halloc := P7.Shuffle.allocate hd hr hg Q θ ha hl i.property.2
  have hc := P7.Shuffle.Allocation.covers_work halloc hd hr hg ha i.property.2
  obtain ⟨hv,ht⟩ := (Path.mem_indices L p x P).mp i.property.1
  exact ⟨⟨first_reachable hd hr hg hv,⟨_,rfl⟩,ht,hc⟩,hd,hr,hg,_,ha⟩

theorem wallPath_proof : WallPath := by
  intro d m hd Q ε h p x hx w hw bs cs hs hb hc hn hm i j
  let L := plan hd Q ε h
  let P := permanents x.P w
  let r := SourceCut.merge (owns bs) i.val.1 j.val.1
  have hg : 2 ≤ L.block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  have hi := ((Path.mem_indices L p x P).mp i.property.1).1
  have hj := ((Path.mem_indices L p x P).mp j.property.1).1
  have h₁ := grouped_confined hd Q hx.1 hg i
  have h₂ := grouped_confined hd Q hx.1 hg j
  have hv : r.Valid := SourceCut.merge_valid hi hj h₁ (fun n hn => right_owns hs (h₂ n hn))
  have hP : ∀ n ∈ insert 0 (insert x.t P), n ≤ x.t := by
    simp only [mem_insert]
    rintro n (rfl|rfl|ht)
    · exact Nat.zero_le _
    · exact le_rfl
    · exact P3.perm_bound x w n ht
  obtain ⟨ti,ri⟩ := tracked hd Q hx.1 hg i
  obtain ⟨tj,rj⟩ := tracked hd Q hx.1 hg j
  have init := joint_start (le_trans (by decide) hg) hP hi hj (remote hs) h₁ h₂ ti.start tj.start
  obtain ⟨q,ys,ht,hf,he,eq⟩ := walk ti tj (first_reachable hd hx.1 hg hv) (remote hs) init
  have hm := group_joint ri rj hf hb hc i.property.2 j.property.2 hs ti.covers tj.covers he
  refine ⟨q,ys,ht,?_,eq⟩
  rw [← ht.work P]
  exact hm

theorem wallStep_proof : WallStep := step_of_path wallPath_proof
theorem wallEnd_proof : WallEnd := end_of_path wallPath_proof

end CritFPTAS.CA1V2J.P22.K.A22.Back
end

noncomputable section
namespace CritFPTAS.CA1V2J.P22.K.A22
open Finset AH ReadoutAsm CA2 SC.Phi P21
open private A22.not_nodup_sum from CritFPTAS.CA1V2_P22K_A2_2
set_option maxHeartbeats 420000
set_option maxRecDepth 4096

namespace Back

variable {d m : ℕ} (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)

abbrev Ix := Fin (D11.records L p x w).length
abbrev entry (i : Ix L p x w) := (D11.records L p x w).get i
abbrev groupSites (i : Ix L p x w) :=
  D11.marks L p x w (entry L p x w i)
abbrev clouds (i : Ix L p x w) :=
  (D11.footprints L p x w (entry L p x w i).parts (entry L p x w i).neg).toFinset
def Apart (S : Finset (Ix L p x w)) : Prop :=
  (S : Set _).Pairwise fun i j => Disjoint (groupSites L p x w i) (groupSites L p x w j)
def negatives (S : Finset (Ix L p x w)) :=
  S.biUnion fun i => (entry L p x w i).neg
def joined (S : Finset (Ix L p x w)) :=
  S.toList.flatMap fun i => (entry L p x w i).parts

open Classical in
private def row (c : D11.Parts x) : List (D11.Record L p x) :=
  (D11.subsets L p x w c).toList.filterMap fun F =>
    if D11.connected (D11.footprints L p x w c F) then some ⟨c,F⟩ else none

private def taggedRows : List (Path.Index d x.t × D11.Record L p x) :=
  (Occurrence.records L p x w).flatMap fun z => (row L p x w z.2).map (z.1,·)

private theorem row_parts {c : D11.Parts x} {r : D11.Record L p x}
    (h : r ∈ row L p x w c) : r.parts = c := by
  obtain ⟨_,_,he⟩ := List.mem_filterMap.mp h
  split at he
  · cases he; rfl
  contradiction

private theorem tagged_nd (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) :
    (taggedRows L p x w).Nodup := by
  classical
  refine List.nodup_flatMap.mpr ⟨fun z _ => ?_,?_⟩
  · apply List.Nodup.map (fun _ _ h => congrArg Prod.snd h)
    refine List.Nodup.filterMap ?_ (nodup_toList _)
    intro a b r ha hb
    simp only [Option.mem_def] at ha hb
    split at ha
    · cases ha
      split at hb
      · cases hb; rfl
      contradiction
    contradiction
  · have hnd : (Occurrence.records L p x w).Nodup :=
      (Occurrence.placed_nd L p x w hr hg).filter _
    apply hnd.imp
    intro u v hne z hu hv
    obtain ⟨r,h₁,rfl⟩ := List.mem_map.mp hu
    obtain ⟨s,h₂,he⟩ := List.mem_map.mp hv
    obtain ⟨e,rfl⟩ := Prod.mk.inj he
    exact hne (Prod.ext e.symm ((row_parts L p x w h₁).symm.trans (row_parts L p x w h₂)))

/-- P21.Occurrence.recover also indexes the D11 sign extension without
identifying two identical records from different replay branches. -/
theorem record_indices (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) :
    ∃ u : Ix L p x w → Pl L p x w,
      (∀ i, (u i).val.2 = (entry L p x w i).parts) ∧
      ∀ i j, u i = u j → (entry L p x w i).neg = (entry L p x w j).neg → i = j := by
  have hm : (taggedRows L p x w).map Prod.snd = D11.records L p x w := by
    change _ = (recorded L p x w).flatMap (row L p x w)
    rw [taggedRows, List.map_flatMap, ← Occurrence.records_map, List.flatMap_map]
    simp [Function.comp_def]
  obtain ⟨e,he⟩ := Occurrence.recover (tagged_nd L p x w hr hg) hm
  have hz (i : Ix L p x w) :
      ((e i).val.1,(entry L p x w i).parts) ∈ Occurrence.placed L p x w := by
    change ((e i).val.1,((D11.records L p x w).get i).parts) ∈ _
    rw [← he]
    obtain ⟨z,hz,h⟩ := List.mem_flatMap.mp (e i).property
    obtain ⟨r,hr',eq⟩ := List.mem_map.mp h
    rw [← eq]
    change (z.1,r.parts) ∈ _
    rw [row_parts L p x w hr']
    exact (List.mem_filter.mp hz).1
  refine ⟨fun i => ⟨_,hz i⟩, fun _ => rfl, ?_⟩
  intro i j heq hn
  apply e.injective
  apply Subtype.ext
  have he' : ((e i).val.1,(entry L p x w i).parts) =
      ((e j).val.1,(entry L p x w j).parts) := congrArg Subtype.val heq
  refine Prod.ext (Prod.mk.inj he').1 ?_
  rw [he,he]
  have hp : (entry L p x w i).parts = (entry L p x w j).parts := (Prod.mk.inj he').2
  change entry L p x w i = entry L p x w j
  exact (show ∀ a b : D11.Record L p x, a.parts = b.parts → a.neg = b.neg → a = b by
    rintro ⟨_,_⟩ ⟨_,_⟩ rfl rfl; rfl) _ _ hp hn

variable {L p x w}
theorem apart_of_keep {S : Finset (Ix L p x w)} {T : D11.Signs L p x}
    (hs : famKeep L p x w T S) : Apart L p x w S := by
  intro i hi j hj hne
  exact disjoint_left.mpr fun _ ha hb => A22.not_nodup_sum S
    (fun k => Dictionary.identifiers L p x w (entry L p x w k)) hi hj hne
    (mark_mem _ ha) (mark_mem _ hb) hs.1

theorem group_nonempty (hg : 1 ≤ L.block.g) (hw : x.P.live w) (i : Ix L p x w) :
    (groupSites L p x w i).Nonempty :=
  ⟨_,(clock_mark hg hw _ (List.get_mem (D11.records L p x w) i)).2⟩

theorem cloud_mem {i : Ix L p x w} {U : Finset x.V} (hu : U ∈ clouds L p x w i) :
    U ⊆ groupSites L p x w i :=
  fun _ hv => List.mem_toFinset.mpr (List.mem_flatMap.mpr
    ⟨U,List.mem_toFinset.mp hu,mem_toList.mpr hv⟩)

theorem cloud_eq (i : Ix L p x w) :
    (clouds L p x w i).biUnion id = groupSites L p x w i := by
  ext v
  simp [clouds,groupSites,D11.marks]

theorem cloud_part {i : Ix L p x w} {I : Part d x.t} (h : I ∈ (entry L p x w i).parts) :
    Components.partSites L p x w I ⊆ groupSites L p x w i :=
  cloud_mem (List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_map_of_mem
    (f := Components.partSites L p x w) h)))

theorem cloud_sign {i : Ix L p x w} {a : D7.SignAddr L p x}
    (h : a ∈ (entry L p x w i).neg) :
    Components.signSites L p x w a ⊆ groupSites L p x w i :=
  cloud_mem (List.mem_toFinset.mpr (List.mem_append_right _ (List.mem_map_of_mem
    (f := Components.signSites L p x w) (mem_toList.mpr h))))

theorem sign_nonempty (hw : x.P.live w) {i : Ix L p x w} {a : D7.SignAddr L p x}
    (ha : a ∈ (entry L p x w i).neg) :
    (Components.signSites L p x w a).Nonempty :=
  Components.sign_nonempty L p x w (entry L p x w i).parts (entry L p x w i).neg hw
    (Contour.record_data p x L w (entry L p x w i) (List.get_mem (D11.records L p x w) i)).2.1 a ha

theorem Apart.unique (hg : 1 ≤ L.block.g) (hw : x.P.live w)
    {S : Finset (Ix L p x w)} (hs : Apart L p x w S) {i j : Ix L p x w}
    (hi : i ∈ S) (hj : j ∈ S) (e : groupSites L p x w i = groupSites L p x w j) :
    i = j := by
  obtain ⟨v,hv⟩ := group_nonempty hg hw i
  exact Classical.byContradiction fun ne => disjoint_left.mp (hs hi hj ne) hv (e ▸ hv)

section FamiliesOfSets
variable {α V : Type} [DecidableEq V] [DecidableEq α]
  {ss : α → Finset V} {cc : α → Finset (Finset V)}
  (cm : ∀ {i : α} {U : Finset V}, U ∈ cc i → U ⊆ ss i)

private def Sep (s : α → Finset V) (S : Finset α) :=
  (S : Set _).Pairwise fun i j => Disjoint (s i) (s j)

include cm
/-- A connected collection covered by disjoint components is contained
in each component that it meets. -/
private theorem inside_block {S : Finset α} (hs : Sep ss S)
    {l : List (Finset V)} (hc : D11.connected l)
    (hle : l.toFinset ⊆ S.biUnion cc)
    {i : α} (hi : i ∈ S)
    {v : V} (hv : v ∈ l.toFinset.biUnion id) (hv' : v ∈ ss i) :
    l.toFinset ⊆ cc i := by
  let B := l.toFinset ∩ cc i
  have hb : B.Nonempty := by
    obtain ⟨U,hu,huv⟩ := mem_biUnion.mp hv
    obtain ⟨j,hj,hju⟩ := mem_biUnion.mp (hle hu)
    have e : i = j := by
      by_contra hn
      exact disjoint_left.mp (hs hi hj hn) hv' (cm hju huv)
    exact ⟨U,mem_inter.mpr ⟨hu,e.symm ▸ hju⟩⟩
  have hd : Disjoint (B.biUnion id) ((l.toFinset \ B).biUnion id) := by
    refine disjoint_left.mpr fun y hy hy' => ?_
    obtain ⟨A,ha,hya⟩ := mem_biUnion.mp hy
    obtain ⟨C,hd,hyc⟩ := mem_biUnion.mp hy'
    obtain ⟨hc,hn⟩ := mem_sdiff.mp hd
    obtain ⟨j,hj,hjc⟩ := mem_biUnion.mp (hle hc)
    have hij : i ≠ j := by
      rintro rfl
      exact hn (mem_inter.mpr ⟨hc,hjc⟩)
    exact disjoint_left.mp (hs hi hj hij) (cm (mem_inter.mp ha).2 hya)
      (cm hjc hyc)
  have he : B = l.toFinset := by
    by_contra hne
    exact hc.2 B (mem_powerset.mpr inter_subset_left) hb hne hd
  exact inter_eq_left.mp he

variable (ce : ∀ i, (cc i).biUnion id = ss i) (nonemp : ∀ i, (ss i).Nonempty)
include ce nonemp

private theorem refine_generic (lc : α → List (Finset V)) (he : ∀ i, cc i = (lc i).toFinset)
    (conn : ∀ i, D11.connected (lc i))
    {S R : Finset α} (hs : Sep ss S) (hr : Sep ss R)
    (eq : S.biUnion cc = R.biUnion cc) :
    S.image ss ⊆ R.image ss := by
  intro M hM
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hM
  obtain ⟨v,hv⟩ := nonemp i
  have hv' : v ∈ (cc i).biUnion id := by rw [ce]; exact hv
  have hsub : cc i ⊆ R.biUnion cc := by
    rw [← eq]
    exact subset_biUnion_of_mem _ hi
  obtain ⟨A,ha,hva⟩ := mem_biUnion.mp hv'
  obtain ⟨j,hj,haj⟩ := mem_biUnion.mp (hsub ha)
  have hvj : v ∈ ss j := cm haj hva
  have hvj' : v ∈ (cc j).biUnion id := by rw [ce]; exact hvj
  have aux {i j : α} {R : Finset α} (hR : Sep ss R)
      (h : cc i ⊆ R.biUnion cc) (hj : j ∈ R) (u : v ∈ (cc i).biUnion id) (t : v ∈ ss j) :
      cc i ⊆ cc j := by
    rw [he i] at h u ⊢
    exact inside_block cm hR (conn i) h hj u t
  have h1 := aux hr hsub hj hv' hvj
  have h2 := aux hs (i := j) (by rw [eq]; exact subset_biUnion_of_mem _ hj) hi hvj' hv
  refine mem_image.mpr ⟨j,hj,?_⟩
  exact (ce j).symm.trans ((congrArg (fun t : Finset (Finset V) => t.biUnion id)
    (Subset.antisymm h2 h1)).trans (ce i))

private theorem disconnected_generic
    {S : Finset α} (hs : Sep ss S) (hcard : 2 ≤ S.card)
    {l : List (Finset V)} (he : l.toFinset = S.biUnion cc) :
    ¬ D11.connected l ∧ l.toFinset.Nonempty := by
  obtain ⟨i,hi,j,hj,ne⟩ := Finset.one_lt_card.mp hcard
  obtain ⟨v,hv⟩ := nonemp i
  obtain ⟨y,hy⟩ := nonemp j
  have hh {k : α} (hk : k ∈ S) : cc k ⊆ l.toFinset := by
    rw [he]; exact subset_biUnion_of_mem _ hk
  have hv' : v ∈ l.toFinset.biUnion id :=
    biUnion_subset_biUnion_of_subset_left id (hh hi) (by rw [ce]; exact hv)
  refine ⟨fun hc => ?_,?_⟩
  · have hsub := inside_block cm hs hc he.le hi hv' hv
    have hs' := (hh hj).trans hsub
    exact disjoint_left.mp (hs hj hi ne.symm) hy (by
      rw [← ce]
      exact biUnion_subset_biUnion_of_subset_left id hs' (by rw [ce]; exact hy))
  · obtain ⟨A,ha,_⟩ := mem_biUnion.mp hv'
    exact ⟨A,ha⟩


omit cm ce nonemp in
private theorem split_generic {A : Type} [DecidableEq A] (neg : α → Finset A) (sites : A → Finset V)
    (nonemp : ∀ i a, a ∈ neg i → (sites a).Nonempty) (sub : ∀ i a, a ∈ neg i → sites a ⊆ ss i) {S : Finset α}
    (hs : Sep ss S) {i : α} (hi : i ∈ S) :
    neg i = (S.biUnion neg).filter
      (fun a => ¬ Disjoint (ss i) (sites a)) ∧
    (S.erase i).biUnion neg = (S.biUnion neg).filter
      (fun a => Disjoint (ss i) (sites a)) := by
  have ha {a : A} (h : a ∈ neg i) :
      ¬ Disjoint (ss i) (sites a) := by
    obtain ⟨v,hv⟩ := nonemp i a h
    exact fun hd => disjoint_left.mp hd (sub i a h hv) hv
  constructor
  · ext a
    rw [mem_filter]
    refine ⟨fun h => ⟨mem_biUnion.mpr ⟨i,hi,h⟩,ha (a := a) h⟩,fun h => ?_⟩
    obtain ⟨j,hj,hj'⟩ := mem_biUnion.mp h.1
    by_cases e : i = j
    · rw [e]; exact hj'
    exact (h.2 ((hs hi hj e).mono_right (sub j a hj'))).elim
  · ext a
    rw [mem_filter]
    constructor
    · intro h
      obtain ⟨j,hj,hj'⟩ := mem_biUnion.mp h
      obtain ⟨hn,hj⟩ := mem_erase.mp hj
      exact ⟨mem_biUnion.mpr ⟨j,hj,hj'⟩,(hs hi hj hn.symm).mono_right (sub j a hj')⟩
    · rintro ⟨h,hd⟩
      obtain ⟨j,hj,hj'⟩ := mem_biUnion.mp h
      refine mem_biUnion.mpr ⟨j,mem_erase.mpr ⟨?_,hj⟩,hj'⟩
      rintro rfl
      exact ha (a := a) hj' hd

end FamiliesOfSets

private theorem refine_support (hg : 1 ≤ L.block.g) (hw : x.P.live w)
    {S R : Finset (Ix L p x w)} (hs : Apart L p x w S) (hr : Apart L p x w R)
    (eq : S.biUnion (clouds L p x w) = R.biUnion (clouds L p x w)) :
    S.image (groupSites L p x w) ⊆ R.image (groupSites L p x w) :=
  refine_generic (ss := groupSites L p x w) (cc := clouds L p x w)
    (fun {_ _} => cloud_mem) cloud_eq (group_nonempty hg hw)
    (fun i => D11.footprints L p x w (entry L p x w i).parts (entry L p x w i).neg)
    (fun _ => rfl) (fun i => (Contour.record_data p x L w (entry L p x w i)
      (List.get_mem (D11.records L p x w) i)).2.2) hs hr eq

private theorem disconnected (hg : 1 ≤ L.block.g) (hw : x.P.live w)
    {S : Finset (Ix L p x w)} (hs : Apart L p x w S) (hcard : 2 ≤ S.card)
    {l : List (Finset x.V)} (he : l.toFinset = S.biUnion (clouds L p x w)) :
    ¬ D11.connected l ∧ l.toFinset.Nonempty :=
  disconnected_generic (ss := groupSites L p x w) (cc := clouds L p x w)
    (fun {_ _} => cloud_mem) cloud_eq (group_nonempty hg hw) hs hcard he

private theorem split_neg (hw : x.P.live w) {S : Finset (Ix L p x w)}
    (hs : Apart L p x w S) {i : Ix L p x w} (hi : i ∈ S) :
    (entry L p x w i).neg = (negatives L p x w S).filter
      (fun a => ¬ Disjoint (groupSites L p x w i) (Components.signSites L p x w a)) ∧
    negatives L p x w (S.erase i) = (negatives L p x w S).filter
      (fun a => Disjoint (groupSites L p x w i) (Components.signSites L p x w a)) :=
  split_generic (ss := groupSites L p x w) (fun j => (entry L p x w j).neg)
    (Components.signSites L p x w) (fun j a => sign_nonempty (i := j) (a := a) hw)
    (fun j a => cloud_sign (i := j) (a := a)) hs hi

private theorem mem_joined {S : Finset (Ix L p x w)} {I : Part d x.t} :
    I ∈ joined L p x w S ↔ ∃ i ∈ S, I ∈ (entry L p x w i).parts := by
  simp [joined]

private theorem perm_erase {S : Finset (Ix L p x w)} {i : Ix L p x w} (hi : i ∈ S) :
    ((entry L p x w i).parts ++ joined L p x w (S.erase i)).Perm (joined L p x w S) := by
  have e : S.toList.Perm (i :: (S.erase i).toList) := by
    simpa only [insert_erase hi] using (toList_insert (notMem_erase i S))
  exact e.symm.flatMap_right (fun k => (entry L p x w k).parts)

private theorem mem_plain {t : ℕ} {u v : List (Part d t)} (hp : (u.map plain).Perm (v.map plain))
    {I : Part d t} (hi : I ∈ u) : ∃ J ∈ v, plain J = plain I :=
  List.mem_map.mp (hp.subset (List.mem_map_of_mem hi))

abbrev Families (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)
    (A : Finset (Finset x.V)) :=
  {S : Finset (Ix L p x w) // Apart L p x w S ∧ S.image (groupSites L p x w) = A}

private theorem erase_family (hg : 1 ≤ L.block.g) (hw : x.P.live w)
    {M : Finset x.V} {A : Finset (Finset x.V)} (hm : M ∉ A)
    (S : Families L p x w (insert M A)) {i : Ix L p x w} (hi : i ∈ S.val)
    (he : groupSites L p x w i = M) :
    Apart L p x w (S.val.erase i) ∧ (S.val.erase i).image (groupSites L p x w) = A := by
  refine ⟨S.property.1.mono (erase_subset _ _),?_⟩
  ext N
  rw [mem_image]
  constructor
  · rintro ⟨j,hj,rfl⟩
    obtain ⟨hne,hj⟩ := mem_erase.mp hj
    have h : groupSites L p x w j ∈ insert M A := S.property.2 ▸ mem_image_of_mem _ hj
    exact (mem_insert.mp h).resolve_left fun e =>
      hne (S.property.1.unique hg hw hj hi (e.trans he.symm))
  · intro hN
    have h : N ∈ S.val.image (groupSites L p x w) := by rw [S.property.2]; exact mem_insert_of_mem hN
    obtain ⟨j,hj,hj'⟩ := mem_image.mp h
    refine ⟨j,mem_erase.mpr ⟨?_,hj⟩,hj'⟩
    rintro rfl
    exact hm ((hj'.symm.trans he) ▸ hN)


/-- Assemble the families with a given set of supports. A singleton support
can also correspond to a record with no parts. -/
theorem assemble (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) (hw : x.P.live w)
    (hj : Joins L p x w) (h0 : [] ∈ recorded L p x w) (A : Finset (Finset x.V)) :
    ∃ f : Families L p x w A → Pl L p x w,
      (∀ S, ((f S).val.2.map plain).Perm ((joined L p x w S.val).map plain)) ∧
      ∀ S R, f S = f R → negatives L p x w S.val = negatives L p x w R.val → S = R := by
  classical
  have hg1 : 1 ≤ L.block.g := by omega
  induction A using Finset.induction_on with
  | empty =>
    have hempty (S : Families L p x w ∅) : S.val = ∅ := image_eq_empty.mp S.property.2
    have hmem := (List.mem_filter.mp h0).1
    rw [← Occurrence.placed_map] at hmem
    obtain ⟨z,hz,he⟩ := List.mem_map.mp hmem
    refine ⟨fun _ => ⟨z,hz⟩,fun S => ?_,fun S R _ _ =>
      Subtype.ext ((hempty S).trans (hempty R).symm)⟩
    change (z.2.map plain).Perm _
    simp [he,joined,hempty S]
  | @insert M A hm ih =>
    obtain ⟨f,hf,hinj⟩ := ih
    obtain ⟨tag,htag,htaginj⟩ := record_indices L p x w hr hg
    have pick (S : Families L p x w (insert M A)) :
        ∃ i ∈ S.val, groupSites L p x w i = M := by
      apply mem_image.mp
      rw [S.property.2]; exact mem_insert_self _ _
    choose i hi hi' using pick
    let tail (S : Families L p x w (insert M A)) : Families L p x w A :=
      ⟨S.val.erase (i S),erase_family hg1 hw hm S (hi S) (hi' S)⟩
    have hu (S) : Inside L p x w M (tag (i S)) := by
      unfold Inside
      rw [htag,← hi' S]
      exact fun _ h => cloud_part h
    have hv (S) : Outside L p x w M (f (tail S)) := by
      intro I hI
      obtain ⟨J,hJ,hJI⟩ := mem_plain (hf (tail S)) hI
      obtain ⟨j,hj,hJ⟩ := mem_joined.mp hJ
      obtain ⟨hn,hj⟩ := mem_erase.mp hj
      rw [← hi' S,← plain_sites I,← hJI,plain_sites]
      exact (S.property.1 (hi S) hj hn.symm).mono_right (cloud_part hJ)
    obtain ⟨r,hperm,hrev⟩ := binary hd hr hg hj M (fun S => tag (i S)) (fun S => f (tail S)) hu hv
    refine ⟨r,fun S => ?_,fun S R e en => ?_⟩
    · have h := hperm S
      rw [htag,List.map_append] at h
      refine (h.trans (List.Perm.append_left _ (hf (tail S)))).trans ?_
      rw [← List.map_append]
      exact (perm_erase (hi S)).map plain
    · obtain ⟨e1,e2⟩ := hrev S R e
      have h1 := split_neg hw S.property.1 (hi S)
      have h2 := split_neg hw R.property.1 (hi R)
      rw [hi' S,en] at h1
      rw [hi' R] at h2
      have eqi := htaginj _ _ e1 (h1.1.trans h2.1.symm)
      have eqt := hinj _ _ e2 (h1.2.trans h2.2.symm)
      have eqe : S.val.erase (i S) = R.val.erase (i R) := congrArg Subtype.val eqt
      apply Subtype.ext
      calc
        S.val = insert (i S) (S.val.erase (i S)) := (insert_erase (hi S)).symm
        _ = insert (i R) (R.val.erase (i R)) := by rw [eqe,eqi]
        _ = R.val := insert_erase (hi R)


theorem assemble_all (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) (hw : x.P.live w)
    (hj : Joins L p x w) (h0 : [] ∈ recorded L p x w) (T : D11.Signs L p x) :
    ∃ f : Fam L p x w T → Pl L p x w,
      (∀ S, ((f S).val.2.map plain).Perm ((joined L p x w S.val).map plain)) ∧
      ∀ S R, f S = f R → S.val.image (groupSites L p x w) = R.val.image (groupSites L p x w) →
        S = R := by
  choose f hf hi using assemble hd hr hg hw hj h0
  let A (S : Fam L p x w T) := S.val.image (groupSites L p x w)
  let z (S : Fam L p x w T) : Families L p x w (A S) :=
    ⟨S.val,apart_of_keep S.property.2.1,rfl⟩
  refine ⟨fun S => f (A S) (z S),fun S => hf _ _,?_⟩
  have hrev (a b : Finset (Finset x.V)) (S : Families L p x w a) (R : Families L p x w b)
      (e : f a S = f b R) (h : a = b)
      (hn : negatives L p x w S.val = negatives L p x w R.val) : S.val = R.val := by
    subst b
    exact congrArg Subtype.val (hi _ _ _ e hn)
  exact fun S R e h => Subtype.ext (hrev _ _ (z S) (z R) e h
    (S.property.2.1.2.trans R.property.2.1.2.symm))

variable {t : ℕ}
private theorem recd_perm {a b : List (Part d t)}
    (hp : (a.map plain).Perm (b.map plain)) :
    (a.map Part.recd).Perm (b.map Part.recd) := by
  simpa only [List.map_map,Function.comp_def,plain] using hp.map Part.recd

private theorem recd_mem {a b : List (Part d t)}
    (hp : (a.map plain).Perm (b.map plain)) {I : Part d t} (hi : I ∈ a) :
    ∃ J ∈ b, J.recd = I.recd :=
  List.mem_map.mp ((recd_perm hp).subset (List.mem_map_of_mem hi))

private theorem allRecorded {S : Finset (Ix L p x w)} {c : D11.Parts x}
    (hp : (c.map plain).Perm ((joined L p x w S).map plain)) : D9.allRecorded c := by
  classical
  intro I hi h
  obtain ⟨J,hJ,hji⟩ := recd_mem hp hi
  obtain ⟨i,hi,hj⟩ := mem_joined.mp hJ
  have hm := (Contour.record_data p x L w (entry L p x w i) (List.get_mem (D11.records L p x w) i)).1
  have hr : D9.allRecorded (entry L p x w i).parts :=
    (of_decide_eq_true (List.mem_filter.mp hm).2).2
  obtain ⟨K,hk,hmark⟩ := hr J hj (by rwa [hji])
  obtain ⟨Y,hy,he⟩ := recd_mem hp.symm (mem_joined.mpr ⟨i,hi,hk⟩)
  exact ⟨Y,hy,by rwa [he,← hji]⟩

private theorem joined_signs {S : Finset (Ix L p x w)} {c : D11.Parts x}
    (hp : (c.map plain).Perm ((joined L p x w S).map plain)) :
    negatives L p x w S ⊆ D11.signs L p x w c := by
  classical
  intro a ha
  obtain ⟨i,hi,h⟩ := mem_biUnion.mp ha
  have hn := (Contour.record_data p x L w (entry L p x w i) (List.get_mem (D11.records L p x w) i)).2.1
  have hsub : (entry L p x w i).neg ⊆ D11.signs L p x w (entry L p x w i).parts :=
    mem_powerset.mp (mem_filter.mp hn).1
  obtain ⟨n,hn,he⟩ := mem_image.mp (mem_filter.mp (hsub h)).2
  refine mem_filter.mpr ⟨mem_univ _,mem_image.mpr ⟨n,mem_filter.mpr ⟨mem_univ _,?_⟩,he⟩⟩
  rcases (mem_filter.mp hn).2 with hobs | ⟨I,hI,hI'⟩
  · exact Or.inl hobs
  obtain ⟨J,hJ,hji⟩ := recd_mem hp.symm (mem_joined.mpr ⟨i,hi,hI⟩)
  exact Or.inr ⟨J,hJ,by rwa [hji]⟩

private theorem footprint_eq {S : Finset (Ix L p x w)} {c : D11.Parts x}
    (hp : (c.map plain).Perm ((joined L p x w S).map plain)) :
    (D11.footprints L p x w c (negatives L p x w S)).toFinset = S.biUnion (clouds L p x w) := by
  have hmp : (c.map (Components.partSites L p x w)).Perm
      ((joined L p x w S).map (Components.partSites L p x w)) := by
    simpa only [List.map_map,Function.comp_def,plain_sites] using hp.map (Components.partSites L p x w)
  have he (u : D11.Parts x) (T : D11.Signs L p x) (U : Finset x.V) :
      U ∈ (D11.footprints L p x w u T).toFinset ↔ U ∈ u.map (Components.partSites L p x w) ∨
        ∃ a ∈ T, Components.signSites L p x w a = U := by
    change U ∈ (u.map (Components.partSites L p x w) ++
      T.toList.map (Components.signSites L p x w)).toFinset ↔ _
    simp
  ext U
  simp only [he,hmp.mem_iff,List.mem_map,mem_joined,negatives,mem_biUnion,clouds]
  constructor
  · rintro (⟨I,⟨i,hi,hI⟩,hu⟩ | ⟨a,⟨i,hi,ha⟩,hu⟩)
    · exact ⟨i,hi,Or.inl ⟨I,hI,hu⟩⟩
    · exact ⟨i,hi,Or.inr ⟨a,ha,hu⟩⟩
  · rintro ⟨i,hi,(⟨I,hI,hu⟩ | ⟨a,ha,hu⟩)⟩
    · exact Or.inl ⟨I,⟨i,hi,hI⟩,hu⟩
    · exact Or.inr ⟨a,⟨i,hi,ha⟩,hu⟩


private theorem assembled_data (hg : 1 ≤ L.block.g) (hw : x.P.live w)
    {T : D11.Signs L p x} (ht : D11.signCost L p x T ≤ H p x)
    (hdj : (T : Set (D7.SignAddr L p x)).Pairwise
      (fun i j => Disjoint (D11.pad x w i.val) (D11.pad x w j.val)))
    (S : Fam L p x w T) (z : Pl L p x w)
    (hp : (z.val.2.map plain).Perm ((joined L p x w S.val).map plain)) :
    z.val ∈ Occurrence.records L p x w ∧ T ∈ affordable L p x w z.val.2 ∧
      Multi L p x w z.val.2 T ∧
      (D11.footprints L p x w z.val.2 T).toFinset = S.val.biUnion (clouds L p x w) := by
  classical
  have hneg : negatives L p x w S.val = T := S.property.2.1.2
  have hgr : D8.zGrade z.val.2 = D8.zGrade (joined L p x w S.val) := by
    simpa only [List.map_map,Function.comp_def,plain,D8.zGrade] using (hp.map Part.cost).sum_eq
  have hfit : D8.zGrade z.val.2 + D11.signCost L p x T ≤ H p x := by
    rw [hgr,joined,zGrade_join]
    exact S.property.2.2
  have hsub := joined_signs hp
  have he := footprint_eq hp
  rw [hneg] at hsub he
  obtain ⟨hn,hne⟩ := disconnected hg hw (apart_of_keep S.property.2.1) S.property.1 he
  refine ⟨List.mem_filter.mpr ⟨z.property,decide_eq_true ⟨by omega,allRecorded hp⟩⟩,
    mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr hsub,ht,hdj⟩,hfit⟩,⟨hn,?_⟩,he⟩
  rintro ⟨hc,hT⟩
  simp [hc,hT,D11.footprints] at hne

theorem multiBwd (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (hw : x.P.live w) (hj : Joins L p x w) (h0 : [] ∈ recorded L p x w)
    (T : D11.Signs L p x) (ht : D11.signCost L p x T ≤ H p x)
    (hdj : (T : Set (D7.SignAddr L p x)).Pairwise
      (fun i j => Disjoint (D11.pad x w i.val) (D11.pad x w j.val))) :
    MultiBwd L p x w T := by
  have hg1 : 1 ≤ L.block.g := by omega
  obtain ⟨f,hf,hrev⟩ := assemble_all hd hr hg hw hj h0 T
  have ha (S) := assembled_data hg1 hw ht hdj S (f S) (hf S)
  obtain ⟨e,he⟩ := Occurrence.recorded_positions L p x w hr hg
  let z (S) : {z // z ∈ Occurrence.records L p x w} := ⟨(f S).val,(ha S).1⟩
  have hget (S) : (recorded L p x w).get (e.symm (z S)) = (f S).val.2 := by
    rw [← he,e.apply_symm_apply]
  have ho (S) : T ∈ affordable L p x w ((recorded L p x w).get (e.symm (z S))) ∧
      Multi L p x w ((recorded L p x w).get (e.symm (z S))) T := by
    rw [hget]; exact ⟨(ha S).2.1,(ha S).2.2.1⟩
  refine ⟨fun S => ⟨_,ho S⟩,fun S R h => ?_⟩
  have hz := e.symm.injective (show e.symm (z S) = e.symm (z R) from congrArg Subtype.val h)
  have hfr : f S = f R := Subtype.ext (show (z S).val = (z R).val from congrArg Subtype.val hz)
  have hU := (ha S).2.2.2
  rw [hfr,(ha R).2.2.2] at hU
  have hS := apart_of_keep S.property.2.1
  have hR := apart_of_keep R.property.2.1
  exact hrev S R hfr (Subset.antisymm (refine_support hg1 hw hS hR hU.symm)
    (refine_support hg1 hw hR hS hU))

end Back

/-- A2.2c from the raw two-wall history splice (words.md:142). -/
theorem a2_2b2_of_path_cx (path : Back.WallPath) : A2_2b2 := by
  have wall : Back.WallJoin := Back.wallJoin_of_pure (Back.pureJoin_of_path path)
  intro d m hd Q ε h p x hx w hw T _ ht hdj
  have hg : 2 ≤ (plan hd Q ε h).block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  have h0 := empty_once hd Q ε h p x hx w hw
  obtain ⟨c,hc,he⟩ := List.countP_pos_iff.mp (show 0 <
    (recorded (plan hd Q ε h) p x w).countP List.isEmpty by rw [h0]; exact zero_lt_one)
  have ec : c = [] := by simpa using he
  exact Back.multiBwd hd hx.1 hg hw (Back.joins_of_wall hd Q ε h p x w wall hx hw)
    (ec ▸ hc) T ht hdj

/-- An equivalent interface using the two local tests. -/
theorem a2_2b2_of_step_end_cx (step : Back.WallStep) (stop : Back.WallEnd) : A2_2b2 :=
  a2_2b2_of_path_cx (Back.path_of_step_end step stop)

/-- Families of separated components inject into joint occurrences. -/
theorem a2_2b2_proof_cx : A2_2b2 :=
  a2_2b2_of_path_cx Back.wallPath_proof

end CritFPTAS.CA1V2J.P22.K.A22
end
