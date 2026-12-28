import CritFPTAS.CA1V2_P22_Contour

/-!
# CA-1 v2, P22. Connected pieces of a recorded occurrence

Apply the support partition in AHPacket to indices into the recorded
list and to individual physical corrections.  Recover the chronological
sublists before multiplying their weights.  Equal parts at different
indices are still separate factors.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P22.Components
open AH CA2 ReadoutAsm Finset D11 SC.Phi
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
variable {d : ℕ} (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)
  (c : Parts x) (T : Signs L p x)

abbrev Block := Finset (Fin c.length) × Signs L p x

def partSites (I : Part d x.t) : Finset x.V :=
  let tags := (D4.declarations L x w I.hist I.recd).flatMap fun z => z.whole.toList
  D11.required L p x w [I] ∅ ∪ support L x w I ∪ (tags.map Prod.fst).toFinset

def signSites (a : D7.SignAddr L p x) : Finset x.V :=
  D11.required L p x w [] {a}

def sub (B : Block L p x c) : Record L p x :=
  ⟨((List.finRange c.length).filter (fun i => i ∈ B.1)).map c.get,B.2⟩

/-- Only the support fields enter `PlacementData.exists_decomp`.
Weights are supplied separately by the list product below. -/
private def geometry : PlacementData ℂ where
  Piece := Fin c.length
  Name := D7.SignAddr L p x
  Site := x.V
  supp i := partSites L p x w (c.get i)
  pad a := sites x w (pad x w a.val)
  csupp := signSites L p x w
  valid _ := True
  wrec _ := 1
  xImp _ := 1
  forbids _ _ := False
  permForb _ := False
  Pl := Unit
  split _ := (∅,∅)
  wPl _ := 1
  PValid _ := True
  m := 2
  WK := 1
  Wp _ := 1
  Wv _ := 1
  Q _ _ := 1
  Sched := Unit
  schedLaw _ := 1
  S _ _ := 1

def Partition (F : Finset (Block L p x c)) : Prop :=
  (geometry L p x w c).IsDecomp (univ,T) F

theorem exists_partition : ∃ F, Partition L p x w c T F :=
  (geometry L p x w c).exists_decomp _ (univ,T) le_rfl

theorem mem_sub (B : Block L p x c) (I : Part d x.t) :
    I ∈ (sub L p x c B).parts ↔ ∃ i ∈ B.1, c.get i = I := by
  simp [sub]

def family (B : Block L p x c) : Finset (Finset x.V) :=
  B.1.image (fun i => partSites L p x w (c.get i)) ∪ B.2.image (signSites L p x w)

theorem sub_family (B : Block L p x c) :
    (footprints L p x w (sub L p x c B).parts B.2).toFinset = family L p x w c B := by
  ext A
  change A ∈ (((sub L p x c B).parts.map (partSites L p x w) ++
    B.2.toList.map (signSites L p x w)).toFinset) ↔ _
  simp only [List.mem_toFinset,List.mem_append,List.mem_map,mem_sub,mem_toList,
    family,mem_union,mem_image]
  apply or_congr_left
  exact ⟨fun ⟨_,⟨i,hi,he⟩,h⟩ => ⟨i,hi,(congrArg _ he).trans h⟩,
    fun ⟨i,hi,he⟩ => ⟨_,⟨i,hi,rfl⟩,he⟩⟩

private theorem support_eq (B : Block L p x c) :
    (geometry L p x w c).clusterSupp B = (family L p x w c B).biUnion id := by
  simp [geometry,PlacementData.clusterSupp,family,Finset.union_biUnion,
    Finset.image_biUnion]
  rfl

theorem marks_eq (B : Block L p x c) :
    marks L p x w (sub L p x c B) = (family L p x w c B).biUnion id := by
  rw [← sub_family]
  ext v
  change v ∈ ((footprints L p x w (sub L p x c B).parts B.2).flatMap Finset.toList).toFinset ↔ _
  simp

variable {F G : Finset (Block L p x c)}

theorem disjoint_marks (hF : Partition L p x w c T F) {B D : Block L p x c}
    (hb : B ∈ F) (hd : D ∈ F) (hne : B ≠ D) :
    Disjoint (marks L p x w (sub L p x c B)) (marks L p x w (sub L p x c D)) := by
  rw [marks_eq,marks_eq,← support_eq,← support_eq]
  exact hF.2.1 hb hd hne

private def restrict (B : Block L p x c) (S : Finset (Finset x.V)) : Block L p x c :=
  (B.1.filter (fun i => partSites L p x w (c.get i) ∈ S),
   B.2.filter (fun a => signSites L p x w a ∈ S))

private theorem family_restrict (B : Block L p x c) (S : Finset (Finset x.V)) :
    family L p x w c (restrict L p x w c B S) = family L p x w c B ∩ S := by
  ext U
  simp only [family,restrict,mem_union,mem_image,mem_filter,mem_inter]
  constructor
  · rintro (⟨i,⟨hi,hs⟩,rfl⟩|⟨a,⟨ha,hs⟩,rfl⟩)
    · exact ⟨Or.inl ⟨_,hi,rfl⟩,hs⟩
    · exact ⟨Or.inr ⟨_,ha,rfl⟩,hs⟩
  · rintro ⟨(⟨i,hi,rfl⟩|⟨a,ha,rfl⟩),hs⟩
    · exact Or.inl ⟨_,⟨hi,hs⟩,rfl⟩
    · exact Or.inr ⟨_,⟨ha,hs⟩,rfl⟩

theorem sub_connected (hF : Partition L p x w c T F) (B : Block L p x c)
    (hb : B ∈ F) : connected (footprints L p x w (sub L p x c B).parts B.2) := by
  obtain ⟨hne,hconn⟩ := hF.1 B hb
  unfold connected
  rw [sub_family]
  constructor
  · by_contra h
    have he := not_nonempty_iff_eq_empty.mp h
    simp [family] at he
    exact hne (Prod.ext he.1 he.2)
  intro S hs hn hneq hd
  let D := restrict L p x w c B S
  have he : family L p x w c D = S :=
    (family_restrict L p x w c B S).trans (inter_eq_right.mpr (mem_powerset.mp hs))
  have h₁ : D ≠ (∅,∅) := by
    intro h
    rw [← he,h] at hn
    simp [family] at hn
  have h₂ : D ≠ B := fun h => hneq (he.symm.trans (congrArg _ h))
  apply hconn D.1 (filter_subset _ _) D.2 (filter_subset _ _) h₁ h₂
  erw [support_eq L p x w c D,support_eq L p x w c (B.1 \ D.1,B.2 \ D.2),he]
  apply hd.mono_right
  apply biUnion_subset_biUnion_of_subset_left
  intro U hu
  rcases mem_union.mp hu with h|h
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
    exact mem_sdiff.mpr ⟨mem_union_left _ (mem_image_of_mem _ hi),
      fun hs => hn (mem_filter.mpr ⟨hi,hs⟩)⟩
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
    exact mem_sdiff.mpr ⟨mem_union_right _ (mem_image_of_mem _ hi),
      fun hs => hn (mem_filter.mpr ⟨hi,hs⟩)⟩


theorem part_nonempty (hg : 1 ≤ L.block.g) (hc : c ∈ recorded L p x w)
    (i : Fin c.length) : (partSites L p x w (c.get i)).Nonempty := by
  obtain ⟨ht,hm⟩ := Contour.part_core p x L w hg c hc _ (List.get_mem c i)
  exact ⟨_,mem_union_left _ (mem_union_right _
    (mem_union_left _ (mem_image_of_mem _ hm)))⟩

theorem sign_nonempty (hw : x.P.live w) (ht : T ∈ subsets L p x w c)
    (a : D7.SignAddr L p x) (ha : a ∈ T) : (signSites L p x w a).Nonempty := by
  obtain ⟨i,hi,hp⟩ := Contour.sign_core p x L w hw c T ht a ha
  exact ⟨_,Contour.core_mem p x L w [] {a} i hi
    (mem_union_right _ (mem_biUnion.mpr ⟨a,mem_singleton_self _,hp⟩))⟩

theorem fst_cover (hF : Partition L p x w c T F) : F.biUnion Prod.fst = univ := hF.2.2.1

theorem snd_cover (hF : Partition L p x w c T F) : F.biUnion Prod.snd = T := hF.2.2.2

theorem sign_sub (hF : Partition L p x w c T F) {B : Block L p x c}
    (hb : B ∈ F) : B.2 ⊆ T := by
  rw [← snd_cover L p x w c T hF]
  exact fun a ha => mem_biUnion.mpr ⟨B,hb,ha⟩

theorem fst_disjoint (hg : 1 ≤ L.block.g) (hc : c ∈ recorded L p x w)
    (hF : Partition L p x w c T F) : Set.PairwiseDisjoint (F : Set (Block L p x c)) Prod.fst := by
  intro B hb D hd he
  refine disjoint_left.mpr fun i hi hj => ?_
  obtain ⟨v,hv⟩ := part_nonempty L p x w c hg hc i
  have hm (E : Block L p x c) (h : i ∈ E.1) : v ∈ marks L p x w (sub L p x c E) := by
    rw [marks_eq]
    exact mem_biUnion.mpr ⟨_,mem_union_left _ (mem_image_of_mem _ h),hv⟩
  exact disjoint_left.mp (disjoint_marks L p x w c T hF hb hd he) (hm B hi) (hm D hj)

theorem snd_disjoint (hw : x.P.live w) (ht : T ∈ subsets L p x w c)
    (hF : Partition L p x w c T F) : Set.PairwiseDisjoint (F : Set (Block L p x c)) Prod.snd := by
  intro B hb D hd he
  refine disjoint_left.mpr fun a ha hj => ?_
  obtain ⟨v,hv⟩ := sign_nonempty L p x w c T hw ht a (sign_sub L p x w c T hF hb ha)
  have hm (E : Block L p x c) (h : a ∈ E.2) : v ∈ marks L p x w (sub L p x c E) := by
    rw [marks_eq]
    exact mem_biUnion.mpr ⟨_,mem_union_right _ (mem_image_of_mem _ h),hv⟩
  exact disjoint_left.mp (disjoint_marks L p x w c T hF hb hd he) (hm B ha) (hm D hj)

theorem sublist (B : Block L p x c) : (sub L p x c B).parts.Sublist c := by
  have h : (sub L p x c B).parts.Sublist ((List.finRange c.length).map c.get) :=
    List.Sublist.map _ List.filter_sublist
  rwa [List.map_get_finRange] at h

@[to_additive]
theorem sub_prod {M : Type} [CommMonoid M] (f : Part d x.t → M) (B : Block L p x c) :
    ((sub L p x c B).parts.map f).prod = ∏ i ∈ B.1, f (c.get i) := by
  let l := (List.finRange c.length).filter (fun i => i ∈ B.1)
  have hl : l.toFinset = B.1 := by ext; simp [l]
  have hn : l.Nodup := (List.nodup_finRange _).filter _
  change ((l.map c.get).map f).prod = _
  rw [List.map_map,← List.prod_toFinset _ hn,hl]
  rfl

/-- This equality includes repeated factors of the original list. -/
@[to_additive]
theorem prod_parts {M : Type} [CommMonoid M] (f : Part d x.t → M) (hg : 1 ≤ L.block.g)
    (hc : c ∈ recorded L p x w) (hF : Partition L p x w c T F) :
    (c.map f).prod = ∏ B ∈ F, ((sub L p x c B).parts.map f).prod := by
  simp_rw [sub_prod]
  rw [← Finset.prod_biUnion (fst_disjoint L p x w c T hg hc hF),
    fst_cover L p x w c T hF,Fin.prod_univ_def]
  simpa only [List.map_map,Function.comp_def] using
    congrArg (fun l => (l.map f).prod) (List.map_get_finRange c).symm

theorem costs (hg : 1 ≤ L.block.g) (hw : x.P.live w) (hc : c ∈ recorded L p x w)
    (ht : T ∈ subsets L p x w c) (hF : Partition L p x w c T F) :
    D8.zGrade c + signCost L p x T = ∑ B ∈ F,
      (D8.zGrade (sub L p x c B).parts + signCost L p x B.2) := by
  rw [sum_add_distrib]
  refine congrArg₂ (· + ·) (sum_parts L p x w c T Part.cost hg hc hF) ?_
  unfold signCost
  rw [← Finset.sum_biUnion (snd_disjoint L p x w c T hw ht hF),snd_cover L p x w c T hF]


/-- A split cannot separate an implicit-shaped interval from an incoming
arrow. The common terminal mark belongs to the two physical footprints. -/
theorem allRecorded (hc : c ∈ recorded L p x w) (hF : Partition L p x w c T F)
    {B : Block L p x c} (hb : B ∈ F) : D9.allRecorded (sub L p x c B).parts := by
  classical
  intro I hi hs
  obtain ⟨i,hiB,rfl⟩ := (mem_sub L p x c B I).mp hi
  have h := (of_decide_eq_true (List.mem_filter.mp hc).2).2
  obtain ⟨J,hj,ht⟩ := h _ (List.get_mem c i) hs
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hj
  have hm := of_decide_eq_true (List.mem_filter.mp (List.mem_filter.mp hc).1).2
  have hf := ((hm.resolve_left (List.ne_nil_of_mem (List.get_mem c j))).2.1 _
    (List.get_mem c j)).1
  have hok : SuppOK4 L.block x.t (c.get j).recd := hf.2.2.2.2.2.2.2.1
  let k := (c.get i).recd.base.tmark
  have hk : k ∈ range (x.t+1) := by
    unfold SuppOK4 at hok
    split at hok
    · exact hok.2 (mem_union_right _ ht)
    · exact hok (mem_union_right _ ht)
  have hp (a : Fin c.length)
      (ha : k ∈ (c.get a).recd.base.supp L.block.toV1 ∪ (c.get a).recd.base.marks) :
      D6.vertex x w k ∈ partSites L p x w (c.get a) := by
    exact mem_union_left _ (mem_union_right _ (mem_union_left _
      (mem_image_of_mem _ (mem_union_right _ (mem_inter.mpr ⟨ha,hk⟩)))))
  have h₁ := hp i (mem_union_right _ (mem_insert_self _ _))
  have h₂ := hp j (mem_union_left _ (mem_union_right _ ht))
  have ha : j ∈ B.1 := by
    refine PlacementData.decomp_piece_mem (𝒟 := geometry L p x w c) hF hb
      (mem_univ j) (not_disjoint_iff.mpr ⟨D6.vertex x w k,h₂,?_⟩)
    rw [support_eq]
    exact mem_biUnion.mpr ⟨_,mem_union_left _ (mem_image_of_mem _ hiB),h₁⟩
  exact ⟨_,(mem_sub L p x c B _).mpr ⟨j,ha,rfl⟩,ht⟩

private theorem subset_of_partition (hg : 1 ≤ L.block.g) (hw : x.P.live w)
    (hc : c ∈ recorded L p x w) (ht : T ∈ subsets L p x w c)
    (hF : Partition L p x w c T F) (hG : Partition L p x w c T G) : F ⊆ G := by
  intro B hb
  let D := geometry L p x w c
  have meet : ∃ E ∈ G, ¬ Disjoint (D.clusterSupp B) (D.clusterSupp E) := by
    by_cases h : B.1.Nonempty
    · obtain ⟨i,hi⟩ := h
      obtain ⟨v,hv⟩ := part_nonempty L p x w c hg hc i
      have hi' : i ∈ G.biUnion Prod.fst := by rw [fst_cover L p x w c T hG]; exact mem_univ _
      obtain ⟨E,he,hj⟩ := mem_biUnion.mp hi'
      exact ⟨E,he,not_disjoint_iff.mpr ⟨v,D.supp_subset_clusterSupp hi hv,
        D.supp_subset_clusterSupp hj hv⟩⟩
    · have ha : B.2.Nonempty := by
        by_contra ha
        exact (hF.1 B hb).1 (Prod.ext (not_nonempty_iff_eq_empty.mp h)
          (not_nonempty_iff_eq_empty.mp ha))
      obtain ⟨a,ha⟩ := ha
      have ha' := sign_sub L p x w c T hF hb ha
      obtain ⟨v,hv⟩ := sign_nonempty L p x w c T hw ht a ha'
      rw [← snd_cover L p x w c T hG] at ha'
      obtain ⟨E,he,hj⟩ := mem_biUnion.mp ha'
      exact ⟨E,he,not_disjoint_iff.mpr ⟨v,D.csupp_subset_clusterSupp ha hv,
        D.csupp_subset_clusterSupp hj hv⟩⟩
  obtain ⟨E,he,hbe⟩ := meet
  have a := PlacementData.decomp_block_le (𝒟 := D) hF hG hb he hbe
  have b := PlacementData.decomp_block_le (𝒟 := D) hG hF he hb (fun h => hbe h.symm)
  have heq : B = E := Prod.ext (Subset.antisymm a.1 b.1) (Subset.antisymm a.2 b.2)
  rwa [heq]

theorem unique (hg : 1 ≤ L.block.g) (hw : x.P.live w)
    (hc : c ∈ recorded L p x w) (ht : T ∈ subsets L p x w c)
    (hF : Partition L p x w c T F) (hG : Partition L p x w c T G) : F = G :=
  Subset.antisymm (subset_of_partition L p x w c T hg hw hc ht hF hG)
    (subset_of_partition L p x w c T hg hw hc ht hG hF)


/-! ## Locality of the union of bans -/

/-- The window inclusion used by RD4LN_forbids_meets, without a
hypothesis about generation by a particular abstract universe. -/
private theorem forb_sub (I : IRec d) : I.forb ⊆ I.wins := by
  have hw (r : RowD) : r.forbWin ⊆ r.suppWin := by
    cases h : r.alt with
    | none => simp [RowD.forbWin,RowD.suppWin,h]
    | some z =>
      obtain ⟨j,b⟩ := z
      cases b <;> intro i hi <;>
        simp only [RowD.forbWin,RowD.suppWin,h,mem_Icc] at hi ⊢ <;> omega
  unfold IRec.forb IRec.wins
  induction I.rows with
  | nil => exact Subset.rfl
  | cons r l ih => exact union_subset_union (hw r) ih

private theorem meets (hw : x.P.live w) (n : Name L p x)
    (hn : n.val.key.markSet ⊆ n.val.key.padPos)
    (I : Part d x.t) (hb : ForbidsKey (D6.Grid L p x) I.recd.base n.val.key) :
    ¬ Disjoint (partSites L p x w I) (signSites L p x w (D9.address L p x w n)) := by
  have hp : ∃ i ∈ n.val.key.padPos, i ∈ I.recd.base.supp L.block.toV1 := by
    rcases hb with h | h | h
    · obtain ⟨i,hi,hj⟩ := not_disjoint_iff.mp h
      exact ⟨i,hi,mem_union_left _ (mem_union_left _ hj)⟩
    · obtain ⟨i,hi,hj⟩ := not_disjoint_iff.mp h
      exact ⟨i,hn hi,mem_union_left _ (mem_union_right _ (forb_sub _ hj))⟩
    · exact ⟨_,hn (mem_insert_self _ _),mem_union_right _ h⟩
  obtain ⟨i,hi,hj⟩ := hp
  have hi' : i ∈ (iv L p x n).times := by
    unfold SchedInterval.times
    rw [(D9.iv_data L p x n).1,(D9.iv_data L p x n).2.1]
    exact hi
  have ht := (mem_Ico.mp hi').2.trans_le (iv L p x n).property
  refine not_disjoint_iff.mpr ⟨D6.vertex x w i,?_,?_⟩
  · exact mem_union_left _ (mem_union_right _ (mem_union_left _
      (mem_image_of_mem _ (mem_union_right _
        (mem_inter.mpr ⟨mem_union_left _ hj,mem_range.mpr ht⟩)))))
  · refine Contour.core_mem p x L w [] _ i (Nat.le_of_lt_succ ht)
      (mem_union_right _ (mem_biUnion.mpr ⟨_,mem_singleton_self _,?_⟩))
    rwa [address_pad L p x w hw]

theorem correction_subsets (hw : x.P.live w)
    (hm : ∀ n : Name L p x, n.val.key.markSet ⊆ n.val.key.padPos)
    (ht : T ∈ subsets L p x w c) (hF : Partition L p x w c T F)
    {B : Block L p x c} (hb : B ∈ F) :
    B.2 ∈ subsets L p x w (sub L p x c B).parts := by
  classical
  have hsub := sign_sub L p x w c T hF hb
  obtain ⟨ha,hlen,hdis⟩ := mem_filter.mp ht
  refine mem_filter.mpr ⟨mem_powerset.mpr ?_,le_trans (sum_le_sum_of_subset hsub) hlen,
    hdis.mono (coe_subset.mpr hsub)⟩
  intro a hab
  have hkey := (mem_filter.mp (mem_powerset.mp ha (hsub hab))).2
  rw [D9.corrections_eq] at hkey
  obtain ⟨n,hn,he⟩ := mem_image.mp hkey
  have e : D9.address L p x w n = a := Subtype.ext he
  subst a
  apply (address_banned L p x w _ hw n).mpr
  rcases (mem_filter.mp hn).2 with h | ⟨I,hI,h⟩
  · exact Or.inl h
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hI
  have hi : i ∈ B.1 := by
    refine PlacementData.decomp_piece_mem (𝒟 := geometry L p x w c) hF hb (mem_univ i) ?_
    intro hd
    exact meets L p x w hw n (hm n) _ h
      (hd.mono_right ((geometry L p x w c).csupp_subset_clusterSupp hab))
  exact Or.inr ⟨_,(mem_sub L p x c B _).mpr ⟨i,hi,rfl⟩,h⟩

theorem sub_cost (hg : 1 ≤ L.block.g) (hw : x.P.live w)
    (hc : c ∈ recorded L p x w) (ht : T ∈ subsets L p x w c)
    (hF : Partition L p x w c T F) {B : Block L p x c} (hb : B ∈ F) :
    D8.zGrade (sub L p x c B).parts + signCost L p x B.2 ≤
      D8.zGrade c + signCost L p x T := by
  rw [costs L p x w c T hg hw hc ht hF]
  exact single_le_sum (f := fun E => D8.zGrade (sub L p x c E).parts + signCost L p x E.2)
    (fun _ _ => Nat.zero_le _) hb

end CritFPTAS.CA1V2J.P22.Components
end
