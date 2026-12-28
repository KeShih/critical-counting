import CritFPTAS.CA1V2_P16K_P1b_cx
import CritFPTAS.CA1V2_P16_alt_agyR2_Z4Edge

/-! A connected component of a required occurrence has its own placement.
Deleting other components changes the external replay tape. The transported
parts retain all local observables, including the complete canonical list.
If the selected reader edges have nonzero mass the resulting placement
is also a required component in the sense of P16K. -/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqRep
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16
open Classical altAgy altAgyR2 altAgy.W2 P22.K.A22
open private W2.defaultRho' from CritFPTAS.CA1V2_P16_alt_agy_W2ReqComp
set_option autoImplicit false
set_option maxHeartbeats 125000
set_option maxRecDepth 680
variable {d m t : ℕ}

section Filter

/-- A time-separated sublist of a purely required list is purely required. -/
theorem pure_filter (L : Plan d) (p : Par) (x : Instc d) (c : List (Part d x.t))
    (sel : Part d x.t → Bool) (hr : W2.PureReq L p x c)
    (hdj : Disjoint (Fibre.footprint L (c.filter sel))
      (Fibre.footprint L (c.filter fun I => !sel I))) :
    W2.PureReq L p x (c.filter sel) := by
  let a := c.filter sel
  let b := c.filter fun I => !sel I
  let T := reqClosure L p x a
  have hb (I : Part d x.t) (hI : I ∈ b) : Fibre.sites L I ⊆ Fibre.footprint L b :=
    fun s hs => (mem_footprint_iff L b s).mpr ⟨I, hI, hs⟩
  have hseed : nonOptSites L p x c ⊆ T ∪ Fibre.footprint L b := by
    intro s hs
    obtain ⟨I, hi, hsI⟩ := (mem_footprint_iff L _ s).mp hs
    obtain ⟨hI, hn⟩ := List.mem_filter.mp hi
    by_cases he : sel I = true
    · exact mem_union_left _ (subset_reachSites L a (nonOptSites L p x a)
        ((mem_footprint_iff L _ s).mpr
          ⟨I, List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hI, he⟩, hn⟩, hsI⟩))
    · exact mem_union_right _ (hb I (List.mem_filter.mpr ⟨hI, by simp [he]⟩) hsI)
  have hfull : reqClosure L p x c ⊆ T ∪ Fibre.footprint L b := by
    refine reachSites_subset_of_closed L c hseed fun I hI hnd => ?_
    by_cases he : sel I = true
    · have hi : I ∈ a := List.mem_filter.mpr ⟨hI, he⟩
      rcases reachSites_splits L a (nonOptSites L p x a) hi with hsub | hdis
      · exact fun s hs => mem_union_left _ (hsub hs)
      · obtain ⟨s, hs, ht⟩ := not_disjoint_iff.mp hnd
        rcases mem_union.mp ht with ht | ht
        · exact (disjoint_left.mp hdis hs ht).elim
        · exact (disjoint_left.mp hdj ((mem_footprint_iff L a s).mpr ⟨I, hi, hs⟩) ht).elim
    · exact fun s hs => mem_union_right _ (hb I (List.mem_filter.mpr ⟨hI, by simp [he]⟩) hs)
  intro s hs
  obtain ⟨I, hi, hsI⟩ := (mem_footprint_iff L a s).mp hs
  have hm := hr ((mem_footprint_iff L c s).mpr ⟨I, (List.mem_filter.mp hi).1, hsI⟩)
  exact (mem_union.mp (hfull hm)).resolve_right (disjoint_left.mp hdj hs)

private theorem nonopt (L : Plan d) (p : Par) (x : Instc d) (c : List (Part d x.t))
    (hr : W2.PureReq L p x c) (hne : c ≠ []) : ¬ isOpt L p x c := by
  intro ho
  have hempty : nonOptSites L p x c ⊆ ∅ := by
    intro s hs
    obtain ⟨I, hi, _⟩ := (mem_footprint_iff L _ s).mp hs
    obtain ⟨hI,hn⟩ := List.mem_filter.mp hi
    simp [ho I hI] at hn
  have hcl : reqClosure L p x c ⊆ ∅ :=
    reachSites_subset_of_closed L c hempty fun _ _ hn => (hn (by simp)).elim
  obtain ⟨s, hs⟩ := (footprint_nonempty_iff L c).mpr hne
  exact notMem_empty s (hcl (hr hs))

/-- Keep the original order of the parts of the chosen component. -/
def keep (L : Plan d) (p : Par) (γ : CanonComp d t) (I : Part d t) : Bool :=
  decide (canonPart L p I ∈ γ.image Prod.fst)

end Filter

section Component
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d)
  (w : Word d x.t) (hx : OK (plan hd Q ε h).K ε p x) (hw : x.P.live w)
  (r : PlacedReq hd Q ε h p x w) (f : ChoiceMap hd Q ε h p x w r)
local notation "L₀" => (plan hd Q ε h)
local notation "M₀" => (mkNode hd Q ε h p x w r f)
local notation "E₀" => (eqClass hd Q ε h p x w r f)
local notation "R₀" => (partReach hd Q ε h p x w r f)

include hx in
theorem keep_iff (k i : Fin r.1.1.2.length) :
    keep L₀ p ((E₀ k).image M₀) (r.1.1.2.get i) = true ↔ R₀ k i := by
  rw [keep, decide_eq_true_eq, image_image, mem_image]
  constructor
  · rintro ⟨j,hj,he⟩
    change canonPart L₀ p (r.1.1.2.get j) = canonPart L₀ p (r.1.1.2.get i) at he
    have hij : j = i := placed_canon_get_injective hd Q ε h p x w hx r.1 he
    exact hij ▸ (mem_filter.mp hj).2
  · intro hki
    exact ⟨i, mem_filter.mpr ⟨mem_univ _, hki⟩, rfl⟩

include hx in
theorem disjoint_filter (γ : CanonComp d x.t) (hγ : γ ∈ mkComp hd Q ε h p x w r f) :
    Disjoint (Fibre.footprint L₀ (r.1.1.2.filter (keep L₀ p γ)))
      (Fibre.footprint L₀ (r.1.1.2.filter fun I => !keep L₀ p γ I)) := by
  obtain ⟨k,_,rfl⟩ := mem_image.mp hγ
  refine disjoint_left.mpr fun s hs ht => ?_
  obtain ⟨I, hi, hsI⟩ := (mem_footprint_iff L₀ _ s).mp hs
  obtain ⟨J, hj, hsJ⟩ := (mem_footprint_iff L₀ _ s).mp ht
  obtain ⟨hI, hik⟩ := List.mem_filter.mp hi
  obtain ⟨hJ, hjk⟩ := List.mem_filter.mp hj
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hI
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hJ
  have hki := (keep_iff hd Q ε h p x w hx r f k i).mp hik
  have hkj : R₀ k j :=
    Relation.ReflTransGen.tail hki (Or.inl (not_disjoint_iff.mpr ⟨s, hsI, hsJ⟩))
  rw [(keep_iff hd Q ε h p x w hx r f k j).mpr hkj] at hjk
  contradiction

theorem filter_canon (γ : CanonComp d x.t) (hγ : γ ∈ mkComp hd Q ε h p x w r f) :
    ((r.1.1.2.filter (keep L₀ p γ)).map (canonPart L₀ p)).toFinset = γ.image Prod.fst := by
  ext u
  rw [List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨I,hi,rfl⟩
    exact of_decide_eq_true (List.mem_filter.mp hi).2
  · obtain ⟨k,_,rfl⟩ := mem_image.mp hγ
    intro hu
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    refine ⟨_, List.mem_filter.mpr ⟨r.1.1.2.get_mem i, ?_⟩, rfl⟩
    exact decide_eq_true (mem_image_of_mem Prod.fst (mem_image_of_mem M₀ hi))

include hx hw in
/-- Project to a genuine standalone occurrence, retaining the local history and
the canonical record of each surviving part, even for splits with walls. -/
theorem project (γ : CanonComp d x.t) (hγ : γ ∈ mkComp hd Q ε h p x w r f) :
    let c := r.1.1.2.filter (keep L₀ p γ)
    ∃ a : CA2.Replay d x.t,
      c.map (P21.Transport.part a) ∈ D8.placements L₀ p x w ∧
      (∀ I ∈ c, W2.PartEquiv L₀ p I (P21.Transport.part a I) ∧
        canonPart L₀ p I = canonPart L₀ p (P21.Transport.part a I)) ∧
      ((c.map (P21.Transport.part a)).map (canonPart L₀ p)).toFinset = γ.image Prod.fst ∧
      W2.PureReq L₀ p x (c.map (P21.Transport.part a)) := by
  have hdj := disjoint_filter hd Q ε h p x w hx r f γ hγ
  have wall : CX.DeleteWall := CX.deleteWall_of_wallOnly
    (CX.wallOnly_of_path (CX.wallPath_of_script CX.wallMoves CX.wallGroup))
  obtain ⟨a,ha,he⟩ := CX.project hd Q ε h p x hx w hw wall (W2.defaultRho' Q x)
    (idx := r.1.1.1) (c := r.1.1.2) r.1.2 (keep L₀ p γ) hdj
  refine ⟨a,ha,he,?_,?_⟩
  · rw [List.map_map, ← filter_canon hd Q ε h p x w r f γ hγ]
    exact congrArg List.toFinset (List.map_congr_left fun I hi => (he I hi).2.symm)
  · have hf : List.Forall₂ (altAgy.PartEquiv L₀ p x w) (r.1.1.2.filter (keep L₀ p γ))
        ((r.1.1.2.filter (keep L₀ p γ)).map (P21.Transport.part a)) := by
      rw [List.forall₂_map_right_iff, List.forall₂_same]
      exact fun I hi => (he I hi).1.toSites
    exact (pureReq_of_forall2_sites hf).mp (pure_filter L₀ p x r.1.1.2 _ r.2 hdj)

/-- No assumption on a part price or on the values of unused edges is necessary. -/
def Supported (γ : CanonComp d x.t) : Prop :=
  ∀ u ∈ γ, ∀ i : Fin (D4.rows u.1.core.recd).length, ∀ v,
    u.2[i.val]? = some (some v) →
    z4EdgeW hd Q ε h p x w (u.1.core.recd, (D4.rows u.1.core.recd).get i) v ≠ 0

theorem supported_of_weight (γ : CanonComp d x.t)
    (partW : CanonPart d x.t → ℝ) (edgeW : P7.Entry d → CanonPart d x.t → ℝ)
    (he : ∀ e u, edgeW e u ≠ 0 → z4EdgeW hd Q ε h p x w e u ≠ 0)
    (hn : compWeight partW edgeW γ ≠ 0) : Supported hd Q ε h p x w γ := by
  intro u hu i v hv
  apply he
  intro hz
  apply hn
  unfold compWeight
  apply prod_eq_zero hu
  unfold nodeWeight
  apply mul_eq_zero_of_right
  apply List.prod_eq_zero
  obtain ⟨hlt,hv⟩ := List.getElem?_eq_some_iff.mp hv
  rw [List.mem_iff_getElem]
  refine ⟨i.val, by simp [hlt], ?_⟩
  rw [List.getElem_zipWith, hv]
  exact hz

/-- A nonzero edge witnesses an actual reading link, with a specific root and label. -/
theorem reads (I J : Part d x.t) (q : D4.Inc d) (hq : q ∈ D4.rows I.recd)
    (hz : q.1.term = .z4)
    (hn : z4EdgeW hd Q ε h p x w (I.recd,q) (canonPart L₀ p J) ≠ 0) :
    P16K.Reads hd Q ε h x w [I] [J] := by
  have hm : (I.recd,q) ∈ P7.ordered x [I] :=
    List.mem_flatMap.mpr ⟨I, List.mem_singleton_self _, List.mem_map.mpr ⟨q, hq, rfl⟩⟩
  refine ⟨_,hm,hz,?_⟩
  unfold z4EdgeW at hn
  dsimp only at hn
  cases hs : reqShortLabel hd Q ε h p x (P7.ask x w hd (I.recd,q)) with
  | none => exact (hn (by rw [hs])).elim
  | some ℓ =>
    rw [hs] at hn
    dsimp only at hn
    obtain ⟨lab,hl,he⟩ := exists_ne_zero_of_sum_ne_zero (mul_ne_zero_iff.mp hn).2
    unfold edgeMass at he
    obtain ⟨z,hz,hm⟩ := exists_ne_zero_of_sum_ne_zero he
    refine ⟨z,hz,lab,?_,(mul_ne_zero_iff.mp hm).1⟩
    rw [canonDeliveries_canonPart] at hl
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hl
    exact mem_image_of_mem _ ((mem_sent_iff x w [J] n).mpr ⟨J,List.mem_singleton_self _,hn⟩)

attribute [local irreducible] allReqComps validChoices
variable (η : D6.Sample (plan hd Q ε h) p x)

theorem edge_reads (hf : ValidChoice hd Q ε h p x w η r f)
    (γ : CanonComp d x.t) (hs : Supported hd Q ε h p x w γ)
    (i j : Fin r.1.1.2.length) (hi : M₀ i ∈ γ)
    (q : Fin (D4.rows (r.1.1.2.get i).recd).length) (he : f i q = some j) :
    P16K.Reads hd Q ε h x w [r.1.1.2.get i] [r.1.1.2.get j] := by
  have hact := (hf i q).mp (by simp [he])
  refine reads hd Q ε h p x w (r.1.1.2.get i) (r.1.1.2.get j) _ (List.get_mem _ q) hact.2.1 ?_
  refine hs (M₀ i) hi q (canonPart L₀ p (r.1.1.2.get j)) ?_
  simp only [mkNode, List.getElem?_map]
  rw [List.getElem?_eq_getElem (by rw [List.length_finRange]; exact q.isLt)]
  simp only [List.getElem_finRange, Option.map_some, Fin.cast_mk, Fin.eta, he]

include hx in
theorem filter_connected (hf : ValidChoice hd Q ε h p x w η r f)
    (γ : CanonComp d x.t) (hγ : γ ∈ mkComp hd Q ε h p x w r f)
    (hs : Supported hd Q ε h p x w γ) :
    P16K.LinkConnected hd Q ε h x w (r.1.1.2.filter (keep L₀ p γ)) := by
  obtain ⟨k,_,rfl⟩ := mem_image.mp hγ
  let c := r.1.1.2.filter (keep L₀ p ((E₀ k).image M₀))
  have mem (i : Fin r.1.1.2.length) (hi : R₀ k i) : r.1.1.2.get i ∈ c :=
    List.mem_filter.mpr ⟨r.1.1.2.get_mem i, (keep_iff hd Q ε h p x w hx r f k i).mpr hi⟩
  have index (I : Part d x.t) (hI : I ∈ c) : ∃ i, R₀ k i ∧ r.1.1.2.get i = I := by
    obtain ⟨hI,hi⟩ := List.mem_filter.mp hI
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hI
    exact ⟨i,(keep_iff hd Q ε h p x w hx r f k i).mp hi,rfl⟩
  have node (i : Fin r.1.1.2.length) (hi : R₀ k i) : M₀ i ∈ (E₀ k).image M₀ :=
    mem_image_of_mem M₀ (mem_filter.mpr ⟨mem_univ _,hi⟩)
  intro a b hp ha hb
  obtain ⟨A,hA⟩ := List.exists_mem_of_ne_nil a ha
  obtain ⟨B,hB⟩ := List.exists_mem_of_ne_nil b hb
  obtain ⟨i,hki,rfl⟩ := index A (hp.symm.subset (List.mem_append_left _ hA))
  obtain ⟨j,hkj,rfl⟩ := index B (hp.symm.subset (List.mem_append_right _ hB))
  rw [P16K.P1.linked_iff]
  have key : ∀ l, R₀ i l → r.1.1.2.get l ∈ a ∨
      ∃ I ∈ a, ∃ J ∈ b, P16K.P1.LinkP hd Q ε h x w I J := by
    intro l hil
    induction hil with
    | refl => exact Or.inl hA
    | @tail l l' hil hll' ih =>
      rcases ih with hl | hex
      · have hkl := partReach_trans hd Q ε h p x w r f hki hil
        have hkl' : R₀ k l' := Relation.ReflTransGen.tail hkl hll'
        rcases List.mem_append.mp (hp.subset (mem l' hkl')) with h1 | h2
        · exact Or.inl h1
        refine Or.inr ⟨_,hl,_,h2,?_⟩
        rcases hll' with hdj | ⟨q,hq⟩ | ⟨q,hq⟩
        · exact Or.inl (P16K.P1.sites_sub_sites' hdj)
        · exact Or.inr (Or.inl
            (edge_reads hd Q ε h p x w r f η hf _ hs l l' (node l hkl) q hq))
        · exact Or.inr (Or.inr
            (edge_reads hd Q ε h p x w r f η hf _ hs l' l (node l' hkl') q hq))
      · exact Or.inr hex
  have hij := partReach_trans hd Q ε h p x w r f (partReach_symm hd Q ε h p x w r f hki) hkj
  rcases key j hij with h1 | hex
  · exact ⟨_,h1,_,hB,P16K.P1.linkP_refl hd Q ε h x w _⟩
  · exact hex

include hx hw in
theorem rep_of_mkComp (hf : ValidChoice hd Q ε h p x w η r f)
    (γ : CanonComp d x.t) (hγ : γ ∈ mkComp hd Q ε h p x w r f)
    (hs : Supported hd Q ε h p x w γ) :
    ∃ j : P16K.Comp hd Q ε h p x w,
      let c := (D8.placements L₀ p x w).get j.1
      (c.map (canonPart L₀ p)).toFinset = γ.image Prod.fst ∧ W2.PureReq L₀ p x c ∧
      List.Forall₂ (W2.PartEquiv L₀ p) (r.1.1.2.filter (keep L₀ p γ)) c ∧
      (r.1.1.2.filter (keep L₀ p γ)).map (canonPart L₀ p) = c.map (canonPart L₀ p) := by
  obtain ⟨a,ha,he,hc,hp⟩ := project hd Q ε h p x w hx hw r f γ hγ
  obtain ⟨j,hj⟩ := List.mem_iff_get.mp ha
  let c := r.1.1.2.filter (keep L₀ p γ)
  have hfn : List.Forall₂ (altAgy.PartEquiv L₀ p x w) c (c.map (P21.Transport.part a)) := by
    rw [List.forall₂_map_right_iff, List.forall₂_same]
    exact fun I hi => (he I hi).1.toSites
  have hne : c ≠ [] := by
    unfold c
    obtain ⟨k,_,rfl⟩ := mem_image.mp hγ
    exact List.ne_nil_of_mem (List.mem_filter.mpr ⟨r.1.1.2.get_mem k,
      (keep_iff hd Q ε h p x w hx r f k k).mpr (partReach_refl hd Q ε h p x w r f k)⟩)
  have hi : P16K.IsComp hd Q ε h p x w ((D8.placements L₀ p x w).get j) := by
    rw [hj]
    apply P16K.P1.isComp_of_forall₂ hd Q ε h x w p hfn
    exact ⟨hne, nonopt L₀ p x c ((pureReq_of_forall2_sites hfn).mpr hp) hne,
      filter_connected hd Q ε h p x w hx r f η hf γ hγ hs⟩
  refine ⟨⟨j,hi⟩,?_⟩
  dsimp only
  rw [hj]
  refine ⟨hc,hp,?_,?_⟩
  · rw [List.forall₂_map_right_iff, List.forall₂_same]
    exact fun I hi => (he I hi).1
  · rw [List.map_map]
    exact List.map_congr_left fun I hi => (he I hi).2

include hx hw in
theorem rep_of_supported (γ : CanonComp d x.t) (hγ : γ ∈ allReqComps hd Q ε h p x w η)
    (hs : Supported hd Q ε h p x w γ) :
    ∃ j : P16K.Comp hd Q ε h p x w,
      let c := (D8.placements L₀ p x w).get j.1
      (c.map (canonPart L₀ p)).toFinset = γ.image Prod.fst ∧ W2.PureReq L₀ p x c := by
  obtain ⟨r,f,hf,hm⟩ := (mem_allReqComps_iff hd Q ε h p x w η γ).mp hγ
  obtain ⟨j,hc,hp,_⟩ := rep_of_mkComp hd Q ε h p x w hx hw r f η hf γ hm hs
  exact ⟨j,hc,hp⟩

include hx hw in
theorem rep_of_allReq (γ : CanonComp d x.t) (hγ : γ ∈ allReqComps hd Q ε h p x w η)
    (partW : CanonPart d x.t → ℝ) (edgeW : P7.Entry d → CanonPart d x.t → ℝ)
    (he : ∀ e u, edgeW e u ≠ 0 → z4EdgeW hd Q ε h p x w e u ≠ 0)
    (hn : compWeight partW edgeW γ ≠ 0) :
    ∃ j : P16K.Comp hd Q ε h p x w,
      let c := (D8.placements L₀ p x w).get j.1
      (c.map (canonPart L₀ p)).toFinset = γ.image Prod.fst ∧ W2.PureReq L₀ p x c :=
  rep_of_supported hd Q ε h p x w hx hw η γ hγ
    (supported_of_weight hd Q ε h p x w γ partW edgeW he hn)

include hx in
/-- Within a single component the part projection loses no node multiplicity. -/
theorem fst_inj (γ : CanonComp d x.t) (hγ : γ ∈ allReqComps hd Q ε h p x w η) :
    Set.InjOn Prod.fst (γ : Set (CanonNode d x.t)) := by
  obtain ⟨r,f,_,hm⟩ := (mem_allReqComps_iff hd Q ε h p x w η γ).mp hγ
  obtain ⟨k,_,rfl⟩ := mem_image.mp hm
  intro u hu v hv he
  obtain ⟨i,_,rfl⟩ := mem_image.mp hu
  obtain ⟨j,_,rfl⟩ := mem_image.mp hv
  have hij : i = j := placed_canon_get_injective hd Q ε h p x w hx r.1 he
  rw [hij]

/-- Every selected target belongs to the same component. -/
theorem targets (γ : CanonComp d x.t) (hγ : γ ∈ allReqComps hd Q ε h p x w η)
    (u : CanonNode d x.t) (hu : u ∈ γ) (v : CanonPart d x.t) (hv : some v ∈ u.2) :
    v ∈ γ.image Prod.fst := by
  obtain ⟨r,f,_,hm⟩ := (mem_allReqComps_iff hd Q ε h p x w η γ).mp hγ
  obtain ⟨k,_,rfl⟩ := mem_image.mp hm
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
  simp only [mkNode,List.mem_map] at hv
  obtain ⟨q,_,he⟩ := hv
  cases hq : f i q with
  | none => simp [hq] at he
  | some j =>
    simp only [hq,Option.map_some,Option.some.injEq] at he
    have hkj : partReach hd Q ε h p x w r f k j :=
      Relation.ReflTransGen.tail (mem_filter.mp hi).2 (Or.inr (Or.inl ⟨q,hq⟩))
    refine mem_image.mpr ⟨mkNode hd Q ε h p x w r f j, ?_, he⟩
    exact mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,hkj⟩)

include hx in
/-- The canonical set determines the placement position including its global index. -/
theorem canon_inj :
    Function.Injective (fun j : Fin (D8.placements L₀ p x w).length =>
      (((D8.placements L₀ p x w).get j).map (canonPart L₀ p)).toFinset) := by
  intro i j he
  apply (P16K.P1.ePl hd Q ε h p x w hx).injective
  apply placed_canon_toFinset_injective hd Q ε h p x w hx
  rw [P16K.P1.ePl_spec, P16K.P1.ePl_spec]
  exact he

include hx hw in
/-- Matrix output darts of the representative form a sublist of the original darts. -/
theorem darts_sublist (γ : CanonComp d x.t) (hγ : γ ∈ mkComp hd Q ε h p x w r f)
    (j : Fin (D8.placements L₀ p x w).length)
    (hc : (((D8.placements L₀ p x w).get j).map (canonPart L₀ p)).toFinset =
      γ.image Prod.fst) :
    List.Sublist (P7.Matrix.darts x (P7.matrixRows x ((D8.placements L₀ p x w).get j)))
      (P7.Matrix.darts x (P7.matrixRows x r.1.1.2)) := by
  obtain ⟨a,ha,he,hcan,_⟩ := project hd Q ε h p x w hx hw r f γ hγ
  obtain ⟨k,hk⟩ := List.mem_iff_get.mp ha
  have heq : j = k := by
    apply canon_inj hd Q ε h p x w hx
    dsimp only
    rw [hk,hcan,hc]
  have hf : List.Forall₂ (altAgy.PartEquiv L₀ p x w) (r.1.1.2.filter (keep L₀ p γ))
      ((r.1.1.2.filter (keep L₀ p γ)).map (P21.Transport.part a)) := by
    rw [List.forall₂_map_right_iff, List.forall₂_same]
    exact fun I hi => (he I hi).1.toSites
  rw [heq,hk]
  unfold P7.matrixRows
  rw [← listForall2_ordered hf]
  unfold P7.Matrix.darts P7.ordered
  apply List.Sublist.filterMap
  apply List.Sublist.map
  exact List.Sublist.flatMap List.filter_sublist _

include hx hw in
theorem darts_of_canon (γ : CanonComp d x.t) (hγ : γ ∈ mkComp hd Q ε h p x w r f)
    (j : P16K.Comp hd Q ε h p x w)
    (hc : (((D8.placements L₀ p x w).get j.1).map (canonPart L₀ p)).toFinset =
      γ.image Prod.fst)
    (hnd : (P7.Matrix.darts x (P7.matrixRows x r.1.1.2)).Nodup) :
    (P7.Matrix.darts x (P7.matrixRows x ((D8.placements L₀ p x w).get j.1))).Nodup :=
  hnd.sublist (darts_sublist hd Q ε h p x w hx hw r f γ hγ j.1 hc)


/-! Projection also retains the marked times, free singles and permanent signature. -/

local notation "D₀" => (D8.placements L₀ p x w)
local notation "Ω₀" => (P16K.Comp hd Q ε h p x w)

include hx in
private theorem owner_iff (j : Ω₀) (γ : CanonComp d x.t)
    (hc : (((D₀).get j.1).map (canonPart L₀ p)).toFinset = γ.image Prod.fst)
    (k : Fin x.t) (P : List (D2.Row d) → Prop) (hP : ¬ P []) :
    (∃ u ∈ γ, P (partKeep u.1 k)) ↔
      P (Copies.keep (ReplayScale.owners L₀ p ((D₀).get j.1) k)) := by
  have ho := owners_keep_eq_of_unique_part hd Q ε h p x w hx
    (P16K.P1.ePl hd Q ε h p x w hx j.1) k
  rw [P16K.P1.ePl_spec] at ho
  constructor
  · rintro ⟨u,hu,hpu⟩
    have hcanon := mem_image_of_mem Prod.fst hu
    rw [← hc,List.mem_toFinset,List.mem_map] at hcanon
    obtain ⟨I,hI,he⟩ := hcanon
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hI
    rw [← he] at hpu
    rcases ho with ⟨hall,_⟩ | ⟨i',_,heq,hother⟩
    · rw [hall] at hpu
      exact (hP hpu).elim
    · by_cases hi : i = i'
      · rw [heq,← hi]
        exact hpu
      · rw [hother i hi] at hpu
        exact (hP hpu).elim
  · intro hp
    rcases ho with ⟨_,hn⟩ | ⟨i,_,heq,_⟩
    · rw [hn] at hp
      exact (hP hp).elim
    · have hh : canonPart L₀ p (((D₀).get j.1).get i) ∈ γ.image Prod.fst := by
        rw [← hc,List.mem_toFinset]
        exact List.mem_map_of_mem (List.get_mem _ i)
      obtain ⟨u,hu,he⟩ := mem_image.mp hh
      refine ⟨u,hu,?_⟩
      rw [he,← heq]
      exact hp

include hx in
theorem marks_eq (j : Ω₀) (γ : CanonComp d x.t)
    (hc : (((D₀).get j.1).map (canonPart L₀ p)).toFinset = γ.image Prod.fst) :
    compMarks x w γ = P16K.marksC hd Q ε h p x w j := by
  ext k
  have he := owner_iff hd Q ε h p x w hx j γ hc (Fin.rev k) (· ≠ []) (by simp)
  rw [compMarks,P16K.marksC,mem_filter,mem_filter]
  simp only [Copies.label,Copies.key,mem_univ,true_and]
  by_cases hp : (Fin.rev k).val ∈ permBare x.P w
  · rw [if_pos hp]
    exact iff_of_false (fun hh => hh.1 hp) (by simp)
  · rw [if_neg hp,and_iff_right hp]
    exact he

include hx in
theorem singles_eq (j : Ω₀) (γ : CanonComp d x.t)
    (hc : (((D₀).get j.1).map (canonPart L₀ p)).toFinset = γ.image Prod.fst) :
    compSingles x w γ = P16K.singlesC hd Q ε h p x w j := by
  ext k
  have he := owner_iff hd Q ε h p x w hx j γ hc (Fin.rev k) (fun l => l.length = 1) (by simp)
  rw [compSingles,P16K.singlesC,mem_filter,mem_filter]
  simp only [Copies.label,Copies.key,mem_univ,true_and]
  by_cases hp : (Fin.rev k).val ∈ permBare x.P w
  · rw [if_pos hp]
    exact iff_of_false (fun hh => hh.1 hp) (by simp)
  · rw [if_neg hp,and_iff_right hp]
    exact he

include hx in
theorem sig_eq (j : Ω₀) (γ : CanonComp d x.t)
    (hc : (((D₀).get j.1).map (canonPart L₀ p)).toFinset = γ.image Prod.fst) :
    compSig x w γ = P16K.sigC hd Q ε h p x w j := by
  ext k
  simp only [compSig,P16K.sigC,Copies.signature,mem_filter]
  by_cases hk : k < x.t
  · rw [dif_pos hk, dif_pos hk]
    exact and_congr_right fun _ =>
      owner_iff hd Q ε h p x w hx j γ hc ⟨k,hk⟩ (· ≠ []) (by simp)
  · simp [hk]

/-! Reconstruct the chosen emitters using the canonical parts of the representative. -/

local notation "A₀" => (P7.Active L₀ p x w hd (P7.Matrix.env L₀ p x η (P7.Matrix.initial L₀ p x)))

private theorem node_rows (γ : CanonComp d x.t)
    (hγ : γ ∈ allReqComps hd Q ε h p x w η)
    (u : CanonNode d x.t) (hu : u ∈ γ) (I : IRec2 d) (he : u.1.core.recd = I) :
    ∃ g : Fin (D4.rows I).length → Option (CanonPart d x.t),
      (List.finRange (D4.rows I).length).map g = u.2 ∧
      (∀ q, (g q).isSome ↔ A₀ (I, (D4.rows I).get q)) := by
  subst I
  obtain ⟨r,f,hf,hm⟩ := (mem_allReqComps_iff hd Q ε h p x w η γ).mp hγ
  obtain ⟨k,_,rfl⟩ := mem_image.mp hm
  obtain ⟨i,_,rfl⟩ := mem_image.mp hu
  refine ⟨fun q => (f i q).map (fun j => canonPart L₀ p (r.1.1.2.get j)), rfl, ?_⟩
  intro q
  rw [Option.isSome_map]
  exact hf i q

include hx in
/-- Re-index the surviving choices on the positions of any representative.
The re-indexing uses the component's own target set, without the deleted parts. -/
theorem choices (γ : CanonComp d x.t)
    (hγ : γ ∈ allReqComps hd Q ε h p x w η)
    (hc : (r.1.1.2.map (canonPart L₀ p)).toFinset = γ.image Prod.fst) :
    ∃ f ∈ validChoices hd Q ε h p x w η r, γ = univ.image (mkNode hd Q ε h p x w r f) := by
  let cp := fun i : Fin r.1.1.2.length => canonPart L₀ p (r.1.1.2.get i)
  have parts (i : Fin r.1.1.2.length) : ∃ u ∈ γ, u.1 = cp i := by
    apply (mem_image (f := Prod.fst) (s := γ) (b := cp i)).mp
    rw [← hc,List.mem_toFinset]
    exact List.mem_map_of_mem (List.get_mem _ i)
  choose u hu he using parts
  have rn (i : Fin r.1.1.2.length) := node_rows hd Q ε h p x w η γ hγ (u i) (hu i)
    (r.1.1.2.get i).recd (congrArg (fun v : CanonPart d x.t => v.core.recd) (he i))
  choose g hmap hact using rn
  have hit (v : CanonPart d x.t) (hv : v ∈ γ.image Prod.fst) : ∃ i, cp i = v := by
    rw [← hc,List.mem_toFinset,List.mem_map] at hv
    obtain ⟨I,hI,rfl⟩ := hv
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hI
    exact ⟨i,rfl⟩
  let back (v : CanonPart d x.t) : Option (Fin r.1.1.2.length) :=
    if hv : v ∈ γ.image Prod.fst then some (hit v hv).choose else none
  let f : ChoiceMap hd Q ε h p x w r := fun i q => (g i q).bind back
  have restore (i : Fin r.1.1.2.length) (q : Fin (D4.rows (r.1.1.2.get i).recd).length) :
      (f i q).map cp = g i q := by
    unfold f
    cases heq : g i q with
    | none => rfl
    | some v =>
      have hv : some v ∈ (u i).2 := by
        rw [← hmap i]
        exact List.mem_map.mpr ⟨q,List.mem_finRange q,heq⟩
      have ht := targets hd Q ε h p x w η γ hγ (u i) (hu i) v hv
      simp only [Option.bind_some,back,dif_pos ht,Option.map_some]
      exact congrArg some (hit v ht).choose_spec
  have hnode (i : Fin r.1.1.2.length) : mkNode hd Q ε h p x w r f i = u i := by
    apply Prod.ext
    · exact (he i).symm
    · rw [← hmap i]
      exact List.map_congr_left fun q _ => restore i q
  refine ⟨f, ?_, ?_⟩
  · unfold validChoices
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    intro i q
    have hh := congrArg Option.isSome (restore i q)
    rw [Option.isSome_map] at hh
    rw [hh]
    exact hact i q
  · ext v
    constructor
    · intro hv
      obtain ⟨i,hi⟩ := hit v.1 (mem_image_of_mem Prod.fst hv)
      refine mem_image.mpr ⟨i,mem_univ _,?_⟩
      rw [hnode i]
      exact fst_inj hd Q ε h p x w hx η γ hγ (hu i) hv ((he i).trans hi)
    · intro hv
      obtain ⟨i,_,rfl⟩ := mem_image.mp hv
      rw [hnode i]
      exact hu i

include hx in
/-- The canonical nodes recover the full choice function at a fixed representative. -/
theorem choice_inj :
    Function.Injective (fun f : ChoiceMap hd Q ε h p x w r =>
      univ.image (mkNode hd Q ε h p x w r f)) := by
  intro f g he
  dsimp only at he
  have hinj := placed_canon_get_injective hd Q ε h p x w hx r.1
  funext i q
  have hm : mkNode hd Q ε h p x w r f i ∈ univ.image (mkNode hd Q ε h p x w r g) := by
    rw [← he]
    exact mem_image_of_mem _ (mem_univ _)
  obtain ⟨j,_,hj⟩ := mem_image.mp hm
  have hji : j = i := hinj (congrArg Prod.fst hj)
  subst j
  have hlist := congrArg Prod.snd hj
  simp only [mkNode] at hlist
  have hq := congrArg (fun l => l[q.val]?) hlist
  have hlt : q.val < (List.finRange (D4.rows (r.1.1.2.get i).recd).length).length := by simp
  rw [List.getElem?_map,List.getElem?_map,List.getElem?_eq_getElem hlt,List.getElem_finRange] at hq
  simp only [Option.map_some,Option.some.injEq,Fin.cast_mk,Fin.eta] at hq
  change f i q = g i q
  cases h1 : f i q <;> cases h2 : g i q <;> rw [h1,h2] at hq
  · simp at hq
  · simp at hq
  · simp only [Option.map_some,Option.some.injEq] at hq
    exact congrArg some (hinj hq.symm)

include hx in
/-- Charge each component in a fixed representative's fibre exactly once,
then include any other valid assignments by nonnegativity. -/
theorem sum_le (s : Finset (CanonComp d x.t))
    (hs : s ⊆ allReqComps hd Q ε h p x w η)
    (hc : ∀ γ ∈ s, (r.1.1.2.map (canonPart L₀ p)).toFinset = γ.image Prod.fst)
    (partW : CanonPart d x.t → ℝ) (edgeW : P7.Entry d → CanonPart d x.t → ℝ)
    (hp : ∀ u, 0 ≤ partW u) (he : ∀ e v, 0 ≤ edgeW e v) :
    ∑ γ ∈ s, compWeight partW edgeW γ ≤
      ∑ f ∈ validChoices hd Q ε h p x w η r,
        ∏ i, nodeWeight partW edgeW (mkNode hd Q ε h p x w r f i) := by
  let S := validChoices hd Q ε h p x w η r
  let nodes := fun f : ChoiceMap hd Q ε h p x w r => univ.image (mkNode hd Q ε h p x w r f)
  have hsub : s ⊆ S.image nodes := by
    intro γ hγ
    obtain ⟨f,hf,heq⟩ := choices hd Q ε h p x w hx r η γ (hs hγ) (hc γ hγ)
    exact mem_image.mpr ⟨f,hf,heq.symm⟩
  refine le_trans (sum_le_sum_of_subset_of_nonneg hsub
    (fun γ _ _ => compWeight_nonneg hp he γ)) ?_
  rw [sum_image (choice_inj hd Q ε h p x w hx r).injOn]
  apply le_of_eq
  refine sum_congr rfl fun f _ => ?_
  exact prod_image (f := nodeWeight partW edgeW) (mkNode_injective hd Q ε h p x w hx r f).injOn

include hx in
theorem sum_le_comp (j : Ω₀) (hq : W2.PureReq L₀ p x ((D₀).get j.1))
    (s : Finset (CanonComp d x.t))
    (hs : s ⊆ allReqComps hd Q ε h p x w η)
    (hc : ∀ γ ∈ s, (((D₀).get j.1).map (canonPart L₀ p)).toFinset = γ.image Prod.fst)
    (partW : CanonPart d x.t → ℝ) (edgeW : P7.Entry d → CanonPart d x.t → ℝ)
    (hp : ∀ u, 0 ≤ partW u) (he : ∀ e v, 0 ≤ edgeW e v) :
    let r : PlacedReq hd Q ε h p x w :=
      ⟨P16K.P1.ePl hd Q ε h p x w hx j.1, by rw [P16K.P1.ePl_spec]; exact hq⟩
    ∑ γ ∈ s, compWeight partW edgeW γ ≤
      ∑ f ∈ validChoices hd Q ε h p x w η r,
        ∏ i, nodeWeight partW edgeW (mkNode hd Q ε h p x w r f i) := by
  intro r
  refine sum_le hd Q ε h p x w hx r η s hs ?_ partW edgeW hp he
  intro γ hγ
  dsimp only [r]
  rw [P16K.P1.ePl_spec]
  exact hc γ hγ

end Component
end CritFPTAS.CA1V2J.P16.P16K3.ReqRep
end
