import CritFPTAS.CA1V2_P22_Reports

/-!
# CA-1 v2, P22. Reading the physical contour of a record

A successful call to D11.frame gives exactly the requested addresses to
D10.asks. Vertices on the connecting walk and the binary return steps
contribute no additional addresses. This statement is needed for the
actual path to be one of the realizing rows in the private dictionary.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P22.Contour
open AH ReadoutAsm CA2 Finset D10 D5
set_option maxHeartbeats 500000
set_option maxRecDepth 4096
variable {d : ℕ} (p : Par) (x : Instc d) (u : x.V)

private theorem bit (b : Bool) (s : Code d) :
    takeBit x u (bounce x u b ++ s) = some (b,s) := by
  have h : (bounce x u b ++ s).head? = some (bitPort b) := by
    simp only [bounce]
    split <;> rfl
  have e : ((bitPort (d := d) b).val == 1) = b := by cases b <;> rfl
  simp [takeBit,h,e,guard]

private theorem len (n : ℕ) (s : Code d) (k : ℕ) (hk : n < k) :
    takeLength x u k ((tally n).flatMap (bounce x u) ++ s) = some (n,s) := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ k => simp [tally,takeLength,bit]
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      have he : tally (n+1) = true :: tally n := by
        simp [tally,List.replicate_succ]
      rw [he,List.flatMap_cons,List.append_assoc]
      simp [takeLength,bit,ih k (by omega)]

private theorem bits (t : Bits) (s : Code d) :
    takeBits x u t.length (t.flatMap (bounce x u) ++ s) = some (t,s) := by
  induction t with
  | nil => rfl
  | cons b t ih =>
    rw [List.flatMap_cons,List.append_assoc]
    simp [takeBits,bit,ih]

private theorem bounce_len (t : Bits) : t.length ≤ (t.flatMap (bounce x u)).length := by
  induction t with
  | nil => simp
  | cons b t ih =>
    have h : 0 < (bounce x u b).length := by simp only [bounce]; split <;> simp
    rw [List.length_cons,List.flatMap_cons,List.length_append]
    omega

theorem unframe_contour (data : Bits) (s : Code d) :
    unframe x u (contour x u data s) = some (data,s) := by
  have he : [true,true,true] ++ tally data.length = tally (data.length+3) := by
    simp [tally,List.replicate_succ]
  have ht : data.length+3 < ((tally (data.length+3)).flatMap (bounce x u) ++
      (data.flatMap (bounce x u) ++ s)).length := by
    have h := bounce_len x u (tally (data.length+3))
    rw [show (tally (data.length+3)).length = data.length+3+1 by simp [tally]] at h
    rw [List.length_append]
    omega
  rw [unframe,contour,he,List.flatMap_append,List.append_assoc,len _ _ _ _ _ ht]
  simp [guard,bits]

private theorem unary (n : ℕ) (s : Bits) :
    ((tally n ++ s).takeWhile id).length = n ∧ (tally n ++ s).drop (n+1) = s := by
  induction n with
  | zero => simp [tally]
  | succ n ih =>
    rw [show tally (n+1) = true :: tally n by simp [tally,List.replicate_succ]]
    simp [ih]

private theorem entry (e : Kind × Bits) (r : Bits) :
    takeEntry ((entryBits e ++ r).tail) = some (e,r) := by
  obtain ⟨k,t⟩ := e
  have h : t.length < (tally t.length ++ (t ++ r)).length := by simp [tally]
  have hl : t.length ≤ (t ++ r).length := by simp
  obtain ⟨ha,hb⟩ := unary t.length (t ++ r)
  cases k <;> simp only [entryBits,takeEntry,List.append_assoc,List.cons_append,
    List.nil_append,List.tail_cons,Option.bind_eq_bind,Option.bind_some,ha,hb,guard,h,hl,
    and_self,if_true,List.take_left,List.drop_left] <;> rfl

private theorem entries_inv (es : List (Kind × Bits)) (r : Bits) (k : ℕ)
    (h : es.length ≤ k) :
    takeEntries k (es.flatMap entryBits ++ false::r) = some (es,r) := by
  induction es generalizing k with
  | nil => cases k <;> rfl
  | cons e es ih =>
    cases k with
    | zero => simp at h
    | succ k =>
      have ht := entry e (es.flatMap entryBits ++ false::r)
      have hn := ih k (by simpa using h)
      rw [List.flatMap_cons,List.append_assoc]
      rw [entryBits] at ht
      simp only [List.cons_append,List.tail_cons] at ht
      rw [entryBits,List.cons_append,takeEntries]
      simp only [ht,Option.bind_eq_bind,Option.bind_some,hn]
      rfl

private theorem sections_inv (vs : List x.V) (f : x.V → Section) (r : Bits) :
    sections x vs (vs.flatMap (sectionBits ∘ f) ++ r) =
      some (vs.map fun v => (v,f v),r) := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    have h : ∀ es : List (Kind × Bits), es.length ≤ (es.flatMap entryBits).length := by
      intro es
      induction es with
      | nil => simp
      | cons e es he =>
        simp only [List.length_cons,List.flatMap_cons,List.length_append,entryBits]
        omega
    have ha := h (f v).names
    let s := vs.flatMap (sectionBits ∘ f) ++ r
    have hb : (f v).names.length ≤ ((f v).names.flatMap entryBits ++ false::s).length := by
      rw [List.length_append]
      omega
    simp only [List.flatMap_cons,Function.comp_apply,sectionBits,List.cons_append,
      List.append_assoc,List.nil_append,sections]
    rw [entries_inv _ _ _ hb]
    simp only [Option.bind_eq_bind,Option.bind_some,ih,List.map_cons]
    rfl

private theorem decode_bit (hd : 2 ≤ d) (b : Bool) (s : Code d) :
    AH.decodeFrom x.P u u s ⊆ AH.decodeFrom x.P u u (bounce x u b ++ s) := by
  have hk : (bitPort (d := d) b).val ≠ d+1 := by
    cases b <;> simp [bitPort]; omega
  simp only [bounce]
  cases he : AH.portNbr x.P u (bitPort (d := d) b).val with
  | none => simp [AH.decodeFrom,hk,he]
  | some y =>
    have hy : y ∈ (x.P.GS.neighborFinset u).toList := List.mem_iff_getElem?.mpr ⟨_,he⟩
    have hu : u ∈ (x.P.GS.neighborFinset y).toList := by
      rw [mem_toList,SimpleGraph.mem_neighborFinset] at hy ⊢
      exact hy.symm
    have hl := List.idxOf_lt_length_iff.mpr hu
    rw [length_toList,SimpleGraph.card_neighborFinset_eq_degree] at hl
    have hlt : D5.port x y u < d+1 := hl.trans_le (x.P.GS_degree_le y)
    have hr : AH.portNbr x.P y (D5.port x y u) = some u := List.getElem?_idxOf hu
    simp only [List.cons_append,List.nil_append,AH.decodeFrom,hk,if_false,he,
      Nat.mod_eq_of_lt hlt,ne_of_lt hlt,hr]
    intro z hz
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz)

private theorem walk_sub (hd : 2 ≤ d) (t : Bits) (s : Code d) :
    AH.decode x.P u s ⊆ AH.decode x.P u (contour x u t s) := by
  have h : ∀ bs : Bits, AH.decodeFrom x.P u u s ⊆
      AH.decodeFrom x.P u u (bs.flatMap (bounce x u) ++ s) := by
    intro bs
    induction bs with
    | nil => exact List.Subset.refl _
    | cons b bs ih =>
      rw [List.flatMap_cons,List.append_assoc]
      exact List.Subset.trans ih (decode_bit x u hd b _)
  exact List.cons_subset_cons _ (h _)

def plate (U V : Finset x.V) (l : D11.Names x) (v : x.V) : D10.Section :=
  ⟨decide (v ∈ U),decide (v ∈ V),((l.filter fun z => z.1 == v).map Prod.snd)⟩

/-- The walk and the typed sections are recovered separately. -/
theorem frame_header {U V : Finset x.V} {l : D11.Names x}
    {tail : Bits} {data : x.V → Bits} {s : Code d}
    (h : D11.frame p x u U V l tail data = some s) :
    ∃ w, D11.planWalk p x u (U ∪ V ∪ (l.map Prod.fst).toFinset) = some w ∧
      let vs := (AH.decode x.P u w).dedup
      D10.header x u s = some (vs.map fun v => (v,plate x U V l v),tail ++ vs.flatMap data) ∧
      s = contour x u (vs.flatMap (sectionBits ∘ plate x U V l) ++
        (tail ++ vs.flatMap data)) w := by
  unfold D11.frame at h
  obtain ⟨w,hw,he⟩ := Option.bind_eq_some_iff.mp h
  refine ⟨w,hw,?_⟩
  let vs := (AH.decode x.P u w).dedup
  have hc : contour x u (vs.flatMap (sectionBits ∘ plate x U V l) ++
      (tail ++ vs.flatMap data)) w = s := by
    rw [← List.append_assoc]
    exact Option.some.inj he
  refine ⟨?_,hc.symm⟩
  rw [← hc,D10.header,unframe_contour]
  exact sections_inv x vs _ _

theorem frame_asks (hd : 2 ≤ d) {U V : Finset x.V} {l : D11.Names x}
    {tail : Bits} {data : x.V → Bits} {s : Code d}
    (h : D11.frame p x u U V l tail data = some s) :
    asks x u s = insert u U := by
  obtain ⟨w,hw,hh,hs⟩ := frame_header p x u h
  have hu : U ⊆ (AH.decode x.P u w).toFinset := by
    unfold D11.planWalk at hw
    exact (subset_union_left (s₁ := U) (s₂ := V)).trans (subset_union_left.trans
      (of_decide_eq_true (List.mem_filter.mp (List.argmin_mem hw)).2).2.1)
  rw [asks,hh]
  ext v
  simp only [mem_inter,List.mem_toFinset,mem_insert,List.mem_map,List.mem_filter]
  constructor
  · rintro ⟨_,h|⟨e,⟨⟨z,_,rfl⟩,hz⟩,rfl⟩⟩
    · exact Or.inl h
    · exact Or.inr (of_decide_eq_true hz)
  · rintro (rfl|hv)
    · exact ⟨List.mem_cons_self,Or.inl rfl⟩
    have hm := List.mem_toFinset.mp (hu hv)
    rw [hs]
    exact ⟨walk_sub x u hd _ _ hm,Or.inr ⟨_,⟨⟨v,List.mem_dedup.mpr hm,rfl⟩,
      decide_eq_true hv⟩,rfl⟩⟩

variable (L : Plan d) (w : Word d x.t)
open D11

private theorem first_sub (i n : ℕ) (U : Finset x.V) :
    (firstClaim x w i n U).positive ⊆ path x w := by
  intro v hv
  change v ∈ (firstPresent x w U) at hv
  rw [firstPresent,Option.mem_toFinset] at hv
  have h := List.mem_of_mem_head? hv
  rw [List.mem_mergeSort,mem_toList] at h
  exact (mem_inter.mp h).2

private theorem cap_sub (i n : ℕ) (a : Claim x.V) (ha : a ∈ capClaims x w i n) :
    a.positive ⊆ path x w := by
  simp only [capClaims,List.mem_append] at ha
  rcases ha with ha|ha
  · split at ha <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    · subst a; exact first_sub x w _ _ _
    · rcases ha with rfl|rfl <;> exact first_sub x w _ _ _
  · split at ha <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    · subst a; exact empty_subset _
    · rcases ha with rfl|rfl <;> exact empty_subset _

private theorem positive_sub (c : Parts x) (F : D11.Signs L p x) (a : Claim x.V)
    (ha : a ∈ claims L p x w c F) : a.positive ⊆ path x w := by
  rcases List.mem_append.mp ha with h|h
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    exact inter_subset_right
  obtain ⟨I,_,h⟩ := List.mem_flatMap.mp h
  obtain ⟨q,_,h⟩ := List.mem_flatMap.mp h
  rcases List.mem_append.mp h with h|h
  · split at h
    · contradiction
    · exact cap_sub x w _ _ a h
  · unfold changeClaims at h
    split at h
    · obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
      exact first_sub x w _ _ _
    · contradiction

private theorem band_le (i n j : ℕ) (hj : j ∈ band x.t i n) : j ≤ x.t :=
  (mem_Icc.mp hj).2.trans (min_le_left _ _)

theorem required_sub (c : Parts x) (F : D11.Signs L p x) :
    D11.required L p x w c F ⊆ path x w := by
  intro v hv
  rcases mem_union.mp hv with h|h
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    refine mem_image.mpr ⟨i,mem_range.mpr (Nat.lt_succ_of_le ?_),rfl⟩
    rcases mem_union.mp hi with h|h
    · rcases mem_union.mp h with h|h
      · obtain ⟨j,_,hj⟩ := mem_biUnion.mp h
        exact band_le x _ _ i hj
      · obtain ⟨a,_,ha⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp h)
        exact band_le x _ _ i (mem_toList.mp ha)
    · obtain ⟨I,_,hi⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp h)
      obtain ⟨r,_,hr⟩ := List.mem_flatMap.mp hi
      exact band_le x _ _ i (mem_toList.mp hr)
  · obtain ⟨a,ha,hv⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp h)
    exact positive_sub p x L w c F a ha (mem_toList.mp hv)

theorem issuer_mem (hw : x.P.live w) (U : Finset x.V) (hp : U ⊆ path x w)
    (hn : U.Nonempty) : issuer x w U ≤ x.t ∧ D6.vertex x w (issuer x w U) ∈ U := by
  obtain ⟨v,hv,he⟩ := exists_mem_eq_sup U hn (atSite x w)
  obtain ⟨i,hi,rfl⟩ := mem_image.mp (hp hv)
  have ha : atSite x w (D6.vertex x w i) = i := atSite_vertex x w hw ⟨i,mem_range.mp hi⟩
  rw [issuer,he,ha]
  exact ⟨Nat.le_of_lt_succ (mem_range.mp hi),hv⟩

open SC.Phi AH.N

theorem record_data (r : Record L p x) (hr : r ∈ records L p x w) :
    r.parts ∈ recorded L p x w ∧ r.neg ∈ subsets L p x w r.parts ∧
      connected (footprints L p x w r.parts r.neg) := by
  classical
  obtain ⟨c,hc,hr⟩ := List.mem_flatMap.mp hr
  obtain ⟨a,ha,hr⟩ := List.mem_filterMap.mp hr
  split at hr
  · cases hr
    exact ⟨hc,mem_toList.mp ha,by assumption⟩
  · contradiction

theorem core_mem (c : Parts x) (F : D11.Signs L p x) (i : ℕ) (hi : i ≤ x.t)
    (hc : i ∈ core L p x w c F) :
    D6.vertex x w i ∈ D11.required L p x w c F := by
  refine mem_union_left _ (mem_image.mpr ⟨i,mem_union_left _ (mem_union_left _
    (mem_biUnion.mpr ⟨i,hc,?_⟩)),rfl⟩)
  exact mem_Icc.mpr ⟨Nat.sub_le _ _,le_min hi (Nat.le_add_right _ _)⟩

theorem sign_core (hw : x.P.live w) (c : Parts x) (F : D11.Signs L p x)
    (hs : F ∈ subsets L p x w c) (a : D7.SignAddr L p x) (ha : a ∈ F) :
    ∃ i ≤ x.t, i ∈ D11.pad x w a.val := by
  classical
  have hmem := mem_powerset.mp (mem_filter.mp hs).1 ha
  obtain ⟨n,_,he⟩ := mem_image.mp (mem_filter.mp hmem).2
  let i := procTime (iv L p x n)
  refine ⟨i,Nat.le_of_lt_succ i.isLt,?_⟩
  rw [← he]
  change i.val ∈ D11.pad x w (D9.address L p x w n).val
  rw [address_pad L p x w hw n]
  exact rd5_mean_procTime_mem _

theorem part_core (hg : 1 ≤ L.block.g) (c : Parts x)
    (hc : c ∈ recorded L p x w) (I : Part d x.t) (hI : I ∈ c) :
    I.recd.base.last ≤ x.t ∧ I.recd.base.last ∈ D11.raw L x I := by
  classical
  have hcomp := of_decide_eq_true (List.mem_filter.mp (List.mem_filter.mp hc).1).2
  have hf := ((hcomp.resolve_left (List.ne_nil_of_mem hI)).2.1 I hI).1
  have ht := hf.last_le hg
  refine ⟨ht,mem_union_right _ (mem_inter.mpr
    ⟨mem_union_left _ (mem_union_left _ (mem_union_left _ ?_)),
      mem_range.mpr (Nat.lt_succ_of_le ht)⟩)⟩
  simp only [IRec.pad,padIv,mem_Icc,ell0]
  have := hf.2.2.1
  change _ ∧ I.recd.base.last ≤ I.recd.base.last + L.block.g - 1
  omega

theorem record_core (hg : 1 ≤ L.block.g) (hw : x.P.live w)
    (r : Record L p x) (hr : r ∈ records L p x w) :
    ∃ i ≤ x.t, i ∈ core L p x w r.parts r.neg := by
  classical
  obtain ⟨hc,hs,hconn⟩ := record_data p x L w r hr
  by_cases h : r.parts = []
  · have hn : r.neg.Nonempty := by
      by_contra he
      have ht := hconn.1
      simp [footprints,h,not_nonempty_iff_eq_empty.mp he] at ht
    obtain ⟨a,ha⟩ := hn
    obtain ⟨i,ht,hi⟩ := sign_core p x L w hw _ _ hs a ha
    exact ⟨i,ht,mem_union_right _ (mem_biUnion.mpr ⟨a,ha,hi⟩)⟩
  · obtain ⟨I,hI⟩ := List.exists_mem_of_ne_nil _ h
    obtain ⟨ht,hm⟩ := part_core p x L w hg _ hc I hI
    exact ⟨I.recd.base.last,ht,
      mem_union_left _ (List.mem_toFinset.mpr (List.mem_flatMap.mpr
        ⟨I,hI,mem_toList.mpr hm⟩))⟩

theorem record_nonempty (hg : 1 ≤ L.block.g) (hw : x.P.live w)
    (r : Record L p x) (hr : r ∈ records L p x w) :
    (D11.required L p x w r.parts r.neg).Nonempty := by
  obtain ⟨i,hi,hm⟩ := record_core p x L w hg hw r hr
  exact ⟨_,core_mem p x L w r.parts r.neg i hi hm⟩

/-- On the actual path, a nonempty record with a code appears at its
issuer in every replay whose string includes that code as a piece. -/
theorem record_mem (hd : 2 ≤ d) (hg : 1 ≤ L.block.g) (hw : x.P.live w) (s t : Code d) (ht : t ∈ pieces s)
    (r : Record L p x) (hr : r ∈ records L p x w)
    (hc : recordCode L p x w r = some t) :
    ∃ hi : issuer x w (D11.required L p x w r.parts r.neg) ≤ x.t,
      r ∈ matching L p x w (Reports.snap x w _ hi s) t := by
  have hp := required_sub p x L w r.parts r.neg
  obtain ⟨hi,hu⟩ := issuer_mem x w hw _ hp (record_nonempty p x L w hg hw r hr)
  refine ⟨hi,Reports.matching_self p x w L hw _ hi s t ht r hr hc rfl ?_ hp⟩
  unfold recordCode at hc
  exact (frame_asks p x _ hd hc).trans (insert_eq_of_mem hu)

/-- A coded record supplies a nonempty row to the actual lookup. The
first match has the same required set and the same positives, even if
the selected word differs from the actual word. -/
theorem lookup_row {m : ℕ} (Q : Quadrature d m) (hd : 2 ≤ d) (hg : 1 ≤ L.block.g)
    (hw : x.P.live w) (s t : Code d) (ht : t ∈ pieces s)
    (r : Record L p x) (hr : r ∈ records L p x w)
    (hc : recordCode L p x w r = some t) (y : Trace.Base L p x) (f : Priorities x m) :
    let U := D11.required L p x w r.parts r.neg
    ∃ (hi : issuer x w U ≤ x.t) (v : Word d x.t),
      let g := Reports.snap x w _ hi s
      let rs := matching L p x v g t
      x.P.live v ∧ rs ≠ [] ∧
      Trace.lookup Q L p x y f g t = rs.flatMap (Trace.designate Q L p x v y f) ∧
      ∀ a ∈ rs, a ∈ records L p x v ∧ D11.required L p x v a.parts a.neg = U ∧
        seen x g t ⊆ known x v g.clock ∧ recordCode L p x v a = some t := by
  classical
  obtain ⟨hi,hm⟩ := record_mem p x L w hd hg hw s t ht r hr hc
  let g := Reports.snap x w _ hi s
  let rows := (liveWords x).map fun v => (v,matching L p x v g t)
  have hw' : w ∈ liveWords x := mem_toList.mpr (mem_filter.mpr ⟨mem_univ _,hw⟩)
  cases he : rows.find? (fun z => !z.2.isEmpty) with
  | none =>
    have h := List.find?_eq_none.mp he _ (List.mem_map.mpr ⟨w,hw',rfl⟩)
    have h0 : matching L p x w g t = [] := by simpa using h
    exact (List.ne_nil_of_mem hm h0).elim
  | some z =>
    have hn := List.find?_some he
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some he)
    refine ⟨hi,v,(mem_filter.mp (mem_toList.mp hv)).2,by simpa [g] using hn,?_,?_⟩
    · unfold rows g at he
      simp only [Trace.lookup,he]
    · intro a ha
      obtain ⟨ha,hz⟩ := List.mem_filter.mp ha
      obtain ⟨_,_,heq,hsub,hcode⟩ := of_decide_eq_true hz
      have heq' := (of_decide_eq_true (List.mem_filter.mp hm).2).2.2.1
      exact ⟨ha,heq.symm.trans heq',hsub,hcode⟩

end CritFPTAS.CA1V2J.P22.Contour
end
