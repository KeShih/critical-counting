import CritFPTAS.CA1V2_P22_Remote
import CritFPTAS.CA1V2_P17
import CritFPTAS.LinOracleTBasic

/-!
# CA-1 v2, P22. Occurrence lists and compatible dictionary rows

Group the actual list by its clock and code, keeping the list inside each
fibre. A compatible row has the same departure labels on the required
vertices. The comparison below uses local indices in each word separately.
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P22.Dictionary
open AH ReadoutAsm CA2 Finset D10 D11
set_option maxHeartbeats 600000
set_option maxRecDepth 4096

variable {d m : ℕ} (L : Plan d) (p : Par) (x : Instc d) (w v : Word d x.t)

def serial (r : Record L p x) : ℕ × Option (Code d) :=
  (issuer x w (D11.required L p x w r.parts r.neg),recordCode L p x w r)

def fibre (k : ℕ × Option (Code d)) : List (Record L p x) :=
  (records L p x w).filter fun r => decide (serial L p x w r = k)

theorem sum_fibres {M : Type*} [AddCommMonoid M] (f : Record L p x → M) :
    ((records L p x w).map f).sum =
      ∑ k ∈ ((records L p x w).map (serial L p x w)).toFinset,
        ((fibre L p x w k).map f).sum :=
  LOT.list_sum_fiberwise _ _ _

theorem matching_fibre (hd : 2 ≤ d) (hg : 1 ≤ L.block.g) (hw : x.P.live w)
    (n : ℕ) (hn : n ≤ x.t) (s t : Code d) (ht : t ∈ pieces s) :
    matching L p x w (Reports.snap x w n hn s) t = fibre L p x w (n,some t) := by
  classical
  apply List.filter_congr
  intro r hr
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,serial,Prod.mk.injEq]
  constructor
  · intro h
    exact ⟨h.1,h.2.2.2.2⟩
  · rintro ⟨hi,hc⟩
    have hp := Contour.required_sub p x L w r.parts r.neg
    have hu := (Contour.issuer_mem x w hw _ hp
      (Contour.record_nonempty p x L w hg hw r hr)).2
    rw [hi] at hu
    have ha := Contour.frame_asks p x _ hd hc
    rw [hi] at ha
    have hm := Reports.matching_self p x w L hw n hn s t ht r hr hc hi
      (ha.trans (insert_eq_of_mem hu)) hp
    exact of_decide_eq_true (List.mem_filter.mp hm).2

/-- The labels on a set of physical vertices transport to the second
word. This relation does not require the global clocks to agree. -/
def Agrees (U : Finset x.V) : Prop :=
  ∀ i ≤ x.t, D6.vertex x v i ∈ U →
    ∃ j ≤ x.t, Reports.raw x v i = Reports.raw x w j

theorem agrees_of_match (hw : x.P.live w) (hv : x.P.live v)
    (n : ℕ) (hn : n ≤ x.t) (s t : Code d) (ht : t ∈ pieces s)
    (r : Record L p x) (hr : r ∈ matching L p x v (Reports.snap x w n hn s) t) :
    Agrees x w v (D11.required L p x v r.parts r.neg) := by
  classical
  obtain ⟨_,_,he,hs,_⟩ := of_decide_eq_true (List.mem_filter.mp hr).2
  intro i hi hu
  obtain ⟨a,ha,ha'⟩ := mem_image.mp (he.symm ▸ hu :
    D6.vertex x v i ∈ (seen x (Reports.snap x w n hn s) t).image Prod.fst)
  obtain ⟨k,hk,hk'⟩ := mem_image.mp (hs ha)
  obtain ⟨j,hj,hj'⟩ := mem_image.mp (Reports.seen_sub x w hw n hn s t ht ha)
  have hk0 : k ≤ n := Nat.le_of_lt_succ (mem_range.mp hk)
  have hk1 : Reports.raw x v k = a := hk'
  have hj1 : Reports.raw x w j = a := hj'
  have heq := Reports.simple x v hv k i (hk0.trans hn) hi
    ((congrArg Prod.fst hk1).trans ha')
  subst k
  exact ⟨j,(Nat.le_of_lt_succ (mem_range.mp hj)).trans hn,hk1.trans hj1.symm⟩

theorem raw_at {U : Finset x.V} (hw : x.P.live w) (h : Agrees x w v U)
    {i j : ℕ} (hi : i ≤ x.t) (hj : j ≤ x.t) (hu : D6.vertex x v i ∈ U)
    (he : D6.vertex x v i = D6.vertex x w j) :
    Reports.raw x v i = Reports.raw x w j := by
  obtain ⟨k,hk,hk'⟩ := h i hi hu
  have e := Reports.simple x w hw k j hk hj ((congrArg Prod.fst hk').symm.trans he)
  exact e ▸ hk'

theorem key_of_raw (hw : x.P.live w) (hv : x.P.live v) {i j : ℕ}
    (hi : i < x.t) (he : Reports.raw x v i = Reports.raw x w j) :
    ∃ h : j < x.t, depKey x.P v (Fin.rev ⟨i,hi⟩) = depKey x.P w (Fin.rev ⟨j,h⟩) := by
  by_cases hj' : j < x.t
  · refine ⟨hj',?_⟩
    rw [Reports.key x w hw,Reports.key x v hv,Fin.rev_rev,Fin.rev_rev]
    simpa only [Reports.raw,dif_pos hi,dif_pos hj',Prod.mk.injEq,Option.some.injEq] using he
  · simp [Reports.raw,hi,hj'] at he

theorem byKey_depKey (hw : x.P.live w) (ρ : Fin x.t → Fin m) (j i : Fin x.t) :
    byKey x w ρ j (depKey x.P w i) = ρ i := by
  unfold byKey
  cases he : (List.finRange x.t).find? (fun a => depKey x.P w a == depKey x.P w i) with
  | none =>
    have hh := List.find?_eq_none.mp he i (List.mem_finRange i)
    simp at hh
  | some a =>
    have he' := List.find?_some he
    have eq : a = i := depKey_injective x.P hw (eq_of_beq he')
    subst a
    rfl


theorem priority (hw : x.P.live w) (hv : x.P.live v) {U : Finset x.V}
    (h : Agrees x w v U) (ρ : Fin x.t → Fin m) (j i : Fin x.t)
    (hu : (depKey x.P v i).1 ∈ U) :
    ∃ k : Fin x.t, depKey x.P v i = depKey x.P w k ∧
      byKey x w ρ j (depKey x.P v i) = ρ k := by
  rw [Reports.key x v hv] at hu
  obtain ⟨k,_,he⟩ := h _ i.rev.isLt.le hu
  obtain ⟨hk,hk'⟩ := key_of_raw x w v hw hv i.rev.isLt he
  rw [Fin.rev_rev] at hk'
  exact ⟨_,hk',hk'.symm ▸ byKey_depKey x w hw ρ j (Fin.rev ⟨k,hk⟩)⟩

section Translation
variable {U : Finset x.V} (hw : x.P.live w) (hv : x.P.live v) (h : Agrees x w v U)
  {i j R : ℕ} (hi : i ≤ x.t) (hj : j ≤ x.t)
  (hu : sites x v (band x.t i R) ⊆ U) (he : D6.vertex x v i = D6.vertex x w j)

theorem left_edge {a b : ℕ} (e : Reports.raw x v a = Reports.raw x w b) :
    a = 0 ↔ b = 0 := by
  have ep : D6.previous x v a = D6.previous x w b := congrArg (fun r => r.2.1) e
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;>
    simp [D6.previous,ha,hb] at ep ⊢

theorem right_edge {a b : ℕ} (e : Reports.raw x v a = Reports.raw x w b) :
    a < x.t ↔ b < x.t := by
  have ep := congrArg (fun r => r.2.2) e
  by_cases ha : a < x.t <;> by_cases hb : b < x.t <;>
    simp [Reports.raw,ha,hb] at ep ⊢

include hw h hi hj hu he in
theorem backward (k : ℕ) (hk : k ≤ R) :
    Reports.raw x v (i-k) = Reports.raw x w (j-k) := by
  induction k with
  | zero =>
    simp only [Nat.sub_zero]
    exact raw_at x w v hw h hi hj (hu (mem_image.mpr
      ⟨i,mem_Icc.mpr (by omega),rfl⟩)) he
  | succ k ih =>
    have e := ih (by omega)
    have ep : D6.previous x v (i-k) = D6.previous x w (j-k) :=
      congrArg (fun r => r.2.1) e
    have h0 := left_edge x w v e
    by_cases ha : i-k = 0
    · rwa [show i-(k+1) = i-k by omega,show j-(k+1) = j-k by omega]
    · simp only [D6.previous,if_neg ha,if_neg (mt h0.mpr ha),Option.some.injEq,
        Nat.sub_sub] at ep
      exact raw_at x w v hw h (by omega) (by omega)
        (hu (mem_image.mpr ⟨_,mem_Icc.mpr (by omega),rfl⟩)) ep

include hw hv h hi hj hu he in
theorem forward (k : ℕ) (hk : k ≤ R) :
    Reports.raw x v (min x.t (i+k)) = Reports.raw x w (min x.t (j+k)) := by
  induction k with
  | zero =>
    simp only [Nat.add_zero,min_eq_right hi,min_eq_right hj]
    exact raw_at x w v hw h hi hj (hu (mem_image.mpr
      ⟨i,mem_Icc.mpr (by omega),rfl⟩)) he
  | succ k ih =>
    have e := ih (by omega)
    have h0 := right_edge x w v e
    by_cases ha : i+k < x.t
    · have hb : j+k < x.t := by omega
      rw [min_eq_right ha.le,min_eq_right hb.le] at e
      simp only [Reports.raw,dif_pos ha,dif_pos hb,Prod.mk.injEq,Option.some.injEq] at e
      have hstep := Remote.target x v hv _ ha
      rw [e.1,e.2.1,e.2.2,Remote.target x w hw _ hb] at hstep
      rw [min_eq_right (show i+(k+1) ≤ x.t by omega),
        min_eq_right (show j+(k+1) ≤ x.t by omega)]
      exact raw_at x w v hw h (by omega) (by omega)
        (hu (mem_image.mpr ⟨_,mem_Icc.mpr (by omega),rfl⟩)) (Option.some.inj hstep.symm)
    · rwa [show min x.t (i+(k+1)) = min x.t (i+k) by omega,
        show min x.t (j+(k+1)) = min x.t (j+k) by omega]


include hw h hi hj hu he in
theorem before_len : min i R = min j R := by
  have el := left_edge x w v (backward x w v hw h hi hj hu he (min i R) (by omega))
  have er := left_edge x w v (backward x w v hw h hi hj hu he (min j R) (by omega))
  omega

include hw hv h hi hj hu he in
theorem after_len : min (x.t+1-i) (R+1) = min (x.t+1-j) (R+1) := by
  have el := right_edge x w v (forward x w v hw hv h hi hj hu he (min (x.t-i) R) (by omega))
  have er := right_edge x w v (forward x w v hw hv h hi hj hu he (min (x.t-j) R) (by omega))
  omega

include hw h hi hj hu he in
theorem before (a : Probe x.V) :
    windowValues x v a (i-R) (min i R) = windowValues x w a (j-R) (min j R) := by
  have hl := before_len x w v hw h hi hj hu he
  simp only [windowValues,List.range'_eq_map_range,List.map_map,Function.comp_def,← hl]
  apply List.map_congr_left
  intro k hk
  have hk' := List.mem_range.mp hk
  have e := backward x w v hw h hi hj hu he (min i R-k) (by omega)
  rw [show i-(min i R-k) = i-R+k by omega,show j-(min i R-k) = j-R+k by omega] at e
  exact congrArg a.u (congrArg Prod.fst e)

include hw hv h hi hj hu he in
theorem after (a : Probe x.V) :
    windowValues x v a i (min (x.t+1-i) (R+1)) =
      windowValues x w a j (min (x.t+1-j) (R+1)) := by
  have hl := after_len x w v hw hv h hi hj hu he
  simp only [windowValues,List.range'_eq_map_range,List.map_map,Function.comp_def,← hl]
  apply List.map_congr_left
  intro k hk
  have hk' := List.mem_range.mp hk
  have e := forward x w v hw hv h hi hj hu he k (by omega)
  rw [min_eq_right (show i+k ≤ x.t by omega),min_eq_right (show j+k ≤ x.t by omega)] at e
  exact congrArg a.u (congrArg Prod.fst e)

end Translation

theorem demand_eq (hw : x.P.live w) (hv : x.P.live v)
    {U : Finset x.V} (h : Agrees x w v U) (a : Probe x.V) (want : Bool)
    (i : ℕ) (hi : i ≤ x.t) (hc : a.center = D6.vertex x v i)
    (hu : sites x v (band x.t i a.width) ⊆ U) :
    Trace.demand L p x v a want = Trace.demand L p x w a want := by
  obtain ⟨j,hj,hr⟩ := h i hi (hu (mem_image.mpr ⟨i,mem_Icc.mpr (by omega),rfl⟩))
  have he : D6.vertex x v i = D6.vertex x w j := congrArg Prod.fst hr
  have ei : atSite x v a.center = i :=
    hc.symm ▸ atSite_vertex x v hv ⟨i,Nat.lt_succ_of_le hi⟩
  have ej : atSite x w a.center = j :=
    (hc.trans he).symm ▸ atSite_vertex x w hw ⟨j,Nat.lt_succ_of_le hj⟩
  have h13 : near13 x v a = near13 x w a := by
    simp only [near13,preceding,ei,ej,before x w v hw h hi hj hu he a]
  have h14 : near14 x v a = near14 x w a := by
    simp only [near14,following,ei,ej,after x w v hw hv h hi hj hu he a]
  simp only [Trace.demand,h13,h14]

theorem full_unique (hw : x.P.live w) (hv : x.P.live v)
    (h : Agrees x w v (path x v)) : v = w := by
  have hu : sites x v (band x.t 0 x.t) ⊆ path x v := by
    apply image_mono
    intro i hi
    exact mem_range.mpr (Nat.lt_succ_of_le ((mem_Icc.mp hi).2.trans (min_le_left _ _)))
  have he : D6.vertex x v 0 = D6.vertex x w 0 := by
    simp [D6.vertex,SCB25.bareVtx_zero]
  funext j
  have e := forward x w v hw hv h (Nat.zero_le _) (Nat.zero_le _) hu he
    j.rev.val j.rev.isLt.le
  simp only [Nat.zero_add,min_eq_right j.rev.isLt.le,Reports.raw,dif_pos j.rev.isLt,
    Prod.mk.injEq,Option.some.injEq] at e
  have ee : v j.rev.rev = w j.rev.rev := e.2.2
  rwa [Fin.rev_rev] at ee

theorem short_required (hg : 1 ≤ L.block.g) (hw : x.P.live w) (hs : x.t ≤ L.block.g+2)
    (r : Record L p x) (hr : r ∈ records L p x w) :
    D11.required L p x w r.parts r.neg = path x w := by
  obtain ⟨i,hi,hm⟩ := Contour.record_core p x L w hg hw r hr
  apply Subset.antisymm (Contour.required_sub p x L w r.parts r.neg)
  intro a ha
  obtain ⟨j,hj,rfl⟩ := mem_image.mp ha
  have hj' := mem_range.mp hj
  exact mem_union_left _ (mem_image.mpr ⟨j,mem_union_left _ (mem_union_left _
    (mem_biUnion.mpr ⟨i,hm,mem_Icc.mpr (by omega)⟩)),rfl⟩)


theorem path_card (hw : x.P.live w) : (path x w).card = x.t+1 := by
  unfold path sites
  rw [card_image_of_injOn,card_range]
  intro i hi j hj
  exact Reports.simple x w hw i j (Nat.le_of_lt_succ (mem_range.mp hi))
    (Nat.le_of_lt_succ (mem_range.mp hj))

theorem full_of_actual (hw : x.P.live w) (hv : x.P.live v)
    (n : ℕ) (hn : n ≤ x.t) (s t : Code d)
    (r : Record L p x) (hr : r ∈ matching L p x v (Reports.snap x w n hn s) t)
    (hs : path x w ⊆ (seen x (Reports.snap x w n hn s) t).image Prod.fst) :
    D11.required L p x v r.parts r.neg = path x v := by
  classical
  have he := (of_decide_eq_true (List.mem_filter.mp hr).2).2.2.1
  refine eq_of_subset_of_card_le (Contour.required_sub p x L v r.parts r.neg) ?_
  rw [path_card x v hv,← path_card x w hw,← he]
  exact card_le_card hs

/-- Full observations identify the word. This applies both to short
words, where the margin covers the path, and to a long word with a
piece for which all sites have been positively reported. -/
theorem lookup_fibre (Q : Quadrature d m) (hd : 2 ≤ d) (hg : 1 ≤ L.block.g)
    (hw : x.P.live w) (n : ℕ) (hn : n ≤ x.t) (s t : Code d) (ht : t ∈ pieces s)
    (y : Trace.Base L p x) (f : Priorities x m)
    (hs : x.t ≤ L.block.g+2 ∨ path x w ⊆ (seen x (Reports.snap x w n hn s) t).image Prod.fst) :
    Trace.lookup Q L p x y f (Reports.snap x w n hn s) t =
      (fibre L p x w (n,some t)).flatMap (Trace.designate Q L p x w y f) := by
  classical
  rw [← matching_fibre L p x w hd hg hw n hn s t ht]
  let g := Reports.snap x w n hn s
  let rows := (liveWords x).map fun v => (v,matching L p x v g t)
  have hw' : w ∈ liveWords x := mem_toList.mpr (mem_filter.mpr ⟨mem_univ _,hw⟩)
  cases he : rows.find? (fun z => !z.2.isEmpty) with
  | none =>
    have h := List.find?_eq_none.mp he _ (List.mem_map.mpr ⟨w,hw',rfl⟩)
    have h0 : matching L p x w g t = [] := by simpa using h
    unfold rows g at he
    simp only [Trace.lookup,he,show matching L p x w (Reports.snap x w n hn s) t = [] from h0,
      List.flatMap_nil]
  | some z =>
    have hz := List.find?_some he
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some he)
    have hv' : x.P.live v := (mem_filter.mp (mem_toList.mp hv)).2
    have hne : matching L p x v g t ≠ [] := by simpa using hz
    obtain ⟨r,hr⟩ := List.exists_mem_of_ne_nil _ hne
    have ha := agrees_of_match L p x w v hw hv' n hn s t ht r hr
    have hfull : D11.required L p x v r.parts r.neg = path x v := by
      rcases hs with hs|hs
      · exact short_required L p x v hg hv' hs r (List.mem_filter.mp hr).1
      · exact full_of_actual L p x w v hw hv' n hn s t r hr hs
    rw [hfull] at ha
    have e := full_unique x w v hw hv' ha
    subst v
    unfold rows g at he
    simp only [Trace.lookup,he]

theorem priorities_full (hw : x.P.live w) (ρ : Fin x.t → Fin m) (j : Fin x.t)
    (a : Record L p x) (hfull : D11.required L p x w a.parts a.neg = path x w) :
    (fun i : Fin x.t => if (depKey x.P w i).1 ∈ D11.required L p x w a.parts a.neg
      then byKey x w ρ j (depKey x.P w i)
      else ⟨0,Nat.zero_lt_of_lt (byKey x w ρ j (depKey x.P w i)).isLt⟩) = ρ := by
    funext i
    have hi : (depKey x.P w i).1 ∈ path x w := by
      rw [Reports.key x w hw]
      exact mem_image.mpr ⟨i.rev.val,mem_range.mpr (by omega),rfl⟩
    rw [hfull,if_pos hi,byKey_depKey x w hw]

theorem full_value (Q : Quadrature d m) (hw : x.P.live w)
    (ρ : Fin x.t → Fin m) (j : Fin x.t) (y : Trace.Base L p x)
    (a : Record L p x) (hfull : D11.required L p x w a.parts a.neg = path x w) :
    Trace.value Q L p x w y (byKey x w ρ j) a =
      Trace.times (Trace.times (Trace.markTerm L p x w a)
        (Trace.prodExpr ((baseReads L x w a.parts).map (Trace.readTerm L p x w))))
        (Trace.pureTerm (a.parts.map (jet Q L p x w ρ (Trace.Base.fixed y))).prod) := by
  unfold Trace.value
  dsimp only
  rw [priorities_full L p x w hw ρ j a hfull]

section Headers
open D5 (Bits)

private theorem count_plate (U V : Finset x.V) (l : Names x) (z : x.V) (a : D10.Kind × Bits) :
    l.count (z,a) = (Contour.plate x U V l z).names.count a := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rcases b with ⟨b,c⟩
    by_cases hb : b = z
    · subst b
      by_cases hc : c = a <;> simp [Contour.plate,hc] at ih ⊢ <;> simp_all
    · simp [Contour.plate,hb] at ih ⊢
      exact ih

private theorem off_walk {U V : Finset x.V} {l : Names x} {u z : x.V} {s : Code d}
    (hw : planWalk p x u (U ∪ V ∪ (l.map Prod.fst).toFinset) = some s)
    (hz : z ∉ (AH.decode x.P u s).dedup) :
    Contour.plate x U V l z = ⟨false,false,[]⟩ := by
  unfold planWalk at hw
  have hp := (of_decide_eq_true (List.mem_filter.mp (List.argmin_mem hw)).2).2.1
  have hm : z ∉ U ∪ V ∪ (l.map Prod.fst).toFinset :=
    fun he => hz (List.mem_dedup.mpr (List.mem_toFinset.mp (hp he)))
  simp only [mem_union,List.mem_toFinset,List.mem_map,not_or] at hm
  have hf : (l.filter fun a => a.1 == z) = [] := by
    apply List.filter_eq_nil_iff.mpr
    exact fun a ha he => hm.2 ⟨a,ha,eq_of_beq he⟩
  simp [Contour.plate,hm.1.1,hm.1.2,hf]

/-- A common header remembers the multiset of names, including repeated
hidden reads. Neither the walks nor the original order need agree. -/
theorem frame_eq {U V U' V' : Finset x.V} {l l' : Names x} {u : x.V} {s : Code d}
    {t t' : Bits} {f f' : x.V → Bits}
    (h : D11.frame p x u U V l t f = some s) (h' : D11.frame p x u U' V' l' t' f' = some s) :
    U = U' ∧ V = V' ∧ l.Perm l' ∧ ∃ b b' : Bits, t ++ b = t' ++ b' := by
  obtain ⟨a,ha,hh,_⟩ := Contour.frame_header p x u h
  obtain ⟨a',ha',hh',_⟩ := Contour.frame_header p x u h'
  obtain ⟨e,et⟩ := Prod.mk.inj (Option.some.inj (hh.symm.trans hh'))
  have ep (z : x.V) : Contour.plate x U V l z = Contour.plate x U' V' l' z := by
    by_cases hz : z ∈ (AH.decode x.P u a).dedup
    · have hm := List.mem_map_of_mem (f := fun y => (y,Contour.plate x U V l y)) hz
      rw [e] at hm
      obtain ⟨b,_,he⟩ := List.mem_map.mp hm
      obtain ⟨rfl,he⟩ := Prod.mk.inj he
      exact he.symm
    · have hz' : z ∉ (AH.decode x.P u a').dedup := by
        intro hz'
        have hm := List.mem_map_of_mem (f := fun y => (y,Contour.plate x U' V' l' y)) hz'
        rw [← e] at hm
        obtain ⟨b,hb,he⟩ := List.mem_map.mp hm
        exact hz ((Prod.mk.inj he).1 ▸ hb)
      rw [off_walk p x ha hz,off_walk p x ha' hz']
  refine ⟨?_,?_,List.perm_iff_count.mpr ?_,_,_,et⟩
  · ext z
    have e := congrArg D10.Section.needed (ep z)
    simpa only [Contour.plate,decide_eq_decide] using e
  · ext z
    have e := congrArg D10.Section.collision (ep z)
    simpa only [Contour.plate,decide_eq_decide] using e
  · rintro ⟨z,b⟩
    rw [count_plate x U V,count_plate x U' V' l',ep z]


open D5 (tally)
-- Sign encoding cancellation as in CA1V2_P25_Frame, with the common prefix lemma.
private theorem fields_inj : Function.Injective D5.fields := by
  intro a b h
  induction a generalizing b with
  | nil => cases b <;> simp_all [D5.fields,tally]
  | cons a l ih =>
    cases b with
    | nil => simp [D5.fields,tally] at h
    | cons b r =>
      obtain ⟨e,f⟩ := tally_prefix _ _ _ _ (show tally a ++ D5.fields l = tally b ++ D5.fields r from h)
      exact congrArg₂ List.cons e (ih f)

private theorem signed_inj : Function.Injective D7.signed := by
  intro a b h
  cases a <;> cases b <;> simp only [D7.signed] at h <;> congr 1 <;> omega

private theorem disp_inv (n : ℕ) : D7.signed (D10.displacement n) = n := by
  unfold D10.displacement
  split <;> simp only [D7.signed] <;> omega

private theorem diff_len (i : ℤ) (s : Tape) : (D10.differences i s).length = s.length := by
  induction s generalizing i <;> simp [D10.differences, *]

private theorem diff_inj (i : ℤ) : Function.Injective (D10.differences i) := by
  intro a b h
  induction a generalizing b i with
  | nil => cases b <;> simp_all [D10.differences]
  | cons a l ih =>
    cases b with
    | nil => simp [D10.differences] at h
    | cons b r =>
      simp only [D10.differences,List.cons.injEq] at h
      have he := sub_left_inj.mp (signed_inj h.1)
      have hab : a = b := by simpa only [disp_inv] using congrArg D7.signed he
      subst b
      exact congrArg (List.cons a) (ih _ h.2)

private theorem signs_inj : Function.Injective D10.signBits := by
  intro a b h
  have he := fields_inj h
  have hl := congrArg List.length he
  simp only [List.length_append,diff_len,List.length_take,List.length_drop] at hl
  have hab : a.length = b.length := by omega
  rw [List.append_assoc,List.append_assoc] at he
  obtain ⟨hs,ht⟩ := List.append_inj he (by simp [hab])
  have hk : a[7]? = b[7]? := by
    exact (List.getElem?_take_of_lt (l := a) (by decide : 7 < 8)).symm.trans
      ((congrArg (fun l : List ℕ => l[7]?) hs).trans
        (List.getElem?_take_of_lt (l := b) (by decide : 7 < 8)))
  simp only [hk] at ht
  obtain ⟨h₁,h₂⟩ := List.append_inj ht (by simp [diff_len,hab])
  have hd : a.drop 8 = b.drop 8 := by
    simpa using congrArg₂ List.append (diff_inj _ h₁) (diff_inj _ h₂)
  simpa using congrArg₂ List.append hs hd

def readLabel (a : ℕ × Tape) : x.V × D10.Kind × Bits :=
  (D6.vertex x w a.1,D10.Kind.read,a.2.map (· == 1))

def namesOf (r : Record L p x) : Names x :=
  (r.neg.toList.map fun a => (a.val.1,D10.Kind.correction,D10.signBits a.val.2)) ++
  (baseReads L x w r.parts).map (readLabel x w) ++
  (demands L p x w r).map fun a => (a.1.center,D10.Kind.descriptor,spelling L p x a.1)

def tailOf (r : Record L p x) : Bits :=
  D5.fields [D8.zGrade r.parts,signCost L p x r.neg] ++ (demands L p x w r).map Prod.snd

theorem frame_of_match (g : Context x) (s : Code d) (r : Record L p x)
    (hr : r ∈ matching L p x w g s) :
    D11.frame p x g.site (D11.required L p x w r.parts r.neg) (marks L p x w r)
      (namesOf L p x w r) (tailOf L p x w r) (details x w r.parts) = some s := by
  classical
  obtain ⟨hi,hu,_,_,hc⟩ := of_decide_eq_true (List.mem_filter.mp hr).2
  rw [← hu,← hi]
  exact hc

private theorem mem_sign (r : Record L p x) (a : D7.SignAddr L p x) :
    (a.val.1,D10.Kind.correction,D10.signBits a.val.2) ∈ namesOf L p x w r ↔ a ∈ r.neg := by
  simp only [namesOf,readLabel,List.mem_append,List.mem_map,Prod.mk.injEq,mem_toList,
    reduceCtorEq,and_false,false_and,exists_false,or_false,true_and]
  constructor
  · rintro ⟨b,hb,h1,h2⟩
    have he : b = a := Subtype.ext (Prod.ext h1 (signs_inj h2))
    rwa [← he]
  · exact fun ha => ⟨a,ha,rfl,rfl⟩

theorem signs_of_names (r q : Record L p x) (e : (namesOf L p x w r).Perm (namesOf L p x v q)) :
    r.neg = q.neg := by
  ext a
  rw [← mem_sign L p x w r a,← mem_sign L p x v q a]
  exact e.mem_iff

private theorem reads_only (r : Record L p x) :
    ((namesOf L p x w r).filter fun a => decide (a.2.1 = D10.Kind.read)) =
      (baseReads L x w r.parts).map (readLabel x w) := by
  simp [namesOf,List.filter_map,Function.comp_def,readLabel]

theorem reads_of_names (r q : Record L p x) (e : (namesOf L p x w r).Perm (namesOf L p x v q)) :
    ((baseReads L x w r.parts).map (readLabel x w)).Perm
      ((baseReads L x v q.parts).map (readLabel x v)) := by
  rw [← reads_only L p x w r,← reads_only L p x v q]
  exact e.filter _

private theorem tail_prefix (r q : Record L p x) (a b : Bits)
    (e : tailOf L p x w r ++ a = tailOf L p x v q ++ b) :
    D8.zGrade r.parts = D8.zGrade q.parts ∧ signCost L p x r.neg = signCost L p x q.neg ∧
      (demands L p x w r).map Prod.snd ++ a = (demands L p x v q).map Prod.snd ++ b := by
  simp only [tailOf,D5.fields,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] at e
  obtain ⟨hg,h⟩ := tally_prefix _ _ _ _ e
  exact ⟨hg,tally_prefix _ _ _ _ h⟩


def asked (r : Record L p x) : Finset (Probe x.V) :=
  ((claims L p x w r.parts r.neg).map Claim.test).toFinset.filter fun a => a.bad.Nonempty

private theorem demand_fst (r : Record L p x) :
    (demands L p x w r).map Prod.fst = (asked L p x w r).toList := by
  simp [demands,asked,Function.comp_def]

theorem mem_asked (r : Record L p x) (a : Probe x.V) :
    a ∈ asked L p x w r ↔ ∃ b, (a,b) ∈ demands L p x w r := by
  rw [← mem_toList,← demand_fst]
  simp

private theorem mem_descriptor (hw : x.P.live w) (r : Record L p x)
    (hr : r ∈ records L p x w) (a : Probe x.V) (ha : a ∈ probes L p x) :
    (a.center,D10.Kind.descriptor,spelling L p x a) ∈ namesOf L p x w r ↔
      a ∈ asked L p x w r := by
  simp only [namesOf,readLabel,List.mem_append,List.mem_map,Prod.mk.injEq,
    reduceCtorEq,and_false,false_and,exists_false,false_or,true_and]
  rw [mem_asked]
  constructor
  · rintro ⟨⟨u,b⟩,hu,he,hf⟩
    have hp := (demand_probe L p x w hw r hr hu).1
    have e : u = a := spelling_injective L p x hp ha he hf
    exact ⟨b,e ▸ hu⟩
  · rintro ⟨b,hb⟩
    exact ⟨(a,b),hb,rfl,rfl⟩

theorem asked_of_names (hw : x.P.live w) (hv : x.P.live v)
    (r q : Record L p x) (hr : r ∈ records L p x w) (hq : q ∈ records L p x v)
    (e : (namesOf L p x w r).Perm (namesOf L p x v q)) :
    asked L p x w r = asked L p x v q := by
  ext a
  by_cases ha : a ∈ probes L p x
  · rw [← mem_descriptor L p x w hw r hr a ha,← mem_descriptor L p x v hv q hq a ha]
    exact e.mem_iff
  · rw [mem_asked,mem_asked]
    constructor
    · rintro ⟨b,hb⟩
      exact (ha (demand_probe L p x w hw r hr hb).1).elim
    · rintro ⟨b,hb⟩
      exact (ha (demand_probe L p x v hv q hq hb).1).elim

private theorem demand_ext {r q : List (Probe x.V × Bool)}
    (h : r.map Prod.fst = q.map Prod.fst)
    (a b : Bits) (he : r.map Prod.snd ++ a = q.map Prod.snd ++ b) : r = q := by
  have hlen := congrArg List.length h
  simp only [List.length_map] at hlen
  have e := (List.append_inj he (by simpa only [List.length_map] using hlen)).1
  have hz := congrArg₂ List.zip h e
  simp only [List.zip_map',Prod.mk.eta] at hz
  change r.map id = q.map id at hz
  simpa using hz

private def fromRead (a : x.V × D10.Kind × Bits) : Option (D7.ReadAddr L p x) :=
  let i := Nat.pair (ConcreteC.vEnc a.1)
    (Nat.pair a.2.2.length (Nat.ofDigits (ConcreteCA1.L.codeAT d) (a.2.2.map Bool.toNat)))
  if h : i ∈ (D6.hidden x L p).toV2.Ard then some ⟨i,h⟩ else none

private theorem readAddr_eq (r : Record L p x) :
    ((baseReads L x w r.parts).map (readLabel x w)).map (fromRead L p x) =
      (baseReads L x w r.parts).map (readAddr L p x w) := by
  rw [List.map_map]
  apply List.map_congr_left
  intro a ha
  obtain ⟨I,_,ha⟩ := List.mem_flatMap.mp ha
  obtain ⟨q,_,ha⟩ := List.mem_filterMap.mp ha
  split at ha
  · cases ha
    have hb (l : Bits) : ((l.map Bool.toNat).map (· == 1)).map Bool.toNat = l.map Bool.toNat := by
      induction l with
      | nil => rfl
      | cons b l ih => cases b <;> simp only [List.map_cons,ih] <;> rfl
    simp only [Function.comp_apply,fromRead,readLabel,readAddr,D5.address,D5.rdEnc,
      List.length_map,hb]
  · contradiction

/-- Common physical data of any two occurrences selected by the same
piece, even if they belong to different compatible words. -/
structure Same (r q : Record L p x) : Prop where
  required : D11.required L p x w r.parts r.neg = D11.required L p x v q.parts q.neg
  marks : D11.marks L p x w r = D11.marks L p x v q
  neg : r.neg = q.neg
  grade : D8.zGrade r.parts = D8.zGrade q.parts
  reads : ((baseReads L x w r.parts).map (readAddr L p x w)).Perm
    ((baseReads L x v q.parts).map (readAddr L p x v))
  demands : D11.demands L p x w r = D11.demands L p x v q

theorem same_of_matching (hw : x.P.live w) (hv : x.P.live v)
    (g : Context x) (s : Code d) (r q : Record L p x)
    (hr : r ∈ matching L p x w g s) (hq : q ∈ matching L p x v g s) :
    Same L p x w v r q := by
  obtain ⟨hu,hm,he,a,b,ht⟩ := frame_eq p x (frame_of_match L p x w g s r hr)
    (frame_of_match L p x v g s q hq)
  obtain ⟨hg,_,hf⟩ := tail_prefix L p x w v r q a b ht
  refine ⟨hu,hm,signs_of_names L p x w v r q he,hg,?_,?_⟩
  · rw [← readAddr_eq L p x w r,← readAddr_eq L p x v q]
    exact (reads_of_names L p x w v r q he).map _
  · refine demand_ext x ?_ a b hf
    rw [demand_fst,demand_fst,asked_of_names L p x w v hw hv r q
      (List.mem_filter.mp hr).1 (List.mem_filter.mp hq).1 he]

end Headers

theorem Same.collision_factor {r q : Record L p x} (e : Same L p x w v r q)
    (η : Ω L p x) :
    collisionFactor L p x w η r = collisionFactor L p x v η q := by
  let F : Option (D7.ReadAddr L p x) → ℂ := fun
    | some i => D7.W L p x η (.inr (.inr (.inl i)))
    | none => 0
  have h := (e.reads.map F).prod_eq
  rw [List.map_map,List.map_map] at h
  simp only [collisionFactor,e.neg,e.marks]
  exact congrArg (_ * ·) h

theorem Same.resolve {r q : Record L p x} (e : Same L p x w v r q) :
    ((D11.demands L p x v q).map fun a => Remote.resolve x w a.1 a.2).prod = 1 := by
  rw [← e.demands]
  exact Remote.demands_resolve x w L p r

theorem Same.answer {r q : Record L p x} (e : Same L p x w v r q)
    {a : Probe x.V} {b : Bool} (h : (a,b) ∈ D11.demands L p x v q) :
    b = absent x w ⟨atSite x w a.center,a,∅⟩ := by
  rw [← e.demands] at h
  obtain ⟨u,_,he⟩ := List.mem_map.mp h
  cases he
  rfl

section Anchors
open SC.Phi SC.Words D4
variable {t : ℕ}

/-- A row retained by a product came from one of the specified factors.
This is the occurrence projection of the product used in P5. -/
private theorem origin {α β : Type} {f : α → List β}
    {xs : List α} {ys : List β} (h : ys ∈ D4.product (xs.map f)) {y : β} (hy : y ∈ ys) :
    ∃ a ∈ xs, y ∈ f a := by
  induction xs generalizing ys with
  | nil => simp [D4.product] at h; simp [h] at hy
  | cons a xs ih =>
    rw [List.map_cons,D4.product] at h
    obtain ⟨v,hv,h⟩ := List.mem_flatMap.mp h
    obtain ⟨vs,hvs,rfl⟩ := List.mem_map.mp h
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨a,List.mem_cons_self,hv⟩
    · obtain ⟨z,hz,h⟩ := ih hvs hy
      exact ⟨z,List.mem_cons_of_mem _ hz,h⟩

private theorem group_terminal (g : ℕ) (a : Replay d t) (ys : List (Item d))
    (ws : List (WWord d)) (bs : List (Block d)) (hbs : bs ∈ D4.group g a ys ws)
    (b : Block d) (hb : b ∈ bs) (u : WWord d) (he : b.terminal = .wd u) :
    Item.wd u ∈ ys := by
  induction ys generalizing ws bs with
  | nil =>
    rw [D4.group] at hbs
    split at hbs <;> simp at hbs
    simp [hbs] at hb
  | cons y ys ih =>
    cases y with
    | ob lo hi att =>
      rw [D4.group] at hbs
      obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hbs
      rcases List.mem_append.mp hb with hm|hm
      · unfold wallBlocks at hm
        split at hm
        · contradiction
        rcases List.mem_cons.mp hm with rfl|hm
        · cases he
        obtain ⟨z,_,rfl⟩ := List.mem_map.mp hm
        cases he
      · exact List.mem_cons_of_mem _ (ih [] l hl hm)
    | wd y =>
      rw [D4.group] at hbs
      split at hbs
      · contradiction
      have hclose : bs ∈ (D4.group g a ys []).map (⟨ws,.wd y⟩ :: ·) →
          Item.wd u ∈ Item.wd y :: ys := by
        intro h
        obtain ⟨l,hl,rfl⟩ := List.mem_map.mp h
        rcases List.mem_cons.mp hb with rfl|hm
        · exact List.mem_cons.mpr (Or.inl he.symm)
        · exact List.mem_cons_of_mem _ (ih [] l hl hm)
      split at hbs
      · rcases List.mem_append.mp hbs with hm|hm
        · exact hclose hm
        · exact List.mem_cons_of_mem _ (ih _ bs hm hb)
      · exact hclose hbs

private theorem outputs_pos (i : ℕ) (s : Fin d) (r : RowD) (hr : r ∈ outputs x w i s) :
    r.pos = i := by
  obtain ⟨a,_,ha⟩ := List.mem_flatMap.mp hr
  rcases List.mem_cons.mp ha with rfl|ha
  · rfl
  obtain ⟨u,_,hu⟩ := List.mem_flatMap.mp ha
  rcases List.mem_cons.mp hu with rfl|hu
  · rfl
  obtain ⟨⟨e,t⟩,_,he⟩ := List.mem_filterMap.mp hu
  dsimp only at he
  split at he
  · contradiction
  cases he
  rfl

private theorem alternatives_pos (dir : Bool) (N : ℕ) (r q : RowD)
    (h : q ∈ alternatives N dir r) : q.pos = r.pos := by
  rcases List.mem_cons.mp h with rfl|h
  · rfl
  split at h
  · obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl <;> rfl
  · contradiction

private theorem terms_pos (s : Fin d) (dir : Bool) (g : ℕ) (r q : RowD)
    (h : q ∈ terms L x w s dir g r) : q.pos = r.pos := by
  rcases List.mem_cons.mp h with rfl|h
  · rfl
  rcases List.mem_append.mp h with h|h
  · split at h
    · rcases List.mem_append.mp h with h|h
      · split at h
        · contradiction
        cases List.mem_singleton.mp h
        rfl
      · obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp h
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
        rcases hi with rfl|rfl <;> rfl
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
      rfl
    · rcases List.mem_cons.mp h with rfl|h
      · rfl
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
      rfl
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    rfl

private theorem slot_pos (n i : ℕ) (a : Option (TieName d)) (s : Fin d) (q : Inc d)
    (h : q ∈ atSlot L x w n i a s) : q.1.pos = i := by
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
  obtain ⟨v,hv,hv'⟩ := List.mem_flatMap.mp hr
  obtain ⟨u,hu,hu'⟩ := List.mem_flatMap.mp hv
  change r.pos = i
  rw [terms_pos L x w _ _ _ _ _ hv',alternatives_pos _ _ _ _ hu']
  rcases List.mem_cons.mp hu with rfl|hu
  · rfl
  exact outputs_pos x w i s u hu

private theorem stop_pos (ij : D4.Span) (q : Inc d)
    (h : q ∈ stopped L x w ij) : q.1.pos < x.t := by
  simp only [stopped] at h
  split at h
  · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
    change r.pos < x.t
    rw [terms_pos L x w _ _ _ _ _ hr]
    assumption
  · contradiction

private theorem side_pos (a : Replay d x.t) (u : WWord d) (R : Role) (b : Side d)
    (q : Inc d) (h : q ∈ sideMenu L x w a u R b) : q.1.pos < x.t := by
  unfold sideMenu at h
  split at h
  · obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp h
    rw [slot_pos L x w _ _ _ _ _ hi]
    assumption
  · contradiction


private theorem terminal_pos (a : Replay d x.t)
    (ha : ∀ u, D4.terminal a = .wd u → u.StPos)
    (s : Fin d) (l : List (Inc d)) (hl : l ∈ terminalRows L x w a s)
    (q : Inc d) (hq : q ∈ l) :
    q.1.pos ≤ max x.t (skeleton p.R a s).last := by
  unfold terminalRows at hl
  split at hl
  · simp at hl; simp [hl] at hq
  · rename_i u hu
    have hp := ha u hu
    have hlast : (skeleton p.R a s).last = u.e := by
      simp only [skeleton,IRec.last,hu,termRec]
    split at hl
    · rename_i j hj
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hl
      cases List.mem_singleton.mp hq
      rw [slot_pos L x w _ _ _ _ _ hb,hlast]
      simp only [WWord.StPos,hj] at hp
      exact le_trans hp.2 (le_max_right _ _)
    · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hl
      cases List.mem_singleton.mp hq
      exact le_trans (side_pos L x w _ _ _ _ _ hb).le (le_max_left _ _)
    · obtain ⟨r,hr,hm⟩ := List.mem_flatMap.mp hl
      obtain ⟨b,hb,he⟩ := List.mem_filterMap.mp hm
      split at he
      · cases he
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
        rcases hq with rfl|rfl
        · exact le_trans (side_pos L x w _ _ _ _ _ hr).le (le_max_left _ _)
        · exact le_trans (side_pos L x w _ _ _ _ _ hb).le (le_max_left _ _)
      · contradiction
    · contradiction

private def RowBound (t : ℕ) (I : IRec2 d) : Prop :=
  ∀ r ∈ I.base.rows, r.pos ≤ max t I.base.last

private theorem frames_pos (a : Replay d x.t) (ha : ∀ u, D4.terminal a = .wd u → u.StPos)
    (F : D4.Frame d x.t) (hf : F ∈ frames L p x w a) : RowBound x.t F.recd := by
  obtain ⟨s,_,hs⟩ := List.mem_flatMap.mp hf
  obtain ⟨front,hfront,hf⟩ := List.mem_flatMap.mp hs
  obtain ⟨back,hback,rfl⟩ := List.mem_map.mp hf
  intro r hr
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
  rcases List.mem_append.mp hq with hq|hq
  · unfold stopMenus at hfront
    obtain ⟨ij,_,hj⟩ := origin hfront hq
    exact le_trans (stop_pos L x w ij q hj).le (le_max_left _ _)
  · exact terminal_pos L p x w a ha s back hback q hq

private theorem arrows_pos (ds : List (Declaration x.V)) (rs : List (Inc d))
    (q r : Inc d) (hr : r ∈ arrows x w ds rs q) : r.1.pos = q.1.pos := by
  unfold arrows at hr
  split at hr
  · obtain ⟨a,_,ha⟩ := List.mem_filterMap.mp hr
    unfold matchInput at ha
    obtain ⟨⟨b,e⟩,_,ha⟩ := Option.bind_eq_some_iff.mp ha
    obtain ⟨⟨u,c⟩,_,ha⟩ := Option.bind_eq_some_iff.mp ha
    obtain ⟨z,_,ha⟩ := Option.bind_eq_some_iff.mp ha
    cases ha
    rfl
  split at hr
  · split at hr
    · obtain ⟨a,_,ha⟩ := List.mem_filterMap.mp hr
      unfold land at ha
      obtain ⟨z,_,ha⟩ := Option.bind_eq_some_iff.mp ha
      obtain ⟨⟨f,n⟩,_,ha⟩ := Option.bind_eq_some_iff.mp ha
      cases ha
      rfl
    · contradiction
  cases List.mem_singleton.mp hr
  rfl

private theorem wire_pos (ds : List (Declaration x.V)) (rs : List (Inc d))
    (F G : D4.Frame d x.t) (hf : RowBound x.t F.recd) (hg : G ∈ wire x w ds rs F) :
    RowBound x.t G.recd := by
  obtain ⟨qs,hqs,rfl⟩ := List.mem_map.mp hg
  intro r hr
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
  obtain ⟨a,ha,hq'⟩ := origin hqs hq
  rw [arrows_pos x w _ _ _ _ hq']
  exact hf a.1 (List.of_mem_zip ha).1

private theorem decorate_pos (hs : List (Replay d x.t))
    (hh : ∀ a ∈ hs, ∀ u, D4.terminal a = .wd u → u.StPos)
    (c : List (Part d x.t)) (hc : c ∈ decorate L p x w hs)
    (I : Part d x.t) (hi : I ∈ c) : RowBound x.t I.recd := by
  obtain ⟨fs,hfs,he⟩ := List.mem_flatMap.mp hc
  obtain ⟨gs,hgs,he⟩ := List.mem_filterMap.mp he
  dsimp only at he
  split at he
  · cases he
    obtain ⟨G,hG,rfl⟩ := List.mem_map.mp hi
    obtain ⟨F,hF,hg⟩ := origin hgs hG
    obtain ⟨a,ha,hf⟩ := origin hfs hF
    exact wire_pos x w _ _ _ _ (frames_pos L p x w a (hh a ha) F hf) hg
  · contradiction

theorem row_pos (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (c : List (Part d x.t)) (hc : c ∈ recorded L p x w)
    (I : Part d x.t) (hi : I ∈ c) (q : Inc d) (hq : q ∈ D4.rows I.recd) :
    q.1.pos ≤ x.t := by
  classical
  have hpl := List.mem_filter.mp (List.mem_filter.mp hc).1
  have hcomp := of_decide_eq_true hpl.2
  have hwf := ((hcomp.resolve_left (List.ne_nil_of_mem hi)).2.1 I hi).1
  have hlast := hwf.last_le (by omega : 1 ≤ L.block.g)
  obtain ⟨a,ha,hc'⟩ := List.mem_flatMap.mp hpl.1
  have hinv := (P3.layer_valid p x L w (n := rounds L p x (permanents x.P w)) hr hg ha).1
  unfold split at hc'
  split at hc'
  · contradiction
  split at hc'
  · simp at hc'; simp [hc'] at hi
  obtain ⟨bs,hbs,hm⟩ := List.mem_flatMap.mp hc'
  obtain ⟨v,_,hv⟩ := mem_biUnion.mp (mem_toList.mp (List.mem_filter.mp hm).1)
  have hb : RowBound x.t I.recd := by
    refine decorate_pos L p x v _ ?_ c (List.mem_toFinset.mp hv) I hi
    intro z hz u he
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hz
    have ht : D4.terminal (restrictTo L.block.g p.R a b) = b.terminal := by
      change (b.stretch.map Item.wd ++ [b.terminal]).getLast?.getD _ = _
      simp
    rw [ht] at he
    exact (hinv.pos u (mem_words (group_terminal _ _ _ _ _ hbs b hb u he))).2
  exact (hb q.1 (List.of_mem_zip hq).1).trans (max_le le_rfl hlast)


private theorem cap_anchor (i r : ℕ) (a : Claim x.V) (ha : a ∈ capClaims x w i r) :
    a.anchor = i ∧ a.test.center = D6.vertex x w i := by
  simp only [capClaims,List.mem_append] at ha
  rcases ha with ha|ha <;> split at ha <;>
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  · subst a; exact ⟨rfl,rfl⟩
  · rcases ha with rfl|rfl <;> exact ⟨rfl,rfl⟩
  · subst a; exact ⟨rfl,rfl⟩
  · rcases ha with rfl|rfl <;> exact ⟨rfl,rfl⟩

theorem claim_anchor (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (r : Record L p x) (hrec : r ∈ records L p x w)
    (a : Claim x.V) (ha : a ∈ claims L p x w r.parts r.neg) :
    a.anchor ≤ x.t ∧ a.test.center = D6.vertex x w a.anchor := by
  rcases List.mem_append.mp ha with h|h
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
    obtain ⟨j,_,hm⟩ := mem_biUnion.mp (mem_toList.mp hi)
    exact ⟨(mem_Icc.mp hm).2.trans (min_le_left _ _),rfl⟩
  obtain ⟨I,hi,h⟩ := List.mem_flatMap.mp h
  obtain ⟨q,hq,h⟩ := List.mem_flatMap.mp h
  have hpos := row_pos L p x w hr hg _ (Contour.record_data p x L w r hrec).1 I hi q hq
  rcases List.mem_append.mp h with h|h
  · split at h
    · contradiction
    obtain ⟨he,hc⟩ := cap_anchor x w _ _ a h
    rw [he]
    exact ⟨hpos,hc⟩
  · unfold changeClaims at h
    split at h
    · obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
      exact ⟨hpos,rfl⟩
    · contradiction

theorem demand_band (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (r : Record L p x) (hrec : r ∈ records L p x w)
    (a : Probe x.V) (b : Bool) (ha : (a,b) ∈ demands L p x w r) :
    ∃ i ≤ x.t, a.center = D6.vertex x w i ∧
      sites x w (band x.t i a.width) ⊆ D11.required L p x w r.parts r.neg := by
  obtain ⟨u,hu,he⟩ := List.mem_map.mp ha
  cases he
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (mem_filter.mp (mem_toList.mp hu)).1)
  obtain ⟨hi,he⟩ := claim_anchor L p x w hr hg r hrec c hc
  refine ⟨c.anchor,hi,he,?_⟩
  intro z hz
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
  exact mem_union_left _ (mem_image.mpr ⟨j,mem_union_left _ (mem_union_right _
    (List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨c,hc,mem_toList.mpr hj⟩))),rfl⟩)

end Anchors


/-- The entire observed part of a designated demand (all three early
actions and both alternatives of the late factor) can run on the real
word. This also holds for false guesses, before their cancellation. -/
theorem matching_demand (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (hw : x.P.live w) (hv : x.P.live v) (n : ℕ) (hn : n ≤ x.t)
    (s t : Code d) (ht : t ∈ pieces s) (q : Record L p x)
    (hq : q ∈ matching L p x v (Reports.snap x w n hn s) t) :
    ((demands L p x v q).map fun z => Trace.demand L p x v z.1 z.2) =
      ((demands L p x v q).map fun z => Trace.demand L p x w z.1 z.2) := by
  apply List.map_congr_left
  rintro ⟨a,b⟩ hab
  obtain ⟨i,hi,he,hu⟩ := demand_band L p x v hr hg q (List.mem_filter.mp hq).1 a b hab
  exact demand_eq L p x w v hw hv (agrees_of_match L p x w v hw hv n hn s t ht q hq)
    a b i hi he hu

theorem matched_demand_eq (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (hw : x.P.live w) (hv : x.P.live v) (n : ℕ) (hn : n ≤ x.t)
    (s t : Code d) (ht : t ∈ pieces s) (r q : Record L p x)
    (hm : r ∈ matching L p x w (Reports.snap x w n hn s) t)
    (hq : q ∈ matching L p x v (Reports.snap x w n hn s) t) :
    ((demands L p x v q).map fun z => Trace.demand L p x v z.1 z.2) =
      ((demands L p x w r).map fun z => Trace.demand L p x w z.1 z.2) := by
  rw [matching_demand L p x w v hr hg hw hv n hn s t ht q hq,
    (same_of_matching L p x w v hw hv _ _ _ _ hm hq).demands]

section Clashes

/-- Every required site belongs to at least one footprint, including
positive witnesses contributed by the claims of an isolated part. -/
theorem required_marks (r : Record L p x) :
    D11.required L p x w r.parts r.neg ⊆ marks L p x w r := by
  let ok (c : Parts x) (T : D11.Signs L p x) :=
    D11.required L p x w c T ⊆ marks L p x w r
  have part (I : Part d x.t) (hi : I ∈ r.parts) : ok [I] ∅ := by
    intro z hz
    refine List.mem_toFinset.mpr (List.mem_flatMap.mpr
      ⟨_,List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨I,hi,rfl⟩)),mem_toList.mpr ?_⟩)
    exact mem_union_left _ (mem_union_left _ hz)
  have sign (a : D7.SignAddr L p x) (ha : a ∈ r.neg) : ok [] {a} := by
    intro z hz
    exact List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨_,List.mem_append.mpr
      (Or.inr (List.mem_map.mpr ⟨a,mem_toList.mpr ha,rfl⟩)),mem_toList.mpr hz⟩)
  have cover (i : ℕ) (hi : i ∈ margin L p x w r.parts r.neg) :
      ∃ c T, ok c T ∧ i ∈ margin L p x w c T := by
    obtain ⟨j,hj,hij⟩ := mem_biUnion.mp hi
    rcases mem_union.mp hj with hj|hj
    · obtain ⟨I,hI,hj⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hj)
      exact ⟨_,_,part I hI,mem_biUnion.mpr ⟨j,mem_union_left _ (List.mem_toFinset.mpr
        (List.mem_flatMap.mpr ⟨I,List.mem_singleton_self _,hj⟩)),hij⟩⟩
    · obtain ⟨a,ha,hj⟩ := mem_biUnion.mp hj
      exact ⟨_,_,sign a ha,mem_biUnion.mpr ⟨j,mem_union_right _ (mem_biUnion.mpr
        ⟨a,mem_singleton_self _,hj⟩),hij⟩⟩
  have test (a : Claim x.V) (ha : a ∈ claims L p x w r.parts r.neg) :
      ∃ c T, ok c T ∧ a ∈ claims L p x w c T := by
    rcases List.mem_append.mp ha with ha|ha
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
      obtain ⟨c,T,hc,h⟩ := cover i (mem_toList.mp hi)
      exact ⟨_,_,hc,List.mem_append.mpr (Or.inl (List.mem_map.mpr
        ⟨i,mem_toList.mpr h,rfl⟩))⟩
    · obtain ⟨I,hi,h⟩ := List.mem_flatMap.mp ha
      exact ⟨_,_,part I hi,List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr
        ⟨I,List.mem_singleton_self _,h⟩))⟩
  intro z hz
  rcases mem_union.mp hz with hz|hz
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    rcases mem_union.mp hi with hi|hi
    · rcases mem_union.mp hi with hi|hi
      · obtain ⟨c,T,hc,h⟩ := cover i hi
        exact hc (mem_union_left _ (mem_image.mpr ⟨i,mem_union_left _
          (mem_union_left _ h),rfl⟩))
      · obtain ⟨a,ha,hi⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hi)
        obtain ⟨c,T,hc,h⟩ := test a ha
        exact hc (mem_union_left _ (mem_image.mpr ⟨i,mem_union_left _ (mem_union_right _
          (List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨a,h,hi⟩))),rfl⟩))
    · obtain ⟨I,hI,hi⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hi)
      exact part I hI (mem_union_left _ (mem_image.mpr ⟨i,mem_union_right _
        (List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨I,List.mem_singleton_self _,hi⟩)),rfl⟩))
  · obtain ⟨a,ha,hz⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hz)
    obtain ⟨c,T,hc,h⟩ := test a ha
    exact hc (mem_union_right _ (List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨a,h,hz⟩)))

theorem issuer_mark (hg : 1 ≤ L.block.g) (hw : x.P.live w)
    (g : Context x) (t : Code d) (r : Record L p x) (hr : r ∈ matching L p x w g t) :
    g.site ∈ marks L p x w r := by
  classical
  obtain ⟨hi,hv,_⟩ := of_decide_eq_true (List.mem_filter.mp hr).2
  have h := (Contour.issuer_mem x w hw _ (Contour.required_sub p x L w r.parts r.neg)
    (Contour.record_nonempty p x L w hg hw r (List.mem_filter.mp hr).1)).2
  rw [hi,hv] at h
  exact required_marks L p x w r h

theorem issuer_identifier (hg : 1 ≤ L.block.g) (hw : x.P.live w)
    (g : Context x) (t : Code d) (r : Record L p x) (hr : r ∈ matching L p x w g t)
    (b : Trial) :
    D4.physical g.site ∈ (D10.piece L p x (D11.view x g b t) []).identifiers := by
  have hm := issuer_mark L p x w hg hw g t r hr
  obtain ⟨a,ha,hh,_⟩ := Contour.frame_header p x g.site (frame_of_match L p x w g t r hr)
  have hmem : g.site ∈ (AH.decode x.P g.site a).dedup := by
    apply List.mem_dedup.mpr
    exact List.mem_cons_self
  simp only [D10.piece,D11.view,fromReport,hh,Option.map_some,Option.getD_some]
  refine mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_image.mpr
    ⟨g.site,List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,List.mem_filter.mpr
      ⟨List.mem_map.mpr ⟨g.site,hmem,rfl⟩,decide_eq_true hm⟩,rfl⟩),rfl⟩)))

theorem nonempty_lookup (Q : Quadrature d m) (g : Context x)
    (u : Trace.Base L p x) (f : Priorities x m) (s : Code d)
    (hne : Trace.lookup Q L p x u f g s ≠ []) :
    ∃ (v : Word d x.t) (q : Record L p x), x.P.live v ∧ q ∈ matching L p x v g s ∧
      ∀ y h, Trace.lookup Q L p x y h g s =
        (matching L p x v g s).flatMap (Trace.designate Q L p x v y h) := by
  classical
  let rows := (liveWords x).map fun v => (v,matching L p x v g s)
  cases he : rows.find? (fun z => !z.2.isEmpty) with
  | none =>
    unfold rows at he
    simp [Trace.lookup,he] at hne
  | some z =>
    have hn := List.find?_some he
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some he)
    have h : matching L p x v g s ≠ [] := by simpa using hn
    obtain ⟨q,hq⟩ := List.exists_mem_of_ne_nil _ h
    refine ⟨v,q,(mem_filter.mp (mem_toList.mp hv)).2,hq,?_⟩
    unfold rows at he
    intro y h
    simp only [Trace.lookup,he]

private theorem product_factors {α β : Type} (ls : List α) (f : α → List β)
    (qs : List β) (hq : qs ∈ D4.product (ls.map f)) :
    ∀ t ∈ ls, f t ≠ [] := by
  induction ls generalizing qs with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons,D4.product] at hq
    obtain ⟨z,hz,hm⟩ := List.mem_flatMap.mp hq
    obtain ⟨r,hr,_⟩ := List.mem_map.mp hm
    intro t ht
    rcases List.mem_cons.mp ht with rfl|ht
    · exact List.ne_nil_of_mem hz
    · exact ih r hr t ht

/-- Every record at the same trial marks its issuer. Consequently a
successful simultaneous record selection has exactly one piece. This
does not constrain the number of auxiliary pieces at a trial. -/
theorem selected_singleton (Q : Quadrature d m) (hg : 1 ≤ L.block.g)
    (g : Context x) (u : Trace.Base L p x) (f : Priorities x m)
    (b : Trial) (hb : SC.Phi.trialKind b = .rcd) (s : Code d)
    (hne : Trace.select Q L p x u f g b s ≠ []) : pieces s = [s] := by
  classical
  unfold Trace.select at hne
  split at hne
  · rename_i hc
    obtain ⟨_,hcan,hsep⟩ := hc
    obtain ⟨z,hz⟩ := List.exists_mem_of_ne_nil _ hne
    obtain ⟨qs,hqs,_⟩ := List.mem_map.mp hz
    have h := product_factors _ _ _ hqs
    have hkey (t : Code d) (ht : t ∈ pieces s) :
        D4.physical g.site ∈ (D10.piece L p x (D11.view x g b t) []).identifiers := by
      have hn := h t ht
      simp only [Trace.menu,hb] at hn
      obtain ⟨v,q,hv,hq,_⟩ := nonempty_lookup L p x Q g u f t hn
      exact issuer_identifier L p x v hg hv g t q hq b
    have hp := hsep hb
    obtain ⟨hne,_,_,he⟩ := hcan
    cases hps : pieces s with
    | nil => exact (hne hps).elim
    | cons t rest =>
      rw [hps] at hp he hkey
      cases rest with
      | nil =>
        have he' : s = t := by simpa using he
        rw [he']
      | cons a l =>
        exact (disjoint_left.mp ((List.pairwise_cons.mp hp).1 a List.mem_cons_self)
          (hkey t List.mem_cons_self) (hkey a (List.mem_cons_of_mem _ List.mem_cons_self))).elim
  · contradiction

end Clashes

private theorem combine_one (a : Trace.Step L p x) : Trace.combine [a] = a := by
  have h (l : Trace.Expr L p x) : Trace.times l (Trace.pureTerm 1) = l := by
    induction l with
    | nil => rfl
    | cons t l ih =>
      have he : Trace.Term.join t {pol := 1} = t := by
        cases t
        simp [Trace.Term.join]
      change ([{pol := (1 : RPol)}].map (Trace.Term.join t) ++
        Trace.times l (Trace.pureTerm 1)) = t :: l
      rw [ih,List.map_cons,he]
      rfl
  cases a
  simp [Trace.combine,Trace.prodExpr,show ∀ l : Trace.Expr L p x,
    Trace.times l (Trace.pureTerm 1) = l from h]

private theorem combine_menu (l : List (Trace.Step L p x)) :
    (D4.product [l]).map Trace.combine = l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change ([a] :: D4.product [l]).map Trace.combine = a :: l
    rw [List.map_cons,combine_one,ih]

theorem select_record (Q : Quadrature d m) (hg : 1 ≤ L.block.g)
    (g : Context x) (u : Trace.Base L p x) (f : Priorities x m)
    (b : Trial) (hb : SC.Phi.trialKind b = .rcd) (s : Code d)
    (hne : Trace.select Q L p x u f g b s ≠ []) :
    Trace.select Q L p x u f g b s = Trace.lookup Q L p x u f g s := by
  have he := selected_singleton L p x Q hg g u f b hb s hne
  unfold Trace.select at hne ⊢
  split
  · simp only [he,List.map_cons,List.map_nil,Trace.menu,hb,combine_menu]
  · rename_i hh
    rw [if_neg hh] at hne
    contradiction

open Classical in
theorem select_record_eq (Q : Quadrature d m) (hg : 1 ≤ L.block.g)
    (g : Context x) (u : Trace.Base L p x) (f : Priorities x m)
    (b : Trial) (hb : SC.Phi.trialKind b = .rcd) (s : Code d) :
    Trace.select Q L p x u f g b s =
      if hit L p x u.fixed g b s ∧ canonical s ∧ pieces s = [s] then
        Trace.lookup Q L p x u f g s else [] := by
  split
  · rename_i hs
    have hsep : separate L p x g b (pieces s) := by
      rw [hs.2.2]
      intro _
      simp
    rw [Trace.select,if_pos ⟨hs.1,hs.2.1,hsep⟩,hs.2.2]
    simp only [List.map_cons,List.map_nil,Trace.menu,hb,combine_menu]
  · rename_i hs
    by_contra hne
    have he := selected_singleton L p x Q hg g u f b hb s hne
    unfold Trace.select at hne
    split at hne
    · rename_i ht
      exact hs ⟨ht.1,ht.2.1,he⟩
    · contradiction


section Draw
open SC.Phi SC.Words D4

private theorem block_bounds {t : ℕ} (g R : ℕ) (a : Replay d t)
    (b : Block d) (s : Fin d) :
    let I := skeleton R (restrictTo g R a b) s
    (I.first,I.last) = b.span := by
  have hs : stretch (restrictTo g R a b) = b.stretch := by
    change SC.Phi.words (b.stretch.map Item.wd ++ [b.terminal]).dropLast = _
    rw [List.dropLast_concat]
    simp [SC.Phi.words,List.filterMap_map]
  have ht : D4.terminal (restrictTo g R a b) = b.terminal := by
    change (b.stretch.map Item.wd ++ [b.terminal]).getLast?.getD _ = _
    simp
  simp only [IRec.first,IRec.last,skeleton,hs,ht,Block.span]
  cases b.stretch <;> cases b.terminal <;> rfl

/-- Each centered draw in a restricted source belongs to the filled
span of its block. Wiring and the matrix sign preserve both endpoints. -/
theorem centered_bounds (c : Parts x) (hc : c ∈ recorded L p x w)
    (I : Part d x.t) (hi : I ∈ c) (k : Fin x.t) (hk : k ∈ I.hist.src.centered) :
    I.recd.base.first ≤ k.val ∧ k.val ≤ I.recd.base.last := by
  classical
  obtain ⟨a,_,hc'⟩ := List.mem_flatMap.mp (List.mem_filter.mp (List.mem_filter.mp hc).1).1
  unfold split at hc'
  split at hc'
  · contradiction
  split at hc'
  · simp at hc'; simp [hc'] at hi
  obtain ⟨bs,_,hm⟩ := List.mem_flatMap.mp hc'
  obtain ⟨v,_,hv⟩ := mem_biUnion.mp (mem_toList.mp (List.mem_filter.mp hm).1)
  obtain ⟨fs,hfs,he⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hv)
  obtain ⟨gs,hgs,he⟩ := List.mem_filterMap.mp he
  dsimp only at he
  split at he
  · cases he
    obtain ⟨G,hG,rfl⟩ := List.mem_map.mp hi
    obtain ⟨F,hF,hg⟩ := origin hgs hG
    obtain ⟨z,hz,hf⟩ := origin hfs hF
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hz
    obtain ⟨qs,_,rfl⟩ := List.mem_map.mp hg
    obtain ⟨s,_,hs⟩ := List.mem_flatMap.mp hf
    obtain ⟨front,_,hf⟩ := List.mem_flatMap.mp hs
    obtain ⟨back,_,rfl⟩ := List.mem_map.mp hf
    change k ∈ a.src.centered.filter (fun j => inside b.span j.val) at hk
    have ht := (mem_filter.mp hk).2
    rw [← block_bounds L.block.g p.R a b s] at ht
    exact of_decide_eq_true ht
  · contradiction

theorem centered_required (hg : 1 ≤ L.block.g) (r : Record L p x)
    (hr : r ∈ records L p x w) (I : Part d x.t) (hi : I ∈ r.parts)
    (k : Fin x.t) (hk : k ∈ I.hist.src.centered) :
    D6.vertex x w k.val ∈ D11.required L p x w r.parts r.neg := by
  have h := centered_bounds L p x w r.parts (Contour.record_data p x L w r hr).1 I hi k hk
  apply Contour.core_mem p x L w _ _ _ k.isLt.le
  refine mem_union_left _ (List.mem_toFinset.mpr (List.mem_flatMap.mpr
    ⟨I,hi,mem_toList.mpr (mem_union_right _ (mem_inter.mpr
      ⟨mem_union_left _ (mem_union_left _ (mem_union_left _ ?_)),
        mem_range.mpr (by omega)⟩))⟩))
  simp only [IRec.pad,padIv,mem_Icc,ell0]
  change _ ∧ k.val ≤ I.recd.base.last + L.block.g - 1
  omega

variable (Q : Quadrature d m) (ρ σ : Fin x.t → Fin m)

private theorem row_weight_eq (s : Source d x.t)
    (he : ∀ k ∈ s.centered, ρ (Fin.rev k) = σ (Fin.rev k))
    (xs : List (Side d)) (u : D3.Spins d) (k : Fin x.t) :
    D3.rowWeight Q s (D3.draw w ρ) xs u k = D3.rowWeight Q s (D3.draw w σ) xs u k := by
  by_cases hk : k ∈ s.centered
  · simp only [D3.rowWeight,D3.draw,he k hk]
  · simp only [D3.rowWeight,D3.draw,if_neg hk]

/-- The replay only uses the priority coordinates of centered rows.
This applies to arbitrary replays, including rejected local moves. -/
theorem jet_congr (η : Ω L p x) (I : Part d x.t)
    (he : ∀ k ∈ I.hist.src.centered, ρ (Fin.rev k) = σ (Fin.rev k)) :
    jet Q L p x w ρ η I = jet Q L p x w σ η I := by
  let a := D2.beginReplay L.block.g p.R (blockers I.hist) I.hist.src
  have hi : D3.initial Q (D3.draw w ρ) {a with fixed := I.hist.fixed} =
      D3.initial Q (D3.draw w σ) {a with fixed := I.hist.fixed} := by
    have ht (z xs ys) : D3.initialTable Q a.src (D3.draw w ρ) z xs ys =
        D3.initialTable Q a.src (D3.draw w σ) z xs ys := by
      funext u
      simp only [D3.initialTable,row_weight_eq x w Q ρ σ a.src he]
    simp only [D3.initial,ht]
  have hl : localLayer Q L.block.g p.R (D3.draw w ρ) I.hist =
      localLayer Q L.block.g p.R (D3.draw w σ) I.hist := by
    unfold localLayer
    dsimp only
    unfold a at hi
    rw [hi]
  have hval : D8.scalar L p x w η Q ρ I = D8.scalar L p x w η Q σ I := by
    funext z
    simp only [D8.scalar,D8.replayFactor,hl]
  simp only [jet,hval]

end Draw


section Marks
open SC.Phi SC.Words D4
variable {t : ℕ}

private def leftEdge (ws : List (WWord d)) (u : WWord d) :=
  (ws.head?.map fun v => v.s).getD u.s

private def Pending (ws : List (WWord d)) (ys : List (Item d)) :=
  ∀ u, Item.wd u ∈ ys → leftEdge ws u ≤ u.s ∧
    ∀ v ∈ ws, leftEdge ws u ≤ v.st.cdPiv.getD 0 ∧ v.st.cdPiv.getD 0 ≤ u.s

private def Enclosed (b : Block d) :=
  ∀ u, b.terminal = Item.wd u →
    (leftEdge b.stretch u ≤ u.st.cdPiv.getD u.s ∧ u.st.cdPiv.getD u.s ≤ u.e) ∧
    ∀ v ∈ b.stretch, leftEdge b.stretch u ≤ v.st.cdPiv.getD 0 ∧ v.st.cdPiv.getD 0 ≤ u.e

/-- Strengthen P6's first-pivot bound to all pivots of the stretch. -/
private theorem group_enclosed {g : ℕ} {a : Replay d t} (ha : SC.Phi.Inv g a.work)
    {ys : List (Item d)} (hs : ys ⊆ a.work)
    (hp : ys.Pairwise fun u v => u.hi + g < v.lo) {ws : List (WWord d)}
    (hw : Pending ws ys) : ∀ bs ∈ group g a ys ws, ∀ b ∈ bs, Enclosed b := by
  induction ys generalizing ws with
  | nil => simp only [group]; split <;> simp
  | cons y ys ih =>
    have hsub : ys ⊆ a.work := fun _ hy => hs (List.mem_cons_of_mem _ hy)
    obtain ⟨hgap,hpair⟩ := List.pairwise_cons.mp hp
    have hrest := ih hsub hpair (ws := []) (fun _ _ => ⟨le_rfl,by simp⟩)
    cases y with
    | ob lo hi att =>
      intro bs hbs b hb
      rw [group] at hbs
      obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hbs
      rcases List.mem_append.mp hb with hb|hb
      · intro u he
        unfold wallBlocks at hb
        split at hb
        · contradiction
        rcases List.mem_cons.mp hb with rfl|hb
        · cases he
        obtain ⟨_,_,rfl⟩ := List.mem_map.mp hb
        cases he
      exact hrest l hl b hb
    | wd v =>
      have hv : Item.wd v ∈ a.work := hs (List.mem_cons_self ..)
      have hve : v.s ≤ v.e := ha.lohi _ hv
      have hvp : (v.s ≤ v.st.cdPiv.getD v.s ∧ v.st.cdPiv.getD v.s ≤ v.e) ∧
          (v.st.cdPiv.isSome → v.s ≤ v.st.cdPiv.getD 0 ∧ v.st.cdPiv.getD 0 ≤ v.e) := by
        have h := (ha.pos v (mem_words hv)).2
        unfold WWord.StPos at h
        cases he : v.st <;> simp [he,WSt.cdPiv] at h ⊢ <;> assumption
      obtain ⟨hv₁,hv₂⟩ := hw v (List.mem_cons_self ..)
      have close : ∀ bs ∈ (group g a ys []).map (⟨ws, .wd v⟩ :: ·),
          ∀ b ∈ bs, Enclosed b := by
        intro bs hbs b hb
        obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hbs
        rcases List.mem_cons.mp hb with rfl|hb
        · intro u he
          change Item.wd v = Item.wd u at he
          cases he
          exact ⟨⟨hv₁.trans hvp.1.1,hvp.1.2⟩,fun z hz =>
            ⟨(hv₂ z hz).1,(hv₂ z hz).2.trans hve⟩⟩
        exact hrest l hl b hb
      rw [group]
      split
      · simp
      split
      · rename_i hcd
        have hnext : Pending (ws ++ [v]) ys := by
          intro u hu
          have hgu : v.e + g < u.s := hgap _ hu
          rw [show leftEdge (ws ++ [v]) u = leftEdge ws v by cases ws <;> rfl]
          refine ⟨by omega,?_⟩
          intro z hz
          rcases List.mem_append.mp hz with hz|hz
          · exact ⟨(hv₂ z hz).1,(hv₂ z hz).2.trans (by omega)⟩
          cases List.mem_singleton.mp hz
          exact ⟨hv₁.trans (hvp.2 hcd).1,(hvp.2 hcd).2.trans (by omega)⟩
        intro bs hbs
        exact (List.mem_append.mp hbs).elim (close bs) (ih hsub hpair hnext bs)
      · exact close

theorem marks_in_pad (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) (n : Name L p x) :
    n.val.key.markSet ⊆ n.val.key.padPos := by
  classical
  obtain ⟨I,hI,he⟩ := mem_image.mp (mem_filter.mp n.property).1
  rw [← he]
  obtain ⟨hi,himplicit,_⟩ := mem_filter.mp hI
  have hn : I.recd.base.tkind ≠ .wall := ne_wall_of_implicitShape himplicit
  obtain ⟨v,_,hv⟩ := mem_biUnion.mp hi
  obtain ⟨c,hc,hi⟩ := List.mem_flatten.mp (List.mem_toFinset.mp hv)
  obtain ⟨a,ha,hc⟩ := List.mem_flatMap.mp hc
  have hinv := (P3.layer_valid p x L v (n := rounds L p x (permanents x.P v)) hr hg ha).1
  unfold split at hc
  split at hc
  · contradiction
  split at hc
  · simp at hc; simp [hc] at hi
  obtain ⟨bs,hbs,hm⟩ := List.mem_flatMap.mp hc
  obtain ⟨y,_,hy⟩ := mem_biUnion.mp (mem_toList.mp (List.mem_filter.mp hm).1)
  obtain ⟨fs,hfs,he⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hy)
  obtain ⟨gs,hgs,he⟩ := List.mem_filterMap.mp he
  dsimp only at he
  split at he
  · cases he
    obtain ⟨G,hG,rfl⟩ := List.mem_map.mp hi
    obtain ⟨F,hF,hg'⟩ := origin hgs hG
    obtain ⟨z,hz,hf⟩ := origin hfs hF
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hz
    obtain ⟨qs,_,rfl⟩ := List.mem_map.mp hg'
    obtain ⟨s,_,hs⟩ := List.mem_flatMap.mp hf
    obtain ⟨front,_,hf⟩ := List.mem_flatMap.mp hs
    obtain ⟨back,_,rfl⟩ := List.mem_map.mp hf
    let z := restrictTo L.block.g p.R a b
    have ht : D4.terminal z = b.terminal := by
      change (b.stretch.map Item.wd ++ [b.terminal]).getLast?.getD _ = _
      simp
    have hz : stretch z = b.stretch := by
      change SC.Phi.words (b.stretch.map Item.wd ++ [b.terminal]).dropLast = _
      rw [List.dropLast_concat]
      simp [SC.Phi.words,List.filterMap_map]
    change D4.kind (D4.terminal z) ≠ .wall at hn
    rw [ht] at hn
    have he := group_enclosed hinv (List.Subset.refl _) (P3.separated hinv.gap hinv.lohi)
      (ws := []) (fun _ _ => ⟨le_rfl,by simp⟩) bs hbs b hb
    cases hu : b.terminal with
    | ob => simp [hu,D4.kind] at hn
    | wd u =>
      obtain ⟨hu',hv'⟩ := he u hu
      let J := skeleton p.R z s
      change insert J.tmark J.strPiv.toFinset ⊆ Ico (J.first-1)
        (J.first-1 + (J.last + L.block.g - 1 + 1 - (J.first-1)))
      have hfirst : J.first = leftEdge b.stretch u := by
        simp only [J,IRec.first,skeleton,hz,ht,hu,termRec]
        cases b.stretch <;> rfl
      intro i hi
      rw [hfirst]
      simp only [J,skeleton,D4.mark,ht,hu,hz,mem_insert,List.mem_toFinset,List.mem_map] at hi
      have hil : leftEdge b.stretch u ≤ i ∧ i ≤ u.e := by
        rcases hi with rfl|⟨j,hj,rfl⟩
        · exact hu'
        · exact hv' _ hj
      have hl : J.last = u.e := by simp only [J,IRec.last,skeleton,ht,hu,termRec]
      rw [hl,mem_Ico]
      omega
  · contradiction

end Marks

end CritFPTAS.CA1V2J.P22.Dictionary
end
