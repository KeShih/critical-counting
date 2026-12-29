import CritFPTAS.CA1V2_P22_Dictionary

/-!
# CA-1 v2, P22. Reconstructing local permanent obstacles

The realizing row need not lie on the actual word. The positive reports
give one inclusion of the two local path sets. Contracting the demand for
the complement of that set gives the other. At an identification the
predecessor fields on the two ends and on any shared neighbour distinguish
the natural lag-two incidence. This is the two-sided form of P17's argument.
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P22.Dictionary
open AH ReadoutAsm CA2 Finset D11 SC.Phi
set_option maxHeartbeats 550000
set_option maxRecDepth 4096
variable {d : ℕ} (L : Plan d) (p : Par) (x : Instc d) (w v : Word d x.t)

def verdict (r : Record L p x) : ℂ :=
  ((demands L p x v r).map fun a => Remote.resolve x w a.1 a.2).prod

theorem verdict_iff (r : Record L p x) :
    verdict L p x w v r ≠ 0 ↔ ∀ a ∈ claims L p x v r.parts r.neg,
      absent x v ⟨atSite x v a.test.center,a.test,∅⟩ =
        absent x w ⟨atSite x w a.test.center,a.test,∅⟩ := by
  constructor
  · intro h a ha
    by_cases hn : a.test.bad.Nonempty
    · have hm : a.test ∈ ((claims L p x v r.parts r.neg).map Claim.test).toFinset.filter
          (fun z => z.bad.Nonempty) :=
        mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨a,ha,rfl⟩),hn⟩
      by_contra he
      apply h
      apply List.prod_eq_zero
      apply List.mem_map.mpr
      refine ⟨_,List.mem_map.mpr ⟨_,mem_toList.mpr hm,rfl⟩,?_⟩
      exact (Remote.resolve_iff x w a.test _).trans (if_neg he)
    · simp [absent,not_nonempty_iff_eq_empty.mp hn]
  · intro h
    suffices verdict L p x w v r = 1 by simp [this]
    apply List.prod_eq_one
    intro z hz
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hz
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hq
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (mem_filter.mp (mem_toList.mp ha)).1)
    exact (Remote.resolve_iff x w b.test _).trans (if_pos (h b hb))

theorem positive_path (r : Record L p x) (h : Agrees x w v (D11.required L p x v r.parts r.neg))
    (a : Claim x.V) (ha : a ∈ claims L p x v r.parts r.neg)
    (hp : a.positive ⊆ path x v) : a.positive ⊆ path x w := by
  intro u hu
  obtain ⟨i,hi,rfl⟩ := mem_image.mp (hp hu)
  obtain ⟨j,hj,he⟩ := h i (Nat.le_of_lt_succ (mem_range.mp hi))
    (mem_union_right _ (List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨a,ha,mem_toList.mpr hu⟩)))
  exact mem_image.mpr ⟨j,mem_range.mpr (Nat.lt_succ_of_le hj),congrArg Prod.fst he.symm⟩

theorem star_agreement (hw : x.P.live w) (r : Record L p x)
    (h : Agrees x w v (D11.required L p x v r.parts r.neg))
    (hc : verdict L p x w v r ≠ 0) (i : ℕ) (hi : i ∈ margin L p x v r.parts r.neg) :
    let U := x.P.gsBall 2 (D6.vertex x v i)
    Agrees x w v U ∧ Agrees x v w U := by
  let U := x.P.gsBall 2 (D6.vertex x v i)
  have ha : starClaim x v i ∈ claims L p x v r.parts r.neg :=
    List.mem_append_left _ (List.mem_map.mpr ⟨i,mem_toList.mpr hi,rfl⟩)
  have he := (verdict_iff L p x w v r).mp hc _ ha
  have hd : Disjoint (U \ path x v) (path x w) := by
    change decide (Disjoint (U \ path x v) (path x v)) =
      decide (Disjoint (U \ path x v) (path x w)) at he
    exact of_decide_eq_true (he.symm.trans (decide_eq_true Finset.disjoint_sdiff.symm))
  have hf : Agrees x w v U := by
    intro k hk hu
    have hpos : D6.vertex x v k ∈ (starClaim x v i).positive :=
      mem_inter.mpr ⟨hu,mem_image_of_mem _ (mem_range.mpr (Nat.lt_succ_of_le hk))⟩
    exact h k hk (mem_union_right _ (List.mem_toFinset.mpr
      (List.mem_flatMap.mpr ⟨_,ha,mem_toList.mpr hpos⟩)))
  refine ⟨hf,?_⟩
  intro k hk hu
  have hp : D6.vertex x w k ∈ path x v := by
    by_contra hn
    exact disjoint_left.mp hd (mem_sdiff.mpr ⟨hu,hn⟩)
      (mem_image_of_mem _ (mem_range.mpr (Nat.lt_succ_of_le hk)))
  obtain ⟨j,hj,hjv⟩ := mem_image.mp hp
  have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
  obtain ⟨m,hm,hmv⟩ := hf j hj' (hjv.symm ▸ hu)
  have e : m = k := Reports.simple x w hw m k hm hk
    ((congrArg Prod.fst hmv.symm).trans hjv)
  subst m
  exact ⟨_,hj',hmv.symm⟩

private theorem neighbour (u z : x.V) (h : x.P.GS.Adj u z) : z ∈ x.P.gsBall 2 u :=
  (x.P.mem_gsBall_iff 2 u z).mpr ⟨.cons h .nil,by simp⟩

private theorem adjacent_time (hv : x.P.live v) {i k j l : ℕ}
    (hi : i ≤ x.t) (hk : k ≤ x.t)
    (ha : Reports.raw x v i = Reports.raw x w j)
    (hb : Reports.raw x v k = Reports.raw x w l)
    (h : l = j+1) : k = i+1 := by
  subst l
  have hk' : k ≠ 0 := mt (left_edge x w v hb).mp (Nat.succ_ne_zero j)
  have hprev : D6.previous x v k = D6.previous x w (j+1) := congrArg (fun z => z.2.1) hb
  simp only [D6.previous,if_neg hk',Nat.succ_ne_zero,if_false,Nat.add_sub_cancel,
    Option.some.injEq] at hprev
  have hki := Reports.simple x v hv (k-1) i (by omega) hi
    (hprev.trans (congrArg Prod.fst ha.symm))
  omega

/-- If a common neighbour becomes a natural middle in the other word,
its predecessor shows that the very same incidence was natural here. -/
private theorem natural (hv : x.P.live v) {i k j l : ℕ}
    (hi : i ≤ x.t) (hk : k ≤ x.t) (hl : l ≤ x.t)
    (ha : Reports.raw x v i = Reports.raw x w j)
    (hb : Reports.raw x v k = Reports.raw x w l)
    {U : Finset x.V} (hr : Agrees x v w U) {z : x.V} (hz : z ∈ U)
    (h : l = j+2 ∧ z = D6.vertex x w (j+1)) :
    k = i+2 ∧ z = D6.vertex x v (i+1) := by
  obtain ⟨b,hb',he⟩ := hr (j+1) (by omega) (h.2 ▸ hz)
  have h₁ := adjacent_time x w v hv hi hb' ha he.symm rfl
  have h₂ := adjacent_time x w v hv hb' hk he.symm hb h.1
  subst b
  exact ⟨h₂,h.2.trans (congrArg Prod.fst he)⟩

private theorem identify (hv : x.P.live v) {i j : ℕ} (hi : i ≤ x.t) (hj : j ≤ x.t)
    (ha : Reports.raw x v i = Reports.raw x w j)
    (hf : Agrees x w v (x.P.gsBall 2 (D6.vertex x v i)))
    (hr : Agrees x v w (x.P.gsBall 2 (D6.vertex x v i))) :
    ((range (x.t+1)).filter (identP x.P.GS (D6.vertex x v) i)).Nonempty →
    ((range (x.t+1)).filter (identP x.P.GS (D6.vertex x w) j)).Nonempty := by
  rintro ⟨k,hk⟩
  obtain ⟨hkt,hne,hh⟩ := mem_filter.mp hk
  have hk := Nat.le_of_lt_succ (mem_range.mp hkt)
  have hu : D6.vertex x v k ∈ x.P.gsBall 2 (D6.vertex x v i) := by
    rcases hh with ⟨_,h⟩|⟨z,hz,hz',_⟩
    · exact neighbour x _ _ h
    · exact (x.P.mem_gsBall_iff 2 _ _).mpr ⟨.cons hz (.cons hz'.symm .nil),by simp⟩
  obtain ⟨l,hl,hb⟩ := hf k hk hu
  have e₁ : D6.vertex x v i = D6.vertex x w j := congrArg Prod.fst ha
  have e₂ : D6.vertex x v k = D6.vertex x w l := congrArg Prod.fst hb
  have hn : j ≠ l := by
    rintro rfl
    exact hne (Reports.simple x v hv i k hi hk (e₁.trans e₂.symm))
  refine ⟨l,mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hl),hn,?_⟩⟩
  rcases hh with ⟨hgap,h⟩|⟨z,hz,hz',hd⟩
  · refine Or.inl ⟨?_,by rwa [← e₁,← e₂]⟩
    by_contra he
    rcases lt_or_gt_of_ne hn with h|h
    · have := adjacent_time x w v hv hi hk ha hb (by omega)
      omega
    · have := adjacent_time x w v hv hk hi hb ha (by omega)
      omega
  · refine Or.inr ⟨z,by rwa [← e₁],by rwa [← e₂],?_⟩
    have hm := neighbour x _ _ hz
    exact fun h => hd (h.imp (natural x w v hv hi hk hl ha hb hr hm)
      (natural x w v hv hk hi hj hb ha hr hm))

private theorem missing {i j : ℕ} (hi : i ≤ x.t) (hj : j ≤ x.t)
    (ha : Reports.raw x v i = Reports.raw x w j) :
    i ∈ SCB25.missBare x.P v ↔ j ∈ SCB25.missBare x.P w := by
  classical
  have h₁ := left_edge x w v ha
  have h₂ := right_edge x w v ha
  have e : D6.vertex x v i = D6.vertex x w j := congrArg Prod.fst ha
  have hp : D6.previous x v i = D6.previous x w j := congrArg (fun z => z.2.1) ha
  simp only [SCB25.missBare,mem_filter,mem_Icc]
  by_cases h : i = 0
  · simp [h,h₁.mp h]
  have h' : j ≠ 0 := mt h₁.mpr h
  simp only [D6.previous,if_neg h,if_neg h',Option.some.injEq] at hp
  change SCB25.bareVtx x.P v (i-1) = SCB25.bareVtx x.P w (j-1) at hp
  change SCB25.bareVtx x.P v i = SCB25.bareVtx x.P w j at e
  rw [hp,e]
  exact and_congr (by omega) Iff.rfl

theorem permanent (hw : x.P.live w) (hv : x.P.live v) (r : Record L p x)
    (h : Agrees x w v (D11.required L p x v r.parts r.neg))
    (hc : verdict L p x w v r ≠ 0) (i : ℕ) (hi : i ∈ margin L p x v r.parts r.neg)
    (j : ℕ) (hj : j ≤ x.t) (he : D6.vertex x v i = D6.vertex x w j) :
    i ∈ permanents x.P v ↔ j ∈ permanents x.P w := by
  classical
  have hit : i ≤ x.t := by
    obtain ⟨k,_,hk⟩ := mem_biUnion.mp hi
    exact (mem_Icc.mp hk).2.trans (min_le_left _ _)
  have ha := raw_at x w v hw h hit hj (mem_union_left _ (mem_image.mpr
    ⟨_,mem_union_left _ (mem_union_left _ hi),rfl⟩)) he
  obtain ⟨hf,hr⟩ := star_agreement L p x w v hw r h hc i hi
  have hident := identify x w v hv hit hj ha hf hr
  rw [he] at hf hr
  have hident' := identify x v w hw hj hit ha.symm hr hf
  have hfirst := left_edge x w v ha
  have hlast := right_edge x w v ha
  simp only [permanents,SCB25.piBare,SCB25.permBare,PermOf,mem_union,mem_insert,
    mem_singleton,mem_filter,mem_range,Nat.lt_succ_of_le hit,Nat.lt_succ_of_le hj,true_and]
  exact or_congr (or_congr (or_congr hfirst (by omega)) (missing x w v hit hj ha))
    ⟨hident,hident'⟩


/-- Transport a possibly clipped band. The equality of sums records
the signed offset without any natural-number subtraction convention. -/
theorem transport_band (hw : x.P.live w) (hv : x.P.live v)
    {U : Finset x.V} (h : Agrees x w v U) {i j R : ℕ} (hi : i ≤ x.t) (hj : j ≤ x.t)
    (hu : sites x v (band x.t i R) ⊆ U) (he : D6.vertex x v i = D6.vertex x w j)
    (a b : ℕ) (hab : a+j = b+i) :
    (a ∈ band x.t i R ↔ b ∈ band x.t j R) ∧
      (a ∈ band x.t i R → Reports.raw x v a = Reports.raw x w b) := by
  have h₁ := before_len x w v hw h hi hj hu he
  have h₂ := after_len x w v hw hv h hi hj hu he
  simp only [band,mem_Icc]
  refine ⟨by omega,?_⟩
  intro ha
  by_cases hle : a ≤ i
  · have e := backward x w v hw h hi hj hu he (i-a) (by omega)
    rwa [show i-(i-a) = a by omega,show j-(i-a) = b by omega] at e
  · have e := forward x w v hw hv h hi hj hu he (a-i) (by omega)
    rwa [show min x.t (i+(a-i)) = a by omega,show min x.t (j+(a-i)) = b by omega] at e

theorem obstruction (hw : x.P.live w) (hv : x.P.live v) (r : Record L p x)
    (h : Agrees x w v (D11.required L p x v r.parts r.neg))
    (hc : verdict L p x w v r ≠ 0) {i j : ℕ} (hit : i ≤ x.t)
    (hi : i ∈ core L p x v r.parts r.neg)
    (hj : j ≤ x.t) (he : D6.vertex x v i = D6.vertex x w j) :
    i ∈ obsOf L.block.g (permanents x.P v) ↔
      j ∈ obsOf L.block.g (permanents x.P w) := by
  have hmargin (k : ℕ) (hk : k ∈ band x.t i (L.block.g+2)) :
      k ∈ margin L p x v r.parts r.neg := mem_biUnion.mpr ⟨i,hi,hk⟩
  have hu : sites x v (band x.t i (L.block.g+2)) ⊆ D11.required L p x v r.parts r.neg := by
    intro z hz
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hz
    exact mem_union_left _ (mem_image_of_mem _ (mem_union_left _
      (mem_union_left _ (hmargin _ hk))))
  have h₁ := before_len x w v hw h hit hj hu he
  have shift (a b : ℕ) (hab : a+j = b+i) (hs : a ∈ band x.t i (L.block.g+2) ∨
      b ∈ band x.t j (L.block.g+2)) :
      (a ∈ permanents x.P v ∧ i ∈ padIv L.block.g a a) ↔
      (b ∈ permanents x.P w ∧ j ∈ padIv L.block.g b b) := by
    obtain ⟨ht,he'⟩ := transport_band x w v hw hv h hit hj hu he a b hab
    have ha := hs.elim id ht.mpr
    have hb := (mem_Icc.mp (ht.mp ha)).2.trans (min_le_left _ _)
    rw [permanent L p x w v hw hv r h hc a (hmargin _ ha) b hb (congrArg Prod.fst (he' ha))]
    simp only [padIv,ell0,mem_Icc]
    have h₂ := left_edge x w v (he' ha)
    have h₃ := left_edge x w v (raw_at x w v hw h hit hj
      (Contour.core_mem p x L v _ _ _ hit hi) he)
    exact and_congr Iff.rfl (by omega)
  constructor
  · intro hm
    obtain ⟨a,ha,hp⟩ := mem_biUnion.mp hm
    have hat := Nat.le_of_lt_succ (mem_range.mp (permBare_subset_range x.P v ha))
    have hpa := hp
    simp only [padIv,ell0,mem_Icc] at hpa
    obtain ⟨hm,hb⟩ := (shift a (a+j-i) (by omega) (Or.inl (mem_Icc.mpr (by omega)))).mp ⟨ha,hp⟩
    exact mem_biUnion.mpr ⟨_,hm,hb⟩
  · intro hm
    obtain ⟨b,hb,hp⟩ := mem_biUnion.mp hm
    have hbt := Nat.le_of_lt_succ (mem_range.mp (permBare_subset_range x.P w hb))
    have hpb := hp
    simp only [padIv,ell0,mem_Icc] at hpb
    obtain ⟨hm,ha⟩ := (shift (b+i-j) b (by omega) (Or.inr (mem_Icc.mpr (by omega)))).mpr ⟨hb,hp⟩
    exact mem_biUnion.mpr ⟨_,hm,ha⟩


/-- Positive reports for each site in a contiguous interval determine
the same offset for every site. Simplicity in the realizing word
prevents skipping a step in the observed word. -/
theorem interval_shift (hw : x.P.live w)
    {U : Finset x.V} (h : Agrees x w v U) {s l : ℕ}
    (hb : s+l ≤ x.t+1) (hu : sites x v (Ico s (s+l)) ⊆ U)
    (k : ℕ) (hk : k < l) {j : ℕ} (hj : j ≤ x.t) (he : D6.vertex x v s = D6.vertex x w j) :
    j+k ≤ x.t ∧ Reports.raw x v (s+k) = Reports.raw x w (j+k) := by
  have get (a : ℕ) (ha : a < l) : D6.vertex x v (s+a) ∈ U :=
    hu (mem_image_of_mem _ (mem_Ico.mpr (by omega)))
  induction k with
  | zero => exact ⟨hj,raw_at x w v hw h (by omega) hj (get 0 hk) he⟩
  | succ k ih =>
    obtain ⟨hj',he'⟩ := ih (by omega)
    obtain ⟨m,hm,hem⟩ := h _ (by omega : s+(k+1) ≤ x.t) (get (k+1) hk)
    have hh := adjacent_time x v w hw hj' hm he'.symm hem.symm rfl
    subst m
    exact ⟨hm,hem⟩

open AH.N in
theorem key_pad (n : Name L p x) :
    n.val.key.padPos = (iv L p x n).times := by
  rw [SchedInterval.times,(D9.iv_data L p x n).1,(D9.iv_data L p x n).2.1]
  rfl

private theorem pad_bounds (n : Name L p x) :
    n.val.key.st + n.val.key.len ≤ x.t+1 ∧ n.val.key.off < n.val.key.len := by
  have hp : (iv L p x n).start.val + (iv L p x n).len ≤ x.t+1 := (iv L p x n).property
  rw [(D9.iv_data L p x n).1,(D9.iv_data L p x n).2.1] at hp
  have hm := AH.N.rd5_mean_procTime_mem (iv L p x n)
  rw [← key_pad L p x,D9.proc_eq] at hm
  exact ⟨hp,Nat.lt_of_add_lt_add_left (mem_Ico.mp hm).2⟩

/-- Across two words a common physical key may occur at two different
times. Once the padding has been reported, all its sites correspond. -/
theorem pad_match (hw : x.P.live w) (hv : x.P.live v) (r : Record L p x)
    (h : Agrees x w v (D11.required L p x v r.parts r.neg))
    (n m : Name L p x) (hn : D9.address L p x v n ∈ r.neg)
    (he : key L p x v n = key L p x w m) :
    n.val.key.len = m.val.key.len ∧ ∀ k < n.val.key.len,
      Reports.raw x v (n.val.key.st + k) = Reports.raw x w (m.val.key.st + k) := by
  rw [D9.key_eq,D9.key_eq] at he
  obtain ⟨hvtx,hcode⟩ := Prod.mk.inj he
  simp only [relative,D7.spelling,List.cons_append,List.nil_append,List.cons.injEq] at hcode
  have hl : n.val.key.len = m.val.key.len := hcode.2.1
  have ho : n.val.key.off = m.val.key.off := hcode.2.2.1
  obtain ⟨hs,hoff⟩ := pad_bounds L p x n
  have hm := (pad_bounds L p x m).1
  have hu : sites x v n.val.key.padPos ⊆ D11.required L p x v r.parts r.neg := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    have ht := (mem_Ico.mp hi).2.trans_le hs
    refine Contour.core_mem p x L v _ _ i (Nat.le_of_lt_succ ht)
      (mem_union_right _ (mem_biUnion.mpr ⟨_,hn,?_⟩))
    rwa [address_pad L p x v hv,← key_pad]
  obtain ⟨j,hj,he'⟩ := h n.val.key.st (by omega)
    (hu (mem_image_of_mem _ (mem_Ico.mpr (by omega))))
  have hall := fun k hk => interval_shift x w v hw h hs hu k hk hj (congrArg Prod.fst he')
  obtain ⟨hj',hjv⟩ := hall _ hoff
  rw [D9.proc_eq,D9.proc_eq,← ho] at hvtx
  have ht := Reports.simple x w hw _ _ hj' (by omega : m.val.key.st+n.val.key.off ≤ x.t)
    ((congrArg Prod.fst hjv.symm).trans hvtx)
  have hjm : j = m.val.key.st := Nat.add_right_cancel ht
  subst j
  exact ⟨hl,fun k hk => (hall k hk).2⟩

theorem permanent_ban (hw : x.P.live w) (hv : x.P.live v) (r : Record L p x)
    (h : Agrees x w v (D11.required L p x v r.parts r.neg))
    (hc : verdict L p x w v r ≠ 0) (n m : Name L p x) (hn : D9.address L p x v n ∈ r.neg)
    (he : key L p x v n = key L p x w m) :
    ban L p x v [] n ↔ ban L p x w [] m := by
  obtain ⟨hl,hshift⟩ := pad_match L p x w v hw hv r h n m hn he
  have hs := (pad_bounds L p x n).1
  have ht := (pad_bounds L p x m).1
  have shift (k : ℕ) (hk : k < n.val.key.len) :
      n.val.key.st+k ∈ obsOf L.block.g (permanents x.P v) ↔
      m.val.key.st+k ∈ obsOf L.block.g (permanents x.P w) := by
    refine obstruction L p x w v hw hv r h hc (by omega) ?_ (by omega)
      (congrArg Prod.fst (hshift k hk))
    refine mem_union_right _ (mem_biUnion.mpr ⟨_,hn,?_⟩)
    rw [address_pad L p x v hv,← key_pad]
    exact mem_Ico.mpr (by omega)
  simp only [ban,D9.forbidden,List.not_mem_nil,false_and,exists_false,or_false,not_disjoint_iff]
  constructor
  · rintro ⟨i,hi,hp⟩
    obtain ⟨ha,hb⟩ := mem_Ico.mp hi
    have h' := (shift (i-n.val.key.st) (by omega)).mp (by rwa [Nat.add_sub_of_le ha])
    exact ⟨_,mem_Ico.mpr (by omega),h'⟩
  · rintro ⟨i,hi,hp⟩
    obtain ⟨ha,hb⟩ := mem_Ico.mp hi
    have h' := (shift (i-m.val.key.st) (by omega)).mpr (by rwa [Nat.add_sub_of_le ha])
    exact ⟨_,mem_Ico.mpr (by omega),h'⟩


/-- After the sign average, every surviving address has a realization
on the actual word. For a correction-only row this suffices to transfer
all ban tests, regardless of the numerical preimages of the addresses. -/
theorem transfer_corrections (hw : x.P.live w) (hv : x.P.live v) (r : Record L p x)
    (hr : r ∈ records L p x v) (he : r.parts = [])
    (h : Agrees x w v (D11.required L p x v r.parts r.neg))
    (hc : verdict L p x w v r ≠ 0)
    (hrange : r.neg ⊆ chosen L p x w univ)
    (hd : (r.neg : Set (D7.SignAddr L p x)).Pairwise
      (fun a b => Disjoint (D11.pad x w a.val) (D11.pad x w b.val))) :
    r.neg ∈ affordable L p x w [] := by
  classical
  have hs := (Contour.record_data p x L v r hr).2.1
  rw [he] at hs
  obtain ⟨ha,hlen,_⟩ := mem_filter.mp hs
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr ?_,hlen,hd⟩,by
    simpa [D8.zGrade] using hlen⟩
  intro a hmem
  obtain ⟨m,_,rfl⟩ := mem_image.mp (hrange hmem)
  have hprev := mem_powerset.mp ha hmem
  obtain ⟨n,hn,hk⟩ := mem_image.mp (mem_filter.mp hprev).2
  have hne : D9.address L p x v n = D9.address L p x w m := Subtype.ext hk
  apply (address_banned L p x w [] hw m).mpr
  exact (permanent_ban L p x w v hw hv r h hc n m (hne.symm ▸ hmem) hk).mp (mem_filter.mp hn).2


/-! ## Correction-only rows on the observed path -/

/-- Two sets of chronological indices select the same physical moves.
Their orders need not agree on disjoint intervals. -/
def Aligned (A B : Finset ℕ) : Prop :=
  A.image (Reports.raw x v) = B.image (Reports.raw x w)

private theorem aligned_union {A B : Finset ℕ} (h : Aligned x w v A B)
    {f g : ℕ → Finset ℕ}
    (hh : ∀ i ∈ A, ∀ j ∈ B, Reports.raw x v i = Reports.raw x w j →
      Aligned x w v (f i) (g j)) :
    Aligned x w v (A.biUnion f) (B.biUnion g) := by
  unfold Aligned at *
  ext z
  constructor
  · intro hz
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
    obtain ⟨i,hi,ha⟩ := mem_biUnion.mp ha
    obtain ⟨j,hj,he⟩ := mem_image.mp (h ▸ mem_image_of_mem (Reports.raw x v) hi :
      Reports.raw x v i ∈ B.image (Reports.raw x w))
    have hm := mem_image_of_mem (Reports.raw x v) ha
    rw [hh i hi j hj he.symm] at hm
    obtain ⟨b,hb,hb'⟩ := mem_image.mp hm
    exact mem_image.mpr ⟨_,mem_biUnion.mpr ⟨j,hj,hb⟩,hb'⟩
  · intro hz
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
    obtain ⟨j,hj,ha⟩ := mem_biUnion.mp ha
    obtain ⟨i,hi,he⟩ := mem_image.mp (h.symm ▸ mem_image_of_mem (Reports.raw x w) hj :
      Reports.raw x w j ∈ A.image (Reports.raw x v))
    have hm := mem_image_of_mem (Reports.raw x w) ha
    rw [← hh i hi j hj he] at hm
    obtain ⟨b,hb,hb'⟩ := mem_image.mp hm
    exact mem_image.mpr ⟨_,mem_biUnion.mpr ⟨i,hi,hb⟩,hb'⟩

theorem aligned_band (hw : x.P.live w) (hv : x.P.live v)
    {U : Finset x.V} (h : Agrees x w v U) {i j R : ℕ} (hi : i ≤ x.t) (hj : j ≤ x.t)
    (hu : sites x v (band x.t i R) ⊆ U) (he : D6.vertex x v i = D6.vertex x w j) :
    Aligned x w v (band x.t i R) (band x.t j R) := by
  have h₁ := before_len x w v hw h hi hj hu he
  unfold Aligned
  ext z
  constructor
  · intro hz
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
    have := mem_Icc.mp ha
    obtain ⟨hab,heq⟩ := transport_band x w v hw hv h hi hj hu he a (a+j-i) (by omega)
    exact mem_image.mpr ⟨_,hab.mp ha,(heq ha).symm⟩
  · intro hz
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hz
    have := mem_Icc.mp hb
    obtain ⟨hab,heq⟩ := transport_band x w v hw hv h hi hj hu he (b+i-j) b (by omega)
    exact mem_image.mpr ⟨_,hab.mpr hb,heq (hab.mpr hb)⟩

section Matched
variable (hw : x.P.live w) (hv : x.P.live v) (r : Record L p x)
  (hr : r ∈ records L p x v)
  (h : Agrees x w v (D11.required L p x v r.parts r.neg))
  (hc : verdict L p x w v r ≠ 0) (hrange : r.neg ⊆ chosen L p x w univ)

include hw hv hr h hrange in
theorem aligned_pad (a : D7.SignAddr L p x) (ha : a ∈ r.neg) :
    Aligned x w v (D11.pad x v a.val) (D11.pad x w a.val) ∧
      D11.pad x v a.val ⊆ range (x.t+1) ∧ D11.pad x w a.val ⊆ range (x.t+1) := by
  classical
  obtain ⟨m,_,rfl⟩ := mem_image.mp (hrange ha)
  have hs := (Contour.record_data p x L v r hr).2.1
  have hpos := mem_powerset.mp (mem_filter.mp hs).1 ha
  obtain ⟨n,_,hk⟩ := mem_image.mp (mem_filter.mp hpos).2
  have e : D9.address L p x v n = D9.address L p x w m := Subtype.ext hk
  obtain ⟨hl,hshift⟩ := pad_match L p x w v hw hv r h n m (e.symm ▸ ha) hk
  rw [address_pad L p x w hw,← e,address_pad L p x v hv,← key_pad,← key_pad]
  have hs := (pad_bounds L p x n).1
  have ht := (pad_bounds L p x m).1
  refine ⟨?_,fun _ hi => mem_range.mpr ((mem_Ico.mp hi).2.trans_le hs),
    fun _ hi => mem_range.mpr ((mem_Ico.mp hi).2.trans_le ht)⟩
  unfold Aligned
  ext z
  constructor
  · intro hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    obtain ⟨ha,hb⟩ := mem_Ico.mp hi
    have hm := hshift (i-n.val.key.st) (by omega)
    rw [Nat.add_sub_of_le ha] at hm
    exact mem_image.mpr ⟨_,mem_Ico.mpr (by omega),hm.symm⟩
  · intro hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    obtain ⟨ha,hb⟩ := mem_Ico.mp hi
    have hm := hshift (i-m.val.key.st) (by omega)
    rw [Nat.add_sub_of_le ha] at hm
    exact mem_image.mpr ⟨_,mem_Ico.mpr (by omega),hm⟩

private theorem margin_sub {T : D11.Signs L p x} (hT : T ⊆ r.neg) :
    margin L p x v [] T ⊆ margin L p x v r.parts r.neg := by
  intro z hz
  obtain ⟨i,hi,hz⟩ := mem_biUnion.mp hz
  simp only [core,List.flatMap_nil,List.toFinset_nil,empty_union] at hi
  obtain ⟨a,ha,hi⟩ := mem_biUnion.mp hi
  exact mem_biUnion.mpr ⟨i,mem_union_right _ (mem_biUnion.mpr ⟨a,hT ha,hi⟩),hz⟩

include hw hv hr h hrange in
theorem aligned_margin {T : D11.Signs L p x} (hT : T ⊆ r.neg) :
    Aligned x w v (margin L p x v [] T) (margin L p x w [] T) := by
  have hh := fun a ha => aligned_pad L p x w v hw hv r hr h hrange a (hT ha)
  have hcore : Aligned x w v (core L p x v [] T) (core L p x w [] T) := by
    simp only [core,List.flatMap_nil,List.toFinset_nil,empty_union,Aligned,Finset.biUnion_image]
    exact biUnion_congr rfl fun a ha => (hh a ha).1
  unfold margin
  apply aligned_union x w v hcore
  intro i hi j hj he
  have hit : i ≤ x.t := by
    simp only [core,List.flatMap_nil,List.toFinset_nil,empty_union] at hi
    obtain ⟨a,ha,hh'⟩ := mem_biUnion.mp hi
    exact Nat.le_of_lt_succ (mem_range.mp ((hh a ha).2.1 hh'))
  have hjt : j ≤ x.t := by
    simp only [core,List.flatMap_nil,List.toFinset_nil,empty_union] at hj
    obtain ⟨a,ha,hh'⟩ := mem_biUnion.mp hj
    exact Nat.le_of_lt_succ (mem_range.mp ((hh a ha).2.2 hh'))
  refine aligned_band x w v hw hv h hit hjt ?_ (congrArg Prod.fst he)
  intro z hz
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hz
  have hm := margin_sub L p x v r hT (mem_biUnion.mpr ⟨i,hi,hk⟩)
  exact mem_union_left _ (mem_image_of_mem _ (mem_union_left _ (mem_union_left _ hm)))

end Matched


theorem Aligned.sites_eq {A B : Finset ℕ} (h : Aligned x w v A B) :
    sites x v A = sites x w B := by
  have he := congrArg (Finset.image Prod.fst) h
  rw [image_image,image_image] at he
  exact he

theorem Aligned.map_eq {A B : Finset ℕ} (h : Aligned x w v A B)
    {α : Type} [DecidableEq α] (f g : ℕ → α)
    (hh : ∀ i ∈ A, ∀ j ∈ B, Reports.raw x v i = Reports.raw x w j → f i = g j) :
    A.image f = B.image g := by
  unfold Aligned at h
  ext z
  constructor
  · intro hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    have hm := mem_image_of_mem (Reports.raw x v) hi
    rw [h] at hm
    obtain ⟨j,hj,he⟩ := mem_image.mp hm
    exact mem_image.mpr ⟨j,hj,(hh i hi j hj he.symm).symm⟩
  · intro hz
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
    have hm := mem_image_of_mem (Reports.raw x w) hj
    rw [← h] at hm
    obtain ⟨i,hi,he⟩ := mem_image.mp hm
    exact mem_image.mpr ⟨i,hi,hh i hi j hj he⟩

section Matched
variable (hw : x.P.live w) (hv : x.P.live v) (r : Record L p x)
  (hr : r ∈ records L p x v)
  (h : Agrees x w v (D11.required L p x v r.parts r.neg))
  (hc : verdict L p x w v r ≠ 0) (hrange : r.neg ⊆ chosen L p x w univ)

include hw h hc in
theorem star_eq {i j : ℕ} (hi : i ∈ margin L p x v r.parts r.neg)
    (he : Reports.raw x v i = Reports.raw x w j) :
    (starClaim x v i).test = (starClaim x w j).test ∧
      (starClaim x v i).positive = (starClaim x w j).positive := by
  have eq : D6.vertex x v i = D6.vertex x w j := congrArg Prod.fst he
  obtain ⟨hf,hb⟩ := star_agreement L p x w v hw r h hc i hi
  let U := x.P.gsBall 2 (D6.vertex x v i)
  have hpath (u : x.V) (hu : u ∈ U) : u ∈ path x v ↔ u ∈ path x w := by
    constructor
    · intro hz
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hz
      obtain ⟨l,hl,he'⟩ := hf k (Nat.le_of_lt_succ (mem_range.mp hk)) hu
      exact mem_image.mpr ⟨l,mem_range.mpr (Nat.lt_succ_of_le hl),congrArg Prod.fst he'.symm⟩
    · intro hz
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hz
      obtain ⟨l,hl,he'⟩ := hb k (Nat.le_of_lt_succ (mem_range.mp hk)) hu
      exact mem_image.mpr ⟨l,mem_range.mpr (Nat.lt_succ_of_le hl),congrArg Prod.fst he'.symm⟩
  have ha : U \ path x v = U \ path x w := by
    ext u
    simp only [mem_sdiff]
    exact and_congr_right fun hu => not_congr (hpath u hu)
  have hb' : U ∩ path x v = U ∩ path x w := by
    ext u
    simp only [mem_inter]
    exact and_congr_right (hpath u)
  simp only [starClaim,← eq]
  exact ⟨by rw [show x.P.gsBall 2 (D6.vertex x v i) = U from rfl,ha],hb'⟩

private theorem empty_required (T : D11.Signs L p x) :
    D11.required L p x w [] T =
      sites x w (margin L p x w [] T ∪
        (margin L p x w [] T).biUnion (fun i => band x.t i 7)) ∪
      ((margin L p x w [] T).image (fun i => (starClaim x w i).positive)).biUnion id := by
  ext z
  simp [D11.required,sites,claims,starClaim,Probe.width]

include hw hv hr h hc hrange in
theorem transfer_required {T : D11.Signs L p x} (hT : T ⊆ r.neg) :
    D11.required L p x v [] T = D11.required L p x w [] T := by
  have hm := aligned_margin L p x w v hw hv r hr h hrange hT
  have hp := Aligned.map_eq x w v hm (fun i => (starClaim x v i).positive)
    (fun j => (starClaim x w j).positive)
    (fun _ hi _ _ he => (star_eq L p x w v hw r h hc (margin_sub L p x v r hT hi) he).2)
  have he : Aligned x w v
      ((margin L p x v [] T).biUnion (fun i => band x.t i 7))
      ((margin L p x w [] T).biUnion (fun j => band x.t j 7)) := by
    apply aligned_union x w v hm
    intro i hi j hj e
    have ha : starClaim x v i ∈ claims L p x v r.parts r.neg :=
      List.mem_append_left _ (List.mem_map.mpr ⟨_,mem_toList.mpr (margin_sub L p x v r hT hi),rfl⟩)
    obtain ⟨_,_,hi⟩ := mem_biUnion.mp hi
    obtain ⟨_,_,hj⟩ := mem_biUnion.mp hj
    refine aligned_band x w v hw hv h ((mem_Icc.mp hi).2.trans (min_le_left _ _))
      ((mem_Icc.mp hj).2.trans (min_le_left _ _)) ?_ (congrArg Prod.fst e)
    intro z hz
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hz
    exact mem_union_left _ (mem_image.mpr ⟨_,mem_union_left _ (mem_union_right _
      (List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨_,ha,mem_toList.mpr hk⟩))),rfl⟩)
  rw [empty_required,empty_required,hp]
  refine congrArg₂ (fun a b : Finset x.V => a ∪ b) ?_ rfl
  apply Aligned.sites_eq
  unfold Aligned at hm he ⊢
  rw [Finset.image_union,Finset.image_union,hm,he]

include hw hv hr h hc hrange in
theorem transfer_footprints {T : D11.Signs L p x} (hT : T ⊆ r.neg) :
    footprints L p x v [] T = footprints L p x w [] T := by
  simp only [footprints,List.map_nil,List.nil_append]
  apply List.map_congr_left
  intro a ha
  exact transfer_required L p x w v hw hv r hr h hc hrange
    (singleton_subset_iff.mpr (hT (mem_toList.mp ha)))

include hw hv hr h hc hrange in
theorem transfer_demands (he : r.parts = []) :
    demands L p x v r = demands L p x w r := by
  have hm := aligned_margin L p x w v hw hv r hr h hrange (Subset.refl r.neg)
  have hp := Aligned.map_eq x w v hm (fun i => (starClaim x v i).test)
    (fun j => (starClaim x w j).test)
    (fun _ hi _ _ he' => (star_eq L p x w v hw r h hc
      (margin_sub L p x v r (Subset.refl _) hi) he').1)
  have ha : asked L p x v r = asked L p x w r := by
    ext a
    have ha := Finset.ext_iff.mp hp a
    simpa [asked,he,claims] using and_congr ha (Iff.rfl (a := a.bad.Nonempty))
  unfold demands
  dsimp only
  rw [show ((claims L p x w r.parts r.neg).map Claim.test).toFinset.filter
    (fun a => a.bad.Nonempty) = asked L p x v r from ha.symm]
  apply List.map_congr_left
  intro a hmem
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp
    (List.mem_toFinset.mp (mem_filter.mp (mem_toList.mp hmem)).1)
  exact congrArg (Prod.mk b.test) ((verdict_iff L p x w v r).mp hc _ hb)

end Matched

end CritFPTAS.CA1V2J.P22.Dictionary
end
