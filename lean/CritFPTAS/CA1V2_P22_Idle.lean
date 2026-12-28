import CritFPTAS.CA1V2_P22_Zero

/-!
# CA-1 v2, P22. The all-default coefficient of the actual register sum

Without a negative sign or a positive z degree, a selected record
cannot contribute. The phase projection then excludes every late
creation. Early openings and flags have no consumer left, and no
late close is possible from the initial state.
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P22.Run
open Finset AH AH.N ReadoutAsm CA2 SC.Phi D11 Trace
open D10 (Trial Code)
set_option maxHeartbeats 600000
set_option maxRecDepth 4096

variable {d m : ℕ} {L : Plan d} {p : Par} {x : Instc d}

def orphan : Write (Des L p x) → Prop
  | .early _ _ f => f ≠ .empty
  | .late _ e _ => e = true

def dormant (s : Step L p x) : Prop :=
  ∀ t ∈ s.e, t.neg = [] → t.pol ∉ rd5i_I 0 →
    t.full = [] ∧ (t.opens = [] → s.writes ≠ [] ∧ ∀ a ∈ s.writes, orphan a)

theorem prod_step (s : Step L p x) (l : List (Step L p x))
    (hs : dormant s) (hl : l ≠ [] → dormant (combine l)) : dormant (combine (s::l)) := by
  intro t ht hn hp
  change t ∈ times s.e (combine l).e at ht
  obtain ⟨a,ha,ht⟩ := List.mem_flatMap.mp ht
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ht
  obtain ⟨ha',hb'⟩ := List.append_eq_nil_iff.mp hn
  have ha'' := hs a ha ha' (fun h => hp (Ideal.mul_mem_right _ _ h))
  have hb'' : b.full = [] ∧ (b.opens = [] → ∀ a ∈ (combine l).writes, orphan a) := by
    by_cases he : l = []
    · subst l
      have h : b = {pol := 1} := List.mem_singleton.mp hb
      simp [h,combine]
    · have hh := hl he b hb hb' (fun h => hp (Ideal.mul_mem_left _ _ h))
      exact ⟨hh.1,fun h => (hh.2 h).2⟩
  refine ⟨by simp [Term.join,ha''.1,hb''.1],?_⟩
  intro ho
  obtain ⟨ho₁,ho₂⟩ := List.append_eq_nil_iff.mp ho
  change s.writes ++ (combine l).writes ≠ [] ∧ ∀ a ∈ s.writes ++ (combine l).writes, orphan a
  exact ⟨fun h => (ha''.2 ho₁).1 (List.append_eq_nil_iff.mp h).1,
    fun a h => (List.mem_append.mp h).elim ((ha''.2 ho₁).2 a) (hb''.2 ho₂ a)⟩

theorem prod_dormant (rs : List (List (Step L p x)))
    (h : ∀ r ∈ rs, ∀ s ∈ r, dormant s)
    (l : List (Step L p x)) (hl : l ∈ D4.product rs) (hne : rs ≠ []) :
    dormant (combine l) := by
  induction rs generalizing l with
  | nil => contradiction
  | cons r rs ih =>
    obtain ⟨s,hs,hh⟩ := List.mem_flatMap.mp hl
    obtain ⟨l,hl',rfl⟩ := List.mem_map.mp hh
    apply prod_step _ _ (h _ List.mem_cons_self s hs)
    intro hn
    apply ih (fun t ht => h _ (List.mem_cons_of_mem _ ht)) l hl'
    rintro rfl
    exact hn (List.mem_singleton.mp hl')

variable (Q : Quadrature d m) (L : Plan d) (p : Par) (x : Instc d)
  (w : Word d x.t) (ρ : Fin x.t → Fin m) (u : Base L p x)
  (f : Priorities x m) (g : Context x) (b : Trial) (s : Code d)

theorem designated_positive (hx : RecordSum.EmptyLaw L p x) (hw : x.P.live w)
    (a : Record L p x) (ha : a ∈ records L p x w)
    (e : Step L p x) (he : e ∈ designate Q L p x w u f a) :
    ∀ t ∈ e.e, t.neg = [] → t.pol ∈ rd5i_I 0 := by
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp he
  intro t ht hn
  obtain ⟨b,hb,ht⟩ := List.mem_flatMap.mp ht
  obtain ⟨c,_,rfl⟩ := List.mem_map.mp ht
  obtain ⟨i,hi,hb⟩ := List.mem_flatMap.mp hb
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hb
  have hi' := (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp hn).1).1
  obtain ⟨k,hk,hi⟩ := List.mem_flatMap.mp hi
  obtain ⟨l,_,rfl⟩ := List.mem_map.mp hi
  have hneg := (List.append_eq_nil_iff.mp hi').1
  obtain rfl := List.mem_singleton.mp hk
  change a.neg.toList = [] at hneg
  have hn' := Finset.toList_eq_nil.mp hneg
  obtain ⟨hparts,_,hconn⟩ := Contour.record_data p x L w a ha
  have hh : D8.zGrade a.parts ≠ 0 := by
    intro hz
    have hm := (hx w hw).2 _ hparts hz
    have h := hconn.1
    simp [hm,hn',footprints] at h
  obtain rfl := List.mem_singleton.mp hj
  apply Ideal.mul_mem_right
  apply Ideal.mul_mem_left
  apply rd5i_mem_I.mpr
  intro ν hν
  rw [parts_grade Q L p x w _ u.fixed a.parts ν hν]
  exact Nat.one_le_iff_ne_zero.mpr hh

theorem lookup_dormant (hx : RecordSum.EmptyLaw L p x) :
    ∀ e ∈ Trace.lookup Q L p x u f g s, dormant e := by
  classical
  simp only [Trace.lookup]
  split
  · simp
  · rename_i v rs he
    obtain ⟨w,hw,hv⟩ := List.mem_map.mp (List.mem_of_find?_eq_some he)
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hv
    intro e he
    obtain ⟨a,ha,he⟩ := List.mem_flatMap.mp he
    intro t ht hn hp
    exact (hp (designated_positive Q L p x w u f hx
      (mem_filter.mp (mem_toList.mp hw)).2 a (List.mem_filter.mp ha).1 e he t ht hn)).elim

theorem auxiliaries_dormant :
    ∀ e ∈ auxiliaries L p x g b s, dormant e := by
  intro e he
  obtain ⟨mode,_,hm⟩ := List.mem_flatMap.mp he
  obtain ⟨a,_,ha⟩ := List.mem_flatMap.mp hm
  obtain ⟨i,_,hi⟩ := List.mem_filterMap.mp ha
  unfold auxStep at hi
  obtain ⟨j,_,hj⟩ := Option.bind_eq_some_iff.mp hi
  obtain ⟨A,_,hA⟩ := Option.bind_eq_some_iff.mp hj
  obtain ⟨_,_,h'⟩ := Option.bind_eq_some_iff.mp hA
  obtain ⟨_,_,h''⟩ := Option.bind_eq_some_iff.mp h'
  cases h''
  cases mode <;> simp [dormant,remote,auxWrite,orphan]

theorem select_dormant (hx : RecordSum.EmptyLaw L p x) :
    ∀ e ∈ Trace.select Q L p x u f g b s, dormant e := by
  classical
  intro e he
  unfold Trace.select at he
  split at he
  · rename_i h
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp he
    apply prod_dormant _ _ l hl (by simpa using h.2.1.1)
    intro r hr
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp hr
    unfold Trace.menu
    cases trialKind b <;> first
      | exact lookup_dormant Q L p x u f g q hx
      | exact auxiliaries_dormant L p x g b q
  · contradiction


section Blank
variable {L p x}

private theorem passive (j : Des L p x) (ws : List (Write (Des L p x)))
    (hw : ∀ a ∈ ws, orphan a) (r : Early) (c : Cell)
    (h : ws.foldlM (change j) (r,false) = some c) :
    c.2 = false ∧ (c.1 = .empty → r = .empty ∧ j ∉ ws.map Write.addr) := by
  induction ws generalizing r with
  | nil =>
    cases h
    simp
  | cons a ws ih =>
    have hh := hw a List.mem_cons_self
    have hi := ih (fun t ht => hw t (List.mem_cons_of_mem _ ht))
    rw [List.foldlM_cons] at h
    by_cases hj : j = a.addr
    · cases a with
      | early k e f =>
        change j = k at hj
        change f ≠ .empty at hh
        subst k
        by_cases he : r = e
        · simp [change,he] at h
          have h' := hi f h
          exact ⟨h'.1,fun he => (hh (h'.2 he).1).elim⟩
        · simp [change,he] at h
      | late k e f =>
        change j = k at hj
        change e = true at hh
        simp [change,hj,hh] at h
    · have he : change j (r,false) a = some (r,false) := by
        cases a <;> simp [Write.addr] at hj <;> simp [change,hj]
      rw [he] at h
      simpa [hj] using hi r h

theorem no_consumer (j : Des L p x) (es : List (Event L p x)) (r : Early)
    (hw : ∀ a ∈ es, ∀ b ∈ a.writes, orphan b)
    (hc : contract j es (r,false) ≠ 0) :
    r = .empty ∧ ∀ a ∈ es, j ∉ a.writes.map Write.addr := by
  induction es generalizing r with
  | nil => simpa [contract] using hc
  | cons a es ih =>
    rw [contract] at hc
    cases he : a.effect j (r,false) with
    | none => simp [he] at hc
    | some c =>
      rw [he] at hc
      let y := if trialKind a.trial = .f13 ∧ j.1 = a.site then freeze r else r
      have hb : a.before j (r,false) = (y,false) := by
        unfold Event.before y
        split <;> rfl
      rw [Event.effect,hb] at he
      obtain ⟨h₂,hn⟩ := passive j _ (hw _ List.mem_cons_self) y c he
      obtain ⟨r',b⟩ := c
      change b = false at h₂
      subst b
      obtain ⟨he,ha⟩ := ih r' (fun t ht => hw _ (List.mem_cons_of_mem _ ht))
        (right_ne_zero_of_mul hc)
      obtain ⟨hy,hj⟩ := hn he
      refine ⟨?_,List.forall_mem_cons.mpr ⟨hj,ha⟩⟩
      unfold y at hy
      split at hy
      · rw [← freeze_freeze r,hy]; rfl
      · exact hy

theorem no_writes (es : List (Event L p x))
    (hw : ∀ a ∈ es, ∀ b ∈ a.writes, orphan b)
    (hc : cells es (blank L p x) ≠ 0) :
    ∀ a ∈ es, a.writes = [] := by
  intro a ha
  by_contra h
  obtain ⟨b,hb⟩ := List.exists_mem_of_ne_nil _ h
  have h' : contract b.addr es (.empty,false) ≠ 0 :=
    fun h => hc (Finset.prod_eq_zero (mem_univ b.addr) h)
  exact (no_consumer b.addr es .empty hw h').2 a ha (List.mem_map.mpr ⟨b,hb,rfl⟩)

end Blank


section Product
variable {L p x}

def idle (a : Event L p x) :=
  a.length = 0 ∧ a.writes = [] ∧ a.term = {pol := 1}

def active (a : Event L p x) :=
  a.length ≠ 0 ∧ (a.term.neg = [] → a.term.pol ∉ rd5i_I 0 →
    a.term.full = [] ∧ (a.term.opens = [] →
      a.writes ≠ [] ∧ ∀ b ∈ a.writes, orphan b))

def regular (r : List (Event L p x)) : Prop :=
  ∃ a s, r = a :: s ∧ idle a ∧ ∀ b ∈ s, active b

theorem idle_contract (es : List (Event L p x)) (he : ∀ a ∈ es, idle a)
    (j : Des L p x) : contract j es (.empty,false) = 1 := by
  induction es with
  | nil => rfl
  | cons a es ih =>
    have ha := (he a List.mem_cons_self).2.1
    have h : a.effect j (.empty,false) = some (.empty,false) := by
      rw [Event.effect,ha,Event.before]
      split <;> rfl
    rw [contract,h]
    change a.factor j (.empty,false) * contract j es (.empty,false) = 1
    rw [ih (fun b hb => he _ (List.mem_cons_of_mem _ hb))]
    cases hh : trialKind a.trial <;> simp [Event.factor,hh]

theorem idle_total (es : List (Event L p x)) (he : ∀ a ∈ es, idle a) :
    total es ∅ = 1 := by
  classical
  have hi : survives es ∅ ∧ permitted es 0 ∧ (es.map fun a => a.term.pol).prod = 1 := by
    induction es with
    | nil => simp [survives,permitted]
    | cons a es ih =>
      obtain ⟨hl,hw,ht⟩ := he a List.mem_cons_self
      simpa [survives,permitted,Event.Valid,ht,hl,hw] using
        ih (fun b hb => he _ (List.mem_cons_of_mem _ hb))
  have hc : cells es (blank L p x) = 1 :=
    Finset.prod_eq_one fun j _ => idle_contract _ he j
  rw [total,if_pos ⟨hi.1,hi.2.1⟩,hc,hi.2.2,map_one,map_one,mul_one]

theorem only_idle (es : List (Event L p x)) (h : ∀ a ∈ es, idle a ∨ active a)
    (ht : total es ∅ ∉ rd5i_I 0) : ∀ a ∈ es, idle a := by
  classical
  unfold total at ht
  split at ht
  · rename_i hu
    have hcell : cells es (blank L p x) ≠ 0 := by
      intro he
      exact ht (by simp [he])
    have hp (a : Event L p x) (ha : a ∈ es) : a.term.pol ∉ rd5i_I 0 := by
      intro hpol
      apply ht
      apply Ideal.mul_mem_left
      apply rd5i_setE1_mem_I
      obtain ⟨l,r,rfl⟩ := List.append_of_mem ha
      rw [List.map_append,List.prod_append,List.map_cons,List.prod_cons]
      exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ hpol)
    have hn (a : Event L p x) (ha : a ∈ es) : a.term.neg = [] := by
      by_contra hh
      obtain ⟨z,hz⟩ := List.exists_mem_of_ne_nil _ hh
      have hm : z ∈ (es.flatMap fun b => b.term.neg).toFinset :=
        List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨a,ha,hz⟩)
      rw [hu.1.2.2.2] at hm
      exact notMem_empty _ hm
    have hf (a : Event L p x) (ha : a ∈ es) : a.term.full = [] := by
      rcases h a ha with hi|ha'
      · rw [hi.2.2]
      · exact (ha'.2 (hn a ha) (hp a ha)).1
    have ho (a : Event L p x) (ha : a ∈ es) : a.term.opens = [] := by
      by_contra hh
      obtain ⟨z,hz⟩ := List.exists_mem_of_ne_nil _ hh
      have hm : z ∈ (es.flatMap fun b => b.term.opens).toFinset :=
        List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨a,ha,hz⟩)
      obtain ⟨b,hb,hz⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp (hu.1.2.2.1 hm))
      rw [hf b hb] at hz
      contradiction
    have hw : ∀ a ∈ es, ∀ b ∈ a.writes, orphan b := by
      intro a ha
      rcases h a ha with hi|ha'
      · simp [hi.2.1]
      · exact ((ha'.2 (hn a ha) (hp a ha)).2 (ho a ha)).2
    intro a ha
    exact (h a ha).resolve_right fun hh =>
      ((hh.2 (hn a ha) (hp a ha)).2 (ho a ha)).1 (no_writes _ hw hcell a ha)
  · exact (ht (zero_mem _)).elim

end Product


theorem table_regular (hx : RecordSum.EmptyLaw L p x) (r : List (Event L p x))
    (hr : r ∈ table Q L p x w ρ u (List.finRange x.t).reverse) : regular r := by
  classical
  obtain ⟨j,_,hr⟩ := List.mem_flatMap.mp hr
  obtain ⟨b,_,hr⟩ := List.mem_flatMap.mp hr
  unfold rows at hr
  split at hr
  · contradiction
  rename_i v G hf
  obtain rfl := List.mem_singleton.mp hr
  refine ⟨_,_,rfl,⟨rfl,rfl,rfl⟩,?_⟩
  intro a ha
  obtain ⟨l,_,hl⟩ := List.mem_flatMap.mp ha
  obtain ⟨s,hs,ha⟩ := List.mem_flatMap.mp hl
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp ha
  refine ⟨?_,select_dormant Q L p x u _ _ b _ hx s hs t ht⟩
  change l.1.val ≠ 0
  intro he
  have h : List.ofFn l.2 = [] := List.eq_nil_of_length_eq_zero (by simp [he])
  rw [h,Trace.select,if_neg] at hs
  · contradiction
  · simp [hit,AH.firstPiece]

section Count
variable {L p x}

private theorem regular_product (rs : List (List (Event L p x)))
    (hr : ∀ r ∈ rs, regular r) (l : List (Event L p x)) (hl : l ∈ D4.product rs) :
    ∀ a ∈ l, idle a ∨ active a := by
  induction rs generalizing l with
  | nil =>
    obtain rfl := List.mem_singleton.mp hl
    simp
  | cons r rs ih =>
    obtain ⟨a,ha,h⟩ := List.mem_flatMap.mp hl
    obtain ⟨l,hl',rfl⟩ := List.mem_map.mp h
    refine List.forall_mem_cons.mpr ⟨?_,ih (fun s hs => hr s (List.mem_cons_of_mem _ hs)) l hl'⟩
    obtain ⟨b,t,rfl,hb,ht⟩ := hr r List.mem_cons_self
    rcases List.mem_cons.mp ha with rfl|ha
    · exact Or.inl hb
    · exact Or.inr (ht _ ha)

private theorem sum_regular (rs : List (List (Event L p x)))
    (hr : ∀ r ∈ rs, regular r) (f : List (Event L p x) → RPol)
    (h₁ : ∀ l ∈ D4.product rs, (∀ a ∈ l, idle a) → f l = 1)
    (h₂ : ∀ l ∈ D4.product rs, f l ∉ rd5i_I 0 → ∀ a ∈ l, idle a) :
    ((D4.product rs).map f).sum - 1 ∈ rd5i_I 0 := by
  induction rs generalizing f with
  | nil =>
    have h := h₁ [] (List.mem_singleton_self _) (by simp)
    simp [D4.product,h]
  | cons r rs ih =>
    obtain ⟨a,s,rfl,ha,hs⟩ := hr r List.mem_cons_self
    have hm (l) (hl : l ∈ D4.product rs) :
        a :: l ∈ D4.product ((a::s)::rs) :=
      List.mem_flatMap.mpr ⟨a,List.mem_cons_self,List.mem_map.mpr ⟨l,hl,rfl⟩⟩
    have hi := ih (fun t ht => hr t (List.mem_cons_of_mem _ ht)) (f ∘ List.cons a)
      (fun l hl h => h₁ _ (hm l hl) (List.forall_mem_cons.mpr ⟨ha,h⟩))
      (fun l hl h => (List.forall_mem_cons.mp (h₂ _ (hm l hl) h)).2)
    rw [D4.product,List.flatMap_cons,List.map_append,List.sum_append,List.map_map,add_sub_right_comm]
    refine add_mem hi ?_
    apply list_sum_mem
    intro c hc
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hc
    obtain ⟨b,hb,hb'⟩ := List.mem_flatMap.mp hl
    obtain ⟨l,hl',rfl⟩ := List.mem_map.mp hb'
    by_contra hn
    have he := h₂ (b::l) (List.mem_flatMap.mpr
      ⟨b,List.mem_cons_of_mem _ hb,List.mem_map.mpr ⟨l,hl',rfl⟩⟩) hn b List.mem_cons_self
    exact (hs b hb).1 he.1

end Count

theorem schedules_empty (hx : RecordSum.EmptyLaw L p x) :
    ((schedules Q L p x w ρ u).map fun es => total es ∅).sum - 1 ∈ rd5i_I 0 := by
  have hr := table_regular Q L p x w ρ u hx
  exact sum_regular _ hr (fun es => total es ∅) (fun l _ => idle_total l)
    (fun l hl => only_idle l (regular_product _ hr l hl))

end CritFPTAS.CA1V2J.P22.Run
end
