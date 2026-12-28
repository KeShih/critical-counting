import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P0
import CritFPTAS.CA1V2_P17
import CritFPTAS.CA1V2_P18
import CritFPTAS.CA1V2_P20
import CritFPTAS.CA1V2_P22_Trace
import CritFPTAS.CA1V2_P22_Contour
import CritFPTAS.CA1V2_P22_Signs

/-!
# P22. Empty boundary and the cost of an accepted register history

CA1V2JSelected.lean:104–116,200 and packets.md:44–79,108–123.
Track writes with no phase and no physical identifier directly through
the two sparse folds. The alternative carrying no identifier survives
exactly once. Keep the live word of each lookup separate from the live
word on which the register machine is run.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.altKimi

open Finset MeasureTheory AH AH.N ReadoutAsm CA2 SC.Phi P22 P22.Trace
open D10 (Trial Code)
open D11 (Bank State Write Early)
set_option maxHeartbeats 500000
set_option maxRecDepth 4096

variable {d m : ℕ} {L : Plan d} {p : Par} {x : Instc d}

section Boundary

/-- The only auxiliary writes with no positive phase are early creations
and late closes. A close cannot use a bank whose late bits are all off. -/
def unphased {A : Type} : Write A → Prop
  | .early _ e f => e = .empty ∧ f ≠ .empty
  | .late _ e _ => e = true

def off {A : Type} (B : A → D11.Cell) := ∀ j, (B j).2 = false

def pending {A : Type} (B : A → D11.Cell) :=
  off B ∧ ∃ j, (B j).1 ≠ .empty

private lemma unphased_writes {A : Type} [DecidableEq A] (ws : List (Write A))
    (hu : ∀ a ∈ ws, unphased a) (B C : A → D11.Cell) (hb : off B)
    (hc : ws.foldlM Write.apply B = some C) (hn : ws ≠ []) : pending C := by
  induction ws generalizing B with
  | nil => exact (hn rfl).elim
  | cons a ws ih =>
    have ha := hu a List.mem_cons_self
    rw [List.foldlM_cons] at hc
    obtain ⟨D,hd,hc⟩ := Option.bind_eq_some_iff.mp hc
    have hm : pending D := by
      cases a with
      | late j e f =>
        have he : e = true := ha
        simp [Write.apply,hb j,he] at hd
      | early j e f =>
        simp only [Write.apply, Option.ite_none_right_eq_some, Option.some.injEq] at hd
        obtain ⟨_,rfl⟩ := hd
        refine ⟨fun k => ?_,j,?_⟩
        · by_cases he : k = j <;> simp [he,Function.update] <;> exact hb _
        · simpa using (show f ≠ .empty from ha.2)
    by_cases h : ws = []
    · subst ws
      cases hc
      exact hm
    exact ih (fun b h' => hu b (List.mem_cons_of_mem _ h')) D hm.1 hc h

private lemma before_off (v : x.V) (B : Bank L p x) (hb : off B) :
    off (D11.default13 L p x v B).1 := by
  intro j
  simp only [D11.default13]
  split <;> exact hb j

private lemma shift_off (α : ℂ) (k : ReqKind) (v : x.V) (q : ℕ)
    (ws : List (Write (D7.Descriptor L p x))) (hne : ws ≠ [])
    (hu : ∀ a ∈ ws, unphased a) (z y : State L p x) (r : RPol)
    (hb : off z.2) (h : D11.shift L p x α k v q z ⟨ws,1⟩ = some (y,r)) :
    pending y.2 := by
  unfold D11.shift at h
  split at h
  · obtain ⟨⟨B,m⟩,hB,h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    simp only [D11.applyAction,guard,Option.bind_eq_bind,pure] at hB
    split at hB
    · rw [Option.bind_some] at hB
      obtain ⟨C,hC,he⟩ := Option.bind_eq_some_iff.mp hB
      cases he
      refine unphased_writes ws hu _ _ ?_ hC hne
      cases k <;> try exact hb
      exact before_off v _ hb
    · contradiction
  · contradiction

private lemma default_pending (k : ReqKind) (v : x.V) (z y : State L p x) (r : RPol)
    (hb : pending z.2) (h : D11.shift L p x 1 k v 0 z ⟨[],1⟩ = some (y,r)) :
    pending y.2 := by
  have hm : pending (D11.default13 L p x v z.2).1 := by
    obtain ⟨j,hj⟩ := hb.2
    refine ⟨before_off v z.2 hb.1,j,?_⟩
    simp only [D11.default13]
    split
    · intro he
      exact hj ((D11.freeze_freeze _).symm.trans (congrArg D11.freeze he))
    · exact hj
  have hz := Nat.le_of_lt_succ z.1.isLt
  cases k <;> simp [D11.shift,D11.applyAction,guard,hz] at h <;>
    obtain ⟨rfl,rfl⟩ := h <;> first | exact hm | exact hb

private lemma shift_start (k : ReqKind) (v : x.V) :
    D11.shift L p x 1 k v 0 (D11.start L p x) ⟨[],1⟩ = some (D11.start L p x,1) := by
  have e : D11.default13 L p x v (D11.blank L p x) = (D11.blank L p x,1) := by
    simp [D11.default13,D11.blank,D11.freeze]
    rfl
  have f : D11.default14 L p x v (D11.blank L p x) [] = 1 := by
    simp [D11.default14,D11.blank]
  cases k <;> simp [D11.shift,D11.applyAction,guard,D11.start,e,f]

end Boundary


open D7

/-- Support bound in the retained cost coordinate. -/
def Pays (n : ℕ) (P : RPol) : Prop := ∀ μ ∈ P.support, n ≤ μ 3

theorem Pays.zero (P : RPol) : Pays 0 P := fun _ _ => Nat.zero_le _

theorem Pays.mul {n m : ℕ} {P T : RPol} (a : Pays n P) (b : Pays m T) :
    Pays (n+m) (P*T) := by
  classical
  intro μ hμ
  obtain ⟨i,hi,j,hj,rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hμ)
  exact Nat.add_le_add (a i hi) (b j hj)

theorem Pays.specialize {n : ℕ} {P : RPol} (a : Pays n P) : Pays n (AH.setE1 P) := by
  cases n with
  | zero => exact zero _
  | succ n => exact rd5i_mem_I.mp (rd5i_setE1_mem_I (rd5i_mem_I.mpr a))

theorem Pays.cost {n k b : ℕ} {P : RPol} {a : A3} (hp : Pays n P)
    (hne : coefRet a k b P ≠ 0) : n ≤ k :=
  (hp.specialize (retExp a k b) (MvPolynomial.mem_support_iff.mpr hne)).trans_eq
    (rd5i_retExp_three _ _ _)

/-- Source occurrence of a local contraction, on the word returned by
the dictionary. Its word may depend on the occurrence. -/
structure Source (L : Plan d) (p : Par) (x : Instc d) where
  v : Word d x.t
  live : x.P.live v
  recd : D11.Record L p x
  mem : recd ∈ D11.records L p x v

private def signId (i : SignAddr L p x) : Identifier L p x := .inr (.inl i)

def Source.ids (s : Source L p x) : List (Identifier L p x) :=
  (D11.marks L p x s.v s.recd).toList.map Sum.inl ++ s.recd.neg.toList.map signId

def Source.cost (s : Source L p x) : ℕ := D8.zGrade s.recd.parts

def Source.neg (s : Source L p x) := s.recd.neg.toList

def Source.codeLength (s : Source L p x) : ℕ :=
  ((D11.recordCode L p x s.v s.recd).map List.length).getD 0

def Source.signCost (s : Source L p x) : ℕ := D11.signCost L p x s.recd.neg

def Source.charge (s : Source L p x) : ℕ := s.cost + s.signCost

/-- A receipt for each term, preserved even for invalid histories.
The sum counts occurrences of parts before the collision test. -/
structure Receipt (l : List (Source L p x)) (t : Term L p x) : Prop where
  payment : Pays (l.map Source.cost).sum t.pol
  marked : (l.flatMap Source.ids).Sublist t.ids
  negative : (l.flatMap Source.neg).Sublist t.neg
  neutral : l = [] → t.full = []

theorem Receipt.empty (r : RPol) : Receipt ([] : List (Source L p x)) {pol := r} :=
  ⟨Pays.zero _,List.Sublist.refl _,List.Sublist.refl _,fun _ => rfl⟩

theorem Receipt.join {a b : List (Source L p x)} {s t : Term L p x}
    (hs : Receipt a s) (ht : Receipt b t) : Receipt (a ++ b) (s.join t) := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [List.map_append,List.sum_append]
    exact hs.payment.mul ht.payment
  · rw [List.flatMap_append]
    exact hs.marked.append ht.marked
  · rw [List.flatMap_append]
    exact hs.negative.append ht.negative
  · intro he
    obtain ⟨ha,hb⟩ := List.append_eq_nil_iff.mp he
    simp [Term.join,hs.neutral ha,ht.neutral hb]

theorem Receipt.specialize {a : List (Source L p x)} {s : Term L p x}
    (hs : Receipt a s) : Receipt a {s with pol := AH.setE1 s.pol} :=
  ⟨hs.payment.specialize,hs.marked,hs.negative,hs.neutral⟩

private theorem joined {a b : Expr L p x} {t : Term L p x} (ht : t ∈ times a b) :
    ∃ s ∈ a, ∃ r ∈ b, s.join r = t := by
  obtain ⟨s,hs,h⟩ := List.mem_flatMap.mp ht
  exact ⟨s,hs,List.mem_map.mp h⟩

section Lookup
variable (Q : Quadrature d m) (u : Base L p x) (f : D11.Priorities x m)

private theorem value_receipt (s : Source L p x) {t : Term L p x}
    (ht : t ∈ Trace.value Q L p x s.v u f s.recd) : Receipt [s] t := by
  let σ : Fin x.t → Fin m := fun j =>
    let k := AH.depKey x.P s.v j
    if k.1 ∈ D11.required L p x s.v s.recd.parts s.recd.neg then f k
    else ⟨0,Nat.zero_lt_of_lt (f k).isLt⟩
  obtain ⟨a,ha,b,hb,rfl⟩ := joined ht
  obtain ⟨r,hr,c,_,rfl⟩ := joined ha
  obtain rfl := List.mem_singleton.mp hr
  obtain rfl := List.mem_singleton.mp hb
  refine ⟨?_,?_,?_,by simp⟩
  · have hp : Pays s.cost (s.recd.parts.map (jet Q L p x s.v σ (Base.fixed u))).prod :=
      fun μ hμ => (parts_grade Q L p x s.v σ (Base.fixed u) s.recd.parts μ hμ).symm.le
    simpa only [Term.join,List.map_cons,List.map_nil,List.sum_nil,List.sum_cons,add_zero,
      Nat.zero_add] using (Pays.zero (1*c.pol)).mul hp
  · simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,Term.join]
    exact List.sublist_append_left _ _
  · simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,Term.join]
    exact List.sublist_append_left _ _

private theorem designated (s : Source L p x) {a : Step L p x}
    (ha : a ∈ Trace.designate Q L p x s.v u f s.recd)
    {t : Term L p x} (ht : t ∈ a.e) : Receipt [s] t := by
  obtain ⟨e,_,rfl⟩ := List.mem_map.mp ha
  obtain ⟨v,hv,w,_,rfl⟩ := joined ht
  have h := value_receipt Q u f s hv
  refine ⟨?_,h.marked.trans (List.sublist_append_left _ _),
    h.negative.trans (List.sublist_append_left _ _),by simp⟩
  simpa only [Term.join,add_zero] using h.payment.mul (Pays.zero w.pol)

theorem lookup_receipt (g : D11.Context x) (c : Code d) {a : Step L p x}
    (ha : a ∈ Trace.lookup Q L p x u f g c) {t : Term L p x} (ht : t ∈ a.e) :
    ∃ s, Receipt [s] t ∧ D11.recordCode L p x s.v s.recd = some c := by
  classical
  simp only [Trace.lookup] at ha
  split at ha
  · contradiction
  · rename_i w rs h
    obtain ⟨v,hv,hv'⟩ := List.mem_map.mp (List.mem_of_find?_eq_some h)
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hv'
    obtain ⟨a',ha',h⟩ := List.mem_flatMap.mp ha
    let s : Source L p x := ⟨v,(mem_filter.mp (mem_toList.mp hv)).2,
      a',(List.mem_filter.mp ha').1⟩
    refine ⟨s,designated Q u f s h ht,?_⟩
    exact (of_decide_eq_true (List.mem_filter.mp ha').2).2.2.2.2
end Lookup


section Select
variable (Q : Quadrature d m) (u : Base L p x) (f : D11.Priorities x m)
  (g : D11.Context x) (b : Trial)

/-- In the absence of a source and of positive phases, only a write
which creates an early entry or consumes a late entry is possible. -/
def Wrote (a : Step L p x) (nonempty : Prop) : Prop :=
  ∀ t ∈ a.e, ∃ l, Receipt l t ∧ (l = [] → t.opens = [] →
    (nonempty → a.writes ≠ []) ∧ ∀ w ∈ a.writes, unphased w)

private theorem aux_wrote (c : Code d) (a : Step L p x)
    (ha : a ∈ Trace.auxiliaries L p x g b c) : Wrote a True := by
  obtain ⟨mode,_,hm⟩ := List.mem_flatMap.mp ha
  obtain ⟨pr,_,hp⟩ := List.mem_flatMap.mp hm
  obtain ⟨i,_,hi⟩ := List.mem_filterMap.mp hp
  unfold auxStep at hi
  obtain ⟨j,_,hj⟩ := Option.bind_eq_some_iff.mp hi
  obtain ⟨A,_,hA⟩ := Option.bind_eq_some_iff.mp hj
  obtain ⟨_,_,hh⟩ := Option.bind_eq_some_iff.mp hA
  obtain ⟨_,_,hh'⟩ := Option.bind_eq_some_iff.mp hh
  cases hh'
  intro t ht
  obtain rfl := List.mem_singleton.mp ht
  refine ⟨[],⟨Pays.zero _,List.nil_sublist _,List.nil_sublist _,?_⟩,?_⟩
  · cases mode <;> intro <;> rfl
  · cases mode <;> simp [remote,D11.auxWrite,unphased]

/-- Auxiliary instructions have no record source. -/
theorem aux_receipt (c : Code d) (a : Step L p x)
    (ha : a ∈ Trace.auxiliaries L p x g b c) {t : Term L p x} (ht : t ∈ a.e) :
    Receipt ([] : List (Source L p x)) t := by
  obtain ⟨mode,_,hm⟩ := List.mem_flatMap.mp ha
  obtain ⟨pr,_,hp⟩ := List.mem_flatMap.mp hm
  obtain ⟨i,_,hi⟩ := List.mem_filterMap.mp hp
  unfold auxStep at hi
  obtain ⟨j,_,hj⟩ := Option.bind_eq_some_iff.mp hi
  obtain ⟨A,_,hA⟩ := Option.bind_eq_some_iff.mp hj
  obtain ⟨_,_,hh⟩ := Option.bind_eq_some_iff.mp hA
  obtain ⟨_,_,hh'⟩ := Option.bind_eq_some_iff.mp hh
  cases hh'
  obtain rfl := List.mem_singleton.mp ht
  exact ⟨Pays.zero _,List.nil_sublist _,List.nil_sublist _,by
    cases mode <;> simp [remote]⟩

private theorem menu_wrote (c : Code d) (a : Step L p x)
    (ha : a ∈ Trace.menu Q L p x u f g b c) : Wrote a True := by
  unfold Trace.menu at ha
  cases hh : trialKind b <;> rw [hh] at ha <;> try exact aux_wrote g b c a ha
  intro t ht
  obtain ⟨s,hs,_⟩ := lookup_receipt Q u f g c ha ht
  exact ⟨[s],hs,by simp⟩

private theorem product_wrote (cs : List (Code d)) (s : List (Step L p x))
    (hs : s ∈ D4.product (cs.map (Trace.menu Q L p x u f g b))) :
    Wrote (Trace.combine s) (cs ≠ []) := by
  induction cs generalizing s with
  | nil =>
    obtain rfl : s = [] := List.mem_singleton.mp hs
    intro t ht
    obtain rfl := List.mem_singleton.mp ht
    exact ⟨[],Receipt.empty _,by simp [Trace.combine]⟩
  | cons c cs ih =>
    rw [List.map_cons,D4.product] at hs
    obtain ⟨a,ha,hs⟩ := List.mem_flatMap.mp hs
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hs
    intro t ht
    change t ∈ times a.e (Trace.combine e).e at ht
    obtain ⟨r,hr,v,hv,rfl⟩ := joined ht
    obtain ⟨l,hl,hwl⟩ := menu_wrote Q u f g b c a ha r hr
    obtain ⟨n,hn,hwn⟩ := ih e he v hv
    refine ⟨l++n,hl.join hn,?_⟩
    intro hnil hopen
    obtain ⟨hl',hn'⟩ := List.append_eq_nil_iff.mp hnil
    obtain ⟨hr',hv'⟩ := List.append_eq_nil_iff.mp hopen
    obtain ⟨hne,hall⟩ := hwl hl' hr'
    change (_ → a.writes ++ (Trace.combine e).writes ≠ []) ∧
      ∀ w ∈ a.writes ++ (Trace.combine e).writes, unphased w
    exact ⟨fun _ h => hne trivial (List.append_eq_nil_iff.mp h).1,
      fun w hw => (List.mem_append.mp hw).elim (hall w) ((hwn hn' hv').2 w)⟩

private theorem select_wrote (c : Code d) (a : Step L p x)
    (ha : a ∈ Trace.select Q L p x u f g b c) : Wrote a True := by
  unfold Trace.select at ha
  split at ha
  · rename_i h
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ha
    intro t ht
    obtain ⟨l,hl,hl'⟩ := product_wrote Q u f g b (D11.pieces c) s hs t ht
    exact ⟨l,hl,fun he ho => ⟨fun _ => (hl' he ho).1 h.2.1.1,(hl' he ho).2⟩⟩
  · contradiction

/-- Public receipt interface for the unclipped schedule fold. -/
theorem select_receipt (c : Code d) (a : Step L p x)
    (ha : a ∈ Trace.select Q L p x u f g b c) : Wrote a True :=
  select_wrote Q u f g b c a ha

end Select


section Fold

/-- If the incoming bank has an outstanding early write and all late
bits off, a term with no positive phase must pay for a contraction or
vanish at the boundary. -/
def Valid (need : Prop) (t : Term L p x) : Prop :=
  ∃ l, Receipt l t ∧ (need → t.opens = [] → t.pol ≠ 0 → l ≠ [])

private lemma Valid.weaken {need want : Prop} {t : Term L p x}
    (ht : Valid need t) (h : want → need) : Valid want t := by
  obtain ⟨l,hl,h'⟩ := ht
  exact ⟨l,hl,fun hw => h' (h hw)⟩

private def First (s : Expr L p x) : Prop :=
  ∃ ts, s = pureTerm 1 ++ ts ∧ ∀ t ∈ ts, Valid True t

private structure Good (f : State L p x → Expr L p x) : Prop where
  all : ∀ z t, t ∈ f z → Valid (pending z.2) t
  first : First (f (D11.start L p x))

private theorem one_times (s : Expr L p x) : times (pureTerm 1) s = s := by
  have e : Term.join ({pol := 1} : Term L p x) = id := by
    funext t
    cases t
    simp [Term.join]
  simp [times,pureTerm,e]

private theorem default_start (b : Trial) (v : x.V) (f : State L p x → Expr L p x) :
    branch L p x 1 b v 0 (D11.start L p x) f ⟨[],pureTerm 1⟩ =
      f (D11.start L p x) := by
  have h : specialize (pureTerm 1 : Expr L p x) = pureTerm 1 := by
    simp [specialize,pureTerm]
  simp only [branch,shift_start,h,map_one,one_times]

private theorem default_valid (b : Trial) (v : x.V) (z : State L p x)
    {f : State L p x → Expr L p x} (hf : Good f) {t : Term L p x}
    (ht : t ∈ branch L p x 1 b v 0 z f ⟨[],pureTerm 1⟩) :
    Valid (pending z.2) t := by
  have h : specialize (pureTerm 1 : Expr L p x) = pureTerm 1 := by
    simp [specialize,pureTerm]
  unfold branch at ht
  split at ht
  · contradiction
  · rename_i y m he
    rw [h,one_times] at ht
    obtain ⟨s,hs,r,hr,rfl⟩ := joined ht
    obtain rfl := List.mem_singleton.mp hs
    obtain ⟨l,hl,h'⟩ := hf.all y r hr
    refine ⟨[]++l,(Receipt.empty _).join hl,fun hz ho hp => ?_⟩
    exact h' (default_pending _ _ _ _ _ hz he) ho (right_ne_zero_of_mul hp)

private theorem selected_valid (α : ℂ) (b : Trial) (v : x.V) (q : ℕ) (z : State L p x)
    {f : State L p x → Expr L p x} (hf : Good f) {a : Step L p x} (ha : Wrote a True)
    {t : Term L p x} (ht : t ∈ branch L p x α b v q z f a) :
    Valid (off z.2) t := by
  unfold branch at ht
  split at ht
  · contradiction
  · rename_i y m he
    obtain ⟨s,hs,v',hv',rfl⟩ := joined ht
    obtain rfl := List.mem_singleton.mp hs
    obtain ⟨u',hu',r,hr,rfl⟩ := joined hv'
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hu'
    obtain ⟨l,hl,hw⟩ := ha u hu
    obtain ⟨n,hn,hh⟩ := hf.all y r hr
    refine ⟨[]++(l++n),(Receipt.empty _).join (hl.specialize.join hn),?_⟩
    intro hz ho hp hn'
    obtain ⟨hl',hn'⟩ := List.append_eq_nil_iff.mp (show l ++ n = [] from hn')
    obtain ⟨hu',hr'⟩ := List.append_eq_nil_iff.mp (show u.opens ++ r.opens = [] from ho)
    obtain ⟨hne,hall⟩ := hw hl' hu'
    have hy := shift_off α (trialKind b) v q a.writes (hne trivial) hall z y m hz he
    exact hh hy hr' (right_ne_zero_of_mul (right_ne_zero_of_mul hp)) hn'

variable (Q : Quadrature d m) (w : Word d x.t) (ρ : Fin x.t → Fin m)
  (u : Base L p x) (j : Fin x.t)

private theorem options_good (b : Trial) {f : State L p x → Expr L p x} (hf : Good f) :
    Good (options Q L p x w ρ u j b f) := by
  unfold options
  cases frame p x w j b with
  | none => exact hf
  | some pair =>
    obtain ⟨v,G⟩ := pair
    let extra (z : State L p x) :=
      (univ : Finset (Label p x)).toList.flatMap fun a =>
        (Trace.select Q L p x u (D11.byKey x w ρ j) (G a) b (List.ofFn a.2)).flatMap
          (branch L p x (p.B : ℂ)⁻¹ b v a.1.val z f)
    have hx (z : State L p x) (t : Term L p x) (ht : t ∈ extra z) : Valid (off z.2) t := by
      obtain ⟨a,_,ha⟩ := List.mem_flatMap.mp ht
      obtain ⟨e,he,h⟩ := List.mem_flatMap.mp ha
      exact selected_valid _ b v _ z hf (select_wrote Q u _ _ b _ e he) h
    change Good (fun z => branch L p x 1 b v 0 z f ⟨[],pureTerm 1⟩ ++ extra z)
    constructor
    · intro z t ht
      rcases List.mem_append.mp ht with ht | ht
      · exact default_valid b v z hf ht
      · exact (hx z t ht).weaken fun hp => hp.1
    · obtain ⟨ts,he,hs⟩ := hf.first
      refine ⟨ts ++ extra (D11.start L p x),?_,?_⟩
      · rw [default_start,he,List.append_assoc]
      · intro t ht
        exact (List.mem_append.mp ht).elim (hs t)
          (fun h => (hx _ _ h).weaken fun _ _ => rfl)

private theorem trials_good (bs : List Trial) {f : State L p x → Expr L p x} (hf : Good f) :
    Good (bs.foldr (options Q L p x w ρ u j) f) := by
  induction bs with
  | nil => exact hf
  | cons b bs ih => exact options_good Q w ρ u j b ih

private structure TapeGood (f : Tape → Expr L p x) : Prop where
  all : ∀ z t, t ∈ f (D11.encode L p x z) → Valid (pending z.2) t
  first : First (f [])

private theorem not_blank {B : Bank L p x} (h : pending B) : B ≠ D11.blank L p x := by
  obtain ⟨j,hj⟩ := h.2
  exact fun e => hj (congrArg (fun C : Bank L p x => (C j).1) e)

private theorem step_good {f : Tape → Expr L p x} (hf : TapeGood f) :
    TapeGood (Trace.step Q L p x w ρ u j f) := by
  classical
  have he : D11.encode L p x (D11.start L p x) = [] := by simp [D11.encode]
  have hg : Good (fun z => f (D11.project L p x j z)) := by
    constructor
    · intro z t ht
      unfold D11.project at ht
      split at ht
      · rename_i h
        rw [← he] at ht
        exact (hf.all _ _ ht).weaken fun hz => (not_blank hz h.2).elim
      · exact hf.all z t ht
    · have hh : D11.project L p x j (D11.start L p x) = [] := by simp [D11.project,he]
      rw [hh]
      exact hf.first
  have ht := trials_good Q w ρ u j (List.finRange (4+4)) hg
  constructor
  · intro z t h
    simp only [Trace.step,D11.decode_encode] at h
    exact ht.all z t h
  · exact ht.first

private theorem terminal_good : TapeGood (fun s => (pureTerm (terminal s) : Expr L p x)) := by
  classical
  constructor
  · intro z t ht
    obtain rfl := List.mem_singleton.mp ht
    refine ⟨[],Receipt.empty _,?_⟩
    intro hp _ hn
    have he : z ≠ D11.start L p x := fun e => not_blank hp (congrArg Prod.snd e)
    exact (hn (by simp [D11.encode,he,terminal])).elim
  · exact ⟨[],rfl,by simp⟩

private theorem paths_good (js : List (Fin x.t)) :
    TapeGood (paths Q L p x w ρ u js) := by
  induction js with
  | nil => exact terminal_good
  | cons j js ih => exact step_good Q w ρ u j ih

/-- The all-default term occurs once. Every other nonzero term that
passes the phase test has a nonempty list of paid source occurrences. -/
theorem paths_split (js : List (Fin x.t)) :
    ∃ ts, paths Q L p x w ρ u js [] = pureTerm 1 ++ ts ∧
      ∀ t ∈ ts, Valid True t :=
  (paths_good Q w ρ u js).first

end Fold


section Budget

/-- Source marks of a term surviving the identifier test are pairwise
disjoint. This uses the ordered list before any conversion to a set. -/
theorem Receipt.disjoint {l : List (Source L p x)} {t : Term L p x}
    (h : Receipt l t) (hnt : t.ids.Nodup) :
    l.Pairwise (fun a b => Disjoint (D11.marks L p x a.v a.recd)
      (D11.marks L p x b.v b.recd)) := by
  have hd := hnt.sublist h.marked
  clear h
  induction l with
  | nil => exact .nil
  | cons a l ih =>
    rw [List.flatMap_cons,List.nodup_append'] at hd
    refine List.pairwise_cons.mpr ⟨?_,ih hd.2.1⟩
    intro b hb
    rw [Finset.disjoint_left]
    intro i hi hj
    have hl (s : Source L p x) (hs : i ∈ D11.marks L p x s.v s.recd) :
        Sum.inl i ∈ s.ids := List.mem_append_left _
      (List.mem_map.mpr ⟨i,mem_toList.mpr hs,rfl⟩)
    exact hd.2.2 (hl a hi) (List.mem_flatMap.mpr ⟨b,hb,hl b hj⟩)

theorem Receipt.neg_bound {l : List (Source L p x)} {t : Term L p x}
    (h : Receipt l t) (hnt : t.ids.Nodup) {T : D11.Signs L p x} (ht : t.neg.toFinset ⊆ T) :
    (l.flatMap Source.neg).length ≤ T.card := by
  have hsub : ((l.flatMap Source.neg).map signId).Sublist (l.flatMap Source.ids) := by
    clear h
    induction l with
    | nil => exact List.Sublist.refl _
    | cons a l ih =>
      rw [List.flatMap_cons,List.flatMap_cons,List.map_append]
      exact (List.sublist_append_right _ _).append ih
  have hn := (hnt.sublist (hsub.trans h.marked)).of_map _
  rw [← List.toFinset_card_of_nodup hn]
  apply card_le_card
  intro i hi
  exact ht (List.mem_toFinset.mpr (h.negative.subset (List.mem_toFinset.mp hi)))

theorem Valid.active {t : Term L p x} (h : Valid True t)
    (ho : t.opens.toFinset ⊆ t.full.toFinset) (hp : t.pol ≠ 0) :
    ∃ l, l ≠ [] ∧ Receipt l t := by
  obtain ⟨l,hl,hs⟩ := h
  refine ⟨l,?_,hl⟩
  intro he
  have hem := hl.neutral he
  rw [hem,List.toFinset_nil] at ho
  apply hs trivial _ hp he
  by_contra hn
  obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil _ hn
  exact Finset.notMem_empty i (ho (List.mem_toFinset.mpr hi))

variable (Q : Quadrature d m) (w : Word d x.t) (ρ : Fin x.t → Fin m) (η : Ω L p x)

theorem free_pays (n : Name L p x) :
    Pays (iv L p x n).len (free Q L p x w ρ n η) := by
  intro ν hν
  unfold free at hν
  obtain ⟨j,_,hj⟩ := mem_biUnion.mp (MvPolynomial.support_sum hν)
  unfold entry at hj
  have hm := AH.N2.fold_support_C_mul _ _ hj
  rw [RD12L.N.d7Mono_eq] at hm
  obtain rfl := mem_singleton.mp (MvPolynomial.support_monomial_subset hm)
  simpa using (D9.grades L p x n j).2.1

theorem implicit_pays (F : Finset (Name L p x)) :
    Pays (∑ i ∈ F, (iv L p x i).len) (∏ i ∈ F, free Q L p x w ρ i η) := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    rw [sum_empty]
    exact Pays.zero _
  | insert i s hi ih =>
    rw [sum_insert hi,prod_insert hi]
    exact (free_pays Q w ρ η i).mul ih

theorem occupied_le (F : Finset (Name L p x)) :
    F.card ≤ ∑ i ∈ F, (iv L p x i).len :=
  calc F.card = ∑ _ ∈ F, 1 := by simp
       _ ≤ _ := Finset.sum_le_sum fun i _ => (iv L p x i).len_pos

end Budget


/-- This condition records only the address and cost information needed
for a register term to contribute to the coefficient of order k. -/
def Fits (w : Word d x.t) (k : ℕ) (F : Finset (Name L p x)) (t : Term L p x) : Prop :=
  ∃ l : List (Source L p x), l ≠ [] ∧ l.length ≤ k ∧ Receipt l t ∧
    (l.map Source.cost).sum + (∑ i ∈ F, (iv L p x i).len) ≤ k ∧
    (l.flatMap Source.neg).toFinset ⊆ chosen L p x w F ∧
    l.Pairwise (fun a b => Disjoint (D11.marks L p x a.v a.recd)
      (D11.marks L p x b.v b.recd))

theorem no_zero_fit (w : Word d x.t) (F : Finset (Name L p x)) (t : Term L p x) :
    ¬ Fits w 0 F t := by
  rintro ⟨l,hne,hl,_⟩
  exact hne (List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hl))

private theorem source_count (h : ∀ s : Source L p x, 1 ≤ s.cost + s.neg.length)
    (l : List (Source L p x)) :
    l.length ≤ (l.map Source.cost).sum + (l.flatMap Source.neg).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have := h a
    rw [List.length_cons,List.map_cons,List.sum_cons,List.flatMap_cons,List.length_append]
    omega

theorem Valid.fits (h : ∀ s : Source L p x, 1 ≤ s.cost + s.neg.length)
    (Q : Quadrature d m) (w : Word d x.t) (ρ : Fin x.t → Fin m) (η : Ω L p x)
    (F : Finset (Name L p x)) (t : Term L p x) (ht : Valid True t)
    (hid : t.ids.Nodup) (ho : t.opens.toFinset ⊆ t.full.toFinset)
    (hn : t.neg.toFinset ⊆ chosen L p x w F)
    {a : A3} {k b : ℕ}
    (hp : coefRet a k b (t.pol * ∏ i ∈ F, free Q L p x w ρ i η) ≠ 0) :
    Fits w k F t := by
  have hne : t.pol ≠ 0 := by
    intro he
    exact hp (by simp [he,coefRet])
  obtain ⟨l,hl,hr⟩ := ht.active ho hne
  have hk := (hr.payment.mul (implicit_pays Q w ρ η F)).cost hp
  refine ⟨l,hl,?_,hr,hk,?_,hr.disjoint hid⟩
  · have hc : (chosen L p x w F).card ≤ F.card := card_image_le
    exact (source_count h l).trans ((Nat.add_le_add_left
      ((hr.neg_bound hid hn).trans (hc.trans (occupied_le F))) _).trans hk)
  · intro i hi
    exact hn (List.mem_toFinset.mpr (hr.negative.subset (List.mem_toFinset.mp hi)))


section Grades

variable (Q : Quadrature d m) (w : Word d x.t) (ρ : Fin x.t → Fin m) (η : Ω L p x)

theorem unsigned_cost (F : Finset (Name L p x)) (c : D11.Parts x)
    {a : A3} {k b : ℕ} (hp : coefRet a k b (unsigned Q L p x w ρ c F η) ≠ 0) :
    D8.zGrade c + (∑ i ∈ F, (iv L p x i).len) ≤ k := by
  have hc : Pays (D8.zGrade c) (piece Q L p x w ρ c η) :=
    fun μ hμ => (parts_grade Q L p x w ρ η c μ hμ).symm.le
  exact (hc.mul (implicit_pays Q w ρ η F)).cost hp

/-- A correction contributes only under the simultaneous budget on
its recorded parts and all the chosen implicit names. -/
theorem correction_cost (F : Finset (Name L p x)) (c : D11.Parts x)
    (T : D11.Signs L p x) (ht : T ⊆ chosen L p x w F)
    {a : A3} {k b : ℕ} (hp : coefRet a k b (unsigned Q L p x w ρ c F η) ≠ 0) :
    D8.zGrade c + T.card ≤ k :=
  (Nat.add_le_add_left (((card_le_card ht).trans (show (chosen L p x w F).card ≤ F.card
    from card_image_le)).trans (occupied_le F)) _).trans (unsigned_cost Q w ρ η F c hp)

theorem affordable_empty (w : Word d x.t) (c : D11.Parts x) (hc : D8.zGrade c ≤ H p x) :
    ∅ ∈ affordable L p x w c := by
  classical
  unfold affordable D11.subsets
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),?_,?_⟩,?_⟩
  · simp [D11.signCost]
  · intro i hi
    exact (Finset.notMem_empty i hi).elim
  · simpa [D11.signCost] using hc

private theorem sum_empty_lists {α : Type} (xs : List (List α))
    (h : xs.filter List.isEmpty = [[]]) (f : List α → ℂ)
    (hz : ∀ c ∈ xs, c ≠ [] → f c = 0) : (xs.map f).sum = f [] := by
  suffices he : (xs.map f).sum = ((xs.filter List.isEmpty).map f).sum by
    simp [he,h]
  clear h
  induction xs with
  | nil => rfl
  | cons c xs ih =>
    have he := ih fun x hx => hz x (List.mem_cons_of_mem _ hx)
    by_cases h : c = []
    · subst c
      simp [he]
    · simp [h,hz c List.mem_cons_self h,he]

end Grades


section Projection

variable (Q : Quadrature d m) (w : Word d x.t) (ρ : Fin x.t → Fin m)
  (a : A3) (k b : ℕ) (e : Base L p x)

def idle (F : Finset (Name L p x)) : ℂ :=
  coefRet a k b (∏ i ∈ F, free Q L p x w ρ i e.fixed)

def emitted (t : Term L p x) (F : Finset (Name L p x)) : ℂ :=
  History.result (L := L) (p := p) (x := x)
    ⟨t.ids,t.opens,t.full,t.neg,chosen L p x w F,
      coefRet a k b (t.pol * ∏ i ∈ F, free Q L p x w ρ i e.fixed)⟩

def planned (c : D11.Parts x) (F : Finset (Name L p x)) (T : D11.Signs L p x) : ℂ :=
  History.result (L := L) (p := p) (x := x)
    ⟨[],[],[],T.toList,chosen L p x w F,coefRet a k b (unsigned Q L p x w ρ c F e.fixed)⟩

open Classical in
/-- Nonempty terms only, with the same list multiplicities as the
algorithm. Each retained history pays for all its occurrences. -/
def emittedActive (t : Term L p x) (F : Finset (Name L p x)) : ℂ :=
  if Fits w k F t then emitted Q w ρ a k b e t F else 0

open Classical in
def plannedActive (c : D11.Parts x) (F : Finset (Name L p x)) (T : D11.Signs L p x) : ℂ :=
  if 1 ≤ D8.zGrade c + T.card ∧ D8.zGrade c + (∑ i ∈ F, (iv L p x i).len) ≤ k
    then planned Q w ρ a k b e c F T else 0

private theorem emitted_eq (h : ∀ s : Source L p x, 1 ≤ s.cost + s.neg.length)
    (t : Term L p x) (ht : Valid True t) (F : Finset (Name L p x)) :
    emitted Q w ρ a k b e t F = emittedActive Q w ρ a k b e t F := by
  classical
  unfold emittedActive
  split
  · rfl
  · rename_i hno
    unfold emitted History.result
    split
    · rename_i ha
      apply mul_eq_zero_of_right
      by_contra hp
      exact hno (ht.fits h Q w ρ e.fixed F t ha.1 ha.2.2.1 ha.2.2.2 hp)
    · rfl

private theorem planned_eq (c : D11.Parts x) (F : Finset (Name L p x)) (T : D11.Signs L p x)
    (hz : D8.zGrade c = 0 → c = []) :
    planned Q w ρ a k b e c F T =
      (if c.isEmpty then if T = ∅ then idle Q w ρ a k b e F else 0 else 0) +
      plannedActive Q w ρ a k b e c F T := by
  classical
  by_cases hc : c = [] ∧ T = ∅
  · obtain ⟨rfl,rfl⟩ := hc
    simp [planned,History.result,History.accept,unsigned,piece,plannedActive,D8.zGrade,idle]
  have he : (if c.isEmpty then if T = ∅ then idle Q w ρ a k b e F else 0 else 0) = 0 := by
    by_cases hc' : c = []
    · simp [hc',show T ≠ ∅ from fun h => hc ⟨hc',h⟩]
    · simp [hc']
  rw [he,zero_add]
  have hp : 1 ≤ D8.zGrade c + T.card := by
    by_contra h
    exact hc ⟨hz (by omega),Finset.card_eq_zero.mp (by omega)⟩
  unfold plannedActive
  split
  · rfl
  · rename_i hn
    unfold planned History.result
    split
    · apply mul_eq_zero_of_right
      by_contra hne
      exact hn ⟨hp,unsigned_cost Q w ρ e.fixed F c hne⟩
    · rfl

theorem emitted_split (h : ∀ s : Source L p x, 1 ≤ s.cost + s.neg.length)
    (js : List (Fin x.t)) (S : Finset (Finset (Name L p x))) :
    ((paths Q L p x w ρ e js []).map fun t =>
      ∑ F ∈ S, emitted Q w ρ a k b e t F).sum =
    (∑ F ∈ S, idle Q w ρ a k b e F) +
      ((paths Q L p x w ρ e js []).tail.map fun t =>
        ∑ F ∈ S, emittedActive Q w ρ a k b e t F).sum := by
  obtain ⟨ts,he,ht⟩ := paths_split Q w ρ e js
  rw [he]
  simp only [pureTerm,List.cons_append,List.nil_append,List.map_cons,List.sum_cons,List.tail_cons]
  congr 1
  · apply sum_congr rfl
    intro F _
    simp [emitted,History.result,History.accept,idle]
  · exact congrArg List.sum (List.map_congr_left fun t hmem =>
      Finset.sum_congr rfl fun F _ => emitted_eq Q w ρ a k b e h t (ht t hmem) F)

theorem planned_split (xs : List (D11.Parts x)) (S : Finset (Finset (Name L p x)))
    (hem : xs.filter List.isEmpty = [[]]) (hz : ∀ c ∈ xs, D8.zGrade c = 0 → c = []) :
    (xs.map fun c => ∑ F ∈ S, ∑ T ∈ affordable L p x w c,
      planned Q w ρ a k b e c F T).sum =
    (∑ F ∈ S, idle Q w ρ a k b e F) +
      (xs.map fun c => ∑ F ∈ S, ∑ T ∈ affordable L p x w c,
        plannedActive Q w ρ a k b e c F T).sum := by
  classical
  let first (c : D11.Parts x) := ∑ F ∈ S, ∑ T ∈ affordable L p x w c,
    (if c.isEmpty then if T = ∅ then idle Q w ρ a k b e F else 0 else 0)
  let rest (c : D11.Parts x) := ∑ F ∈ S, ∑ T ∈ affordable L p x w c,
    plannedActive Q w ρ a k b e c F T
  have hfirst : (xs.map first).sum = ∑ F ∈ S, idle Q w ρ a k b e F := by
    rw [sum_empty_lists xs hem first (by intro c _ hc; simp [first,hc])]
    have hmem : ∅ ∈ affordable L p x w [] := affordable_empty w [] (by simp [D8.zGrade])
    simp [first,hmem]
  rw [← hfirst]
  change _ = (xs.map first).sum + (xs.map rest).sum
  rw [← List.sum_map_add]
  refine congrArg List.sum (List.map_congr_left fun c hc => ?_)
  simp only [first,rest,← sum_add_distrib]
  exact sum_congr rfl fun F _ => sum_congr rfl fun T _ =>
    planned_eq Q w ρ a k b e c F T (hz c hc)

theorem emitted_zero (t : Term L p x) (F : Finset (Name L p x)) :
    emittedActive Q w ρ a 0 b e t F = 0 :=
  if_neg (no_zero_fit w F t)

theorem planned_zero (c : D11.Parts x) (F : Finset (Name L p x)) (T : D11.Signs L p x) :
    plannedActive Q w ρ a 0 b e c F T = 0 := by
  unfold plannedActive
  split
  · rename_i h
    unfold planned History.result
    split
    · rename_i ha
      apply mul_eq_zero_of_right
      by_contra hne
      have ht : T ⊆ chosen L p x w F := by
        simpa only [toList_toFinset] using (show T.toList.toFinset ⊆ chosen L p x w F from ha.2.2.2)
      have := correction_cost Q w ρ e.fixed F c T ht hne
      omega
    · rfl
  · rfl
end Projection


theorem Source.positive
    (hz : ∀ v : Word d x.t, x.P.live v → ∀ c ∈ recorded L p x v, D8.zGrade c = 0 → c = [])
    (s : Source L p x) : 1 ≤ s.cost + s.neg.length := by
  obtain ⟨hc,_,hp⟩ := Contour.record_data p x L s.v s.recd s.mem
  by_contra h
  have he : s.recd.parts = [] := hz s.v s.live s.recd.parts hc
    (show s.cost = 0 from by omega)
  have hn : s.recd.neg.toList = [] := List.length_eq_zero_iff.mp
    (show s.neg.length = 0 from by omega)
  have hem := hp.1
  simp [D11.footprints,he,hn] at hem

theorem Pays.mem_I {n k : ℕ} {P : RPol} (hp : Pays n P) (hk : k < n) :
    P ∈ rd5i_I k :=
  rd5i_mem_I.mpr fun μ hμ => by have := hp μ hμ; omega

theorem Pays.le_of_not_mem {n k : ℕ} {P : RPol} (hp : Pays n P)
    (hn : P ∉ rd5i_I k) : n ≤ k := by
  by_contra h
  exact hn (hp.mem_I (by omega))

/-- Surviving sign identifiers make the receipt's signed pads exactly
those of the retained correction set. -/
theorem Receipt.signCost {l : List (Source L p x)} {t : Term L p x}
    (h : Receipt l t) (hnt : t.ids.Nodup) {T : D11.Signs L p x}
    (ht : t.neg.toFinset = T) :
    ((l.flatMap Source.neg).map fun a => D11.padLen x a.val).sum ≤
      D11.signCost L p x T := by
  have hsub : ((l.flatMap Source.neg).map signId).Sublist (l.flatMap Source.ids) := by
    clear h
    induction l with
    | nil => exact List.Sublist.refl _
    | cons a l ih =>
      rw [List.flatMap_cons,List.flatMap_cons,List.map_append]
      exact (List.sublist_append_right _ _).append ih
  have hn : (l.flatMap Source.neg).Nodup :=
    (hnt.sublist (hsub.trans h.marked)).of_map _
  rw [← List.sum_toFinset _ hn]
  calc
    _ ≤ ∑ a ∈ t.neg.toFinset, D11.padLen x a.val := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro a ha
        exact List.mem_toFinset.mpr (h.negative.subset (List.mem_toFinset.mp ha))
      · intro _ _ _
        exact Nat.zero_le _
    _ = D11.signCost L p x T := by rw [ht]; rfl


#print axioms Pays.mul
#print axioms Pays.cost
#print axioms paths_split
#print axioms Receipt.disjoint
#print axioms Receipt.neg_bound
#print axioms Valid.active
#print axioms Valid.fits
#print axioms unsigned_cost
#print axioms correction_cost
#print axioms emitted_split
#print axioms planned_split
#print axioms Source.positive

end CritFPTAS.CA1V2J.altKimi
end
