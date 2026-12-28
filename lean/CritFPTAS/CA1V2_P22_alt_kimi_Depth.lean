import CritFPTAS.CA1V2_P22_alt_kimi_Contraction

/-!
# CA-1 v2, P22 alternate schedule source budgets

Associate record occurrences directly to selected events.  Their payments
bound the total retained grade and their negative addresses bound the
weighted correction budget, without passing through the clipped run.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.altKimi

open Finset AH AH.N ReadoutAsm CA2 SC.Phi P22 P22.Trace
open D10 (Trial Code)
open D11 (Bank State Write Early)
open D7

set_option maxHeartbeats 600000
set_option maxRecDepth 4096

variable {d m : ℕ} {L : Plan d} {p : Par} {x : Instc d}

/-- One lookup contributes one source, whose code is the lookup string. -/
theorem lookup_sources (Q : Quadrature d m) (u : Base L p x)
    (f : D11.Priorities x m) (g : D11.Context x) (c : Code d)
    {a : Step L p x} (ha : a ∈ Trace.lookup Q L p x u f g c)
    {t : Term L p x} (ht : t ∈ a.e) :
    ∃ l : List (Source L p x), Receipt l t ∧
      c.length + 1 ≤ (l.map fun s => s.codeLength + 1).sum := by
  classical
  obtain ⟨s,hs,hc⟩ := lookup_receipt Q u f g c ha ht
  refine ⟨[s],hs,?_⟩
  simp [Source.codeLength,hc]

/-- Menu alternatives carry either one record source or no source. -/
theorem menu_sources (Q : Quadrature d m) (u : Base L p x)
    (f : D11.Priorities x m) (g : D11.Context x) (b : Trial) (c : Code d)
    {a : Step L p x} (ha : a ∈ Trace.menu Q L p x u f g b c)
    {t : Term L p x} (ht : t ∈ a.e) :
    ∃ l : List (Source L p x), Receipt l t ∧
      (SC.Phi.trialKind b ≠ .rcd → l = []) ∧
      (SC.Phi.trialKind b = .rcd →
        c.length + 1 ≤ (l.map fun s => s.codeLength + 1).sum) := by
  unfold Trace.menu at ha
  cases hb : SC.Phi.trialKind b with
  | rcd =>
    rw [hb] at ha
    obtain ⟨l,hl,hc⟩ := lookup_sources Q u f g c ha ht
    exact ⟨l,hl,by simp,fun _ => hc⟩
  | f13 | o13 | r14 =>
    rw [hb] at ha
    exact ⟨[],aux_receipt g b c a ha ht,by simp,by simp⟩

private theorem joined_sources {a b : Expr L p x} {t : Term L p x}
    (ht : t ∈ times a b) : ∃ r ∈ a, ∃ s ∈ b, r.join s = t := by
  obtain ⟨r,hr,h⟩ := List.mem_flatMap.mp ht
  exact ⟨r,hr,List.mem_map.mp h⟩

/-- Sources of all pieces of a selected simultaneous instruction. -/
theorem select_sources (Q : Quadrature d m) (u : Base L p x)
    (f : D11.Priorities x m) (g : D11.Context x) (b : Trial) (c : Code d)
    {a : Step L p x} (ha : a ∈ Trace.select Q L p x u f g b c)
    {t : Term L p x} (ht : t ∈ a.e) :
    ∃ l : List (Source L p x), Receipt l t ∧
      (SC.Phi.trialKind b ≠ .rcd → l = []) ∧
      (SC.Phi.trialKind b = .rcd →
        c.length ≤ (l.map fun s => s.codeLength + 1).sum) := by
  classical
  unfold Trace.select at ha
  split at ha
  · rename_i hsel
    obtain ⟨ss,hss,rfl⟩ := List.mem_map.mp ha
    have aux : ∀ cs : List (Code d), ∀ ss : List (Step L p x),
        ss ∈ D4.product (cs.map (Trace.menu Q L p x u f g b)) →
        ∀ t ∈ (Trace.combine ss).e,
        ∃ l : List (Source L p x), Receipt l t ∧
          (SC.Phi.trialKind b ≠ .rcd → l = []) ∧
          (SC.Phi.trialKind b = .rcd →
            (cs.map fun z => z.length + 1).sum ≤
              (l.map fun s => s.codeLength + 1).sum) := by
      intro cs
      induction cs with
      | nil =>
        intro ss hss t ht
        obtain rfl : ss = [] := List.mem_singleton.mp hss
        obtain rfl := List.mem_singleton.mp ht
        exact ⟨[],Receipt.empty _,by simp,by simp⟩
      | cons c cs ih =>
        intro ss hss t ht
        rw [List.map_cons,D4.product] at hss
        obtain ⟨a,ha,hss⟩ := List.mem_flatMap.mp hss
        obtain ⟨ss',hss',rfl⟩ := List.mem_map.mp hss
        change t ∈ times a.e (Trace.combine ss').e at ht
        obtain ⟨r,hr,s,hs,rfl⟩ := joined_sources ht
        obtain ⟨l,hl,hla,hlc⟩ := menu_sources Q u f g b c (a := a) (t := r) ha hr
        obtain ⟨n,hn,hna,hnc⟩ := ih ss' hss' s hs
        refine ⟨l++n,hl.join hn,?_,?_⟩
        · intro hb
          simp [hla hb,hna hb]
        · intro hb
          simp only [List.map_cons,List.sum_cons,List.map_append,List.sum_append]
          exact Nat.add_le_add (hlc hb) (hnc hb)
    obtain ⟨l,hl,hla,hlc⟩ := aux (D11.pieces c) ss hss t ht
    refine ⟨l,hl,hla,?_⟩
    intro hb
    have hcode : c = List.intercalate [Fin.last (d+1)] (D11.pieces c) := hsel.2.1.2.2.2
    rw [hcode]
    have hlen : (List.intercalate [Fin.last (d+1)] (D11.pieces c)).length ≤
        ((D11.pieces c).map fun z => z.length + 1).sum := by
      generalize D11.pieces c = cs
      induction cs with
      | nil => simp
      | cons z cs ih =>
        cases cs with
        | nil => simp
        | cons y ys =>
          simp only [List.intercalate_cons_cons,List.length_append,List.map_cons,
            List.sum_cons,List.length_cons,List.length_nil] at ih ⊢
          omega
    exact hlen.trans (hlc hb)
  · contradiction

/-- Every offered event has sources with its code-length bound. -/
theorem offer_sources (Q : Quadrature d m) (w : Word d x.t)
    (ρ : Fin x.t → Fin m) (u : Base L p x) (j : Fin x.t) (b : Trial)
    (v : x.V) (G : Label p x → D11.Context x) (a : Run.Event L p x)
    (ha : a ∈ Run.offers Q L p x w ρ u j b v G) :
    ∃ l : List (Source L p x), Receipt l a.term ∧
      (a.length = 0 → l = []) ∧
      (SC.Phi.trialKind a.trial ≠ .rcd → l = []) ∧
      (SC.Phi.trialKind a.trial = .rcd →
        a.length ≤ (l.map fun s => s.codeLength + 1).sum) := by
  classical
  rcases List.mem_cons.mp ha with rfl | ha
  · exact ⟨[],Receipt.empty _,by simp,by simp,by simp⟩
  obtain ⟨lab,hl,ha⟩ := List.mem_flatMap.mp ha
  obtain ⟨s,hs,ha⟩ := List.mem_flatMap.mp ha
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp ha
  obtain ⟨l,hl,hla,hlc⟩ := select_sources Q u (D11.byKey x w ρ j) (G lab) b
    (List.ofFn lab.2) (a := s) (t := t) hs ht
  have hz : lab.1.val ≠ 0 := by
    intro hz
    have he : List.ofFn lab.2 = [] := List.eq_nil_of_length_eq_zero (by simp [hz])
    rw [he,Trace.select,if_neg] at hs
    · contradiction
    · simp [D11.hit,AH.firstPiece]
  refine ⟨l,hl,?_,hla,?_⟩
  · intro hzero
    exact (hz (by simpa using hzero)).elim
  · intro hb
    simpa only [Run.Event.length,List.length_ofFn] using hlc hb

/-- The source data attached to one event. -/
def EventSources (a : Run.Event L p x) : Prop :=
  ∃ l : List (Source L p x), Receipt l a.term ∧
    (a.length = 0 → l = []) ∧
    (SC.Phi.trialKind a.trial ≠ .rcd → l = []) ∧
    (SC.Phi.trialKind a.trial = .rcd →
      a.length ≤ (l.map fun s => s.codeLength + 1).sum)

private theorem product_sources (rs : List (List (Run.Event L p x)))
    (hr : ∀ r ∈ rs, ∀ a ∈ r, EventSources a)
    (es : List (Run.Event L p x)) (he : es ∈ D4.product rs) :
    ∀ a ∈ es, EventSources a := by
  induction rs generalizing es with
  | nil =>
    obtain rfl : es = [] := List.mem_singleton.mp he
    simp
  | cons r rs ih =>
    obtain ⟨a,ha,he'⟩ := List.mem_flatMap.mp he
    obtain ⟨es',hes',rfl⟩ := List.mem_map.mp he'
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact hr r List.mem_cons_self z ha
    · exact ih (fun q hq => hr q (List.mem_cons_of_mem _ hq)) es' hes' z hz

/-- Every event of a complete schedule has a source assignment. -/
theorem schedule_sources (Q : Quadrature d m) (w : Word d x.t)
    (ρ : Fin x.t → Fin m) (u : Base L p x) (es : List (Run.Event L p x))
    (he : es ∈ Run.schedules Q L p x w ρ u) : ∀ a ∈ es, EventSources a := by
  classical
  apply product_sources (Run.table Q L p x w ρ u (List.finRange x.t).reverse) _ es he
  intro r hr
  obtain ⟨j,hj,hr⟩ := List.mem_flatMap.mp hr
  obtain ⟨b,hb,hr⟩ := List.mem_flatMap.mp hr
  unfold Run.rows at hr
  split at hr
  · contradiction
  · rename_i v G hf
    obtain rfl : r = Run.offers Q L p x w ρ u j b v G := List.mem_singleton.mp hr
    exact offer_sources Q w ρ u j b v G

/-- The product of all event polynomials pays the sum of source costs. -/
theorem schedule_pays (σ : Run.Event L p x → List (Source L p x))
    (es : List (Run.Event L p x))
    (hσ : ∀ a ∈ es, Receipt (σ a) a.term) :
    Pays ((es.flatMap σ).map Source.cost).sum (es.map fun a => a.term.pol).prod := by
  induction es with
  | nil => exact Pays.zero _
  | cons a es ih =>
    rw [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.prod_cons]
    exact (hσ a List.mem_cons_self).payment.mul
      (ih fun z hz => hσ z (List.mem_cons_of_mem _ hz))

/-- Low-grade schedules have total source cost below the remaining cutoff. -/
theorem source_cost_le (σ : Run.Event L p x → List (Source L p x))
    (es : List (Run.Event L p x)) (T : D11.Signs L p x)
    (hσ : ∀ a ∈ es, Receipt (σ a) a.term)
    (hp : AH.setE1 (es.map fun a => a.term.pol).prod ∉
      rd5i_I (H p x - D11.signCost L p x T)) :
    ((es.flatMap σ).map Source.cost).sum ≤ H p x - D11.signCost L p x T :=
  (schedule_pays σ es hσ).specialize.le_of_not_mem hp

private theorem negative_ids {l : List (Source L p x)} {t : Term L p x}
    (h : Receipt l t) :
    ((l.flatMap Source.neg).map fun i =>
      (Sum.inr (Sum.inl i) : Identifier L p x)).Sublist t.ids := by
  have hsub : ((l.flatMap Source.neg).map fun i =>
      (Sum.inr (Sum.inl i) : Identifier L p x)).Sublist (l.flatMap Source.ids) := by
    clear h
    induction l with
    | nil => exact List.Sublist.refl _
    | cons a l ih =>
      rw [List.flatMap_cons,List.flatMap_cons,List.map_append]
      exact (List.sublist_append_right _ _).append ih
  exact hsub.trans h.marked

private theorem schedule_negative_ids (σ : Run.Event L p x → List (Source L p x))
    (es : List (Run.Event L p x)) (hσ : ∀ a ∈ es, Receipt (σ a) a.term) :
    (((es.flatMap σ).flatMap Source.neg).map fun i =>
      (Sum.inr (Sum.inl i) : Identifier L p x)).Sublist
      (es.flatMap fun a => a.term.ids) := by
  induction es with
  | nil => exact List.Sublist.refl _
  | cons a es ih =>
    rw [List.flatMap_cons,List.flatMap_cons,List.flatMap_append,List.map_append]
    exact (negative_ids (hσ a List.mem_cons_self)).append
      (ih fun z hz => hσ z (List.mem_cons_of_mem _ hz))

private theorem schedule_negative (σ : Run.Event L p x → List (Source L p x))
    (es : List (Run.Event L p x)) (hσ : ∀ a ∈ es, Receipt (σ a) a.term) :
    ((es.flatMap σ).flatMap Source.neg).Sublist
      (es.flatMap fun a => a.term.neg) := by
  induction es with
  | nil => exact List.Sublist.refl _
  | cons a es ih =>
    rw [List.flatMap_cons,List.flatMap_append]
    exact (hσ a List.mem_cons_self).negative.append
      (ih fun z hz => hσ z (List.mem_cons_of_mem _ hz))

/-- Source signs have no duplicates and their total padded length is at
most that of the surviving physical correction set. -/
theorem source_signCost_le (σ : Run.Event L p x → List (Source L p x))
    (es : List (Run.Event L p x)) (T : D11.Signs L p x)
    (hσ : ∀ a ∈ es, Receipt (σ a) a.term) (hs : Run.survives es T) :
    ((es.flatMap σ).map Source.signCost).sum ≤ D11.signCost L p x T := by
  classical
  let N := (es.flatMap σ).flatMap Source.neg
  have hids : (N.map fun i => (Sum.inr (Sum.inl i) : Identifier L p x)).Sublist
      (es.flatMap fun a => a.term.ids) := schedule_negative_ids σ es hσ
  have hn : N.Nodup := (hs.1.sublist hids).of_map _
  have hneg : N.Sublist (es.flatMap fun a => a.term.neg) := schedule_negative σ es hσ
  have hsub : N.toFinset ⊆ T := by
    intro a ha
    rw [← hs.2.2.2]
    exact List.mem_toFinset.mpr (hneg.subset (List.mem_toFinset.mp ha))
  have hsum (F : D11.Signs L p x) :
      (∑ a ∈ F, D11.padLen x a.val) = (F.toList.map fun a => D11.padLen x a.val).sum := by
    rw [← Multiset.sum_coe,← Multiset.map_coe,Finset.coe_toList]
    rfl
  have he : ((es.flatMap σ).map Source.signCost).sum =
      (N.map fun a => D11.padLen x a.val).sum := by
    change ((es.flatMap σ).map Source.signCost).sum =
      (((es.flatMap σ).flatMap Source.neg).map fun a => D11.padLen x a.val).sum
    generalize es.flatMap σ = S
    induction S with
    | nil => rfl
    | cons s S ih =>
      simp only [List.map_cons,List.sum_cons,List.flatMap_cons,List.map_append,
        List.sum_append,ih]
      simp only [Source.signCost,Source.neg,D11.signCost]
      rw [hsum]
  rw [he,← List.sum_toFinset _ hn]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)

/-- The combined retained charge of all source occurrences is at most `H`. -/
theorem source_charge_le (σ : Run.Event L p x → List (Source L p x))
    (es : List (Run.Event L p x)) (T : D11.Signs L p x)
    (hσ : ∀ a ∈ es, Receipt (σ a) a.term) (hs : Run.survives es T)
    (hp : AH.setE1 (es.map fun a => a.term.pol).prod ∉
      rd5i_I (H p x - D11.signCost L p x T))
    (hT : D11.signCost L p x T ≤ H p x) :
    ((es.flatMap σ).map Source.charge).sum ≤ H p x := by
  have hc := Nat.add_le_add (source_cost_le σ es T hσ hp) (source_signCost_le σ es T hσ hs)
  change ((es.flatMap σ).map fun s => s.cost + s.signCost).sum ≤ H p x
  rw [List.sum_map_add]
  exact hc.trans_eq (Nat.sub_add_cancel hT)

/-- Linear spelling of a nonzero record, including its separator allowance. -/
def RecordLengthBound (C : ℕ) : Prop :=
  ∀ s : Source L p x, 1 ≤ s.charge → s.codeLength + 1 ≤ C * s.charge

/-- Legacy auxiliary interface, retained only for its counterexample in
`CA1V2_P22_alt_kimi_B1.lean`: `σ` need not be the receipt assignment. -/
def LegacyAuxiliaryLengthBound (C : ℕ) : Prop :=
  ∀ (T : D11.Signs L p x) (es : List (Run.Event L p x))
    (σ : Run.Event L p x → List (Source L p x)),
    (∀ a ∈ es, EventSources a) → Run.survives es T → (∀ a ∈ es, a.Valid) →
    Run.cells es (D11.blank L p x) ≠ 0 →
    AH.setE1 (es.map fun a => a.term.pol).prod ∉
      rd5i_I (H p x - D11.signCost L p x T) →
    ((es.filter fun a => SC.Phi.trialKind a.trial ≠ .rcd).map Run.Event.length).sum ≤
      C * ((es.flatMap σ).map Source.charge).sum

/-- Auxiliary instructions are paid by the records owning their descriptors.
Only actual schedules, with their genuine receipt assignment, passing the
phase tests and with a nonzero cell contraction occur in the depth estimate. -/
def AuxiliaryLengthBound (C : ℕ) : Prop :=
  ∀ (Q : Quadrature d m) (w : Word d x.t) (ρ : Fin x.t → Fin m)
    (u : Base L p x) (T : D11.Signs L p x) (es : List (Run.Event L p x))
    (σ : Run.Event L p x → List (Source L p x)),
    es ∈ Run.schedules Q L p x w ρ u →
    (∀ a ∈ es, EventSources a) → (∀ a ∈ es, Receipt (σ a) a.term) →
    Run.survives es T → (∀ a ∈ es, a.Valid) →
    Run.cells es (D11.blank L p x) ≠ 0 →
    AH.setE1 (es.map fun a => a.term.pol).prod ∉
      rd5i_I (H p x - D11.signCost L p x T) →
    ((es.filter fun a => SC.Phi.trialKind a.trial ≠ .rcd).map Run.Event.length).sum ≤
      C * ((es.flatMap σ).map Source.charge).sum

/-- Record events in a schedule. -/
def recordLength (es : List (Run.Event L p x)) : ℕ :=
  ((es.filter fun a => SC.Phi.trialKind a.trial = .rcd).map Run.Event.length).sum

/-- Auxiliary events in a schedule. -/
def auxiliaryLength (es : List (Run.Event L p x)) : ℕ :=
  ((es.filter fun a => SC.Phi.trialKind a.trial ≠ .rcd).map Run.Event.length).sum

theorem lengths_split (es : List (Run.Event L p x)) :
    recordLength es + auxiliaryLength es = (es.map Run.Event.length).sum := by
  induction es with
  | nil => rfl
  | cons a es ih =>
    by_cases ha : SC.Phi.trialKind a.trial = .rcd <;>
      simp [recordLength,auxiliaryLength,ha] at ih ⊢ <;> omega

private theorem source_code_sum_le (C : ℕ) (hC : RecordLengthBound (L := L) (p := p) (x := x) C)
    (l : List (Source L p x)) (hpos : ∀ s ∈ l, 1 ≤ s.charge) :
    (l.map fun s => s.codeLength + 1).sum ≤ C * (l.map Source.charge).sum := by
  induction l with
  | nil => simp
  | cons s l ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [Nat.mul_add]
    exact Nat.add_le_add (hC s (hpos s List.mem_cons_self))
      (ih fun z hz => hpos z (List.mem_cons_of_mem _ hz))

/-- All record events are bounded by their sources' linear spelling charge. -/
theorem recordLength_le (C : ℕ) (hC : RecordLengthBound (L := L) (p := p) (x := x) C)
    (σ : Run.Event L p x → List (Source L p x)) (es : List (Run.Event L p x))
    (hσ : ∀ a ∈ es, Receipt (σ a) a.term)
    (hpos : ∀ a ∈ es, ∀ s ∈ σ a, 1 ≤ s.charge)
    (hc : ∀ a ∈ es, SC.Phi.trialKind a.trial = .rcd →
      a.length ≤ ((σ a).map fun s => s.codeLength + 1).sum) :
    recordLength es ≤ C * ((es.flatMap σ).map Source.charge).sum := by
  induction es with
  | nil => simp [recordLength]
  | cons a es ih =>
    have htail := ih (fun z hz => hσ z (List.mem_cons_of_mem _ hz))
      (fun z hz s hs => hpos z (List.mem_cons_of_mem _ hz) s hs)
      (fun z hz hk => hc z (List.mem_cons_of_mem _ hz) hk)
    by_cases ha : SC.Phi.trialKind a.trial = .rcd
    · have hhead : a.length ≤ C * ((σ a).map Source.charge).sum :=
        (hc a List.mem_cons_self ha).trans (source_code_sum_le C hC (σ a)
          (hpos a List.mem_cons_self))
      simp only [recordLength,List.filter_cons,ha,List.map_cons,List.sum_cons,
        List.flatMap_cons,List.map_append,List.sum_append]
      rw [Nat.mul_add]
      exact Nat.add_le_add hhead htail
    · simp only [recordLength,List.filter_cons,ha,List.flatMap_cons,List.map_append,
        List.sum_append]
      rw [Nat.mul_add]
      change recordLength es ≤ C * ((σ a).map Source.charge).sum +
        C * ((es.flatMap σ).map Source.charge).sum
      exact htail.trans (Nat.le_add_left
        (C * ((es.flatMap σ).map Source.charge).sum)
        (C * ((σ a).map Source.charge).sum))

/-- Complete low-grade depth estimate from the two local linear bounds. -/
theorem schedule_depth_le (C A : ℕ)
    (hC : RecordLengthBound (L := L) (p := p) (x := x) C)
    (hA : AuxiliaryLengthBound (m := m) (L := L) (p := p) (x := x) A)
    (hCA : C + A ≤ L.charge) (Q : Quadrature d m) (w : Word d x.t)
    (hx : RecordSum.EmptyLaw L p x) (ρ : Fin x.t → Fin m) (u : Base L p x) (T : D11.Signs L p x)
    (hT : D11.signCost L p x T ≤ H p x) (es : List (Run.Event L p x))
    (he : es ∈ Run.schedules Q L p x w ρ u) (hs : Run.survives es T)
    (hv : ∀ a ∈ es, a.Valid) (hcell : Run.cells es (D11.blank L p x) ≠ 0)
    (hp : AH.setE1 (es.map fun a => a.term.pol).prod ∉
      rd5i_I (H p x - D11.signCost L p x T)) :
    (es.map Run.Event.length).sum ≤ depth L p x := by
  classical
  have hs' := schedule_sources Q w ρ u es he
  unfold EventSources at hs'
  let σ : Run.Event L p x → List (Source L p x) := fun a =>
    if ha : a ∈ es then Classical.choose (hs' a ha) else []
  have hσ : ∀ a ∈ es, Receipt (σ a) a.term := by
    intro a ha
    simp only [σ,dif_pos ha]
    exact (Classical.choose_spec (hs' a ha)).1
  have hz : ∀ a ∈ es, a.length = 0 → σ a = [] := by
    intro a ha
    simp only [σ,dif_pos ha]
    exact (Classical.choose_spec (hs' a ha)).2.1
  have hn : ∀ a ∈ es, SC.Phi.trialKind a.trial ≠ .rcd → σ a = [] := by
    intro a ha
    simp only [σ,dif_pos ha]
    exact (Classical.choose_spec (hs' a ha)).2.2.1
  have hc : ∀ a ∈ es, SC.Phi.trialKind a.trial = .rcd →
      a.length ≤ ((σ a).map fun s => s.codeLength + 1).sum := by
    intro a ha
    simp only [σ,dif_pos ha]
    exact (Classical.choose_spec (hs' a ha)).2.2.2
  have hpos : ∀ a ∈ es, ∀ s ∈ σ a, 1 ≤ s.charge := by
    intro a ha s hs'
    have hp := Source.positive (fun v hv => (hx v hv).2) s
    have hc := card_le_signCost s.v s.recd.neg
    change 1 ≤ s.cost + D11.signCost L p x s.recd.neg
    change 1 ≤ s.cost + s.neg.length at hp
    simp only [Source.neg,Finset.length_toList] at hp
    omega
  have hsrc : ((es.flatMap σ).map Source.charge).sum ≤ H p x :=
    source_charge_le (L := L) (p := p) (x := x) σ es T hσ hs hp hT
  have hr : recordLength es ≤ C * ((es.flatMap σ).map Source.charge).sum :=
    recordLength_le (L := L) (p := p) (x := x) C hC σ es hσ hpos hc
  have ha : auxiliaryLength es ≤ A * ((es.flatMap σ).map Source.charge).sum :=
    hA Q w ρ u T es σ he (fun a ha => ⟨σ a,hσ a ha,hz a ha,hn a ha,hc a ha⟩)
      (fun a ha => hσ a ha) hs hv hcell hp
  rw [← lengths_split]
  calc
    recordLength es + auxiliaryLength es ≤
        (C + A) * ((es.flatMap σ).map Source.charge).sum := by
      rw [Nat.add_mul]
      exact Nat.add_le_add hr ha
    _ ≤ L.charge * H p x := Nat.mul_le_mul hCA hsrc
    _ = depth L p x := rfl

/-- A flat map whose every fibre has length at most `n`. -/
theorem flatMap_length_le {A B : Type} (l : List A) (f : A → List B) (n : ℕ)
    (h : ∀ a ∈ l, (f a).length ≤ n) : (l.flatMap f).length ≤ l.length * n := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,
      Nat.add_comm (l.length*n)]
    exact Nat.add_le_add (h a List.mem_cons_self)
      (ih fun b hb => h b (List.mem_cons_of_mem _ hb))

open D10 D5 in
/-- Exact linear size of the framed contour, after bounding the covering
walk, names, tail and per-site data. -/
theorem frame_length_le (p : Par) (x : Instc d) (u : x.V)
    (A C : Finset x.V) (l : D11.Names x) (e : Bits) (f : x.V → Bits)
    (s : Code d) (n m b t r : ℕ)
    (hf : D11.frame p x u A C l e f = some s)
    (hw : ∃ w, D11.planWalk p x u (A ∪ C ∪ (l.map Prod.fst).toFinset) = some w ∧
      w.length ≤ n)
    (hm : l.length ≤ m) (hb : ∀ a ∈ l, a.2.2.length ≤ b)
    (ht : e.length ≤ t) (hr : ∀ z, (f z).length ≤ r) :
    let z := (n+1) * (3 + m*(4+2*b)) + t + (n+1)*r
    s.length ≤ n + 4*z + 8 := by
  obtain ⟨w,hw,hn⟩ := hw
  unfold D11.frame at hf
  obtain ⟨w',hw',he⟩ := Option.bind_eq_some_iff.mp hf
  rw [hw] at hw'
  cases hw'
  let vs := (AH.decode x.P u w).dedup
  let plate := Contour.plate x A C l
  let data := vs.flatMap (sectionBits ∘ plate) ++ e ++ vs.flatMap f
  let bits := [true,true,true] ++ tally data.length ++ data
  have hs : s = contour x u data w := (Option.some.inj he).symm
  have hv : vs.length ≤ n+1 := by
    refine List.Sublist.length_le (List.dedup_sublist _) |>.trans ?_
    exact (AH.decode_length_le _ _ _).trans (by omega)
  have hp (z : x.V) : (sectionBits (plate z)).length ≤ 3 + m*(4+2*b) := by
    let as := (l.filter fun a => a.1 == z).map Prod.snd
    have ha : as.length ≤ m := by
      unfold as
      rw [List.length_map]
      exact (List.length_filter_le _ _).trans hm
    have hl : (as.flatMap entryBits).length ≤ m*(4+2*b) := by
      refine (flatMap_length_le _ _ _ ?_).trans (Nat.mul_le_mul_right _ ha)
      intro a ha
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp ha
      have hy' := hb y (List.mem_filter.mp hy).1
      unfold entryBits
      split <;> simp only [List.length_cons,List.length_append,List.length_nil,tally,
        List.length_replicate] <;> omega
    change ((plate z).needed :: (plate z).collision ::
      (as.flatMap entryBits ++ [false]) : Bits).length ≤ _
    simp only [List.length_cons,List.length_append,List.length_nil]
    omega
  have h₁ := (flatMap_length_le vs (sectionBits ∘ plate) _
    (fun z _ => hp z)).trans (Nat.mul_le_mul_right _ hv)
  have h₂ := (flatMap_length_le vs f r (fun z _ => hr z)).trans
    (Nat.mul_le_mul_right _ hv)
  have h₃ := flatMap_length_le bits (bounce x u) 2 (by
    intro c _
    simp only [bounce]
    split <;> simp)
  rw [hs]
  change (bits.flatMap (bounce x u) ++ w).length ≤ _
  rw [List.length_append]
  simp only [bits,tally,data,List.length_append,List.length_cons,List.length_nil,
    List.length_replicate] at h₃ ⊢
  omega

#print axioms flatMap_length_le
#print axioms frame_length_le
#print axioms lookup_sources
#print axioms menu_sources
#print axioms select_sources
#print axioms offer_sources
#print axioms schedule_sources
#print axioms schedule_pays
#print axioms source_cost_le
#print axioms source_signCost_le
#print axioms source_charge_le
#print axioms lengths_split
#print axioms recordLength_le
#print axioms schedule_depth_le

end CritFPTAS.CA1V2J.altKimi
end
