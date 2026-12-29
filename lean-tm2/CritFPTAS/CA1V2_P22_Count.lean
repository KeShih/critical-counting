import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_D13
import CritFPTAS.CA1V2_P22_Trace

/-!
# CA-1 v2, P22. Counting occurrences before projection

Count the complete lists of names in every possible attempted string,
including repeated base reads. Each successful frame pays for all of
its marked sites and names by its actual port length. The frame length
estimates below adapt the private P25 counting lemmas.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P22.Trace
open Finset AH ReadoutAsm CA2 SC.Phi D7
open D10 (Code Trial)
set_option maxHeartbeats 450000
set_option maxRecDepth 4096
variable {d m : ℕ} (Q : Quadrature d m) (L : Plan d) (p : Par) (x : Instc d)
section Frame

private theorem total_length (ls : List (Code d)) :
    (ls.map List.length).sum ≤ (List.intercalate [Fin.last (d+1)] ls).length := by
  induction ls with
  | nil => simp
  | cons a l ih =>
    cases l with
    | nil => simp
    | cons b bs =>
      rw [List.intercalate_cons_cons,List.length_append,List.length_append,
        List.map_cons,List.sum_cons]
      omega

private theorem bounce_length (u : x.V) (bs : D5.Bits) :
    bs.length ≤ (bs.flatMap (D10.bounce x u)).length := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    have h : 1 ≤ (D10.bounce x u b).length := by
      simp only [D10.bounce]
      split <;> simp
    rw [List.flatMap_cons,List.length_append,List.length_cons]
    omega

private theorem contour_length (u : x.V) (bs : D5.Bits) (w : Code d) :
    bs.length ≤ (D10.contour x u bs w).length := by
  unfold D10.contour
  rw [List.length_append]
  apply le_trans _ (Nat.le_add_right _ _)
  apply le_trans _ (bounce_length x u _)
  rw [List.length_append]
  omega

private theorem walk_spec (u : x.V) (S : Finset x.V) (w : Code d)
    (h : D11.planWalk p x u S = some w) : S ⊆ (AH.decode x.P u w).toFinset := by
  unfold D11.planWalk at h
  exact (of_decide_eq_true (List.mem_filter.mp (List.argmin_mem h)).2).2.1

private theorem entry_length (l : List (D10.Kind × D5.Bits)) :
    l.length ≤ (l.flatMap D10.entryBits).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.length_cons,List.flatMap_cons,List.length_append,D10.entryBits]
    omega

private theorem count_names (l : D11.Names x) (S : Finset x.V)
    (hs : (l.map Prod.fst).toFinset ⊆ S) :
    (∑ v ∈ S, (l.filter fun z => z.1 == v).length) = l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha : a.1 ∈ S := hs (by simp)
    have ht : (l.map Prod.fst).toFinset ⊆ S :=
      fun _ hv => hs (by simp [hv])
    have he (v : x.V) :
        ((a :: l).filter fun z => z.1 == v).length =
          (l.filter fun z => z.1 == v).length + if a.1 = v then 1 else 0 := by
      by_cases h : a.1 = v <;> simp [h]
    simp only [he,sum_add_distrib,ih ht,sum_ite_eq,if_pos ha,List.length_cons]

private theorem frame_bound (u : x.V) (U M : Finset x.V) (l : D11.Names x)
    (bs : D5.Bits) (extra : x.V → D5.Bits) (s : Code d)
    (hs : D11.frame p x u U M l bs extra = some s) :
    M.card + l.length + bs.length ≤ s.length := by
  unfold D11.frame at hs
  obtain ⟨w,hw,he⟩ := Option.bind_eq_some_iff.mp hs
  let vs := (AH.decode x.P u w).dedup
  let sec (v : x.V) := D10.sectionBits
    ⟨decide (v ∈ U),decide (v ∈ M),((l.filter fun z => z.1 == v).map Prod.snd)⟩
  have hsub := walk_spec p x u (U ∪ M ∪ (l.map Prod.fst).toFinset) w hw
  have hM : M ⊆ vs.toFinset := by
    intro v hv
    exact List.mem_toFinset.mpr (List.mem_dedup.mpr
      (List.mem_toFinset.mp (hsub (mem_union_left _ (mem_union_right _ hv)))))
  have hl : (l.map Prod.fst).toFinset ⊆ vs.toFinset := by
    intro v hv
    exact List.mem_toFinset.mpr (List.mem_dedup.mpr
      (List.mem_toFinset.mp (hsub (mem_union_right _ hv))))
  have hn : M.card + l.length ≤ (vs.flatMap sec).length := by
    rw [List.length_flatMap,← List.sum_toFinset _ (show vs.Nodup from List.nodup_dedup _)]
    conv_lhs => rhs; rw [← count_names x l vs.toFinset hl]
    refine (Nat.add_le_add_right (card_le_card hM) _).trans ?_
    have hone : vs.toFinset.card = ∑ _v ∈ vs.toFinset, (1 : ℕ) := by simp
    rw [hone]
    rw [← sum_add_distrib]
    refine sum_le_sum fun v _ => ?_
    have h := entry_length ((l.filter fun z => z.1 == v).map Prod.snd)
    rw [List.length_map] at h
    simp only [sec,D10.sectionBits,List.length_cons,List.length_append]
    omega
  have he' : D10.contour x u (vs.flatMap sec ++ bs ++ vs.flatMap extra) w = s :=
    Option.some.inj he
  rw [← he']
  apply le_trans _ (contour_length x u _ w)
  rw [List.length_append,List.length_append]
  omega

variable (w : Word d x.t)

private theorem record_bound (r : D11.Record L p x) (s : Code d)
    (h : D11.recordCode L p x w r = some s) :
    (D11.marks L p x w r).card + r.neg.card + (D11.baseReads L x w r.parts).length +
      (D11.demands L p x w r).length + D8.zGrade r.parts ≤ s.length := by
  simp only [D11.recordCode] at h
  have he := frame_bound p x _ _ _ _ _ _ _ h
  simp only [List.length_append,List.length_map,Finset.length_toList,D5.fields,List.flatMap_cons,
    D5.tally,List.length_replicate,List.length_cons] at he
  omega

end Frame

section Algebra
variable {L p x}

def negId (i : SignAddr L p x) : Identifier L p x := .inr (.inl i)
def fullId (i : Descriptor L p x) : Identifier L p x := .inr (.inr (.inr i))

def Limit (e : Expr L p x) (k : ℕ) : Prop :=
  ∀ t ∈ e, t.ids.length + t.opens.length ≤ k ∧
    (t.neg.map negId).Sublist t.ids ∧ (t.full.map fullId).Sublist t.ids

variable {a b : Expr L p x} {i j : ℕ}
theorem Limit.mono (h : Limit a i) (hij : i ≤ j) : Limit a j :=
  fun t ht => ⟨(h t ht).1.trans hij,(h t ht).2⟩

theorem Limit.times (ha : Limit a i) (hb : Limit b j) : Limit (times a b) (i+j) := by
  intro t ht
  obtain ⟨s,hs,h⟩ := List.mem_flatMap.mp ht
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
  obtain ⟨h₁,h₂,h₃⟩ := ha s hs
  obtain ⟨h₄,h₅,h₆⟩ := hb r hr
  simp only [Term.join,List.length_append,List.map_append]
  exact ⟨by omega,h₂.append h₅,h₃.append h₆⟩

theorem Limit.specialize (h : Limit a i) : Limit (specialize a) i := by
  intro t ht
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ht
  exact h s hs

theorem Limit.pure (v : RPol) : Limit (L := L) (p := p) (x := x) (pureTerm v) 0 := by
  simp [Limit,pureTerm]

theorem Limit.append (ha : Limit a i) (hb : Limit b i) : Limit (a ++ b) i := by
  intro t ht
  exact (List.mem_append.mp ht).elim (ha t) (hb t)

theorem Limit.flat {α : Type} (xs : List α) (g : α → Expr L p x)
    (h : ∀ n ∈ xs, Limit (g n) i) : Limit (xs.flatMap g) i := by
  intro t ht
  obtain ⟨n,hn,he⟩ := List.mem_flatMap.mp ht
  exact h n hn t he

private theorem Limit.sequence {α : Type} (xs : List α) (g : α → Expr L p x)
    (h : ∀ n, Limit (g n) 1) : Limit (prodExpr (xs.map g)) xs.length := by
  induction xs with
  | nil => exact Limit.pure _
  | cons a xs ih =>
    rw [List.length_cons,Nat.add_comm]
    exact (h a).times ih

private theorem combined {α : Type} (xs : List α) (c : α → ℕ) (g : α → List (Step L p x))
    (h : ∀ n ∈ xs, ∀ e ∈ g n, Limit e.e (c n)) :
    ∀ s ∈ D4.product (xs.map g), Limit (combine s).e (xs.map c).sum := by
  induction xs with
  | nil =>
    intro s hs
    obtain rfl : s = [] := List.mem_singleton.mp hs
    exact Limit.pure _
  | cons n xs ih =>
    intro s hs
    rw [List.map_cons,D4.product] at hs
    obtain ⟨e,he,hs⟩ := List.mem_flatMap.mp hs
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hs
    exact (h n List.mem_cons_self e he).times
      (ih (fun i hi => h i (List.mem_cons_of_mem _ hi)) l hl)

theorem Limit.bounded (h : Limit a i) (hi : i ≤ occurrences L p x) {t : Term L p x} (ht : t ∈ a)
    (F : D11.Signs L p x) (v : ℂ) :
    History.Bounded (L := L) (p := p) (x := x) ⟨t.ids,t.opens,t.full,t.neg,F,v⟩ := by
  classical
  obtain ⟨hz,hn,hf⟩ := h t ht
  refine ⟨?_,?_,fun hd => ?_⟩
  · intro m
    exact (@List.count_le_length (Identifier L p x) instBEqOfDecidableEq _ _).trans
      ((Nat.le_add_right t.ids.length t.opens.length).trans (hz.trans hi))
  · intro m
    exact List.count_le_length.trans
      ((Nat.le_add_left t.opens.length t.ids.length).trans (hz.trans hi))
  exact ⟨List.Nodup.of_map _ (List.Nodup.sublist hf hd),List.Nodup.of_map _ (List.Nodup.sublist hn hd)⟩

end Algebra

section Record

variable (w : Word d x.t) (u : Base L p x) (h : D11.Priorities x m)

private theorem read_limit (t : ℕ × Tape) : Limit (readTerm L p x w t) 1 := by
  unfold readTerm
  split <;> simp [Limit]

private theorem value_limit (a : D11.Record L p x) :
    Limit (value Q L p x w u h a)
      ((D11.marks L p x w a).card + a.neg.card + (D11.baseReads L x w a.parts).length) := by
  have hm : Limit (markTerm L p x w a) ((D11.marks L p x w a).card + a.neg.card) := by
    simp only [Limit,markTerm,List.mem_singleton,forall_eq,List.length_append,List.length_map,
      Finset.length_toList,List.length_nil,add_zero,le_refl,true_and]
    exact ⟨List.sublist_append_right ..,List.nil_sublist _⟩
  have hr := Limit.sequence (D11.baseReads L x w a.parts) _ (read_limit L p x w)
  exact ((hm.times hr).times (Limit.pure _))

private theorem demand_limit (a : D11.Probe x.V) (b : Bool) :
    ∀ e ∈ demand L p x w a b, Limit e.e 1 := by
  intro e he
  obtain ⟨j,_,hej⟩ := List.mem_flatMap.mp he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hej
  rcases hej with rfl|rfl|rfl <;>
    cases ha : a.full <;> cases b <;>
    simp [times,pureTerm,Limit,Term.join,fullId]

private theorem designate_limit (a : D11.Record L p x) (s : Code d)
    (hs : D11.recordCode L p x w a = some s) :
    ∀ e ∈ designate Q L p x w u h a, Limit e.e s.length := by
  intro e he
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp he
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hb
  have hl' := combined (D11.demands L p x w a) (fun _ => 1)
    (fun z => demand L p x w z.1 z.2) (fun z _ => demand_limit L p x w z.1 z.2) l hl
  refine ((value_limit Q L p x w u h a).times hl').mono ?_
  have hq := record_bound L p x w a s hs
  simp
  omega

end Record
section Selection
variable (u : Base L p x) (h : D11.Priorities x m) (g : D11.Context x)
  (b : Trial) (s : Code d)

private theorem lookup_limit :
    ∀ e ∈ lookup Q L p x u h g s, Limit e.e s.length := by
  classical
  simp only [lookup]
  split
  · simp
  · rename_i w rs he
    obtain ⟨v,_,hv⟩ := List.mem_map.mp (List.mem_of_find?_eq_some he)
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hv
    intro e he
    obtain ⟨a,ha,he⟩ := List.mem_flatMap.mp he
    have hc : D11.matchesReport L p x v g s a := of_decide_eq_true (List.mem_filter.mp ha).2
    exact designate_limit Q L p x v u h a s hc.2.2.2.2 e he

private theorem aux_limit (hs : s ≠ []) :
    ∀ e ∈ auxiliaries L p x g b s, Limit e.e s.length := by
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
  have hp := List.length_pos_iff.mpr hs
  cases mode <;> simp [Limit,remote] <;> omega

private theorem menu_limit (hs : s ≠ []) :
    ∀ e ∈ menu Q L p x u h g b s, Limit e.e s.length := by
  unfold menu
  cases trialKind b <;> first | exact lookup_limit Q L p x u h g s | exact aux_limit L p x g b s hs

theorem select_limit : ∀ e ∈ select Q L p x u h g b s, Limit e.e s.length := by
  classical
  unfold select
  split
  · next hh =>
    intro e he
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
    have hc := hh.2.1
    refine (combined (D11.pieces s) List.length (menu Q L p x u h g b)
      (fun t ht => menu_limit Q L p x u h g b t (fun he => hc.2.1 (he ▸ ht))) a ha).mono ?_
    exact (total_length (D11.pieces s)).trans (le_of_eq (congrArg List.length hc.2.2.2.symm))
  · simp

end Selection

section Paths
open D11 (State byKey)
variable (w : Word d x.t) (ρ : Fin x.t → Fin m) (u : Base L p x)

private theorem branch_limit (α : ℂ) (b : Trial) (v : x.V) (q : ℕ) (z : State L p x)
    (f : State L p x → Expr L p x) (k : ℕ) (hf : ∀ y, Limit (f y) k)
    (a : Step L p x) (ha : Limit a.e q) : Limit (branch L p x α b v q z f a) (q+k) := by
  unfold branch
  split
  · simp [Limit]
  · simpa only [zero_add] using
      (Limit.pure _).times (ha.specialize.times (hf _))

private theorem options_limit (j : Fin x.t) (b : Trial)
    (f : State L p x → Expr L p x) (k : ℕ) (hf : ∀ y, Limit (f y) k)
    (z : State L p x) : Limit (options Q L p x w ρ u j b f z) (cutL p.CQ x.n x.s + 1 + k) := by
  unfold options
  split
  · exact (hf z).mono (by omega)
  · next v G _ =>
    apply Limit.append
    · exact (branch_limit L p x 1 b v 0 z f k hf ⟨[],pureTerm 1⟩ (Limit.pure _)).mono (by omega)
    refine Limit.flat _ _ fun a _ => Limit.flat _ _ fun e he => ?_
    have hl := select_limit Q L p x u (byKey x w ρ j) (G a) b (List.ofFn a.2) e he
    rw [List.length_ofFn] at hl
    exact (branch_limit L p x _ b v a.1.val z f k hf e hl).mono
      (Nat.add_le_add_right (le_of_lt a.1.isLt) k)

private theorem options_fold_limit (j : Fin x.t) (bs : List Trial)
    (f : State L p x → Expr L p x) (k : ℕ) (hf : ∀ y, Limit (f y) k) (z : State L p x) :
    Limit (bs.foldr (options Q L p x w ρ u j) f z)
      (bs.length * (cutL p.CQ x.n x.s + 1) + k) := by
  induction bs generalizing z with
  | nil => simpa using hf z
  | cons b bs ih =>
    rw [List.foldr_cons,List.length_cons,Nat.succ_mul]
    exact (options_limit Q L p x w ρ u j b _ _ ih z).mono (by omega)

private theorem step_limit (j : Fin x.t) (f : Tape → Expr L p x)
    (k : ℕ) (hf : ∀ y, Limit (f y) k) (t : Tape) :
    Limit (step Q L p x w ρ u j f t) ((4+4) * (cutL p.CQ x.n x.s + 1) + k) := by
  unfold step
  split
  · simp [Limit]
  · next z _ =>
    simpa only [List.length_finRange] using
      options_fold_limit Q L p x w ρ u j (List.finRange (4+4))
        (fun y => f (D11.project L p x j y)) k (fun _ => hf _) z

theorem paths_limit (js : List (Fin x.t)) (t : Tape) :
    Limit (paths Q L p x w ρ u js t) (js.length * (4+4) * (cutL p.CQ x.n x.s + 1)) := by
  induction js generalizing t with
  | nil => simpa [paths] using (Limit.pure (L := L) (p := p) (x := x) (terminal t))
  | cons j js ih =>
    rw [List.length_cons,Nat.succ_mul,Nat.add_mul,add_comm]
    exact step_limit Q L p x w ρ u j _ _ ih t

theorem paths_bounded :
    Limit (paths Q L p x w ρ u (List.finRange x.t).reverse []) (occurrences L p x) := by
  apply (paths_limit Q L p x w ρ u _ _).mono
  rw [List.length_reverse,List.length_finRange]
  exact le_max_right _ _

end Paths
end CritFPTAS.CA1V2J.P22.Trace
end
