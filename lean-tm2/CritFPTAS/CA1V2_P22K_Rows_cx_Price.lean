import CritFPTAS.CA1V2_P22K_Rows_cx_Configs

/-! # P22K. Local descriptor price sufficient for availability

Only the sum of descriptor lengths enters this estimate. In particular there is no
term for the length of the issuer's walk or the other fields of the record.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P22.K.B2.RowsCX
open Finset AH AH.N ReadoutAsm CA2 SC.Phi
open D11 (Write Early Cell Des Mode Probe)
open D10 (Trial Code)
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

variable {d m : ℕ} {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
open scoped Classical
variable {Q : Quadrature d m} {ρ : Fin x.t → Fin m} {u : Trace.Base L p x}
  {R : List (Run.Event L p x)} {T : D11.Signs L p x}

open private altKimi.designated from CritFPTAS.CA1V2_P22_alt_kimi_Budget

def cost (j : Des L p x) : ℕ := 112 * j.2.1.val

def demandCost (s : altKimi.Source L p x) :=
  ((Dictionary.addresses L p x s.v s.recd).map cost).sum

def Issuable (s : altKimi.Source L p x) :=
  ∃ c, D11.recordCode L p x s.v s.recd = some c ∧ c.length ≤ cutL p.CQ x.n x.s

def priceOf (f : Des L p x → ℕ) (s : altKimi.Source L p x) :=
  ((Dictionary.addresses L p x s.v s.recd).map f).sum

theorem issued_at (f : Des L p x → ℕ) (hg : 1 ≤ L.block.g)
    (hR : R ∈ D4.product ((rows Q L p x w ρ u).filter isRcd))
    (y : Run.Event L p x) (hy : y ∈ R) :
    ∃ l : List (altKimi.Source L p x), altKimi.Receipt l y.term ∧
      ((y.writes.map Write.addr).map f).sum = (l.map (priceOf f)).sum ∧
      (∀ s ∈ l, Issuable s) ∧ y.term.opens = [] := by
  obtain ⟨r,hrs,ha⟩ := mem_product_mem hR y hy
  obtain ⟨hr,hk⟩ := List.mem_filter.mp hrs
  obtain ⟨k,b,v,G,_,rfl⟩ := mem_rows Q L p x w ρ u hr
  have hb : trialKind b = .rcd := by rw [isRcd_offers] at hk; simpa using hk
  have ho := offers_rcd_opens Q L p x w ρ u hg k b hb v G y ha
  rcases List.mem_cons.mp ha with rfl|ha
  · exact ⟨[],altKimi.Receipt.empty _,rfl,by simp,ho⟩
  obtain ⟨l,_,hl⟩ := List.mem_flatMap.mp ha
  obtain ⟨q,hq,h₀⟩ := List.mem_flatMap.mp hl
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp h₀
  rw [Dictionary.select_record_eq L p x Q hg _ u _ b hb] at hq
  split at hq
  · simp only [Trace.lookup] at hq
    split at hq
    · contradiction
    · rename_i y rs he
      obtain ⟨v',hv',heq⟩ := List.mem_map.mp (List.mem_of_find?_eq_some he)
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj heq
      obtain ⟨r,hm,hq'⟩ := List.mem_flatMap.mp hq
      let s : altKimi.Source L p x := ⟨v',(mem_filter.mp (mem_toList.mp hv')).2,
        r,(List.mem_filter.mp hm).1⟩
      refine ⟨[s],altKimi.designated Q u (D11.byKey x w ρ k) s hq' ht,?_,?_,ho⟩
      · obtain ⟨q',hq'',rfl⟩ := List.mem_map.mp hq'
        change ((q'.writes.map Write.addr).map f).sum = _
        rw [(Dictionary.choice_layout L p x v' r q' hq'').1,List.map_singleton,List.sum_singleton]
        rfl
      · intro z hz
        rw [List.mem_singleton.mp hz]
        exact ⟨_,(of_decide_eq_true (List.mem_filter.mp hm).2).2.2.2.2,
          by simpa only [List.length_ofFn] using Nat.le_of_lt_succ l.1.isLt⟩
  · contradiction


theorem issued (hg : 1 ≤ L.block.g)
    (hR : R ∈ D4.product ((rows Q L p x w ρ u).filter isRcd))
    (y : Run.Event L p x) (hy : y ∈ R) :
    ∃ l : List (altKimi.Source L p x), altKimi.Receipt l y.term ∧
      ((y.writes.map Write.addr).map cost).sum = (l.map demandCost).sum ∧
      (∀ s ∈ l, Issuable s) ∧ y.term.opens = [] :=
  issued_at cost hg hR y hy

theorem demandCost_le (s : altKimi.Source L p x) :
    demandCost s ≤ 112 *
      ((D11.demands L p x s.v s.recd).map fun q => (D11.spelling L p x q.1).length).sum := by
  unfold demandCost Dictionary.addresses
  generalize D11.demands L p x s.v s.recd = ds
  induction ds with
  | nil => simp
  | cons q ds ih =>
    rw [List.filterMap_cons,List.map_cons,List.sum_cons,Nat.mul_add]
    cases hj : Dictionary.demanded L p x q with
    | none => exact le_trans ih (Nat.le_add_left _ _)
    | some j =>
      have hc : cost j = 112 * (D11.spelling L p x q.1).length := by
        unfold Dictionary.demanded D11.desc D11.label at hj
        split at hj
        · simp only [Option.map_some,Option.some.injEq] at hj
          subst j
          rfl
        · contradiction
      exact Nat.add_le_add hc.le ih

def LocalPrice (L : Plan d) (p : Par) (x : Instc d) : Prop :=
  ∀ s : altKimi.Source L p x, Issuable s → s.charge ≤ H p x →
    demandCost s ≤ L.charge * s.charge

theorem budget_at (f : Des L p x → ℕ) (hg : 1 ≤ L.block.g)
    (hT : D11.signCost L p x T ≤ H p x)
    (hR : R ∈ D4.product ((rows Q L p x w ρ u).filter isRcd)) (hi : Ind T R = 1)
    (hp : AH.setE1 (R.map fun a => a.term.pol).prod ∉
      rd5i_I (H p x - D11.signCost L p x T))
    (hl : ∀ s : altKimi.Source L p x, Issuable s → s.charge ≤ H p x →
      priceOf f s ≤ L.charge * s.charge) (hcut : depth L p x ≤ cutL p.CQ x.n x.s) :
    ∑ j ∈ wD R, f j ≤ cutL p.CQ x.n x.s := by
  classical
  choose! σ hσ hprice hc ho using issued_at f hg hR
  have hs : Run.survives R T := by
    have hnil : (R.flatMap fun a => a.term.opens) = [] := List.flatMap_eq_nil_iff.mpr ho
    unfold Ind at hi
    split at hi
    · rename_i h
      exact ⟨h.1,by simp [hnil],by simp [hnil],h.2⟩
    · exact (zero_ne_one hi).elim
  have hsum := altKimi.source_charge_le σ R T hσ hs hp hT
  let l := (R.flatMap Run.Event.writes).map Write.addr
  have extend (ys : List (Run.Event L p x)) (hys : ys ⊆ R) :
      (((ys.flatMap Run.Event.writes).map Write.addr).map f).sum =
        ((ys.flatMap σ).map (priceOf f)).sum := by
    induction ys with
    | nil => rfl
    | cons a ys ih =>
      rw [List.flatMap_cons,List.map_append,List.map_append,List.sum_append,
        List.flatMap_cons,List.map_append,List.sum_append,hprice a (hys List.mem_cons_self),
        ih (fun _ ha => hys (List.mem_cons_of_mem _ ha))]
  have hcost : (l.map f).sum = ((R.flatMap σ).map (priceOf f)).sum :=
    extend R (List.Subset.refl _)
  change ∑ j ∈ l.toFinset, f j ≤ _
  rw [show l.toFinset = l.dedup.toFinset by ext; simp, List.sum_toFinset f (List.nodup_dedup _)]
  refine le_trans (((List.dedup_sublist l).map f).sum_le_sum fun _ _ => Nat.zero_le _) ?_
  rw [hcost]
  refine le_trans ?_ ((Nat.mul_le_mul_left L.charge hsum).trans hcut)
  rw [← List.sum_map_mul_left]
  apply List.sum_le_sum
  intro s hs'
  have hle := (List.single_le_sum (fun _ _ => Nat.zero_le _) _
    (List.mem_map_of_mem (f := altKimi.Source.charge) hs')).trans hsum
  obtain ⟨a,ha,hs'⟩ := List.mem_flatMap.mp hs'
  exact hl s (hc a ha s hs') hle

theorem budget_of_local (hg : 1 ≤ L.block.g)
    (hT : D11.signCost L p x T ≤ H p x)
    (hR : R ∈ D4.product ((rows Q L p x w ρ u).filter isRcd)) (hi : Ind T R = 1)
    (hp : AH.setE1 (R.map fun a => a.term.pol).prod ∉
      rd5i_I (H p x - D11.signCost L p x T))
    (hl : LocalPrice L p x) (hcut : depth L p x ≤ cutL p.CQ x.n x.s) : Budget (wD R) :=
  budget_at cost hg hT hR hi hp hl hcut

/-- A price for tests in a simultaneous trial can be charged to their
issuing records, even if other tests in the records are never used. -/
theorem trial_price (f : Probe x.V → ℕ) (hg : 1 ≤ L.block.g)
    (hT : D11.signCost L p x T ≤ H p x)
    (hR : R ∈ D4.product ((rows Q L p x w ρ u).filter isRcd)) (hi : Ind T R = 1)
    (hp : AH.setE1 (R.map fun a => a.term.pol).prod ∉
      rd5i_I (H p x - D11.signCost L p x T))
    (hl : ∀ s : altKimi.Source L p x, Issuable s → s.charge ≤ H p x →
      ((D11.demands L p x s.v s.recd).map fun q => f q.1).sum ≤ L.charge * s.charge)
    (hcut : depth L p x ≤ cutL p.CQ x.n x.s)
    {n : ℕ} {b : Trial} {zs : List (Atom L p x)} (hz : Fits w n b (wD R) zs) :
    (zs.map fun z => f z.a).sum ≤ cutL p.CQ x.n x.s := by
  let g (j : Des L p x) := ((pick zs j).map fun z => f z.a).getD 0
  have he : (zs.map fun z => f z.a) = (zs.map Atom.j).map g := by
    rw [List.map_map]
    apply List.map_congr_left
    intro z hm
    simp [g,(pick_iff hz.1 z.j z).mpr ⟨rfl,hm⟩]
  have hsub : (zs.map Atom.j).toFinset ⊆ wD R := by
    intro j hj
    obtain ⟨z,hz',rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hj)
    exact (hz.2 z hz').1
  rw [he,← List.sum_toFinset g hz.1]
  refine (sum_le_sum_of_subset hsub).trans (budget_at g hg hT hR hi hp ?_ hcut)
  intro s hs hc
  apply le_trans _ (hl s hs hc)
  have hh : ∀ q ∈ D11.demands L p x s.v s.recd, q.1 ∈ D11.probes L p x :=
    fun q hq => (demand_probe L p x s.v s.live s.recd s.mem (u := q.1) (b := q.2) hq).1
  unfold priceOf Dictionary.addresses
  generalize D11.demands L p x s.v s.recd = ds at hh ⊢
  induction ds with
  | nil => simp
  | cons q ds ih =>
    have ih' := ih (fun a ha => hh a (List.mem_cons_of_mem q ha))
    rw [List.filterMap_cons,List.map_cons,List.sum_cons]
    cases hj : Dictionary.demanded L p x q with
    | none => exact le_trans ih' (Nat.le_add_left _ _)
    | some j =>
      refine Nat.add_le_add ?_ ih'
      unfold g
      cases h : pick zs j with
      | none => exact Nat.zero_le _
      | some z =>
        obtain ⟨hm,hz'⟩ := pick_some h
        have ha := (hz.2 _ hz').2
        have ht := desc_injective L p x ha.2.1 (hh q List.mem_cons_self)
          (ha.2.2.1.trans (congrArg some hm)) hj
        exact (congrArg f ht).le

def PiecePrice : Prop :=
  ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d),
    OK (plan hd Q ε h).K ε p x → LocalPrice (plan hd Q ε h) p x

end CritFPTAS.CA1V2J.P22.K.B2.RowsCX
end
