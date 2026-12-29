import CritFPTAS.CA1V2_P22_Replay
import CritFPTAS.CA1V2_P22_Sweep

/-!
# CA-1 v2, P22. Contracting the demands of a selected row

Sum all the actions of a report against the product of the single-cell
responses. A realizing word supplies the claims and the actual path
supplies their tests. This contraction still retains the list of jet
occurrences, including repeated equal terms.
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P22.Dictionary
open Finset AH AH.N ReadoutAsm CA2 SC.Phi D7 D11 Trace
open D10 (Code)
set_option maxHeartbeats 600000
set_option maxRecDepth 4096

variable {d m : ℕ} (Q : Quadrature d m) (L : Plan d) (p : Par) (x : Instc d)
  (w v : Word d x.t)

section Labels

private theorem member_size {α : Type} (l : List α) (f : α → D5.Bits) (a : α) (ha : a ∈ l) :
    (f a).length ≤ (l.flatMap f).length := by
  induction l with
  | nil => contradiction
  | cons b l ih =>
    rw [List.flatMap_cons,List.length_append]
    rcases List.mem_cons.mp ha with rfl | ha
    · exact Nat.le_add_right _ _
    · exact (ih ha).trans (Nat.le_add_left _ _)

private theorem frame_size (u : x.V) (U M : Finset x.V) (l : Names x)
    (bs : D5.Bits) (extra : x.V → D5.Bits) (s : Code d)
    (hs : D11.frame p x u U M l bs extra = some s)
    (a : x.V × D10.Kind × D5.Bits) (ha : a ∈ l) :
    a.2.2.length ≤ s.length := by
  unfold D11.frame at hs
  obtain ⟨y,hy,he⟩ := Option.bind_eq_some_iff.mp hs
  let vs := (AH.decode x.P u y).dedup
  let sec (z : x.V) := D10.sectionBits
    ⟨decide (z ∈ U),decide (z ∈ M),((l.filter fun i => i.1 == z).map Prod.snd)⟩
  have hm : a.1 ∈ vs := by
    unfold D11.planWalk at hy
    have hv := (of_decide_eq_true (List.mem_filter.mp (List.argmin_mem hy)).2).2.1
    exact List.mem_dedup.mpr (List.mem_toFinset.mp
      (hv (mem_union_right _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨a,ha,rfl⟩)))))
  have hs' : D10.contour x u (vs.flatMap sec ++ bs ++ vs.flatMap extra) y = s :=
    Option.some.inj he
  have he' := member_size ((l.filter fun i => i.1 == a.1).map Prod.snd) D10.entryBits a.2
    (List.mem_map.mpr ⟨a,List.mem_filter.mpr ⟨ha,by simp⟩,rfl⟩)
  have hv := member_size vs sec a.1 hm
  have hb (l : D5.Bits) : l.length ≤ (l.flatMap (D10.bounce x u)).length := by
    induction l with
    | nil => simp
    | cons b l ih =>
      have h : 1 ≤ (D10.bounce x u b).length := by simp only [D10.bounce]; split <;> simp
      rw [List.flatMap_cons,List.length_append,List.length_cons]
      omega
  rw [← hs',D10.contour,List.length_append]
  apply le_trans _ (Nat.le_add_right _ _)
  apply le_trans _ (hb _)
  simp only [D10.entryBits,sec,D10.sectionBits,List.length_cons,List.length_append] at he' hv ⊢
  omega

theorem desc_exists (r : Record L p x) (s : Code d)
    (hs : D11.recordCode L p x w r = some s) (hl : s.length ≤ cutL p.CQ x.n x.s)
    {a : Probe x.V} {b : Bool} (ha : (a,b) ∈ demands L p x w r) :
    ∃ j, desc L p x a = some j := by
  unfold recordCode at hs
  have h := frame_size p x _ _ _ _ _ _ _ hs
    (a.center,D10.Kind.descriptor,spelling L p x a)
    (List.mem_append_right _ (List.mem_map.mpr ⟨(a,b),ha,rfl⟩))
  have hb : (spelling L p x a).length ≤ max (horizon L p x) (cutL p.CQ x.n x.s) :=
    le_trans (h.trans hl) (le_max_right _ _)
  simp [desc,label,hb]

end Labels

def centerValue (a : Probe x.V) (e : Early) := Remote.atCenter a.width (Remote.before x w a) e
def postValue (a : Probe x.V) := 1 + ((Remote.beyond x w a).foldr Remote.lateStep (0,0)).1

def probeAt (j : Descriptor L p x) :=
  (probes L p x).toList.find? fun a => desc L p x a == some j

theorem probeAt_eq (a : Probe x.V) (j : Descriptor L p x)
    (ha : a ∈ probes L p x) (hj : desc L p x a = some j) :
    probeAt L p x j = some a := by
  unfold probeAt
  cases e : (probes L p x).toList.find? (fun a => desc L p x a == some j) with
  | none =>
    have hn := List.find?_eq_none.mp e a (mem_toList.mpr ha)
    simp [hj] at hn
  | some u =>
    have hu := mem_toList.mp (List.mem_of_find?_eq_some e)
    have he := List.find?_some e
    exact congrArg some (desc_injective L p x hu ha (eq_of_beq he) hj)

def source : Write (Descriptor L p x) → ℂ
  | .early j e .empty => ((probeAt L p x j).map fun a => centerValue x w a e).getD 0
  | _ => 0

def lateValue (j : Descriptor L p x) : ℂ :=
  ((probeAt L p x j).map (postValue x w)).getD 0

def charge : Test L p x := fun ws _ _ fs _ =>
  MvPolynomial.C ((ws.map (source L p x w)).prod * (fs.map (lateValue L p x w)).prod)

def termValue (t : Term L p x) : RPol :=
  AH.setE1 t.pol * MvPolynomial.C (t.full.map (lateValue L p x w)).prod

def exprValue (e : Expr L p x) : RPol := (e.map (termValue L p x w)).sum

theorem term_join (s t : Term L p x) :
    termValue L p x w (s.join t) = termValue L p x w s * termValue L p x w t := by
  simp only [termValue,Term.join,List.map_append,List.prod_append,map_mul]
  exact mul_mul_mul_comm _ _ _ _

theorem expr_times (e f : Expr L p x) :
    exprValue L p x w (times e f) = exprValue L p x w e * exprValue L p x w f := by
  rw [exprValue,times,List.map_flatMap,List.flatMap_def,List.sum_flatten,List.map_map,
    exprValue,exprValue,← List.sum_map_mul_right]
  simp only [List.map_map,Function.comp_def,term_join,List.sum_map_mul_left]

theorem expr_pure (u : RPol) : exprValue L p x w (pureTerm u) = AH.setE1 u := by
  simp [exprValue,pureTerm,termValue]

theorem expr_add (e f : Expr L p x) :
    exprValue L p x w (e ++ f) = exprValue L p x w e + exprValue L p x w f := by
  simp [exprValue]

theorem assess_eq (s : Step L p x) :
    assess L p x (charge L p x w) s =
      MvPolynomial.C (s.writes.map (source L p x w)).prod * exprValue L p x w s.e := by
  rw [assess,exprValue,← List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t _
  simp only [charge,termValue,map_mul]
  ring

theorem combine_charge (ss : List (Step L p x)) :
    assess L p x (charge L p x w) (combine ss) =
      (ss.map (assess L p x (charge L p x w))).prod := by
  induction ss with
  | nil => simp [assess_eq,combine,prodExpr,expr_pure]
  | cons s ss ih =>
    rw [List.map_cons,List.prod_cons,← ih,assess_eq,assess_eq,assess_eq]
    simp only [combine,List.flatMap_cons,List.map_append,List.prod_append,map_mul,
      List.map_cons,prodExpr,List.foldr_cons,expr_times]
    ring

theorem choices_charge (ls : List (List (Step L p x))) :
    (((D4.product ls).map combine).map (assess L p x (charge L p x w))).sum =
      (ls.map fun s => (s.map (assess L p x (charge L p x w))).sum).prod := by
  simp only [List.map_map,Function.comp_def,combine_charge]
  induction ls with
  | nil => simp [D4.product]
  | cons s ls ih =>
    rw [D4.product,List.map_flatMap,List.flatMap_def,List.sum_flatten,List.map_map,
      List.map_cons,List.prod_cons,← ih,← List.sum_map_mul_right]
    simp only [List.map_map,Function.comp_def,List.map_cons,List.prod_cons,List.sum_map_mul_left]

private theorem expr_id (j : Descriptor L p x) :
    exprValue L p x w [{ids := [.inr (.inr (.inr j))], pol := 1}] = 1 := by
  simp [exprValue,termValue]

private theorem expr_full (j : Descriptor L p x) :
    exprValue L p x w [{full := [j], pol := 1}] = MvPolynomial.C (lateValue L p x w j) := by
  simp [exprValue,termValue]

theorem demand_charge (a : Probe x.V) (b : Bool)
    (ha : a ∈ probes L p x) (j : Descriptor L p x) (hj : desc L p x a = some j) :
    ((Trace.demand L p x w a b).map (assess L p x (charge L p x w))).sum =
      MvPolynomial.C (Remote.resolve x w a b) := by
  rw [← Remote.discharge_eq]
  unfold Trace.demand
  rw [hj]
  have hi := probeAt_eq L p x a j ha hj
  cases hb : a.full <;> cases b <;>
    simp only [Option.toList_some,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      Bool.false_eq_true,if_true,if_false,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      assess_eq,expr_times,expr_add,expr_id,expr_full,expr_pure,
      rd5i_setE1_C,map_one,map_neg,source,lateValue,hi,Option.map_some,Option.getD_some,
      List.prod_cons,List.prod_nil,centerValue,postValue,Remote.discharge,hb,map_mul,map_add,
      map_sub] <;> ring

theorem response_charge (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) (hw : x.P.live w)
    (hv : x.P.live v) (n : ℕ) (hn : n ≤ x.t) (s t : Code d) (ht : t ∈ pieces s)
    (hl : t.length ≤ cutL p.CQ x.n x.s) (r : Record L p x)
    (hm : r ∈ matching L p x v (Reports.snap x w n hn s) t) :
    response L p x v r (charge L p x w) =
      if none ∈ dependencies L p x v r then 0 else MvPolynomial.C (verdict L p x w v r) := by
  classical
  by_cases hh : none ∈ dependencies L p x v r
  · rw [if_pos hh,response]
    apply List.sum_eq_zero
    intro z hz
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
    exact if_pos hh
  rw [if_neg hh]
  have he : payload L p x v r (charge L p x w) = assess L p x (charge L p x w) := by
    funext y
    rw [payload,if_neg hh]
    rfl
  rw [response,he,choices,matching_demand L p x w v hr hg hw hv n hn s t ht r hm,
    choices_charge,verdict,map_list_prod,List.map_map,List.map_map]
  apply congrArg List.prod
  apply List.map_congr_left
  rintro ⟨a,b⟩ ha
  have hp := (demand_probe L p x v hv r (List.mem_filter.mp hm).1 ha).1
  obtain ⟨_,_,_,_,hc⟩ := of_decide_eq_true (List.mem_filter.mp hm).2
  obtain ⟨j,hj⟩ := desc_exists L p x v r t hc hl ha
  exact demand_charge L p x w a b hp j hj

theorem chosen_charge (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) (hw : x.P.live w)
    (n : ℕ) (hn : n ≤ x.t) (s t : Code d) (ht : t ∈ pieces s)
    (hl : t.length ≤ cutL p.CQ x.n x.s) (u : Base L p x) (f : Priorities x m)
    (hsel : Trace.lookup Q L p x u f (Reports.snap x w n hn s) t ≠ []) :
    ∃ (v : Word d x.t) (r : Record L p x), x.P.live v ∧
      r ∈ matching L p x v (Reports.snap x w n hn s) t ∧
      ∀ e f', ((Trace.lookup Q L p x e f' (Reports.snap x w n hn s) t).map
          (assess L p x (charge L p x w))).sum =
        AH.setE1 ((matching L p x v (Reports.snap x w n hn s) t).map fun q =>
          piece Q L p x v (fun i => f' (depKey x.P v i)) q.parts e.fixed).sum *
        (if none ∈ dependencies L p x v r then 0 else MvPolynomial.C (verdict L p x w v r)) := by
  obtain ⟨v,r,hv,hm,he⟩ := chosen_row Q L p x (by omega) _ t u f hsel
  refine ⟨v,r,hv,hm,?_⟩
  intro e f'
  rw [he,response_charge L p x w v hr hg hw hv n hn s t ht hl r hm]

/-- Dropping the Walsh branch shortens the read spelling, and leaves
at least the two endpoint flags. Adapt the horizon estimate for menu
addresses from P7 to the unbranched addresses of D11. -/
theorem base_read_mem (r : Record L p x) (hr : r ∈ records L p x v)
    (z : ℕ × Tape) (hz : z ∈ baseReads L x v r.parts) :
    D5.rdEnc x v z ∈ (D6.hidden x L p).toV2.Ard := by
  classical
  have hc := (List.mem_filter.mp (Contour.record_data p x L v r hr).1).1
  obtain ⟨a,ha,hs⟩ := List.mem_flatMap.mp (List.mem_filter.mp hc).1
  obtain ⟨I,hi,hz⟩ := List.mem_flatMap.mp hz
  obtain ⟨q,hq,he⟩ := List.mem_filterMap.mp hz
  split at he
  case isFalse => contradiction
  rename_i ht
  let raw := D5.window L x v I.recd.base q.1
  let t := D5.address x I.recd q raw (D5.walsh x ∅)
  have he' : z = D5.address x I.recd q raw [] := (Option.some.inj he).symm
  have hm : t ∈ D5.menu L p x I.recd q := by
    rw [D5.menu,if_pos ht]
    exact List.mem_flatMap.mpr ⟨raw,mem_toList.mpr (mem_image.mpr ⟨v,mem_univ _,rfl⟩),
      List.mem_map.mpr ⟨_,List.mem_append_right _
        (List.mem_map.mpr ⟨∅,mem_toList.mpr (by simp),rfl⟩),rfl⟩⟩
  let l := r.parts.flatMap (reads L p x) ++ r.parts.flatMap (emissions x)
  have hmem : t ∈ l := List.mem_append_left _ (List.mem_flatMap.mpr
      ⟨I,hi,List.mem_flatMap.mpr ⟨q,hq,hm⟩⟩)
  have hh : D5.needed l ≤ horizon L p x :=
    le_trans (D5.le_preGridMax L p x (fun _ c =>
      D5.needed (c.flatMap (reads L p x) ++ c.flatMap (emissions x))) v ha hs)
      (le_trans (le_max_right _ _) (le_max_right _ _))
  have hh' : t.2.length ≤ horizon L p x := le_trans (le_max_right (t.1+1) _)
      (le_trans (Finset.le_sup (f := fun b => max (b.1+1) b.2.length) (List.mem_toFinset.mpr hmem))
        (le_trans (le_max_right _ _) hh))
  have hbase : 1 < ConcreteCA1.L.codeAT d := by
    unfold ConcreteCA1.L.codeAT
    exact one_lt_pow₀ (by omega) (by decide)
  have hlen : z.2.length ≤ t.2.length := by simp [he',t,D5.address]
  have hg : 1 ≤ z.2.length := by
    simp only [he',D5.address,raw,D5.window,List.length_map,List.length_append,
      List.length_cons,List.length_nil]
    omega
  have hd : ∀ i ∈ z.2, i < ConcreteCA1.L.codeAT d := by
    rw [he']
    intro i hi
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hi
    cases b <;> simp <;> omega
  change D5.rdEnc x v z ∈ D6.addresses x (horizon L p x)
  exact mem_biUnion.mpr ⟨SCB25.bareVtx x.P v z.1,mem_univ _,mem_biUnion.mpr
    ⟨z.2.length,mem_Icc.mpr ⟨hg,hlen.trans hh'⟩,mem_image.mpr
      ⟨_,mem_range.mpr (Nat.ofDigits_lt_base_pow_length hbase hd),rfl⟩⟩⟩

theorem all_reads (r : Record L p x) (hr : r ∈ records L p x v) :
    none ∉ dependencies L p x v r := by
  intro h
  obtain ⟨z,hz,he⟩ := List.mem_map.mp h
  simp [readAddr,base_read_mem L p x v r hr z hz] at he

theorem test_actual (hw : x.P.live w) (r : Record L p x) (hr : r ∈ records L p x w)
    (t : Code d) (ht : D11.recordCode L p x w r = some t) (hl : t.length ≤ cutL p.CQ x.n x.s) :
    response L p x w r (charge L p x w) = 1 := by
  have he : payload L p x w r (charge L p x w) = assess L p x (charge L p x w) := by
    funext y
    rw [payload,if_neg (all_reads L p x w r hr)]
    rfl
  rw [response,he,choices,choices_charge,List.map_map]
  apply List.prod_eq_one
  intro a ha
  obtain ⟨⟨b,c⟩,hb,rfl⟩ := List.mem_map.mp ha
  obtain ⟨hp,hc⟩ := demand_probe L p x w hw r hr hb
  obtain ⟨j,hj⟩ := desc_exists L p x w r t ht hl hb
  dsimp only [Function.comp_apply]
  rw [demand_charge L p x w b c hp j hj,Remote.resolve_iff,if_pos hc,map_one]

end CritFPTAS.CA1V2J.P22.Dictionary
end
