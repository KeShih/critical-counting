import CritFPTAS.CA1V2_P22_Settlement

/-!
# CA-1 v2, P22. Exclusion tests around a contracted row

The W identifiers and negative addresses are independent of which
early source is consumed and which summand of a complemented demand
is chosen. Keep an arbitrary test on them throughout the contraction.
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P22.Dictionary
open Finset AH AH.N ReadoutAsm CA2 SC.Phi D7 D11 Trace
open D10 (Code Trial)
set_option maxHeartbeats 600000
set_option maxRecDepth 4096

variable {d m : ℕ} (Q : Quadrature d m) (L : Plan d) (p : Par) (x : Instc d)
  (w v : Word d x.t)

def demanded (a : Probe x.V × Bool) := desc L p x a.1

def layout (s : Step L p x) (l : List (Descriptor L p x)) : Prop :=
  s.writes.map Write.addr = l ∧
    ∀ t ∈ s.e, t.ids = l.map fullId ∧ t.opens = [] ∧ t.neg = []

theorem demand_layout (a : Probe x.V × Bool) (s : Step L p x)
    (hs : s ∈ Trace.demand L p x v a.1 a.2) :
    layout L p x s (demanded L p x a).toList := by
  obtain ⟨a,b⟩ := a
  unfold Trace.demand at hs
  cases he : desc L p x a with
  | none => simp [he] at hs
  | some j =>
    cases hh : a.full <;> cases b <;>
      simp only [he,hh,Option.toList_some,List.flatMap_cons,List.flatMap_nil,List.append_nil,
        Bool.false_eq_true,if_false,if_true,List.mem_cons,List.not_mem_nil,or_false] at hs <;>
      rcases hs with rfl|rfl|rfl <;>
      simp [layout,demanded,he,times,pureTerm,Term.join,Write.addr,fullId]

theorem combine_layout (ss : List (Step L p x)) (ls : List (Probe x.V × Bool))
    (hs : ss ∈ D4.product (ls.map fun q => Trace.demand L p x v q.1 q.2)) :
    layout L p x (combine ss) (ls.filterMap (demanded L p x)) := by
  induction ls generalizing ss with
  | nil =>
    obtain rfl := List.mem_singleton.mp hs
    simp [combine,layout,prodExpr,pureTerm]
  | cons a ls ih =>
    rw [List.map_cons,D4.product] at hs
    obtain ⟨s,h₁,h₂⟩ := List.mem_flatMap.mp hs
    obtain ⟨ys,h₃,rfl⟩ := List.mem_map.mp h₂
    obtain ⟨hw,ht⟩ := demand_layout L p x v a s h₁
    obtain ⟨hw',ht'⟩ := ih ys h₃
    have he : (a::ls).filterMap (demanded L p x) =
        (demanded L p x a).toList ++ ls.filterMap (demanded L p x) := by
      cases hh : demanded L p x a <;> simp [hh]
    rw [he]
    constructor
    · change (s.writes ++ (combine ys).writes).map Write.addr = _
      rw [List.map_append,hw,hw']
    intro t h
    change t ∈ times s.e (combine ys).e at h
    obtain ⟨u,hu,h⟩ := List.mem_flatMap.mp h
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
    obtain ⟨h₁,h₂,h₃⟩ := ht u hu
    obtain ⟨h₄,h₅,h₆⟩ := ht' v hv
    simp [Term.join,h₁,h₂,h₃,h₄,h₅,h₆]

def addresses (r : Record L p x) :=
  (demands L p x v r).filterMap (demanded L p x)

theorem choice_layout (r : Record L p x) (s : Step L p x) (hs : s ∈ choices L p x v r) :
    layout L p x s (addresses L p x v r) := by
  obtain ⟨ss,hss,rfl⟩ := List.mem_map.mp hs
  exact combine_layout L p x v _ _ hss

def identifiers (r : Record L p x) : Multiset (Identifier L p x) :=
  ↑(idsOf L p x v r) + ↑((addresses L p x v r).map fullId)

abbrev Check := Multiset (Identifier L p x) → List (SignAddr L p x) → RPol

def testing (K : Check L p x) : Test L p x :=
  fun ws ids os fs neg => charge L p x w ws ids os fs neg * K ids neg

theorem tested_response (r : Record L p x) (K : Check L p x) :
    response L p x v r (testing L p x w K) =
      response L p x v r (charge L p x w) * K (identifiers L p x v r) r.neg.toList := by
  unfold response
  rw [← List.sum_map_mul_right]
  apply congrArg List.sum
  apply List.map_congr_left
  intro s hs
  rw [payload,payload]
  split
  · rw [zero_mul]
  rw [← List.sum_map_mul_right]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t ht
  obtain ⟨hi,_,hn⟩ := (choice_layout L p x v r s hs).2 t ht
  rw [testing,hi,hn,List.append_nil,mul_assoc]
  rfl

theorem tested_designation (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) (hw : x.P.live w)
    (hv : x.P.live v) (n : ℕ) (hn : n ≤ x.t) (s t : Code d) (ht : t ∈ pieces s)
    (hl : t.length ≤ cutL p.CQ x.n x.s) (r : Record L p x)
    (hm : r ∈ matching L p x v (Reports.snap x w n hn s) t)
    (u : Base L p x) (f : Priorities x m) (K : Check L p x) :
    ((Trace.designate Q L p x v u f r).map (assess L p x (testing L p x w K))).sum =
      AH.setE1 (piece Q L p x v (fun i => f (depKey x.P v i)) r.parts u.fixed) *
        MvPolynomial.C (verdict L p x w v r) * K (identifiers L p x v r) r.neg.toList := by
  have hr' := (List.mem_filter.mp hm).1
  rw [designate_sum,tested_response,response_charge L p x w v hr hg hw hv n hn s t ht hl r hm,
    if_neg (all_reads L p x v r hr'),localJet_extend Q L p x v (by omega) hv _ _ r hr',mul_assoc]

abbrev Report := Word d x.t × Record L p x

/-- All occurrences in the first matching row, with their realizing
word. The list can be empty. Each occurrence is still counted once. -/
def realized (g : Context x) (t : Code d) : List (Report L p x) :=
  let rows := (D11.liveWords x).map fun v => (v,D11.matching L p x v g t)
  match rows.find? (fun z => !z.2.isEmpty) with
  | none => []
  | some (v,rs) => rs.map (Prod.mk v)

theorem realized_mem (g : Context x) (t : Code d) (a : Report L p x)
    (ha : a ∈ realized L p x g t) : x.P.live a.1 ∧ a.2 ∈ matching L p x a.1 g t := by
  classical
  simp only [realized] at ha
  split at ha
  · contradiction
  · rename_i v rs he
    obtain ⟨u,hu,he'⟩ := List.mem_map.mp (List.mem_of_find?_eq_some he)
    cases he'
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ha
    exact ⟨(mem_filter.mp (mem_toList.mp hu)).2,hr⟩

theorem lookup_realized (g : Context x) (t : Code d) (u : Base L p x) (f : Priorities x m) :
    Trace.lookup Q L p x u f g t = (realized L p x g t).flatMap fun a =>
      Trace.designate Q L p x a.1 u f a.2 := by
  unfold Trace.lookup realized
  dsimp only
  split <;> simp only [*,List.flatMap_nil,List.flatMap_map]

def pay (u : Base L p x) (f : Priorities x m) (a : Report L p x) : RPol :=
  AH.setE1 (piece Q L p x a.1 (fun i => f (depKey x.P a.1 i)) a.2.parts u.fixed) *
    MvPolynomial.C (verdict L p x w a.1 a.2)

theorem tested_lookup (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) (hw : x.P.live w)
    (n : ℕ) (hn : n ≤ x.t) (s t : Code d) (ht : t ∈ pieces s)
    (hl : t.length ≤ cutL p.CQ x.n x.s) (u : Base L p x) (f : Priorities x m)
    (K : Check L p x) :
    ((Trace.lookup Q L p x u f (Reports.snap x w n hn s) t).map
        (assess L p x (testing L p x w K))).sum =
      ((realized L p x (Reports.snap x w n hn s) t).map fun a =>
        pay Q L p x w u f a * K (identifiers L p x a.1 a.2) a.2.neg.toList).sum := by
  rw [lookup_realized,List.map_flatMap,List.flatMap_def,List.sum_flatten,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a ha
  obtain ⟨hv,hm⟩ := realized_mem L p x _ _ a ha
  exact tested_designation Q L p x w a.1 hr hg hw hv n hn s t ht hl a.2 hm u f K

open Classical in
def selectedReports (u : Base L p x) (g : Context x) (b : Trial) (s : Code d) :=
  if hit L p x u.fixed g b s ∧ canonical s ∧ pieces s = [s] then
    realized L p x g s else []

theorem tested_select (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) (hw : x.P.live w)
    (n : ℕ) (hn : n ≤ x.t) (s : Code d) (hl : s.length ≤ cutL p.CQ x.n x.s)
    (u : Base L p x) (f : Priorities x m) (b : Trial) (hb : trialKind b = .rcd)
    (K : Check L p x) :
    ((Trace.select Q L p x u f (Reports.snap x w n hn s) b s).map
        (assess L p x (testing L p x w K))).sum =
      ((selectedReports L p x u (Reports.snap x w n hn s) b s).map fun a =>
        pay Q L p x w u f a * K (identifiers L p x a.1 a.2) a.2.neg.toList).sum := by
  classical
  rw [select_record_eq L p x Q (by omega) _ u f b hb s,selectedReports]
  split
  · rename_i h
    exact tested_lookup Q L p x w hr hg hw n hn s s (by simp [h.2.2]) hl u f K
  · rfl

end CritFPTAS.CA1V2J.P22.Dictionary
end
