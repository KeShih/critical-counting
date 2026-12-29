import CritFPTAS.CA1V2_P22_Continuation
import CritFPTAS.CA1V2_P22_Complete

/-!
# CA-1 v2, P22. Record schedules after single-cell contraction

The projected sum below retains the multiplicities of every degree,
including the zero-degree report. There is one choice per issued
record, and the arbitrary continuation carries the W and sign tests
across all departure trials.
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P22.RecordSum
open Finset AH AH.N ReadoutAsm CA2 SC.Phi D7 D11 Trace Dictionary
open D10 (Trial Code)
set_option maxHeartbeats 600000
set_option maxRecDepth 4096

variable {d m : ℕ} (Q : Quadrature d m) (L : Plan d) (p : Par) (x : Instc d)
  (w : Word d x.t) (ρ : Fin x.t → Fin m) (u : Base L p x)

structure Weight where
  ids : Multiset (Identifier L p x)
  neg : List (SignAddr L p x)
  value : RPol
  origins : List (Fin x.t × Report L p x)

section Algebra
variable {L p x}

def zeroChoice : Weight L p x := ⟨0,[],1,[]⟩

def observe (K : Check L p x) (a : Weight L p x) :=
  a.value * K a.ids a.neg

def push (l : List (Weight L p x)) (K : Check L p x) : Check L p x :=
  fun ids neg => (l.map (observe (L := L) (p := p) (x := x)
    fun js ns => K (ids+js) (neg++ns))).sum

def fold (ls : List (List (Weight L p x))) (K : Check L p x) :=
  ls.foldr push K

def merge (l : List (Weight L p x)) : Weight L p x :=
  ⟨(l.map Weight.ids).sum,l.flatMap Weight.neg,(l.map Weight.value).prod,l.flatMap Weight.origins⟩

theorem fold_eq (ls : List (List (Weight L p x))) (K : Check L p x)
    (ids : Multiset (Identifier L p x)) (neg : List (SignAddr L p x)) :
    fold ls K ids neg = ((D4.product ls).map fun l =>
      (merge l).value * K (ids+(merge l).ids) (neg++(merge l).neg)).sum := by
  induction ls generalizing ids neg with
  | nil => simp [fold,D4.product,merge]
  | cons l ls ih =>
    change push l (fold ls K) ids neg = _
    rw [D4.product,List.map_flatMap,List.flatMap_def,List.sum_flatten,List.map_map,push]
    apply congrArg List.sum
    apply List.map_congr_left
    intro a _
    simp only [observe,ih,Function.comp_def,List.map_map,merge,List.map_cons,List.sum_cons,
      List.flatMap_cons,List.prod_cons,add_assoc,List.append_assoc,mul_assoc,List.sum_map_mul_left]

theorem fold_initial (ls : List (List (Weight L p x))) (K : Check L p x) :
    fold ls K 0 [] = ((D4.product ls).map fun l => observe K (merge l)).sum := by
  simp [fold_eq,observe]

end Algebra

/-- At this stage the auxiliary trials only contribute their default.
The scalar test on a record includes its entire remote sweep. -/
def contracted (a : Run.Event L p x) : Weight L p x :=
  if trialKind a.trial = .rcd then
    ⟨a.term.ids,a.term.neg,AH.setE1 a.term.pol * charge L p x w a.writes
      a.term.ids a.term.opens a.term.full a.term.neg,[]⟩
  else if a.length = 0 then zeroChoice else ⟨0,[],0,[]⟩

def fromReport (j : Fin x.t) (a : Report L p x) : Weight L p x :=
  ⟨identifiers L p x a.1 a.2,a.2.neg.toList,pay Q L p x w u (byKey x w ρ j) a,[(j,a)]⟩

def reports (j : Fin x.t) (b : Trial) (G : Label p x → Context x) : List (Weight L p x) :=
  if trialKind b = .rcd then
    zeroChoice :: (univ : Finset (Label p x)).toList.flatMap fun a =>
      (selectedReports L p x u (G a) b (List.ofFn a.2)).map (fromReport Q L p x w ρ u j)
  else [zeroChoice]

theorem default_eq (b : Trial) (v : x.V) :
    contracted L p x w ⟨b,v,1,0,[],{pol := 1}⟩ = zeroChoice := by
  simp [contracted,Dictionary.charge,zeroChoice]

theorem expand_eq (b : Trial) (hb : trialKind b = .rcd)
    (v : x.V) (α : ℂ) (n : ℕ) (s : Step L p x) (K : Check L p x) :
    (((Run.expand b v α n s).map (contracted L p x w)).map (observe K)).sum =
      assess L p x (testing L p x w K) s := by
  simp only [Run.expand,List.map_map,Function.comp_def,contracted,hb,if_true,observe,
    assess,testing,mul_assoc]

private theorem no_empty (j : Fin x.t) (b : Trial) (g : Context x)
    (a : Label p x) (ha : a.1.val = 0) :
    Trace.select Q L p x u (byKey x w ρ j) g b (List.ofFn a.2) = [] := by
  classical
  have h : List.ofFn a.2 = [] := List.eq_nil_of_length_eq_zero (by simp [ha])
  rw [h,Trace.select,if_neg]
  simp [hit,AH.firstPiece]

theorem row_value (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) (hw : x.P.live w)
    (j : Fin x.t) (b : Trial) (v : x.V) (G : Label p x → Context x)
    (hf : P22.frame p x w j b = some (v,G)) (K : Check L p x) :
    (((Run.offers Q L p x w ρ u j b v G).map (contracted L p x w)).map (observe K)).sum =
      ((reports Q L p x w ρ u j b G).map (observe K)).sum := by
  rw [Run.offers,List.map_cons,List.map_cons,List.sum_cons,default_eq,reports]
  split
  · rename_i hb
    rw [List.map_cons,List.sum_cons]
    apply congrArg (observe K zeroChoice + ·)
    simp only [List.map_flatMap,List.map_map,Function.comp_def]
    simp only [List.flatMap_def,List.sum_flatten,List.map_map,Function.comp_def]
    apply congrArg List.sum
    apply List.map_congr_left
    intro a _
    have he := (Reports.frame_report p x w hw j b hf a).2
    have hl : (List.ofFn a.2).length ≤ cutL p.CQ x.n x.s :=
      by rw [List.length_ofFn]; exact Nat.le_of_lt_succ a.1.isLt
    have hh := tested_select Q L p x w hr hg hw _ (Reports.time_le x j b)
      (List.ofFn a.2) hl u (byKey x w ρ j) b hb K
    rw [← he] at hh
    refine Eq.trans ?_ hh
    apply congrArg List.sum
    apply List.map_congr_left
    intro s _
    simpa only [List.map_map,Function.comp_def] using
      expand_eq L p x w b hb v (p.B : ℂ)⁻¹ a.1.val s K
  · rename_i hb
    rw [List.map_singleton,List.sum_singleton]
    apply add_eq_left.mpr
    apply List.sum_eq_zero
    intro z hz
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp ha
    obtain ⟨l,_,hl⟩ := List.mem_flatMap.mp he
    obtain ⟨s,hs,he⟩ := List.mem_flatMap.mp hl
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp he
    have hne : l.1.val ≠ 0 := fun h => List.ne_nil_of_mem hs
      (no_empty Q L p x w ρ u j b (G l) l h)
    simp [contracted,hb,hne,observe]

def rows (j : Fin x.t) (b : Trial) : List (List (Weight L p x)) :=
  match P22.frame p x w j b with
  | none => []
  | some (_,G) => [reports Q L p x w ρ u j b G]

def table (js : List (Fin x.t)) :=
  js.flatMap fun j => (List.finRange (4+4)).flatMap (rows Q L p x w ρ u j)

theorem row_fold (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) (hw : x.P.live w)
    (j : Fin x.t) (b : Trial) (K : Check L p x) :
    fold ((Run.rows Q L p x w ρ u j b).map (List.map (contracted L p x w))) K =
      fold (rows Q L p x w ρ u j b) K := by
  rw [Run.rows,rows]
  cases hf : P22.frame p x w j b with
  | none => rfl
  | some z =>
    obtain ⟨v,G⟩ := z
    funext ids neg
    exact row_value Q L p x w ρ u hr hg hw j b v G hf (fun js ns => K (ids+js) (neg++ns))

private theorem fold_over {A : Type} (l : List A)
    (f : A → List (List (Run.Event L p x))) (g : A → List (List (Weight L p x)))
    (h : ∀ a K, fold ((f a).map (List.map (contracted L p x w))) K = fold (g a) K)
    (K : Check L p x) :
    fold ((l.flatMap f).map (List.map (contracted L p x w))) K = fold (l.flatMap g) K := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons,List.flatMap_cons,List.map_append]
    simp only [fold,List.foldr_append] at ih ⊢
    rw [ih]
    exact h _ _

theorem table_fold (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) (hw : x.P.live w)
    (js : List (Fin x.t)) (K : Check L p x) :
    fold ((Run.table Q L p x w ρ u js).map (List.map (contracted L p x w))) K =
      fold (table Q L p x w ρ u js) K := by
  apply fold_over
  intro j K'
  apply fold_over
  exact row_fold Q L p x w ρ u hr hg hw j

open Classical in
def keep (T : D11.Signs L p x) : Check L p x :=
  fun ids neg => if ids.Nodup ∧ neg.toFinset = T then 1 else 0

def demandSum (T : D11.Signs L p x) :=
  ((Run.schedules Q L p x w ρ u).map fun es =>
    observe (keep L p x T) (merge (es.map (contracted L p x w)))).sum

def reportSum (T : D11.Signs L p x) :=
  ((D4.product (table Q L p x w ρ u (List.finRange x.t).reverse)).map fun rs =>
    observe (keep L p x T) (merge rs)).sum

theorem demand_eq_report (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) (hw : x.P.live w)
    (T : D11.Signs L p x) :
    demandSum Q L p x w ρ u T = reportSum Q L p x w ρ u T := by
  have h := congrFun (congrFun (table_fold Q L p x w ρ u hr hg hw
    (List.finRange x.t).reverse (keep L p x T)) 0) []
  rw [fold_initial,fold_initial,Trace.product_natural,List.map_map] at h
  exact h

end CritFPTAS.CA1V2J.P22.RecordSum
end
