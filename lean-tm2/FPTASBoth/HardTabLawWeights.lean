import FPTASBoth.HardTabLawGroups

/-! The two rational pushforward laws. Reverse mass counts distinct paths.
Every request label contributes separately, even if decoding has collisions. -/
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open CritFPTAS (DirectedProblem Letter)
open CritFPTAS.MSATab
open CriticalCounting.Ising.Cost CriticalCounting.Ising.Cost.TimeM
open CriticalCounting.Walks.Cost (dedupL_val)
namespace FPTASBoth.HardInput.TabLaw
open Problem
open private simplePathsCM_val reqAddrM_val
  strLM_val addN_val mulN_val
  castQ_val lengthL_val mulQ_val
  revWeightM_val revMassM_val revLawM_val
  listEqM_val reqMassM_val reqLabLawM_val
  from CritFPTAS.MSATabN_tabLawM_val
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

def revWeight (d : ℕ) (κ c : ℚ) (b : ℕ) := c * κ ^ b / (d : ℚ) ^ b

def revTotal (d : ℕ) (κ c : ℚ) (l : Groups) : ℚ :=
  (l.map fun y => (y.2.dedup.length : ℚ) * revWeight d κ c y.1).sum

def revScore (d : ℕ) (κ c : ℚ) (l : Groups) (t : List ℕ) : ℚ :=
  let M := revTotal d κ c l
  if 0 ≤ c ∧ 0 ≤ κ ∧ M ≤ 1 then
    if t = [] then 1 - M else
      if t ∈ [] :: l.flatMap Prod.snd then revWeight d κ c (t.length - 1) else 0
  else if t = [] then 1 else 0

def labelWeight (B : ℕ) (M : ℚ) (q : ℕ) : ℚ :=
  if M ≤ 1 then (if q = 0 then 1 - M else 1 / (B : ℚ) ^ q)
  else if q = 0 then 1 else 0

def labelSum (B : ℕ) (M : ℚ) (t : List ℕ) (y : Group) : ℚ :=
  (y.2.map fun w => if w = t then labelWeight B M y.1 else 0).sum

def reqScore (d B Q : ℕ) (l : Groups) (t : List ℕ) : ℚ :=
  (l.map (labelSum B (CritFPTAS.AH.reqMass d B Q) t)).sum

section Exact
variable {d n : ℕ} (P : DirectedProblem (Fin n) d) (x : Context n)

theorem revTotal_eq (H : ℕ) (κ c : ℚ) :
    revTotal d κ c (revGroups P x H) = revMassG d (pathsC P) H κ c x.1 x.2 := by
  rw [← revMassM_val]
  simp only [revTotal,revGroups,List.ofFn_eq_map,List.map_map,Function.comp_def,
    revMassM,lensM,val_bind,mapL_val,addN_val,sumL_val,simplePathsCM_val,mulN_val,
    dedupL_val,lengthL_val,castQ_val,revWeightM_val,mulQ_val,revWeight,
    List.dedup_map_of_injective report_inj,List.length_map]

theorem revSupp_iff (H : ℕ) (T : List (Fin n)) :
    report T ∈ [] :: (revGroups P x H).flatMap Prod.snd ↔ T ∈ revSuppG (pathsC P) H x.1 x.2 := by
  have hn : report T = [] ↔ T = [] := by
    change report T = report (n := n) [] ↔ _
    exact report_inj.eq_iff
  simp only [revGroups,List.ofFn_eq_map,List.flatMap_map,List.mem_cons,hn,
    List.mem_flatMap,List.mem_finRange,true_and,List.mem_map_of_injective report_inj,
    revSuppG,Finset.mem_insert,Finset.mem_biUnion,Finset.mem_Icc,pathsC,List.mem_toFinset]
  refine or_congr Iff.rfl ?_
  constructor
  · rintro ⟨j,hj⟩
    exact ⟨j.val+1,⟨by omega,by omega⟩,hj⟩
  · rintro ⟨b,⟨hb,hh⟩,hm⟩
    refine ⟨⟨b-1,by omega⟩,?_⟩
    simpa only [Nat.sub_add_cancel hb] using hm

theorem revScore_eq (H : ℕ) (κ c : ℚ) (ℓ : Letter d) (T : List (Fin n)) :
    revScore d κ c (revGroups P x H) (report T) =
      (revLawM P H κ c x.1 x.2 T).val := by
  rw [revLawM_val P H κ c ⟨0,Nat.zero_lt_one⟩ 0 x.1 x.2 ℓ T]
  have hn : report T = [] ↔ T = [] := by
    change report T = report (n := n) [] ↔ _
    exact report_inj.eq_iff
  have hl : (report T).length = T.length := by simp only [report, List.length_map]
  simp only [revScore,revTotal_eq,revSupp_iff,hn,hl,revWeight,revTableC,revTableG,
    revLawG,revGuardG]

theorem labelWeight_eq (d B Q : ℕ) (q : Fin (Q+1)) :
    labelWeight B (CritFPTAS.AH.reqMass d B Q) q.val =
      (reqLabLawM B (CritFPTAS.AH.reqMass d B Q) q.val).val := by
  exact (reqLabLawM_val d B Q ⟨q,fun _ => ⟨0,by omega⟩⟩).symm

theorem reqScore_eq (B Q : ℕ) (T : List (Fin n)) :
    reqScore d B Q (reqGroups P x Q) (report T) =
      (reqLawM P B Q x.1 x.2 T).val := by
  rw [reqScore,reqGroups,List.ofFn_eq_map]
  simp only [reqLawM,val_bind,reqMassM_val,addN_val,
    mapL_val,val_pure,List.map_id_fun',id_eq,sumL_val,strLM_val,List.map_map,Function.comp_def,
    reqAddrM_val,listEqM_val]
  apply congrArg List.sum
  apply List.map_congr_left
  intro q _
  simp only [labelSum,reqRows,words,List.map_map,Function.comp_def]
  apply congrArg List.sum
  apply List.map_congr_left
  intro f _
  simp only [report_inj.eq_iff,decide_eq_true_eq]
  by_cases h : (if q.val = 0 then [] else decodeC P x.1 x.2 (List.ofFn f)) = T
  · rw [if_pos h,if_pos h]
    exact labelWeight_eq d B Q q
  · rw [if_neg h,if_neg h] <;> rfl
end Exact

section Poly
variable {A : Type} {e : A ↪ List Bool} {l : A → Groups} {t : A → List ℕ}
  {q : A → ℕ} {m : A → ℚ}

theorem revWeight_poly (d : ℕ) (κ c : ℚ) (hq : ComputableInPolyTime q e encUnary) :
    ComputableInPolyTime (fun a => revWeight d κ c (q a)) e encRat :=
  rat_div' (rat_mul' (const c) (rat_pow' (const κ) hq))
    (rat_pow' (const (d : ℚ)) hq)

theorem revTotal_poly (d : ℕ) (κ c : ℚ) (hl : ComputableInPolyTime l e encGroups) :
    ComputableInPolyTime (fun a => revTotal d κ c (l a)) e encRat := by
  have hw := revWeight_poly d κ c (ComputableInPolyTime.fst encUnary encRows)
  have hn := length_list' (ComputableInPolyTime.dedup (ComputableInPolyTime.snd encUnary encRows))
  exact rat_sum.comp ((ComputableInPolyTime.map
    (rat_mul' (rat_natCast.comp (unary_to_binary.comp hn)) hw)).comp hl)

theorem revScore_poly (d : ℕ) (κ c : ℚ) (hl : ComputableInPolyTime l e encGroups)
    (ht : ComputableInPolyTime t e encVertices) :
    ComputableInPolyTime (fun a => revScore d κ c (l a) (t a)) e encRat := by
  have hm := revTotal_poly d κ c hl
  have hg : ComputableInPolyTime (fun a => decide (0 ≤ c ∧ 0 ≤ κ ∧ revTotal d κ c (l a) ≤ 1))
      e encBool :=
    decide_and (const (decide (0 ≤ c)))
      (decide_and (const (decide (0 ≤ κ))) (rat_le' hm (const 1)))
  have hz := ht.decide_eq' (const [])
  have hp := decide_mem (cons' (const []) (join_poly hl)) ht
  have hw := revWeight_poly d κ c (unary_sub' (length_list' ht) (const 1))
  exact ite_decide hg (ite_decide hz (rat_sub' (const 1) hm)
    (ite_decide hp hw (const 0))) (ite_decide hz (const 1) (const 0))

theorem reqMass_poly (d B : ℕ) (hq : ComputableInPolyTime q e encUnary) :
    ComputableInPolyTime (fun a => CritFPTAS.AH.reqMass d B (q a)) e encRat := by
  let f (j : ℕ) := ((d : ℚ) + 2)^(j+1) / (B : ℚ)^(j+1)
  have hj := unary_add' (ComputableInPolyTime.snd e encUnary) (const 1)
  have h := LA.sumQ_poly (f := fun _ => f) hq
    (rat_div' (rat_pow' (const ((d : ℚ)+2)) hj) (rat_pow' (const (B : ℚ)) hj))
  refine h.of_enc_eq (fun a => congrArg encRat ?_)
  rw [LA.sumQ_eq,Fin.sum_univ_eq_sum_range f] <;> rfl

theorem labelWeight_poly (B : ℕ) (hm : ComputableInPolyTime m e encRat)
    (hq : ComputableInPolyTime q e encUnary) :
    ComputableInPolyTime (fun a => labelWeight B (m a) (q a)) e encRat := by
  have hz := hq.decide_eq' (const 0)
  exact ite_decide (rat_le' hm (const 1))
    (ite_decide hz (rat_sub' (const 1) hm)
      (rat_div' (const 1) (rat_pow' (const (B : ℚ)) hq)))
    (ite_decide hz (const 1) (const 0))

theorem labelSum_poly (B : ℕ) {y : A → Group} (hm : ComputableInPolyTime m e encRat)
    (ht : ComputableInPolyTime t e encVertices) (hy : ComputableInPolyTime y e encGroup) :
    ComputableInPolyTime (fun a => labelSum B (m a) (t a) (y a)) e encRat := by
  have ha := ComputableInPolyTime.fst e encVertices
  have hw := ComputableInPolyTime.snd e encVertices
  have hp := (labelWeight_poly B hm hy.fst').comp ha
  exact rat_sum.comp (mapWithInput (f := fun a w =>
    if w = t a then labelWeight B (m a) (y a).1 else 0) hy.snd'
      (ite_decide (hw.decide_eq' (ht.comp ha)) hp (const 0)))

theorem reqScore_poly (d B : ℕ) (hq : ComputableInPolyTime q e encUnary)
    (hl : ComputableInPolyTime l e encGroups) (ht : ComputableInPolyTime t e encVertices) :
    ComputableInPolyTime (fun a => reqScore d B (q a) (l a) (t a)) e encRat := by
  have ha := ComputableInPolyTime.fst e encGroup
  exact rat_sum.comp (mapWithInput (f := fun a =>
    labelSum B (CritFPTAS.AH.reqMass d B (q a)) (t a)) hl
    (labelSum_poly B ((reqMass_poly d B hq).comp ha) (ht.comp ha)
      (ComputableInPolyTime.snd e encGroup)))

end Poly

#print axioms revScore_eq
#print axioms reqScore_eq
#print axioms revScore_poly
#print axioms reqScore_poly
end FPTASBoth.HardInput.TabLaw
