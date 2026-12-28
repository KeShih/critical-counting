import CritFPTAS.CA1V2_P22_RecordSum

/-!
# CA-1 v2, P22. Retained lists of reports

Forget the default decisions after contracting all the record trials.
A surviving list remembers only its actual issuing departures, its
realizing words and its record occurrences. The projection applies to
the total z grade of this list plus the physical negative sign cost.
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P22
open Finset AH AH.N ReadoutAsm CA2 SC.Phi D7 D11 Trace Dictionary
open D10 (Trial Code)
set_option maxHeartbeats 600000
set_option maxRecDepth 4096

variable {d m : ℕ} (Q : Quadrature d m) (L : Plan d) (p : Par) (x : Instc d)
  (w : Word d x.t) (ρ : Fin x.t → Fin m) (u : Base L p x)

namespace Dictionary
theorem verdict_one (v : Word d x.t) (r : Record L p x) (hc : verdict L p x w v r ≠ 0) :
    verdict L p x w v r = 1 := by
  have h := (verdict_iff L p x w v r).mp hc
  apply List.prod_eq_one
  intro z hz
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hz
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hq
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (mem_filter.mp (mem_toList.mp ha)).1)
  exact (Remote.resolve_iff x w b.test _).trans (if_pos (h b hb))

end Dictionary

namespace RecordSum

abbrev Origin := Fin x.t × Dictionary.Report L p x

def groups :=
  (D4.product (table Q L p x w ρ u (List.finRange x.t).reverse)).map
    fun rs => rs.flatMap Weight.origins

def Presented (a : Origin L p x) : Prop :=
  x.P.live a.2.1 ∧ a.2.2 ∈ records L p x a.2.1 ∧
  Agrees x w a.2.1 (D11.required L p x a.2.1 a.2.2.parts a.2.2.neg) ∧
    ∃ (b : Trial) (s : Code d), trialKind b = .rcd ∧ s.length ≤ cutL p.CQ x.n x.s ∧
      a.2.2 ∈ matching L p x a.2.1
        (Reports.snap x w (D10.time a.1 b) (Reports.time_le x a.1 b) s) s

def weight (a : Origin L p x) := fromReport Q L p x w ρ u a.1 a.2

def Valid (e : Weight L p x) :=
  e = zeroChoice ∨ ∃ a, Presented L p x w a ∧ e = weight Q L p x w ρ u a

theorem valid_choice (hw : x.P.live w) (r : List (Weight L p x))
    (hr : r ∈ table Q L p x w ρ u (List.finRange x.t).reverse) (e : Weight L p x) (he : e ∈ r) :
    Valid Q L p x w ρ u e := by
  classical
  obtain ⟨j,_,hr⟩ := List.mem_flatMap.mp hr
  obtain ⟨b,_,hr⟩ := List.mem_flatMap.mp hr
  unfold rows at hr
  split at hr
  · contradiction
  rename_i z G hf
  obtain rfl := List.mem_singleton.mp hr
  unfold reports at he
  split at he
  · rename_i hb
    rcases List.mem_cons.mp he with he|he
    · exact Or.inl he
    obtain ⟨l,_,hl⟩ := List.mem_flatMap.mp he
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hl
    have hG := (Reports.frame_report p x w hw j b hf l).2
    rw [hG] at ha
    unfold selectedReports at ha
    split at ha
    · rename_i hc
      obtain ⟨hv,hm⟩ := realized_mem L p x _ _ _ ha
      refine Or.inr ⟨(j,a),⟨hv,(List.mem_filter.mp hm).1,?_,b,List.ofFn l.2,hb,?_,hm⟩,rfl⟩
      · exact agrees_of_match L p x w a.1 hw hv _ (Reports.time_le x j b) _ _
          (by simp [hc.2.2]) a.2 hm
      · rw [List.length_ofFn]
        exact Nat.le_of_lt_succ l.1.isLt
    · contradiction
  · exact Or.inl (List.mem_singleton.mp he)

private theorem product_mem {A : Type} (rs : List (List A))
    (l : List A) (hl : l ∈ D4.product rs) (a : A) (ha : a ∈ l) :
    ∃ r ∈ rs, a ∈ r := by
  induction rs generalizing l with
  | nil =>
    obtain rfl := List.mem_singleton.mp hl
    contradiction
  | cons r rs ih =>
    obtain ⟨x,hx,h⟩ := List.mem_flatMap.mp hl
    obtain ⟨l,hl',rfl⟩ := List.mem_map.mp h
    rcases List.mem_cons.mp ha with rfl|ha
    · exact ⟨r,List.mem_cons_self,hx⟩
    obtain ⟨s,hs,he⟩ := ih _ hl' ha
    exact ⟨s,List.mem_cons_of_mem _ hs,he⟩

theorem valid_list (hw : x.P.live w) (rs : List (Weight L p x))
    (hr : rs ∈ D4.product (table Q L p x w ρ u (List.finRange x.t).reverse)) :
    ∀ e ∈ rs, Valid Q L p x w ρ u e := by
  intro e he
  obtain ⟨r,hr,he⟩ := product_mem _ rs hr e he
  exact valid_choice Q L p x w ρ u hw _ hr e he

theorem group_presented (hw : x.P.live w) (ls : List (Origin L p x))
    (hl : ls ∈ groups Q L p x w ρ u) (a : Origin L p x) (ha : a ∈ ls) :
    Presented L p x w a := by
  obtain ⟨rs,hr,rfl⟩ := List.mem_map.mp hl
  obtain ⟨e,he,ha⟩ := List.mem_flatMap.mp ha
  rcases valid_list Q L p x w ρ u hw rs hr e he with rfl|⟨a',hp,rfl⟩
  · contradiction
  · obtain rfl : a = a' := List.mem_singleton.mp ha
    exact hp

theorem merge_origins (rs : List (Weight L p x)) (hr : ∀ e ∈ rs, Valid Q L p x w ρ u e) :
    merge rs = merge ((rs.flatMap Weight.origins).map (weight Q L p x w ρ u)) := by
  induction rs with
  | nil => rfl
  | cons a rs ih =>
    have he := ih (fun e h => hr _ (List.mem_cons_of_mem _ h))
    have hs (l : List (Weight L p x)) (e : Weight L p x) :
        merge (e::l) = ⟨e.ids+(merge l).ids,e.neg++(merge l).neg,e.value*(merge l).value,
          e.origins++(merge l).origins⟩ := by simp [merge]
    rcases hr _ List.mem_cons_self with rfl|⟨b,_,rfl⟩
    · simp [hs,zeroChoice,he]
    · rw [hs,he]
      change _ = merge ((b::rs.flatMap Weight.origins).map _)
      rw [List.map_cons,hs]

def ids (ls : List (Origin L p x)) :=
  (ls.map fun a => identifiers L p x a.2.1 a.2.2).sum

def negatives (ls : List (Origin L p x)) :=
  ls.flatMap fun a => a.2.2.neg.toList

def cost (ls : List (Origin L p x)) :=
  (ls.map fun a => D8.zGrade a.2.2.parts).sum

def correct (T : D11.Signs L p x) (ls : List (Origin L p x)) : Prop :=
  (ids L p x ls).Nodup ∧ (negatives L p x ls).toFinset = T ∧
    ∀ a ∈ ls, verdict L p x w a.2.1 a.2.2 ≠ 0

def jetProduct (a : Origin L p x) :=
  piece Q L p x a.2.1 (fun i => byKey x w ρ a.1 (depKey x.P a.2.1 i)) a.2.2.parts u.fixed

open Classical in
def sumAt (T : D11.Signs L p x) (ls : List (Origin L p x)) :=
  if correct L p x w T ls then AH.setE1 (ls.map (jetProduct Q L p x w ρ u)).prod else 0

theorem observe_eq (T : D11.Signs L p x) (ls : List (Origin L p x)) :
    observe (keep L p x T) (merge (ls.map (weight Q L p x w ρ u))) =
      sumAt Q L p x w ρ u T ls := by
  classical
  have he : (merge (ls.map (weight Q L p x w ρ u))).ids = ids L p x ls := by
    simp only [merge,List.map_map,Function.comp_def,weight,fromReport,ids]
  have hn : (merge (ls.map (weight Q L p x w ρ u))).neg = negatives L p x ls := by
    simp only [merge,List.flatMap_map,weight,fromReport,negatives]
  rw [observe,he,hn,keep,sumAt,correct]
  by_cases h : (ids L p x ls).Nodup ∧ (negatives L p x ls).toFinset = T
  · rw [if_pos h,mul_one]
    split
    · rename_i hc
      simp only [merge,List.map_map,Function.comp_def,map_list_prod]
      apply congrArg List.prod
      apply List.map_congr_left
      intro a ha
      simp only [weight,fromReport,pay,verdict_one L p x w _ _ (hc.2.2 a ha),
        map_one,mul_one,jetProduct]
    · rename_i hc
      have hn' : ¬ ∀ a ∈ ls, verdict L p x w a.2.1 a.2.2 ≠ 0 :=
        fun g => hc ⟨h.1,h.2,g⟩
      push Not at hn'
      obtain ⟨a,ha,hv⟩ := hn'
      apply List.prod_eq_zero
      rw [List.map_map]
      exact List.mem_map.mpr ⟨a,ha,by simp [weight,fromReport,pay,hv]⟩
  · rw [if_neg h,mul_zero,if_neg (fun g => h ⟨g.1,g.2.1⟩)]

theorem report_expansion (hw : x.P.live w) (T : D11.Signs L p x) :
    reportSum Q L p x w ρ u T = ((groups Q L p x w ρ u).map (sumAt Q L p x w ρ u T)).sum := by
  rw [reportSum,groups,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro rs hr
  rw [merge_origins Q L p x w ρ u rs (valid_list Q L p x w ρ u hw rs hr),observe_eq]
  rfl

theorem group_grade (ls : List (Origin L p x)) :
    ∀ ν ∈ (ls.map (jetProduct Q L p x w ρ u)).prod.support, ν 3 = cost L p x ls := by
  induction ls with
  | nil => simp [cost]
  | cons a l ih =>
    intro ν hν
    rw [List.map_cons,List.prod_cons] at hν
    obtain ⟨b,hb,c,hc,rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hν)
    have h := parts_grade Q L p x a.2.1 (fun i => byKey x w ρ a.1 (depKey x.P a.2.1 i))
      u.fixed a.2.2.parts b hb
    simp only [Finsupp.add_apply,h,ih c hc,cost,List.map_cons,List.sum_cons]

def clipped (T : D11.Signs L p x) (ls : List (Origin L p x)) :=
  if cost L p x ls + signCost L p x T ≤ H p x then sumAt Q L p x w ρ u T ls else 0

def retained (T : D11.Signs L p x) :=
  ((groups Q L p x w ρ u).map (clipped Q L p x w ρ u T)).sum

theorem tail (hw : x.P.live w) (T : D11.Signs L p x) (ht : signCost L p x T ≤ H p x) :
    reportSum Q L p x w ρ u T - retained Q L p x w ρ u T ∈ rd5i_I (H p x - signCost L p x T) := by
  classical
  rw [report_expansion Q L p x w ρ u hw,retained]
  generalize groups Q L p x w ρ u = gs
  induction gs with
  | nil => simp
  | cons ls gs ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,add_sub_add_comm]
    refine add_mem ?_ ih
    rw [clipped]
    split
    · simp
    · rw [sub_zero,sumAt]
      split
      · apply rd5i_setE1_mem_I
        apply rd5i_mem_I.mpr
        intro ν hν
        rw [group_grade Q L p x w ρ u ls ν hν]
        omega
      · exact zero_mem _

end RecordSum
end CritFPTAS.CA1V2J.P22
end
