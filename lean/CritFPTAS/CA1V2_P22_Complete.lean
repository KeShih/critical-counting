import CritFPTAS.CA1V2_P22_Cells

/-!
# CA-1 v2, P22. Projected weight of a full schedule

The lists used for the phase tests and W tests do not depend on the
state of the bank. Combine the terms of the instructions in their
original order, including the negative characters, before projection.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P22.Run
open Finset AH AH.N ReadoutAsm CA2 SC.Phi D11 Trace
set_option maxHeartbeats 500000
set_option maxRecDepth 4096

variable {d m : ℕ} {L : Plan d} {p : Par} {x : Instc d}

theorem run_data (es : List (Event L p x)) (z : State L p x)
    (t : Term L p x) (ht : t ∈ run es z) :
    t.ids = es.flatMap (fun a => a.term.ids) ∧
    t.opens = es.flatMap (fun a => a.term.opens) ∧
    t.full = es.flatMap (fun a => a.term.full) ∧
    t.neg = es.flatMap (fun a => a.term.neg) := by
  induction es generalizing z t with
  | nil =>
    simp only [run,List.foldr_nil,finish,pureTerm,List.mem_singleton] at ht
    simp [ht]
  | cons a es ih =>
    rw [run_cons] at ht
    split at ht
    · contradiction
    · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ht
      obtain ⟨h₁,h₂,h₃,h₄⟩ := ih _ r hr
      simp only [List.flatMap_cons,Event.prepend,h₁,h₂,h₃,h₄,and_self]

def survives (es : List (Event L p x)) (T : D11.Signs L p x) : Prop :=
  (es.flatMap fun a => a.term.ids).Nodup ∧
  (es.flatMap fun a => a.term.opens).Nodup ∧
  (es.flatMap fun a => a.term.opens).toFinset ⊆ (es.flatMap fun a => a.term.full).toFinset ∧
  (es.flatMap fun a => a.term.neg).toFinset = T

open Classical in
def total (es : List (Event L p x)) (T : D11.Signs L p x) : RPol :=
  if survives es T ∧ permitted es 0 then
    MvPolynomial.C (cells es (blank L p x)) *
      AH.setE1 (es.map fun a => a.term.pol).prod
  else 0

def UnitGain (es : List (Event L p x)) := ∀ a ∈ es, a.gain = 1

theorem unit_weight (es : List (Event L p x)) (h : UnitGain es) :
    (es.map fun a => MvPolynomial.C a.gain * AH.setE1 a.term.pol).prod =
      AH.setE1 (es.map fun a => a.term.pol).prod := by
  rw [map_list_prod,List.map_map]
  apply congrArg List.prod
  apply List.map_congr_left
  intro a ha
  rw [h a ha,map_one,one_mul]
  rfl

open Classical in
theorem project_run (es : List (Event L p x)) (h : UnitGain es) (T : D11.Signs L p x) :
    ((run es (D11.start L p x)).map fun t =>
      if t.ids.Nodup ∧ t.opens.Nodup ∧ t.opens.toFinset ⊆ t.full.toFinset ∧
        t.neg.toFinset = T then t.pol else 0).sum = total es T := by
  by_cases hm : survives es T
  · refine Eq.trans ?_ ((run_weight es (D11.start L p x)).trans ?_)
    · apply congrArg List.sum
      apply List.map_congr_left
      intro t ht
      obtain ⟨h₁,h₂,h₃,h₄⟩ := run_data _ _ _ ht
      exact if_pos (by rw [h₁,h₂,h₃,h₄]; exact hm)
    · simp only [weight,unit_weight es h,total,hm,true_and,D11.start,Fin.val_zero]
  · rw [total,if_neg (fun hh => hm hh.1)]
    apply List.sum_eq_zero
    intro c hc
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hc
    obtain ⟨h₁,h₂,h₃,h₄⟩ := run_data _ _ _ ht
    exact if_neg (by rw [h₁,h₂,h₃,h₄]; exact hm)

variable (Q : Quadrature d m) (L : Plan d) (p : Par) (x : Instc d)
  (w : Word d x.t) (ρ : Fin x.t → Fin m) (u : Base L p x)

theorem offers_gain (hp : p.B ≠ 0) (j : Fin x.t) (b : D10.Trial) (v : x.V)
    (G : Label p x → Context x) :
    UnitGain (offers Q L p x w ρ u j b v G) := by
  intro a ha
  rcases List.mem_cons.mp ha with rfl | ha
  · exact pow_zero _
  obtain ⟨l,_,hl⟩ := List.mem_flatMap.mp ha
  obtain ⟨s,_,hs⟩ := List.mem_flatMap.mp hl
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp hs
  simp [Event.gain, hp]

private theorem product_gain (rs : List (List (Event L p x))) (h : ∀ r ∈ rs, UnitGain r)
    (es : List (Event L p x)) (he : es ∈ D4.product rs) : UnitGain es := by
  induction rs generalizing es with
  | nil =>
    obtain rfl := List.mem_singleton.mp he
    intro a ha
    contradiction
  | cons r rs ih =>
    obtain ⟨a,ha,hh⟩ := List.mem_flatMap.mp he
    obtain ⟨ys,hy,rfl⟩ := List.mem_map.mp hh
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact h r List.mem_cons_self _ ha
    exact ih (fun t ht => h _ (List.mem_cons_of_mem _ ht)) ys hy b hb

theorem schedule_gain (hp : p.B ≠ 0) (es : List (Event L p x))
    (he : es ∈ schedules Q L p x w ρ u) : UnitGain es := by
  refine product_gain L p x _ ?_ es he
  intro r hr
  obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp hr
  obtain ⟨b,_,hb⟩ := List.mem_flatMap.mp hj
  unfold rows at hb
  split at hb
  · contradiction
  · obtain rfl := List.mem_singleton.mp hb
    exact offers_gain Q L p x w ρ u hp j b _ _

end CritFPTAS.CA1V2J.P22.Run
end
