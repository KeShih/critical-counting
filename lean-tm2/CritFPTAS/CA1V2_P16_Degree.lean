import CritFPTAS.CA1V2_P16_Short

/-!
# P16. Intrinsic and cost powers on the original occurrence list

Extend the monomial calculation of P7 to unrestricted z and v. The
degree of a nonempty placement is nonzero, even if the signed sum of
placements with that degree is zero.
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P16
open Finset MeasureTheory AH SCB25 ReadoutAsm CA2 SC.Phi
set_option maxHeartbeats 650000
set_option maxRecDepth 4096
variable {d m t : ℕ}

private lemma prod_grade {α : Type} (A : α → A3) (k : α → ℕ) (f : α → ℂ)
    (u : U3) (z : ℂ) (l : List α) :
    (l.map fun i => mon (A i) u * z^(k i) * f i).prod =
      mon (l.map A).sum u * z^(l.map k).sum * (l.map f).prod := by
  induction l with
  | nil => simp [mon]
  | cons i l ih =>
    simp only [List.map_cons,List.prod_cons,List.sum_cons,ih]
    simp only [mon,Prod.fst_add,Prod.snd_add,pow_add]
    ring

variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)
local notation "C₀" => (D8.placements L₀ p x)

lemma original_grade (hx : OK (L₀).K ε p x) {w : Word d x.t} (hw : x.P.live w)
    {c : List (Part d x.t)} (hc : c ∈ C₀ w) :
    ∃ a ∈ finals L₀ p x (permanents x.P w),
      c ∈ split L₀ p x a ∧ a.src ∈ original x ∧ D8.uGrade c = a.src.degree p.R := by
  classical
  have hm := missing_proof hd Q ε h p x hx
  have hor := origin_proof hd Q ε h p x hx
  have hg := graded_proof hd Q ε h p x hx hm hor (walls_proof hd Q ε h p x hx)
  obtain ⟨hs,hcomp⟩ := List.mem_filter.mp hc
  obtain ⟨a,ha,hc'⟩ := List.mem_flatMap.mp hs
  have he := (hor w hw a ha c hc' (of_decide_eq_true hcomp)).1
  have hf : a ∈ P3.layer L₀ p x w (rounds L₀ p x (permanents x.P w)) := ha
  refine ⟨a,ha,hc',(P3.layer_reach p x L₀ w hf).1,(congrArg List.sum ?_).trans he⟩
  apply List.map_congr_left
  exact fun I hi => (hg I ((hm w (x.P.sdl_bareLive_of_live w hw)).2 c hc I hi)).2.2.1

lemma degree_ne_zero (hx : OK (L₀).K ε p x) {w : Word d x.t} (hw : x.P.live w)
    {c : List (Part d x.t)} (hc : c ∈ C₀ w) (hne : c ≠ []) : D8.uGrade c ≠ 0 := by
  intro hzero
  obtain ⟨a,_,hs,ho,he⟩ := original_grade hd Q ε h p x hx hw hc
  have hv := P7.zero_occurrence hx.1 ho (he.symm.trans hzero)
  unfold split at hs
  split at hs
  · contradiction
  · exact hne (by simpa [hv] using hs)

theorem term_grade (η : D6.Sample L₀ p x) (a : D7.Cover L₀ p x)
    (w : Word d x.t) (u : U3) (z v : ℂ) (i : Fin (C₀ w).length) :
    core hd Q ε h p x η a u z v w i =
      mon (D8.uGrade ((C₀ w).get i)) u * z^(D8.zGrade ((C₀ w).get i)) *
        core hd Q ε h p x η a 1 1 v w i := by
  let c := (C₀ w).get i
  let F := fun y I => ReplayScale.stripped L₀ p x w y I (1 : U3) 1 v
  have hf (y : Ω L₀ p x) :
      (c.map fun I => ReplayScale.stripped L₀ p x w y I u z v).prod =
        mon (D8.uGrade c) u * z^(D8.zGrade c) * (c.map (F y)).prod := by
    rw [D8.uGrade,D8.zGrade,← prod_grade]
    exact congrArg List.prod (List.map_congr_left fun I _ => by simp [F,ReplayScale.stripped,mon])
  unfold core
  simp_rw [show (C₀ w).get i = c from rfl,hf]
  exact direct_const hd Q ε h p x _ _ _ _

theorem shadow_zero_input (hx : OK (L₀).K ε p x) (w : Word d x.t) (hw : x.P.live w)
    (ρ : Fin x.t → Fin m) (η : Ω L₀ p x) (z v : ℂ) :
    shadow Q L₀ p x w ρ η 0 z v = 1 := by
  have he (c : List (Part d x.t)) (hc : c ∈ C₀ w) :
      (c.map fun I => full Q L₀ p x w ρ η I 0 z v).prod =
      (c.map fun I => full Q L₀ p x w ρ η I 0 0 v).prod := by
    by_cases hnil : c = []
    · simp [hnil]
    have hdg := degree_ne_zero hd Q ε h p x hx hw hc hnil
    have hm : mon (D8.uGrade c) 0 = 0 := by
      generalize D8.uGrade c = δ at *
      by_cases h₁ : δ.1 = 0
      · by_cases h₂ : δ.2.1 = 0
        · have h₃ : δ.2.2 ≠ 0 := fun e => hdg (Prod.ext h₁ (Prod.ext h₂ e))
          simp [mon,zero_pow h₃]
        simp [mon,zero_pow h₂]
      simp [mon,zero_pow h₁]
    unfold D8.uGrade at hm
    simp only [full,prod_grade,hm,zero_mul]
  refine Eq.trans ?_ (shadow_zero_cost hd Q ε h p x hx w (x.P.sdl_bareLive_of_live w hw) ρ η 0 v)
  exact congrArg List.sum (List.map_congr_left he)

theorem zero_input_bound (hx : OK (L₀).K ε p x)
    (z : ℂ) {v : ℂ} (hv : v ∈ InterpLog.tube (L₀).K.rv) :
    SquareBound hd Q ε h p x 0 z v := by
  apply unit_comparison hd Q ε h p x hx 0 z hv
  intro w hw _ ρ
  unfold avg
  simp_rw [shadow_zero_input hd Q ε h p x hx w hw]
  rw [integral_const,probReal_univ,one_smul,norm_one]

end CritFPTAS.CA1V2J.P16
end
