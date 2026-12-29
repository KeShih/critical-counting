import FPTASBoth.Comp.KeysProduct

/-! Effective past types and reports, in the order in which the table
enumerator uses them. No sorting, duplicate elimination or removal of empty
trials is done here. -/
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open CritFPTAS (DirectedProblem Letter TrialReport PublicTable qEff)
open CritFPTAS.KEnum
namespace FPTASBoth.HardInput.Store.CompAlg.MixRow.EKeys
open Problem Keys

abbrev encSupport := encList encVertices
abbrev encSupports := encList encSupport
abbrev encReport := encList encReading
abbrev encOutcome := encList encReport

def choices (d : ℕ) (ds : List Dart) (a : ℕ) : List Reading :=
  (a,none) :: ds.flatMap fun x => if x.2 = a then
    (lettersQ d).map fun ℓ => (a,some (toPred x.1,packLetter ℓ)) else []

theorem choices_poly {A : Type} {e : A ↪ List Bool} {ds : A → List Dart} {a : A → ℕ}
    (d : ℕ) (hd : ComputableInPolyTime ds e encDarts) (ha : ComputableInPolyTime a e encUnary) :
    ComputableInPolyTime (fun x => choices d (ds x) (a x)) e encReport := by
  have hx := ComputableInPolyTime.snd e encDart
  have hv := ha.comp (ComputableInPolyTime.fst e encDart)
  refine cons' (ha.prod (const none)) (flatMapWithInput
    (f := fun z (x : Dart) => if x.2 = a z then
      (lettersQ d).map fun ℓ => (a z,some (toPred x.1,packLetter ℓ)) else []) hd ?_)
  refine ite_decide (hx.snd'.decide_eq' hv) ?_ (const [])
  exact mapConst (lettersQ d) (f := fun (z : A × Dart) ℓ =>
    (a z.1,some (toPred z.2.1,packLetter ℓ))) fun ℓ _ =>
      hv.prod ((optionSome encMove).comp ((toPredPoly.comp hx.fst').prod (const (packLetter ℓ))))

section Spec
variable {n d : ℕ}

theorem choices_eq (ds : List (Context n)) (a : Fin n) :
    choices d (ds.map dart) a.val =
      (pastTypesL (lettersQ d) ds a).map fun h => packReading (a,h) := by
  simp only [choices,pastTypesL,List.map_cons,List.map_flatMap,List.flatMap_map]
  refine congrArg (List.cons (a.val,none)) ?_
  apply List.flatMap_congr
  intro x _
  by_cases h : x.2 = a <;>
    simp [dart,packReading,packMove,Fin.val_inj,h,toPred_eq,Function.comp_def]

theorem choices_bound (P : DirectedProblem (Fin n) d) (a : Fin n) :
    (choices d ((dartsQ P n).map dart) a.val).length ≤ qEff d + 1 := by
  rw [choices_eq,List.length_map]
  exact (CritFPTAS.KEnum.N.length_pastTypesL_le P n a).trans (Nat.le_succ _)

theorem reports_eq (ds : List (Context n)) (T : List (Fin n)) :
    listProd ((T.map Fin.val).map (choices d (ds.map dart))) =
      (reportsL (lettersQ d) ds T).map packReport := by
  induction T with
  | nil => rfl
  | cons a T ih =>
    rw [List.map_cons,List.map_cons,listProd,choices_eq,ih,reportsL]
    simp only [List.flatMap_map,List.map_flatMap,List.map_map,Function.comp_def,packReport,
      List.map_cons] <;> rfl

def support {T : PublicTable (Fin n) d} (s : SuppEnum T) (j : ℕ) (x : Context n)
    (ℓ : Letter d) : List (List (List ℕ)) :=
  (List.finRange T.k).map fun i => (s.L i j x.1 x.2 ℓ).map (List.map Fin.val)

theorem support_length {T : PublicTable (Fin n) d} (s : SuppEnum T) (j : ℕ) (x : Context n)
    (ℓ : Letter d) : (support s j x ℓ).length = T.k := by simp [support]

end Spec

variable {A E : Type} {e : A ↪ List Bool} {ρ : E → A} {d : ℕ} {n : E → ℕ}
    {P : ∀ x, DirectedProblem (Fin (n x)) d} {cap : E → ℕ}

theorem reports_realize {T : ∀ x, List (Fin (n x))}
    (hd : Realize e ρ encDarts (fun z => (dartsQ (P z) (n z)).map dart))
    (ht : Realize e ρ encVertices (fun z => (T z).map Fin.val))
    (hc : Realize e ρ encUnary cap)
    (hb : ∀ z, (qEff d + 1) ^ (T z).length ≤ cap z) :
    Realize e ρ (encList encReport) (fun z =>
      (reportsL (lettersQ d) (dartsQ (P z) (n z)) (T z)).map packReport) := by
  let l (z : E) := ((T z).map Fin.val).map (choices d ((dartsQ (P z) (n z)).map dart))
  have hl : Realize e ρ (encList encReport) l := by
    obtain ⟨f,hf,hf'⟩ := hd
    obtain ⟨g,hg,hg'⟩ := ht
    refine ⟨_,mapWith (f := fun x : List Dart × ℕ => choices d x.1 x.2)
      (choices_poly d (ComputableInPolyTime.fst encDarts encUnary)
        (ComputableInPolyTime.snd encDarts encUnary)) hf hg,fun z => ?_⟩
    rw [hf',hg'] <;> rfl
  have h : Realize e ρ (encList encReport) (fun z => listProd (l z)) := by
    refine productRealize (D := fun _ => qEff d + 1) hl (fun _ => Nat.succ_pos _) ?_
      (hc.unaryAmount.mono fun z => ?_)
    · intro z t h
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp ha
      exact choices_bound (P z) v
    · simpa only [l,List.length_map] using hb z
  simpa only [l,reports_eq] using h

theorem outcomes_realize {T : ∀ z, PublicTable (Fin (n z)) d}
    (s : ∀ z, SuppEnum (T z)) (j : E → ℕ) (x : ∀ z, Context (n z)) (ℓ : Letter d)
    (hd : Realize e ρ encDarts (fun z => (dartsQ (P z) (n z)).map dart))
    (hs : Realize e ρ encSupports (fun z => support (s z) (j z) (x z) ℓ))
    (hc : Realize e ρ encUnary cap) (hk : ∀ z, (T z).k = trials d)
    (hb : ∀ z, ∀ i, ∀ t ∈ (s z).L i (j z) (x z).1 (x z).2 ℓ,
      (qEff d + 1) ^ t.length ≤ cap z) :
    Realize e ρ (encList encOutcome) (fun z =>
      (outcomesL (lettersQ d) (dartsQ (P z) (n z)) (s z) (j z) (x z).1 (x z).2 ℓ).map
        (List.map packReport)) := by
  let lists (z : E) (i : Fin (T z).k) := (s z).L i (j z) (x z).1 (x z).2 ℓ
  let reps (z : E) := reportsL (lettersQ d) (dartsQ (P z) (n z))
  let cols (z : E) := (List.finRange (T z).k).map fun i =>
    (lists z i).flatMap fun t => (reps z t).map packReport
  have hcols : Realize e ρ (encList (encList encReport)) cols := by
    refine mapEnc (α := fun z => Fin (T z).k) (l := fun z => List.finRange (T z).k)
      (fun z i => (lists z i).map (List.map Fin.val))
      (fun z i => (lists z i).flatMap fun t => (reps z t).map packReport) hs ?_
    let I := Σ z : E, {i // i ∈ List.finRange (T z).k}
    let ts (v : I) := lists v.1 v.2.val
    refine flatEnc (α := fun v : I => List (Fin (n v.1))) (l := ts)
      (fun _ t => t.map Fin.val) (fun v t => (reps v.1 t).map packReport)
      ⟨_,ComputableInPolyTime.snd e encSupport,fun _ => rfl⟩ ?_
    let J := Σ v : I, {t // t ∈ ts v}
    have hread {B : Type} {u : B ↪ List Bool} {f : E → B} (h : Realize e ρ u f) :
        Realize (encProd (encProd e encSupport) encVertices)
          (fun w : J => ((ρ w.1.1,(ts w.1).map (List.map Fin.val)),w.2.val.map Fin.val))
          u (fun w => f w.1.1) := by
      obtain ⟨p,hp,he⟩ := h
      exact ⟨_,hp.comp (ComputableInPolyTime.fst (encProd e encSupport) encVertices).fst',
        fun w => he w.1.1⟩
    exact reports_realize (n := fun w : J => n w.1.1) (P := fun w => P w.1.1)
      (T := fun w => w.2.val) (hread hd)
      ⟨_,ComputableInPolyTime.snd _ encVertices,fun _ => rfl⟩ (hread hc)
      (fun w => hb w.1.1 w.1.2.val _ w.2.property)
  have hp := fixedProduct (trials d) hcols (fun z => by simp [cols,hk])
  have he (z : E) : listProd (cols z) =
      (outcomesL (lettersQ d) (dartsQ (P z) (n z)) (s z) (j z) (x z).1 (x z).2 ℓ).map
        (List.map packReport) := by
    rw [outcomesL,← mapProduct]
    simp only [cols,lists,reps,List.map_map,Function.comp_def,List.map_flatMap]
  simpa only [he] using hp

#print axioms reports_realize
#print axioms outcomes_realize
end FPTASBoth.HardInput.Store.CompAlg.MixRow.EKeys
