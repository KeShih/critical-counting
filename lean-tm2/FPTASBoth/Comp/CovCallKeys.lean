import FPTASBoth.Comp.Keys
import FPTASBoth.Comp.CovInputs

/-! Each outcome of the doubled table is an ordered pair of outcomes of
the original table at the same departure. We concatenate reports in trial
order and deduplicate only after generating the whole layer. -/

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open CritFPTAS (Letter PublicTable)
open CritFPTAS.MSA (MSAConsts BoundsK)
open CritFPTAS.KEnum (effKeysAtList effKeysAtL outcomesL lettersQ dartsQ reportsL
  listProd SuppEnum)
open CritFPTAS.CompC (suppAppend)
namespace FPTASBoth.HardInput.Store.CompAlg.MixRow.Cov

open Problem Keys EKeys

variable {B C : Type} {d n : ℕ}

theorem listProd_append (l r : List (List B)) :
    listProd (l ++ r) = (listProd l).flatMap fun a => (listProd r).map (a ++ ·) := by
  induction l with
  | nil => simp [listProd]
  | cons x l ih =>
    rw [List.cons_append,listProd,ih,listProd]
    simp only [List.map_flatMap,List.flatMap_assoc,List.flatMap_map,List.map_map,
      Function.comp_def,List.cons_append]

def pairs (l : List (List B)) := l.flatMap fun a => l.map (a ++ ·)

theorem pairs_map (f : B → C) (l : List (List B)) :
    (pairs l).map (List.map f) = pairs (l.map (List.map f)) := by
  simp only [pairs,List.map_flatMap,List.flatMap_map,List.map_map,List.map_append,
    Function.comp_def]

theorem pairs_poly (u : B ↪ List Bool) :
    ComputableInPolyTime (pairs (B := B)) (encList (encList u)) (encList (encList u)) := by
  have hx := ComputableInPolyTime.fst (encList (encList u)) (encList u)
  have ha := ComputableInPolyTime.snd (encList (encList u)) (encList u)
  exact flatMapWith (f := fun p : List (List B) × List B => p.1.map (p.2 ++ ·))
    (mapWith (listAppend u) ha hx) id' id'

theorem outcomes_double (T : PublicTable (Fin n) d) (s : SuppEnum T)
    (L : List (Letter d)) (D : List (Context n)) (j : ℕ) (x : Context n) (ℓ : Letter d) :
    outcomesL L D (suppAppend s s) j x.1 x.2 ℓ = pairs (outcomesL L D s j x.1 x.2 ℓ) := by
  have he {U : PublicTable (Fin n) d} (u : SuppEnum U) :
      outcomesL L D u j x.1 x.2 ℓ =
        listProd ((List.ofFn fun i => u.L i j x.1 x.2 ℓ).map fun l =>
          l.flatMap (reportsL L D)) := by
    rw [outcomesL,List.ofFn_eq_map,List.map_map] <;> rfl
  rw [he (suppAppend s s),he s,lists_eq T s,List.map_append,listProd_append] <;> rfl

variable {A E : Type} {e : A ↪ List Bool} {ρ : E → A}
  (K : MSAConsts d) (hk : BoundsK CritFPTAS.MSATab.tabQ K)

def doubleSupp (a : Visit d) (t : ℕ) := suppAppend (table K a t) (table K a t)

def outcomesAt (a : Visit d) (t j : ℕ) (x : Context a.x.n) (ℓ : Letter d) :=
  outcomesL (lettersQ d) (dartsQ (problem a) a.x.n) (doubleSupp K a t) j x.1 x.2 ℓ

def doubleKeysAt (a : Visit d) (t j : ℕ) :=
  effKeysAtList (problem a) a.x.n (doubleSupp K a t) j

include hk

theorem readOutcomesAt (a : E → Visit d) (t j : E → ℕ)
    (x : ∀ z, Context (a z).x.n) (ℓ : Letter d)
    (ha : Realize e ρ encQuery (fun z => address (a z)))
    (hx : Realize e ρ encDart (fun z => dart (x z))) :
    Realize e ρ (encList encOutcome) (fun z =>
      (outcomesAt K (a z) (t z) (j z) (x z) ℓ).map (List.map packReport)) := by
  obtain ⟨f,hf,he⟩ := readOutcomes K hk a t j x ℓ ha hx
  refine ⟨_,(pairs_poly encReport).comp hf,fun z => ?_⟩
  change pairs (f (ρ z)) =
    (outcomesAt K (a z) (t z) (j z) (x z) ℓ).map (List.map packReport)
  rw [he,outcomesAt,doubleSupp,outcomes_double _ _ _ _ _ (x z),pairs_map] <;> rfl

theorem readDoubleLetter (a : E → Visit d) (t j : E → ℕ)
    (x : ∀ z, Context (a z).x.n) (ℓ : Letter d)
    (ha : Realize e ρ encQuery (fun z => address (a z)))
    (hx : Realize e ρ encDart (fun z => dart (x z)))
    (hj : Realize e ρ encUnary j) :
    Realize e ρ (encList encKey) (fun z =>
      (outcomesAt K (a z) (t z) (j z) (x z) ℓ).map fun o =>
        packKey (j z,(x z).1,(x z).2,ℓ,o)) := by
  obtain ⟨f,hf,he⟩ := readOutcomesAt K hk a t j x ℓ ha hx
  obtain ⟨g,hg,hg'⟩ := hx
  obtain ⟨p,hp,hp'⟩ := hj
  have hu := ComputableInPolyTime.fst e encOutcome
  have hv := ComputableInPolyTime.snd e encOutcome
  have hd := hg.comp hu
  refine ⟨_,mapWithInput (f := fun y o =>
    (p y,toPred (g y).1,(g y).2,packLetter ℓ,o)) hf
    ((hp.comp hu).prod ((toPredPoly.comp hd.fst').prod
      (hd.snd'.prod ((const (packLetter ℓ)).prod hv)))),fun z => ?_⟩
  rw [he,List.map_map]
  apply List.map_congr_left
  intro o _
  simp only [Function.comp_def,hp',hg',dart,toPred_eq,packKey]

theorem readDoubleLayer (a : E → Visit d) (t j : E → ℕ)
    (ha : Realize e ρ encQuery (fun z => address (a z))) (hj : Realize e ρ encUnary j) :
    Realize e ρ (encList encKey) (fun z => (doubleKeysAt K (a z) (t z) (j z)).map packKey) := by
  let ds (z : E) := dartsQ (problem (a z)) (a z).x.n
  let row (z : E) (x : Context (a z).x.n) (ℓ : Letter d) :=
    (outcomesAt K (a z) (t z) (j z) x ℓ).map fun o => packKey (j z,x.1,x.2,ℓ,o)
  have hr := readProblem (a := a) ha
  have hd := readDarts hr (readSize hr)
  simp only [doubleKeysAt,effKeysAtList,effKeysAtL,List.map_flatMap,List.map_map,Function.comp_def]
  refine flatEnc (α := fun z => Context (a z).x.n) (l := ds)
    (fun _ x => dart x) (fun z x => (lettersQ d).flatMap (row z x)) hd ?_
  let I := Σ z : E, {x // x ∈ ds z}
  let π (u : I) := u.1
  let x (u : I) := u.2.val
  let y (u : I) := dart (x u)
  exact flatFixed (lettersQ d) (f := fun u : I => row u.1 u.2.val)
    (fun ℓ => readDoubleLetter K hk (a ∘ π) (t ∘ π) (j ∘ π) x ℓ
      (ha.extend π y) ⟨_,ComputableInPolyTime.snd e encDart,fun _ => rfl⟩ (hj.extend π y))

theorem readDoubleKeys (a : E → Visit d) (t j : E → ℕ)
    (ha : Realize e ρ encQuery (fun z => address (a z))) (hj : Realize e ρ encUnary j) :
    Realize e ρ (encList encKey) (fun z =>
      (CritFPTAS.CITN.citKs (problem (a z)) (doubleSupp K (a z) (t z)) (j z)).map packKey) := by
  obtain ⟨f,hf,he⟩ := readDoubleLayer K hk a t j ha hj
  refine ⟨_,ComputableInPolyTime.dedup hf,fun z => ?_⟩
  change (f (ρ z)).dedup =
    (CritFPTAS.CITN.citKs (problem (a z)) (doubleSupp K (a z) (t z)) (j z)).map packKey
  rw [he,List.dedup_map_of_injective packKey_injective,CritFPTAS.CITN.citKs,
    Fintype.card_fin] <;> rfl

#print axioms outcomes_double
#print axioms readDoubleKeys
end FPTASBoth.HardInput.Store.CompAlg.MixRow.Cov
