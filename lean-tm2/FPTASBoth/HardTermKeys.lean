import FPTASBoth.HardTermKeysProduct
import FPTASBoth.HardTermCall

/-! Exact support of the contact-term CIT. The request supplies the
substitution time and letter. The current and known tables are computed
from the same query. The packed list is deduplicated only after joining
all three blocks and constructing the complete keys of this layer. -/

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open CritFPTAS (Letter)
open CritFPTAS.MSA (MSAConsts BoundsK)
open CritFPTAS.KEnum (lettersQ dartsQ effKeysAtL effKeysAtList outcomesL)
open CritFPTAS.ContactAsm (seAppend seSubst seBall)

namespace FPTASBoth.HardInput.Store.Terms
namespace JointKeys
open Problem Keys CompAlg.MixRow.EKeys

variable {A E : Type} {e : A ↪ List Bool} {ρ : E → A} {d : ℕ}
    (K : MSAConsts d) (b : Bool)

abbrev query (w : Member K b) := visit K w.1

def selectedLetter (w : Member K b) (j : ℕ) (ℓ : Letter d) :=
  if j = w.2.val.s₀ then w.2.val.ℓs else ℓ

def fullLayer (w : Member K b) (j : ℕ) :=
  effKeysAtList (problem (query K b w)) (query K b w).x.n (call K b w).S j

theorem fullLayer_eq (w : Member K b) (j : ℕ) :
    ((call K b w).keys j).map packKey = ((fullLayer K b w j).map packKey).dedup := by
  rw [List.dedup_map_of_injective packKey_injective]
  change (effKeysAtList (problem (query K b w)) (Fintype.card (Fin (query K b w).x.n))
    (call K b w).S j).dedup.map packKey = _
  rw [Fintype.card_fin] <;> rfl

theorem readQuery (w : E → Member K b)
    (hw : Realize e ρ encMember (fun z => memberInput K b (w z))) :
    Realize e ρ encQuery (fun z => address (query K b (w z))) :=
  hw.post (ComputableInPolyTime.fst encRow encArg).fst'.fst'

theorem readSelected (w : E → Member K b) (j : E → ℕ) (ℓ : Letter d)
    (hw : Realize e ρ encMember (fun z => memberInput K b (w z)))
    (hj : Realize e ρ encUnary j) :
    Realize e ρ encUnary (fun z => packLetter (selectedLetter K b (w z) (j z) ℓ)) := by
  obtain ⟨p,hp,ep⟩ := hw
  obtain ⟨q,hq,eq⟩ := hj
  have hs := hp.snd'.fst'.snd'.snd'.snd'.fst'
  refine ⟨_,ite_decide (hq.decide_eq' hs.fst') hs.snd'.fst' (const (packLetter ℓ)),fun z => ?_⟩
  change (if q (ρ z) = (p (ρ z)).2.1.2.2.2.1.1 then (p (ρ z)).2.1.2.2.2.1.2.1
    else packLetter ℓ) = _
  rw [ep,eq]
  change (if j z = (w z).2.val.s₀ then packLetter (w z).2.val.ℓs else packLetter ℓ) = _
  by_cases h : j z = (w z).2.val.s₀ <;> simp [selectedLetter,h]

variable (hk : BoundsK CritFPTAS.MSATab.tabQ K)
include hk

theorem readJoint (w : E → Member K b) (j : E → ℕ)
    (x : ∀ z, Context (query K b (w z)).x.n) (ℓ : Letter d)
    (hw : Realize e ρ encMember (fun z => memberInput K b (w z)))
    (hj : Realize e ρ encUnary j)
    (hx : Realize e ρ encDart (fun z => dart (x z))) :
    Realize e ρ (encList encOutcome) (fun z =>
      packedOutcomes (problem (query K b (w z))) (call K b (w z)).S (j z) (x z) ℓ) := by
  let a (z : E) := query K b (w z)
  let t (z : E) := (w z).1.2.val
  let k (z : E) := (w z).2.val.tK
  let s (z : E) := (w z).2.val.s₀
  let u (z : E) := (w z).2.val.ℓs
  let v (z : E) := selectedLetter K b (w z) (j z) ℓ
  have ha := readQuery K b w hw
  have hu : Realize e ρ (encList encOutcome) (fun z =>
      packedOutcomes (problem (a z)) (table K (a z) (t z)) (j z) (x z) ℓ) :=
    readOutcomes K hk a t j x ℓ ha hx
  have hv : Realize e ρ (encList encOutcome) (fun z =>
      packedOutcomes (problem (a z)) (table K (a z) (k z)) (j z) (x z) (v z)) :=
    readLetterValue v (fun z lt =>
      packedOutcomes (problem (a z)) (table K (a z) (k z)) (j z) (x z) lt) []
      (readSelected K b w j ℓ hw hj) (fun lt => readOutcomes K hk a k j x lt ha hx)
  have hz := ball_realize (n := fun z => (a z).x.n) (P := fun z => problem (a z))
    (K.r+2) j x ℓ (readProblem (a := a) ha) hx
  change Realize e ρ (encList encOutcome) (fun z =>
    packedOutcomes (problem (a z))
      (seAppend (table K (a z) (t z)) (seAppend (seSubst (table K (a z) (k z)) (s z) (u z))
        (seBall (problem (a z)) (K.r+2)))) (j z) (x z) ℓ)
  simp only [packed_append,packed_subst]
  exact combine_realize hu (combine_realize hv hz)

theorem readKeysForLetter (w : E → Member K b) (j : E → ℕ)
    (x : ∀ z, Context (query K b (w z)).x.n) (ℓ : Letter d)
    (hw : Realize e ρ encMember (fun z => memberInput K b (w z)))
    (hj : Realize e ρ encUnary j)
    (hx : Realize e ρ encDart (fun z => dart (x z))) :
    Realize e ρ (encList encKey) (fun z =>
      (outcomesL (lettersQ d)
        (dartsQ (problem (query K b (w z))) (query K b (w z)).x.n)
        (call K b (w z)).S (j z) (x z).1 (x z).2 ℓ).map fun o =>
          packKey (j z,(x z).1,(x z).2,ℓ,o)) := by
  obtain ⟨f,hf,ef⟩ := readJoint K b hk w j x ℓ hw hj hx
  obtain ⟨g,hg,eg⟩ := hx
  obtain ⟨p,hp,ep⟩ := hj
  have h₁ := ComputableInPolyTime.fst e encOutcome
  have h₂ := ComputableInPolyTime.snd e encOutcome
  have hctx := hg.comp h₁
  refine ⟨_,mapWithInput (f := fun y o =>
    (p y,toPred (g y).1,(g y).2,packLetter ℓ,o)) hf
    ((hp.comp h₁).prod ((toPredPoly.comp hctx.fst').prod
      (hctx.snd'.prod ((const (packLetter ℓ)).prod h₂)))),fun z => ?_⟩
  simp only [ef,packedOutcomes,List.map_map]
  apply List.map_congr_left
  intro o _
  simp only [Function.comp_def,ep,eg,dart,toPred_eq,packKey]

theorem readFullLayer (w : E → Member K b) (j : E → ℕ)
    (hw : Realize e ρ encMember (fun z => memberInput K b (w z)))
    (hj : Realize e ρ encUnary j) :
    Realize e ρ (encList encKey) (fun z => (fullLayer K b (w z) (j z)).map packKey) := by
  let a (z : E) := query K b (w z)
  let ds (z : E) := dartsQ (problem (a z)) (a z).x.n
  let row (z : E) (x : Context (a z).x.n) (ℓ : Letter d) :=
    (outcomesL (lettersQ d) (ds z) (call K b (w z)).S (j z) x.1 x.2 ℓ).map fun o =>
      packKey (j z,x.1,x.2,ℓ,o)
  have hr := readProblem (a := a) (readQuery K b w hw)
  have hd := readDarts hr (readSize hr)
  simp only [fullLayer,effKeysAtList,effKeysAtL,List.map_flatMap,List.map_map,Function.comp_def]
  refine flatEnc (α := fun z => Context (a z).x.n) (l := ds)
    (fun _ x => dart x) (fun z x => (lettersQ d).flatMap (row z x)) hd ?_
  let I := Σ z : E, {x // x ∈ ds z}
  let π (i : I) := i.1
  let x (i : I) := i.2.val
  let y (i : I) := dart (x i)
  exact flatFixed (lettersQ d) (f := fun i : I => row i.1 i.2.val)
    (fun ℓ => readKeysForLetter K b hk (w ∘ π) (j ∘ π) x ℓ
      (hw.extend π y) (hj.extend π y) ⟨_,ComputableInPolyTime.snd e encDart,fun _ => rfl⟩)

end JointKeys

open scoped Keys
variable {d : ℕ}

theorem support_realize (K : MSAConsts d) (b : Bool) (hk : BoundsK CritFPTAS.MSATab.tabQ K) :
    Realize (encProd encMember encUnary) (CIT.Call.atLayer (memberInput K b) (call K b))
      (encList Keys.encKey) (fun z => ((call K b z.1.1).keys z.1.2).map Keys.packKey) := by
  let I := CIT.Call.Layer (call K b)
  let σ := CIT.Call.atLayer (memberInput K b) (call K b)
  have hw : Realize (encProd encMember encUnary) σ encMember
      (fun z : I => memberInput K b z.1.1) :=
    ⟨_,ComputableInPolyTime.fst encMember encUnary,fun _ => rfl⟩
  have hj : Realize (encProd encMember encUnary) σ encUnary (fun z : I => z.1.2) :=
    ⟨_,ComputableInPolyTime.snd encMember encUnary,fun _ => rfl⟩
  obtain ⟨p,hp,ep⟩ := JointKeys.readFullLayer K b hk (fun z : I => z.1.1)
    (fun z => z.1.2) hw hj
  refine ⟨_,ComputableInPolyTime.dedup hp,fun z => ?_⟩
  change (p (σ z)).dedup = _
  simp only [ep,JointKeys.fullLayer_eq]

#print axioms JointKeys.readJoint
#print axioms JointKeys.readFullLayer
#print axioms support_realize
end FPTASBoth.HardInput.Store.Terms
