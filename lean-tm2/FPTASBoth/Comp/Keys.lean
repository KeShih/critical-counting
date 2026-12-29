import FPTASBoth.Comp.KeysSupport

/-! Effective keys for the actual compression input. Deduplication is done
separately in each layer, after the full ordered outcome lists have been
computed. The list of layers is left in increasing order. -/
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open CritFPTAS (Letter qEff epsN)
open CritFPTAS.MSA (MSAConsts BoundsK)
open CritFPTAS.KEnum (effKeysAtList effKeysAtL outcomesL lettersQ dartsQ)
namespace FPTASBoth.HardInput.Store.CompAlg.MixRow
open Problem Keys
namespace EKeys

variable {A E : Type} {e : A ↪ List Bool} {ρ : E → A} {d : ℕ}
    (K : MSAConsts d) (hk : BoundsK CritFPTAS.MSATab.tabQ K)

def outcomes (a : Visit d) (t j : ℕ) (x : Context a.x.n) (ℓ : Letter d) :=
  outcomesL (lettersQ d) (dartsQ (problem a) a.x.n) (table K a t) j x.1 x.2 ℓ

def keysAt (a : Visit d) (t j : ℕ) :=
  effKeysAtList (problem a) a.x.n (table K a t) j

def output (a : Visit d) (t : ℕ) :=
  CritFPTAS.CompC.outKeys (problem a) (table K a t) t

include hk

theorem readOutcomes (a : E → Visit d) (t j : E → ℕ)
    (x : ∀ z, Context (a z).x.n) (ℓ : Letter d)
    (ha : Realize e ρ encQuery (fun z => address (a z)))
    (hx : Realize e ρ encDart (fun z => dart (x z))) :
    Realize e ρ (encList encOutcome) (fun z =>
      (outcomes K (a z) (t z) (j z) (x z) ℓ).map (List.map packReport)) := by
  have hr := readProblem (a := a) ha
  have hd := readDarts hr (readSize hr)
  have hs := support_realize K hk a t j x ℓ ha hx
  have hc := via ha ((Params.wordCount K hk (qEff d+1) (K.tp.CH+K.tp.CQ) (extra K)).pull a)
  refine outcomes_realize (n := fun z => (a z).x.n) (P := fun z => problem (a z))
    (fun z => table K (a z) (t z)) j x ℓ hd hs hc ?_ ?_
  · exact fun z => trial_count K (Fin (a z).x.n) (problem (a z)) (a z).x.n
      (epsN (a z).x.m) (t z)
  · intro z i u hu
    exact Nat.pow_le_pow_right (Nat.succ_pos _)
      (actual_length K (a z) (t z) (j z) (x z) ℓ i u hu)

theorem readLetter (a : E → Visit d) (t j : E → ℕ)
    (x : ∀ z, Context (a z).x.n) (ℓ : Letter d)
    (ha : Realize e ρ encQuery (fun z => address (a z)))
    (hx : Realize e ρ encDart (fun z => dart (x z)))
    (hj : Realize e ρ encUnary j) :
    Realize e ρ (encList encKey) (fun z =>
      (outcomes K (a z) (t z) (j z) (x z) ℓ).map fun o =>
        packKey (j z,(x z).1,(x z).2,ℓ,o)) := by
  obtain ⟨f,hf,he⟩ := readOutcomes K hk a t j x ℓ ha hx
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

theorem readLayer (a : E → Visit d) (t j : E → ℕ)
    (ha : Realize e ρ encQuery (fun z => address (a z))) (hj : Realize e ρ encUnary j) :
    Realize e ρ (encList encKey) (fun z => (keysAt K (a z) (t z) (j z)).map packKey) := by
  let ds (z : E) := dartsQ (problem (a z)) (a z).x.n
  let row (z : E) (x : Context (a z).x.n) (ℓ : Letter d) :=
    (outcomes K (a z) (t z) (j z) x ℓ).map fun o => packKey (j z,x.1,x.2,ℓ,o)
  have hr := readProblem (a := a) ha
  have hd := readDarts hr (readSize hr)
  simp only [keysAt,effKeysAtList,effKeysAtL,List.map_flatMap,List.map_map,Function.comp_def]
  refine flatEnc (α := fun z => Context (a z).x.n) (l := ds)
    (fun _ x => dart x) (fun z x => (lettersQ d).flatMap (row z x)) hd ?_
  let I := Σ z : E, {x // x ∈ ds z}
  let π (u : I) := u.1
  let x (u : I) := u.2.val
  let y (u : I) := dart (x u)
  exact flatFixed (lettersQ d) (f := fun u : I => row u.1 u.2.val)
    (fun ℓ => readLetter K hk (a ∘ π) (t ∘ π) (j ∘ π) x ℓ
      (ha.extend π y) ⟨_,ComputableInPolyTime.snd e encDart,fun _ => rfl⟩ (hj.extend π y))

theorem readOutput (a : E → Visit d) (t : E → ℕ)
    (ha : Realize e ρ encQuery (fun z => address (a z))) (ht : Realize e ρ encUnary t) :
    Realize e ρ (encList encKey) (fun z => (output K (a z) (t z)).map packKey) := by
  simp only [output,CritFPTAS.CompC.outKeys,Fintype.card_fin,List.map_flatMap]
  refine flat (f := fun z j => (keysAt K (a z) (t z) j).dedup.map packKey)
    (ht.post ComputableInPolyTime.range) ?_
  let I := {z : E × ℕ // z.2 ∈ List.range (t z.1)}
  let π (u : I) := u.val.1
  let j (u : I) := u.val.2
  obtain ⟨p,hp,he⟩ := readLayer K hk (a ∘ π) (t ∘ π) j
    (ha.extend (c := encUnary) π j) ⟨_,ComputableInPolyTime.snd e encUnary,fun _ => rfl⟩
  refine ⟨_,ComputableInPolyTime.dedup hp,fun z => ?_⟩
  change (p (ρ (π z),j z)).dedup = _
  rw [he,List.dedup_map_of_injective packKey_injective] <;> rfl

end EKeys

variable {d : ℕ} (K : MSAConsts d)

theorem query_realize (b : Bool) :
    Realize encInput (input K b) encQuery (fun z => address (visit K z)) :=
  ⟨_,(ComputableInPolyTime.fst encRow encMix).fst'.fst',fun _ => rfl⟩

theorem effKeysAtList_realize (hk : BoundsK CritFPTAS.MSATab.tabQ K) (b : Bool) :
    Realize (encProd encInput encUnary)
      (fun z : Row K × ℕ => (input K b z.1,z.2)) (encList encKey)
      (fun z => (effKeysAtList (problem (visit K z.1)) (visit K z.1).x.n
        (EKeys.table K (visit K z.1) z.1.2.val) z.2).map packKey) :=
  EKeys.readLayer (E := Row K × ℕ) K hk (fun z => visit K z.1) (fun z => z.1.2.val) Prod.snd
    ((query_realize K b).extend Prod.fst Prod.snd)
    ⟨_,ComputableInPolyTime.snd encInput encUnary,fun _ => rfl⟩

theorem outKeys_realize (hk : BoundsK CritFPTAS.MSATab.tabQ K) (b : Bool) :
    Realize encInput (input K b) (encList encKey) (fun z =>
      (CritFPTAS.CompC.outKeys (problem (visit K z))
        (CritFPTAS.MSARun.sEsR K (Fin (visit K z).x.n) (problem (visit K z))
          (visit K z).x.n (epsN (visit K z).x.m) z.2.val) z.2.val).map packKey) :=
  EKeys.readOutput K hk (visit K) (fun z => z.2.val) (query_realize K b) (height_realize K b)

#print axioms EKeys.readOutcomes
#print axioms EKeys.readLayer
#print axioms effKeysAtList_realize
#print axioms outKeys_realize
end FPTASBoth.HardInput.Store.CompAlg.MixRow
