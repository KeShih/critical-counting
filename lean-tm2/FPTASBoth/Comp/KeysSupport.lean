import FPTASBoth.Comp.KeysRows

/-! Materialization of all actual support blocks. The only graph input
needed is the Visit address and the dart. Neither the table height nor the
layer number influences the support for this family. -/
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open CritFPTAS (DirectedProblem Letter)
open CritFPTAS.MSA (MSAConsts BoundsK)
open CritFPTAS.ContactAsm (ballL)
open CritFPTAS.KEnum (lettersQ)
namespace FPTASBoth.HardInput.Store.CompAlg.MixRow.EKeys
open Problem

variable {A E : Type} {e : A ↪ List Bool} {ρ : E → A} {n H Q : E → ℕ} {d : ℕ}
    {P : ∀ z, DirectedProblem (Fin (n z)) d} {x : ∀ z, Context (n z)}

def rawTarget (r : Raw) (x : Dart) (j : ℕ) : Flag :=
  let y := slot r x.2 x.1 j
  if y.1 && (member r x.2 && member r y.2) then y else (false,0)

theorem rawTarget_eq {n : ℕ} (P : DirectedProblem (Fin n) d) (x : Context n) (ℓ : Letter d) :
    rawTarget (Problem.pack P) (dart x) (ℓ.1 ℓ.2).val = flag (P.shiftTarget x.1 x.2 ℓ) := by
  simp only [rawTarget,dart,slot_eq,CritFPTAS.DirectedProblem.shiftTarget]
  cases P.slots x.2 x.1 (ℓ.1 ℓ.2) with
  | none => simp [flag]
  | some y =>
    by_cases hc : x.2 ∈ P.S <;> by_cases hy : y ∈ P.S <;>
      simp [flag,member_eq,hc,hy]

theorem target_realize (ℓ : Letter d)
    (hr : Realize e ρ encRaw (fun z => Problem.pack (P z)))
    (hx : Realize e ρ encDart (fun z => dart (x z))) :
    Realize e ρ encFlag (fun z => flag ((P z).shiftTarget (x z).1 (x z).2 ℓ)) := by
  obtain ⟨f,hf,he⟩ := hr
  obtain ⟨g,hg,hg'⟩ := hx
  have hy := slotPoly hf hg.snd' hg.fst' (const (ℓ.1 ℓ.2).val)
  refine ⟨_,ComputableInPolyTime.ite (bool_and' hy.fst'
    (bool_and' (memberPoly hf hg.snd') (memberPoly hf hy.snd'))) hy (const (false,0)),fun z => ?_⟩
  change rawTarget (f (ρ z)) (g (ρ z)) (ℓ.1 ℓ.2).val = _
  rw [he,hg',rawTarget_eq]

theorem move_realize (ℓ : Letter d)
    (hr : Realize e ρ encRaw (fun z => Problem.pack (P z)))
    (hx : Realize e ρ encDart (fun z => dart (x z))) :
    Realize e ρ encDart (fun z => dart (moved (P z) (x z) ℓ)) := by
  obtain ⟨p,hp,he⟩ := target_realize (P := P) (x := x) ℓ hr hx
  obtain ⟨g,hg,hg'⟩ := hx
  refine ⟨_,freshPoly.comp (hg.prod (withDefaultPoly hp hg.snd')),fun z => ?_⟩
  change fresh (g (ρ z)) (withDefault (p (ρ z)) (g (ρ z)).2) = _
  rw [he,hg']
  change fresh (dart (x z)) (withDefault _ (x z).2.val) = _
  rw [withDefault_eq] <;> rfl

theorem atTarget_realize (ℓ : Letter d) (k : ℕ) (f : ∀ z, Context (n z) → Block (n z))
    (hr : Realize e ρ encRaw (fun z => Problem.pack (P z)))
    (hx : Realize e ρ encDart (fun z => dart (x z)))
    (hf : Realize e ρ encSupports (fun z => blockMap (f z (moved (P z) (x z) ℓ)))) :
    Realize e ρ encSupports (fun z => blockMap (atTarget (P z) (x z) ℓ k (f z))) := by
  obtain ⟨p,hp,he⟩ := target_realize (P := P) (x := x) ℓ hr hx
  obtain ⟨g,hg,hg'⟩ := hf
  refine ⟨_,ComputableInPolyTime.ite hp.fst' hg (const (List.replicate k [[]])),fun z => ?_⟩
  change (if (p (ρ z)).1 then g (ρ z) else List.replicate k [[]]) = _
  rw [he,hg']
  cases h : (P z).shiftTarget (x z).1 (x z).2 ℓ <;>
    simp [blockMap,atTarget,flag,h,List.map_replicate]

theorem base_realize (r : ℕ)
    (hr : Realize e ρ encRaw (fun z => Problem.pack (P z)))
    (hx : Realize e ρ encDart (fun z => dart (x z)))
    (hH : Realize e ρ encUnary H) (hQ : Realize e ρ encUnary Q)
    (hb : Realize e ρ encUnary (fun z => (d+2)^H z))
    (hc : Realize e ρ encUnary (fun z => (d+2)^Q z)) :
    Realize e ρ encSupports (fun z => blockMap (baseBlock (P z) (H z) (Q z) r (x z))) := by
  have ha := single (reverse_realize (x := x) (P := P) hr hx hH hb)
  have hu := single (request_realize (x := x) (P := P) hr hx hQ hc)
  have hz := single (single (readBall (P := P) (x := x) hr hx (Realize.const ρ e encUnary r)))
  exact join ha (join hu (join hu (join hu (join hu hz))))

theorem read_realize (r : ℕ) (ℓ : Letter d)
    (hr : Realize e ρ encRaw (fun z => Problem.pack (P z)))
    (hx : Realize e ρ encDart (fun z => dart (x z)))
    (hH : Realize e ρ encUnary H) (hQ : Realize e ρ encUnary Q)
    (hb : Realize e ρ encUnary (fun z => (d+2)^H z))
    (hc : Realize e ρ encUnary (fun z => (d+2)^Q z)) :
    Realize e ρ encSupports (fun z => blockMap (readBlock (P z) (H z) (Q z) r (x z) ℓ)) := by
  let y (z : E) := moved (P z) (x z) ℓ
  have hy := move_realize (x := x) (P := P) ℓ hr hx
  have ha := base_realize (x := x) (P := P) r hr hx hH hQ hb hc
  have hu := base_realize (x := y) (P := P) r hr hy hH hQ hb hc
  have hv := atTarget_realize (x := x) (P := P) ℓ 6
    (fun z => baseBlock (P z) (H z) (Q z) r) hr hx hu
  simpa only [readBlock,blockMap,List.map_append] using join ha hv

theorem blocks_realize (r R : ℕ) (ℓ : Letter d)
    (hr : Realize e ρ encRaw (fun z => Problem.pack (P z)))
    (hx : Realize e ρ encDart (fun z => dart (x z)))
    (hH : Realize e ρ encUnary H) (hQ : Realize e ρ encUnary Q)
    (hb : Realize e ρ encUnary (fun z => (d+2)^H z))
    (hc : Realize e ρ encUnary (fun z => (d+2)^Q z)) :
    Realize e ρ encSupports (fun z => blockMap (allBlocks (P z) (H z) (Q z) r R (x z) ℓ)) := by
  let y (z : E) := moved (P z) (x z) ℓ
  have hy := move_realize (x := x) (P := P) ℓ hr hx
  have ha := read_realize (x := x) (P := P) r ℓ hr hx hH hQ hb hc
  have hz := single (single (readBall (P := P) (x := x) hr hx (Realize.const ρ e encUnary (R+1))))
  have hs := flatFixed (lettersQ d) (f := fun z lt => blockMap
    (atTarget (P z) (x z) ℓ 12 (fun w => readBlock (P z) (H z) (Q z) r w lt)))
    (fun lt => atTarget_realize (x := x) (P := P) ℓ 12
      (fun z w => readBlock (P z) (H z) (Q z) r w lt) hr hx
      (read_realize (x := y) (P := P) r lt hr hy hH hQ hb hc))
  simpa only [allBlocks,blockMap,List.map_append,List.map_flatMap,List.map_cons,List.map_nil]
    using join (join ha hz) (join (join (join ha hs) hz) hz)

theorem support_realize (K : MSAConsts d) (hk : BoundsK CritFPTAS.MSATab.tabQ K)
    (a : E → Visit d) (t j : E → ℕ) (x : ∀ z, Context (a z).x.n) (ℓ : Letter d)
    (ha : Realize e ρ encQuery (fun z => address (a z)))
    (hx : Realize e ρ encDart (fun z => dart (x z))) :
    Realize e ρ encSupports (fun z => support (table K (a z) (t z)) (j z) (x z) ℓ) := by
  have hd := via ha ((Params.tableDepths K).pull a)
  have hp := hd.post (ComputableInPolyTime.snd encUnary (encProd encUnary encUnary))
  have hH := hp.post (ComputableInPolyTime.fst encUnary encUnary)
  have hQ := hp.post (ComputableInPolyTime.snd encUnary encUnary)
  have hw (c : ℕ) : Realize e ρ encUnary (fun z => (d+2)^(c * Params.cutoff K (a z))) :=
    via ha ((Params.wordCount K hk (d+2) c 0).pull a)
  simp only [enum_support,actual_row]
  exact blocks_realize (n := fun z => (a z).x.n) (P := fun z => problem (a z))
    (x := x) (H := fun z => K.tp.CH * Params.cutoff K (a z))
    (Q := fun z => K.tp.CQ * Params.cutoff K (a z)) K.tp.r₁ K.tp.R ℓ (readProblem (a := a) ha) hx hH hQ (hw K.tp.CH) (hw K.tp.CQ)

#print axioms target_realize
#print axioms blocks_realize
#print axioms support_realize
end FPTASBoth.HardInput.Store.CompAlg.MixRow.EKeys
