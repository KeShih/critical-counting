import FPTASBoth.Comp.MixAccess

/-! Inputs supplied by the actual hard-core row. The count used to expand
the powers is obtained from the global magnitude estimate for etaCT.
Only rows with positive height need the covariance and output routines. -/

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open CritFPTAS (epsN MixRepT)
open CritFPTAS.MSA (MSAConsts BoundsK)
open CritFPTAS.CompC (bigX mixQ tauMix theta nSel nCov eta1 etaC fuel)
namespace FPTASBoth.HardInput.Store.CompAlg.MixRow

abbrev encInput := encProd encRow encMix
variable {d : ℕ} (K : MSAConsts d)

def input (b : Bool) (z : Row K) := (rowInput K z,mix (merged K b z))
def accuracy (z : Row K) := K.c.etaCT d (visit K z).x.n (epsN (visit K z).x.m)
def scale (z : Row K) := bigX (visit K z).x.n z.2.val (accuracy K z)
def product (b : Bool) (z : Row K) :=
  mixQ (merged K b z) (tauMix (accuracy K z) (merged K b z).len)

theorem mix_realize (b : Bool) :
    Realize encInput (input K b) encMix (fun z => mix (merged K b z)) :=
  ⟨_,ComputableInPolyTime.snd encRow encMix,fun _ => rfl⟩

theorem height_realize (b : Bool) :
    Realize encInput (input K b) encUnary (fun z => z.2.val) :=
  ⟨_,(ComputableInPolyTime.fst encRow encMix).snd',fun _ => rfl⟩

theorem accuracy_realize (b : Bool) :
    Realize encInput (input K b) encRat (accuracy K) := by
  have hq := (ComputableInPolyTime.fst encRow encMix).fst'.fst'
  exact ⟨_,(Params.argsBinary K.c d).snd'.snd'.snd'.snd'.fst'.comp hq,fun _ => rfl⟩

theorem scale_realize (hk : BoundsK CritFPTAS.MSATab.tabQ K) (b : Bool) :
    Realize encInput (input K b) encUnary (scale K) := by
  obtain ⟨p,hp,he⟩ := Params.magnitudes K hk
  have hr := ComputableInPolyTime.fst encRow encMix
  have hq := hr.fst'.fst'
  refine ⟨_,scaleFromCeil_poly (Params.nPoly.comp hq) hr.snd' (hp.snd'.snd'.comp hq),?_⟩
  intro z
  change scaleFromCeil (visit K z).x.n z.2.val (p (address (visit K z))).2.2 = _
  rw [he] <;> rfl

theorem ends_realize (b : Bool) :
    Realize encInput (input K b) encEnds
      (fun z => (LA.vec (product K b z).u,LA.vec (product K b z).v)) :=
  starts_realize (mix_realize K b) (accuracy_realize K b)

theorem width_realize (b : Bool) :
    Realize encInput (input K b) encUnary (fun z => (product K b z).r) :=
  CompAlg.width_realize (mix_realize K b)

abbrev encCutParams := encProd (encProd encRat encNat)
  (encProd (encProd encRat encUnary) (encProd encRat (encProd encNat encUnary)))

def cutParams (kc X r : ℕ) :=
  ((eta1 kc X r,nCov kc X r),
    (etaC kc X r,⌈(etaC kc X r)⁻¹⌉₊),theta kc X,nSel kc X r,fuel kc X)

theorem cutParams_poly {A : Type} {e : A ↪ List Bool} {X r : A → ℕ} (kc : ℕ)
    (hX : ComputableInPolyTime X e encUnary) (hr : ComputableInPolyTime r e encUnary) :
    ComputableInPolyTime (fun z => cutParams kc (X z) (r z)) e encCutParams :=
  ((eta1_poly kc hX hr).prod (nCov_poly kc hX hr)).prod
    (((etaC_poly kc hX hr).prod (etaC_magnitude_poly kc hX hr)).prod
      ((theta_poly kc hX).prod ((nSel_poly kc hX hr).prod (fuel_poly kc hX))))

theorem cutParams_realize (hk : BoundsK CritFPTAS.MSATab.tabQ K) (b : Bool) :
    Realize encInput (input K b) encCutParams
      (fun z => cutParams K.p.kc (scale K z) (product K b z).r) := by
  obtain ⟨f,hf,he⟩ := scale_realize K hk b
  obtain ⟨g,hg,hd⟩ := width_realize K b
  refine ⟨_,cutParams_poly K.p.kc hf hg,fun z => ?_⟩
  exact congrArg₂ (cutParams K.p.kc) (he z) (hd z)

theorem zero_eq (z : Row K) (m : MixRepT (Fin (visit K z).x.n) d) (hz : z.2.val = 0) :
    rootOutput (mix m) (accuracy K z) = mix (shrink K z m) := by
  unfold shrink
  dsimp only
  rw [hz]
  exact rootOutput_compressQS m K.p _ _ _ _

/-- Attach the complete zero-height computation to a positive-height
implementation. The same raw machine is polynomial on all inputs. -/
theorem shrink_of_positive (b : Bool)
    (h : Realize encInput
      (fun z : {z : Row K // z.2.val ≠ 0} => input K b z.val) encMix
      (fun z => mix (shrink K z.val (merged K b z.val)))) :
    Realize encInput (input K b) encMix (fun z => mix (shrink K z (merged K b z))) := by
  obtain ⟨p,hp,he⟩ := h
  obtain ⟨q,hq,hη⟩ := accuracy_realize K b
  have ht := (ComputableInPolyTime.fst encRow encMix).snd'
  have hm := ComputableInPolyTime.snd encRow encMix
  refine ⟨_,ite_decide (ht.decide_eq' (const 0)) (rootOutput_poly hm hq) hp,?_⟩
  intro z
  change (if z.2.val = 0 then rootOutput (mix (merged K b z)) (q (input K b z))
    else p (input K b z)) = _
  by_cases hz : z.2.val = 0
  · rw [if_pos hz,hη]
    exact zero_eq K z _ hz
  · rw [if_neg hz]
    exact he ⟨z,hz⟩

#print axioms accuracy_realize
#print axioms scale_realize
#print axioms ends_realize
#print axioms width_realize
#print axioms cutParams_realize
#print axioms zero_eq
#print axioms shrink_of_positive
end FPTASBoth.HardInput.Store.CompAlg.MixRow
