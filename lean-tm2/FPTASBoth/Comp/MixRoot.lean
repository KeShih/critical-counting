import FPTASBoth.Comp.MixParams
import CritFPTAS.MSARunN_rootValCM_val

/-! Exact tolerance and the zero-height branch of compression. The scalar
uses the grid with D = 1. The returned component has width one even if the
input direct sum is empty. -/

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open CritFPTAS (MixRepT DirectedProblem PublicTable Prec)
open CritFPTAS.KEnum (SuppEnum)
open CritFPTAS.CompC (RProd mixQ tauMix kap0 nOut compressWith compressQS)
open CritFPTAS.MSARun (rootValCM rootValCM_val_proof)

namespace FPTASBoth.HardInput.Store.CompAlg

def tolerance (m : Mix) (η : ℚ) : ℚ := tauMix η m.length
def starts (m : Mix) (η : ℚ) : Vec × Vec := vecs m (tolerance m η)

def rootVal (u v : Vec) (η : ℚ) : ℚ :=
  let h := (nOut 0 η 1 : ℚ)
  let s := (1 - kap0 0 η) * LA.dot v u
  max (-1) (min 1 ((⌊s * h⌋ : ℚ) / h))

def rootComponent (z : ℚ) : Comp := (1,[],[z],[1])
def singleton (c : Comp) : Mix := [(1,c)]

def rootOutput (m : Mix) (η : ℚ) : Mix :=
  let p := starts m η
  singleton (rootComponent (rootVal p.1 p.2 η))

section Spec
variable {n d : ℕ} (m : MixRepT (Fin n) d)

theorem tolerance_eq (η : ℚ) : tolerance (mix m) η = tauMix η m.len := by
  simp only [tolerance,mix,List.length_ofFn]

theorem starts_eq (η : ℚ) :
    starts (mix m) η =
      (LA.vec (mixQ m (tauMix η m.len)).u,LA.vec (mixQ m (tauMix η m.len)).v) := by
  rw [starts,tolerance_eq,vecs_eq]

theorem rootVal_eq (f : RProd (Fin n) d) (η : ℚ) :
    rootVal (LA.vec f.u) (LA.vec f.v) η = CritFPTAS.CompC.rootVal f η := by
  simp only [rootVal,LA.dot_eq,CritFPTAS.CompC.rootVal]

theorem rootValCM_eq (τ η : ℚ) :
    rootVal (vecs (mix m) τ).1 (vecs (mix m) τ).2 η =
      (rootValCM (mixQ m τ).u (mixQ m τ).v η).val := by
  rw [vecs_eq,rootValCM_val_proof]
  exact rootVal_eq (mixQ m τ) η

theorem singleton_eq (c : CritFPTAS.CPRepT (Fin n) d) :
    singleton (comp c) = mix (MixRepT.single 1 c) := by
  simp [singleton,mix,MixRepT.single]

theorem rootComponent_eq (z : ℚ) :
    rootComponent z =
      comp (⟨1,[],fun _ => z,fun _ => 1⟩ : CritFPTAS.CPRepT (Fin n) d) := by
  simp [rootComponent,comp]

theorem rootOutput_eq (cit : CritFPTAS.CITN.CITProc d) (kc : ℕ)
    (P : DirectedProblem (Fin n) d) (T : PublicTable (Fin n) d) (s : SuppEnum T) (η : ℚ) :
    rootOutput (mix m) η = mix (compressWith cit kc (Fin n) P T s 0 m η) := by
  simp only [rootOutput,starts_eq,rootVal_eq (mixQ m (tauMix η m.len)) η]
  rw [rootComponent_eq (n := n) (d := d),singleton_eq] <;> rfl

theorem rootOutput_compressQS (p : Prec) (P : DirectedProblem (Fin n) d)
    (T : PublicTable (Fin n) d) (s : SuppEnum T) (η : ℚ) :
    rootOutput (mix m) η = mix (compressQS p (Fin n) P T s 0 m η) :=
  rootOutput_eq m (CritFPTAS.CITN.citN p) p.kc P T s η

end Spec

section Poly
variable {X : Type} {e : X ↪ List Bool} {m : X → Mix} {η z : X → ℚ}
    {u v : X → Vec} {c : X → Comp}

theorem tolerance_poly (hm : ComputableInPolyTime m e encMix)
    (hη : ComputableInPolyTime η e encRat) :
    ComputableInPolyTime (fun x => tolerance (m x) (η x)) e encRat :=
  tauMix_poly hη (length_list' hm)

theorem starts_poly (hm : ComputableInPolyTime m e encMix)
    (hη : ComputableInPolyTime η e encRat) :
    ComputableInPolyTime (fun x => starts (m x) (η x)) e encEnds :=
  vecs_poly hm (tolerance_poly hm hη)

theorem rootVal_poly (hu : ComputableInPolyTime u e encV)
    (hv : ComputableInPolyTime v e encV) (hη : ComputableInPolyTime η e encRat) :
    ComputableInPolyTime (fun x => rootVal (u x) (v x) (η x)) e encRat := by
  have hs := rat_mul' (rat_sub' (const 1) (kap0_poly (const 0) hη)) (LA.dot_poly hv hu)
  have hN := rat_natCast.comp (nOut_poly (const 0) hη (const 1))
  have hz := rat_div' (rat_intCast.comp (rat_floor.comp (rat_mul' hs hN))) hN
  exact rat_max.comp ((const (-1 : ℚ)).prod (rat_min.comp ((const (1 : ℚ)).prod hz)))

theorem rootComponent_poly (hz : ComputableInPolyTime z e encRat) :
    ComputableInPolyTime (fun x => rootComponent (z x)) e encComp := by
  have hv := (ComputableInPolyTime.cons encRat).comp (hz.prod (const []))
  have hw : ComputableInPolyTime (fun _ : X => 1) e encUnary := const 1
  have hl : ComputableInPolyTime (fun _ : X => []) e (encList encEntry) := const []
  exact hw.prod (hl.prod (hv.prod (const [1])))

theorem singleton_poly (hc : ComputableInPolyTime c e encComp) :
    ComputableInPolyTime (fun x => singleton (c x)) e encMix :=
  (ComputableInPolyTime.cons (encProd encRat encComp)).comp
    (((const (1 : ℚ)).prod hc).prod (const []))

theorem rootOutput_poly (hm : ComputableInPolyTime m e encMix)
    (hη : ComputableInPolyTime η e encRat) :
    ComputableInPolyTime (fun x => rootOutput (m x) (η x)) e encMix := by
  have hp := starts_poly hm hη
  exact singleton_poly (rootComponent_poly (rootVal_poly hp.fst' hp.snd' hη))

end Poly

#print axioms starts_eq
#print axioms rootVal_eq
#print axioms rootValCM_eq
#print axioms rootOutput_eq
#print axioms rootOutput_compressQS
#print axioms starts_poly
#print axioms rootVal_poly
#print axioms rootOutput_poly
end FPTASBoth.HardInput.Store.CompAlg
