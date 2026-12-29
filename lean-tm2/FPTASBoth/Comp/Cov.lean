import FPTASBoth.Comp.CovInputs
import FPTASBoth.Comp.CovSetup
import FPTASBoth.Comp.CovBounds

/-! The covariance subroutine reduces to one call to CIT on the doubled
table. The matrix recurrence runs once. Its result serves all pairs of
terminal coordinates. -/

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open CritFPTAS.CITN (citN)
open CritFPTAS.MSA (MSAConsts BoundsK)
open CritFPTAS.CompC (CutQ covQ tauMix)

namespace FPTASBoth.HardInput.Store.CompAlg.MixRow

variable {d : ℕ} (K : MSAConsts d) (b : Bool)

namespace Cov

def evalCov (g : Eval.Args → Mat) (m : Mix) (u : Vec) (cs : List Cut) (k s : ℕ)
    (o : Obj) := contract (width m) o (g (prepare m u cs k s o))

theorem evalCov_eq (g : Eval.Args → Mat)
    (hg : ∀ x : Eval.Job d, g (Eval.args x) = (Eval.stage x x.t).2)
    (z : Row K) (cs : List (CutQ (product K b z).r)) (s : ℕ) (η : ℚ) :
    evalCov g (mix (merged K b z)) (LA.vec (product K b z).u) (cs.map cut)
        (Keys.trials d) s (obj (objectAt K z s η)) =
      LA.mat (covQ (citN K.p) (problem (visit K z)) (rowTable K z) (rowSupp K z)
        (product K b z) cs s η) := by
  let m := merged K b z
  let τ := tauMix (accuracy K z) m.len
  have hp : prepare (mix m) (LA.vec (product K b z).u) (cs.map cut)
      (rowTable K z).k s (obj (objectAt K z s η)) =
      Eval.args (job (product K b z) cs (rowTable K z).k s (objectAt K z s η)) :=
    prepare_eq m τ cs (rowTable K z).k s (objectAt K z s η)
  have hr : width (mix (merged K b z)) = (product K b z).r := width_mixQ m τ
  rw [evalCov,← row_trials K z,hp,hg,hr]
  exact contract_eq (product K b z) cs (rowTable K z).k s (objectAt K z s η)

theorem evalCov_poly {E : Type} {e : E ↪ List Bool}
    {g : Eval.Args → Mat} {m : E → Mix} {u : E → Vec} {cs : E → List Cut}
    {k s : E → ℕ} {o : E → Obj}
    (hg : ComputableInPolyTime g Eval.encArgs encM)
    (hm : ComputableInPolyTime m e encMix) (hu : ComputableInPolyTime u e encV)
    (hc : ComputableInPolyTime cs e encCuts) (hk : ComputableInPolyTime k e encUnary)
    (hs : ComputableInPolyTime s e encUnary) (ho : ComputableInPolyTime o e encObj) :
    ComputableInPolyTime
      (fun x => evalCov g (m x) (u x) (cs x) (k x) (s x) (o x)) e encM :=
  contract_poly (width_poly hm) ho (hg.comp (prepare_poly hm hu hc hk hs ho))

/-- Input type of an individual step of the cuts loop, allowing independent
families of earlier cuts and requested depths. -/
def stepInput (z : Row K) (cs : List (CutQ (product K b z).r)) (s : ℕ) :=
  ((input K b z,cs.map cut),s)

theorem of_object {E : Type} (z : E → Row K)
    (cs : ∀ x, List (CutQ (product K b (z x)).r)) (s : E → ℕ) (η : E → ℚ)
    (ho : Realize encCovariance (fun x => stepInput K b (z x) (cs x) (s x)) encObj
      (fun x => obj (objectAt K (z x) (s x) (η x)))) :
    Realize encCovariance (fun x => stepInput K b (z x) (cs x) (s x)) encM
      (fun x => LA.mat (covQ (citN K.p) (problem (visit K (z x))) (rowTable K (z x))
        (rowSupp K (z x)) (product K b (z x)) (cs x) (s x) (η x))) := by
  obtain ⟨v,hv,he⟩ := ho
  obtain ⟨u,hu,hu'⟩ := ends_realize K b
  obtain ⟨g,hg,hg'⟩ := Eval.realize d
  have hp := ComputableInPolyTime.fst encPrevious encUnary
  have hs := ComputableInPolyTime.snd encPrevious encUnary
  refine ⟨_,evalCov_poly hg hp.fst'.snd' (hu.fst'.comp hp.fst') hp.snd'
    (const (Keys.trials d)) hs hv,?_⟩
  intro x
  change evalCov g (mix (merged K b (z x))) (u (input K b (z x))).1 ((cs x).map cut)
    (Keys.trials d) (s x) (v (stepInput K b (z x) (cs x) (s x))) = _
  rw [hu',he]
  exact evalCov_eq K b g hg' (z x) (cs x) (s x) (η x)

end Cov

/-- Here CIT may use the entire step input. This also supports sharing a
prepared representation among all calls of the outer loop. -/
theorem covariance_of_object
    (ho : Realize encCovariance (request K b) encObj (Cov.citAnswer K b)) :
    Realize encCovariance (request K b) encM (fun p => LA.mat (covariance K b p)) :=
  Cov.of_object K b (fun p : Stage K => p.val.1)
    (fun p => cutPrefix K b p.val.1 p.val.2) (fun p => p.val.2+1)
    (fun p => Cov.eta K b p.val.1) ho

/-- The specialized interface for CIT only exposes the directed query, the
original table height, the CIT depth, its rational tolerance and the unary
inverse-tolerance ceiling. It is enough to implement the reachable calls. -/
theorem covariance_of_cit (hk : BoundsK CritFPTAS.MSATab.tabQ K)
    (hc : Realize Cov.encCitInput (Cov.citCall K b) encObj (Cov.citAnswer K b)) :
    Realize encCovariance (request K b) encM (fun p => LA.mat (covariance K b p)) := by
  obtain ⟨f,hf,hf'⟩ := Cov.citCall_realize K b hk
  obtain ⟨g,hg,hg'⟩ := hc
  exact covariance_of_object K b ⟨_,hg.comp hf,fun p => (congrArg g (hf' p)).trans (hg' p)⟩

theorem shrink_of_cit (hk : BoundsK CritFPTAS.MSATab.tabQ K)
    (hc : Realize Cov.encCitInput (Cov.citCall K b) encObj (Cov.citAnswer K b))
    (hkeys : Realize encInput (input K b) (encList Keys.encKey) (keyList K)) :
    Realize encInput (input K b) encMix (fun z => mix (shrink K z (merged K b z))) :=
  shrink_of_covariance K b hk (covariance_of_cit K b hk hc) hkeys

#print axioms Cov.evalCov_eq
#print axioms Cov.of_object
#print axioms covariance_of_object
#print axioms covariance_of_cit
#print axioms shrink_of_cit

end FPTASBoth.HardInput.Store.CompAlg.MixRow
