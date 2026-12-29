import FPTASBoth.LP.Sep
import FPTASBoth.LP.Search

/-! Connecting separation to the relaxation and bisection routines. The
same raw program serves all thresholds, degrees and numbers of layers. -/

open Turing.MultiTapeTM
open CritFPTAS (ObjRepT)
open CritFPTAS.LOPerc (Pt nH sepQ sepQM sepQM_val vmat)
namespace FPTASBoth.HardInput.Store.LP

theorem hasSeparation (d : ℕ) : HasSeparation d := by
  refine ⟨_,separate_raw,?_⟩
  intro n o t ε θ x
  exact separate_eq o t ε θ x

variable {E A : Type} {e : A ↪ List Bool} {r : E → A} {d : ℕ}
  {n t : E → ℕ} {o : ∀ a, ObjRepT (Fin (n a)) d} {ε θ : E → ℚ}
  {x : ∀ a, Pt (o a) (t a)}

theorem Sep.width_realize (ho : Realize e r encObj (fun a => obj (o a))) :
    Realize e r encUnary (fun a => nH (o a)) := by
  obtain ⟨p,hp,hp'⟩ := ho
  refine ⟨_,Sep.width_poly hp,fun a => ?_⟩
  change Sep.width (p (r a)) = _
  rw [hp',Sep.width_eq]

theorem separate_realize (ho : Realize e r encObj (fun a => obj (o a)))
    (ht : Realize e r encUnary t) (he : Realize e r encRat ε) (hq : Realize e r encRat θ)
    (hx : Realize e r encPoint (fun a => point (x a))) :
    Realize e r encCut (fun a => (sepQ (o a) (t a) (ε a) (θ a) (x a)).map point) := by
  obtain ⟨p,hp,hp'⟩ := (((ho.pair ht).pair (he.pair hq)).pair hx).post separate_raw
  exact ⟨p,hp,fun a => (hp' a).trans (separate_eq (o a) (t a) (ε a) (θ a) (x a))⟩

theorem separate_run (ho : Realize e r encObj (fun a => obj (o a)))
    (ht : Realize e r encUnary t) (he : Realize e r encRat ε) (hq : Realize e r encRat θ)
    (hx : Realize e r encPoint (fun a => point (x a))) :
    Run (α := fun a => Option (Pt (o a) (t a))) e r encCut (fun a => Option.map (point (o := o a) (t := t a)))
      (fun a => sepQM (o a) (t a) (ε a) (θ a) (fun j => vmat (o a) j) (x a)) := by
  apply Run.of_value
  obtain ⟨p,hp,hp'⟩ := separate_realize (o := o) (x := x) ho ht he hq hx
  refine ⟨p,hp,fun a => ?_⟩
  exact (hp' a).trans (congrArg (Option.map (point (o := o a) (t := t a)))
    (sepQM_val (o a) (t a) (ε a) (θ a) (x a)).2.2.2.symm)

#print axioms Sep.width_realize
#print axioms hasSeparation
#print axioms separate_realize
#print axioms separate_run
end FPTASBoth.HardInput.Store.LP

