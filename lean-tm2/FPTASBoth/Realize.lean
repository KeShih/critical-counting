import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops

/-! A machine operates on ordinary encoded data. An environment can include proofs or
dependent types which are absent from its input. Only the data selected by ρ is available
to the machine. Its time bound holds on every raw input, including those outside range ρ. -/
open Turing.MultiTapeTM
namespace FPTASBoth

variable {E D A B C : Type} {eA : A ↪ List Bool} {eB : B ↪ List Bool}
  {eC : C ↪ List Bool} {ρ : E → A}

def Realize (eA : A ↪ List Bool) (ρ : E → A) (eB : B ↪ List Bool) (f : E → B) : Prop :=
  ∃ p : A → B, ComputableInPolyTime p eA eB ∧ ∀ x, p (ρ x) = f x

namespace Realize

theorem raw (ρ : E → A) (eA : A ↪ List Bool) : Realize eA ρ eA ρ :=
  ⟨id, ComputableInPolyTime.id', fun _ => rfl⟩

theorem const (ρ : E → A) (eA : A ↪ List Bool) (eB : B ↪ List Bool) (b : B) :
    Realize eA ρ eB (fun _ => b) :=
  ⟨_, ComputableInPolyTime.const b, fun _ => rfl⟩

theorem pull {f : E → B} (h : Realize eA ρ eB f) (r : D → E) :
    Realize eA (ρ ∘ r) eB (f ∘ r) := by
  obtain ⟨p,hp,h⟩ := h
  exact ⟨p,hp,fun x => h (r x)⟩

theorem pair {f : E → B} {g : E → C} (h : Realize eA ρ eB f) (k : Realize eA ρ eC g) :
    Realize eA ρ (encProd eB eC) (fun x => (f x, g x)) := by
  obtain ⟨p,hp,h⟩ := h
  obtain ⟨q,hq,k⟩ := k
  exact ⟨_,hp.prod hq,fun x => Prod.ext (h x) (k x)⟩

theorem post {f : E → B} {g : B → C} (h : Realize eA ρ eB f)
    (hg : ComputableInPolyTime g eB eC) : Realize eA ρ eC (fun x => g (f x)) := by
  obtain ⟨p,hp,h⟩ := h
  exact ⟨_,hg.comp hp,fun x => congrArg g (h x)⟩

theorem bind {f : E → B} {g : E → C} (h : Realize eA ρ eB f)
    (hg : Realize (encProd eA eB) (fun x => (ρ x, f x)) eC g) :
    Realize eA ρ eC g := by
  obtain ⟨p,hp,h⟩ := (raw ρ eA).pair h
  obtain ⟨q,hq,k⟩ := hg
  exact ⟨_,hq.comp hp,fun x => (congrArg q (h x)).trans (k x)⟩

theorem finish {f : A → B} (h : Realize eA id eB f) :
    ComputableInPolyTime f eA eB := by
  obtain ⟨p,hp,h⟩ := h
  exact hp.of_enc_eq (fun x => congrArg eB (h x).symm)

theorem map {l : E → List B} {f : E → B → C}
    (hl : Realize eA ρ (encList eB) l)
    (hf : Realize (encProd eA eB) (fun z : {z : E × B // z.2 ∈ l z.1} => (ρ z.1.1,z.1.2))
      eC (fun z => f z.1.1 z.1.2)) :
    Realize eA ρ (encList eC) (fun x => (l x).map (f x)) := by
  obtain ⟨p,hp,h⟩ := hl
  obtain ⟨q,hq,k⟩ := hf
  refine ⟨_,ComputableInPolyTime.mapWithInput (f := fun a b => q (a,b)) hp hq, ?_⟩
  intro x
  rw [h]
  exact List.map_congr_left fun b hb => k ⟨(x,b),hb⟩

end Realize
end FPTASBoth

