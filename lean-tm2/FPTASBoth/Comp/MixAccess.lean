import FPTASBoth.Comp.MixRoot
import FPTASBoth.Run

/-! Interfaces for a varying mixture and term count. The coefficient
tolerance affects the two endpoint vectors. A request for a key is
independent of that tolerance. -/

open Turing.MultiTapeTM
open CritFPTAS (MixRepT TKey)
open CritFPTAS.CompC (mixQ tauMix)
open CritFPTAS.MSARun (mixWM mixUVM fAM)

namespace FPTASBoth.HardInput.Store.CompAlg

variable {E A : Type} {e : A ↪ List Bool} {ρ : E → A}
    {d : ℕ} {n : E → ℕ} {m : ∀ z, MixRepT (Fin (n z)) d}
    {k : ∀ z, TKey (Fin (n z)) d} {η τ : E → ℚ}

theorem width_realize (hm : Realize e ρ encMix (fun z => mix (m z))) :
    Realize e ρ encUnary (fun z => ∑ i, ((m z).comp i).r) := by
  obtain ⟨p,hp,he⟩ := hm.post width_raw
  exact ⟨p,hp,fun z => (he z).trans (width_eq (m z))⟩

theorem vecs_realize (hm : Realize e ρ encMix (fun z => mix (m z)))
    (hτ : Realize e ρ encRat τ) :
    Realize e ρ encEnds (fun z => (LA.vec (mixQ (m z) (τ z)).u,LA.vec (mixQ (m z) (τ z)).v)) := by
  obtain ⟨p,hp,he⟩ := (hm.pair hτ).post vecs_raw
  exact ⟨p,hp,fun z => (he z).trans (vecs_eq (m z) (τ z))⟩

theorem core_realize (τ : E → ℚ) (hm : Realize e ρ encMix (fun z => mix (m z)))
    (hk : Realize e ρ Keys.encKey (fun z => Keys.packKey (k z))) :
    Realize e ρ encM (fun z => LA.mat ((mixQ (m z) (τ z)).A (k z))) := by
  obtain ⟨p,hp,he⟩ := (hm.pair hk).post core_raw
  exact ⟨p,hp,fun z => (he z).trans (core_eq (m z) (τ z) (k z))⟩

theorem tolerance_realize (hm : Realize e ρ encMix (fun z => mix (m z)))
    (hη : Realize e ρ encRat η) :
    Realize e ρ encRat (fun z => tauMix (η z) (m z).len) := by
  obtain ⟨p,hp,he⟩ := hm
  obtain ⟨q,hq,hf⟩ := hη
  refine ⟨_,tolerance_poly hp hq,fun z => ?_⟩
  change tolerance (p (ρ z)) (q (ρ z)) = _
  rw [he,hf,tolerance_eq]

theorem starts_realize (hm : Realize e ρ encMix (fun z => mix (m z)))
    (hη : Realize e ρ encRat η) :
    Realize e ρ encEnds (fun z =>
      (LA.vec (mixQ (m z) (tauMix (η z) (m z).len)).u,
       LA.vec (mixQ (m z) (tauMix (η z) (m z).len)).v)) :=
  vecs_realize hm (tolerance_realize hm hη)

theorem mixWM_run (hm : Realize e ρ encMix (fun z => mix (m z))) :
    Run (α := fun _ => ℕ) e ρ encUnary (fun _ => id) (fun z => mixWM (m z)) := by
  apply Run.of_value
  obtain ⟨p,hp,he⟩ := hm.post width_raw
  exact ⟨p,hp,fun z => (he z).trans (mixWM_eq (m z))⟩

theorem mixUVM_run (hm : Realize e ρ encMix (fun z => mix (m z)))
    (hτ : Realize e ρ encRat τ) :
    Run (α := fun z => (position (m z) → ℚ) × (position (m z) → ℚ)) e ρ encEnds
      (fun _ p => (LA.vec p.1,LA.vec p.2)) (fun z => mixUVM (m z) (τ z)) := by
  apply Run.of_value
  obtain ⟨p,hp,he⟩ := (hm.pair hτ).post vecs_raw
  exact ⟨p,hp,fun z => (he z).trans (mixUVM_eq (m z) (τ z))⟩

theorem fAM_run (ce : E → ℕ) (hm : Realize e ρ encMix (fun z => mix (m z)))
    (hk : Realize e ρ Keys.encKey (fun z => Keys.packKey (k z))) :
    Run (α := fun z => Matrix (position (m z)) (position (m z)) ℚ) e ρ encM (fun _ => LA.mat)
      (fun z => fAM (ce z) (m z) (k z)) := by
  apply Run.of_value
  obtain ⟨p,hp,he⟩ := (hm.pair hk).post core_raw
  exact ⟨p,hp,fun z => (he z).trans (fAM_eq (m z) (ce z) (k z))⟩

#print axioms width_realize
#print axioms vecs_realize
#print axioms core_realize
#print axioms tolerance_realize
#print axioms starts_realize
#print axioms mixWM_run
#print axioms mixUVM_run
#print axioms fAM_run

end FPTASBoth.HardInput.Store.CompAlg
