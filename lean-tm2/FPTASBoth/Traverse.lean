import FPTASBoth.Run
import CriticalCounting.Walks.Cost.HCBase
import Mathlib.Data.List.GetD

/-! Access to dependent tables. Each call receives a single actual entry.
The body is implemented by one machine uniform over all indices and environments. -/

open Turing.MultiTapeTM CriticalCounting.Ising.Cost CriticalCounting.Walks.Cost

namespace FPTASBoth

variable {E A B C : Type} {α β : E → Type} {eA : A ↪ List Bool}
  {eB : B ↪ List Bool} {eC : C ↪ List Bool} {ρ : E → A}
  {src : ∀ x, α x → B} {dst : ∀ x, β x → C}

theorem Realize.read {n : E → ℕ} {g : ∀ x, Fin (n x) → B} {i : ∀ x, Fin (n x)}
    (hl : Realize eA ρ (encList eB) (fun x => List.ofFn (g x)))
    (hi : Realize eA ρ encUnary (fun x => (i x).val)) (fallback : B) :
    Realize eA ρ eB (fun x => g x (i x)) := by
  obtain ⟨p,hp,he⟩ := hl
  obtain ⟨q,hq,hv⟩ := hi
  refine ⟨_,ComputableInPolyTime.listGetDWithInput hp hq fallback,?_⟩
  intro x
  rw [he,hv,List.getD_eq_getElem _ _ (by simpa using (i x).isLt)]
  simp

namespace Run

theorem table {n : E → ℕ} {f : ∀ x, Fin (n x) → TimeM (β x)}
    (hn : Realize eA ρ encUnary n)
    (hf : Run (α := fun z : Σ x, Fin (n x) => β z.1)
      (encProd eA encUnary) (fun z => (ρ z.1,z.2.val)) eC
      (fun z => dst z.1) (fun z => f z.1 z.2)) :
    Run (α := fun x => Fin (n x) → β x) eA ρ (encList eC)
      (fun x g => List.ofFn (fun i => dst x (g i))) (fun x => tabF (f x)) := by
  obtain ⟨p,hp,he⟩ := hn
  obtain ⟨q,hq,hv⟩ := hf
  have hu := ComputableInPolyTime.fst (encProd eA encUnary) encUnary
  have hw := ComputableInPolyTime.snd (encProd eA encUnary) encUnary
  refine ⟨_,ComputableInPolyTime.listTabulate
    (g := fun a j => q ((a.1,j),a.2)) (hp.comp (ComputableInPolyTime.fst eA encUnary))
    (hq.comp ((hu.fst'.prod hw).prod hu.snd')),?_⟩
  intro x t ht
  change (List.range (p (ρ x))).map (fun j => q ((ρ x,j),t)) = _
  rw [he]
  apply List.ext_getElem
  · simp
  intro j hj hk
  have hj' : j < n x := by simpa using hj
  let i : Fin (n x) := ⟨j,hj'⟩
  have hle : (f x i).time ≤ ∑ k, (f x k).time :=
    Finset.single_le_sum (f := fun k => (f x k).time) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  change (∑ k, (f x k).time) + n x + 1 ≤ t at ht
  rw [List.getElem_map,List.getElem_range,List.getElem_ofFn]
  exact hv ⟨x,i⟩ t (by change (f x i).time ≤ t; omega)

private theorem memberCost {X : Type} {y : X} {l : List X}
    (f : X → ℕ) (h : y ∈ l) : f y ≤ (l.map f).sum := by
  induction l with
  | nil => simp at h
  | cons z l ih =>
    rw [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp h with rfl|hy
    · exact Nat.le_add_right _ _
    · exact (ih hy).trans (Nat.le_add_left _ _)

variable {l : ∀ x, List (α x)} {f : ∀ x, α x → TimeM (β x)}

theorem traverse
    (hl : Realize eA ρ (encList eB) (fun x => (l x).map (src x)))
    (hf : Run (α := fun z : Σ x, {y // y ∈ l x} => β z.1)
      (encProd eA eB) (fun z => (ρ z.1,src z.1 z.2.val)) eC
      (fun z => dst z.1) (fun z => f z.1 z.2.val)) :
    Run (α := fun x => List (β x)) eA ρ (encList eC)
      (fun x ys => ys.map (dst x)) (fun x => mapL (f x) (l x)) := by
  obtain ⟨p,hp,he⟩ := hl
  obtain ⟨q,hq,hv⟩ := hf
  have hu := ComputableInPolyTime.fst (encProd eA encUnary) eB
  have hw := ComputableInPolyTime.snd (encProd eA encUnary) eB
  refine ⟨_,ComputableInPolyTime.mapWithInput
    (f := fun a b => q ((a.1,b),a.2)) (hp.comp (ComputableInPolyTime.fst eA encUnary))
    (hq.comp ((hu.fst'.prod hw).prod hu.snd')),?_⟩
  intro x t ht
  change (p (ρ x)).map (fun b => q ((ρ x,b),t)) = (mapL (f x) (l x)).val.map (dst x)
  rw [he,mapL_val,List.map_map,List.map_map]
  apply List.map_congr_left
  intro y hy
  have hle := memberCost (fun a => (f x a).time) hy
  change (mapL (f x) (l x)).time ≤ t at ht
  rw [mapL_time] at ht
  exact hv ⟨x,⟨y,hy⟩⟩ t (hle.trans (Nat.le_of_add_right_le (Nat.le_of_add_right_le ht)))

end Run
#print axioms Run.traverse
#print axioms Run.table
#print axioms Realize.read
end FPTASBoth
