import FPTASBoth.Realize
import CriticalCounting.Ising.Cost.TimeM

/-! A budgeted realization has a polynomial program on the whole raw domain.
Correctness is required at every unary budget covering the specified cost.
Cost alone supplies neither a program nor the semantic representation of its result. -/

open Turing.MultiTapeTM
open CriticalCounting.Ising.Cost

namespace FPTASBoth

variable {E A B C : Type} {α β : E → Type} {eA : A ↪ List Bool}
  {eB : B ↪ List Bool} {eC : C ↪ List Bool} {ρ : E → A}

def Run (eA : A ↪ List Bool) (ρ : E → A) (eB : B ↪ List Bool)
    (repr : ∀ x, α x → B) (m : ∀ x, TimeM (α x)) : Prop :=
  ∃ p : A × ℕ → B, ComputableInPolyTime p (encProd eA encUnary) eB ∧
    ∀ x t, (m x).time ≤ t → p (ρ x,t) = repr x (m x).val

namespace Run

variable {out : ∀ x, α x → B} {res : ∀ x, β x → C} {m : ∀ x, TimeM (α x)}

theorem of_value (h : Realize eA ρ eB (fun x => out x (m x).val)) :
    Run eA ρ eB out m := by
  obtain ⟨p,hp,he⟩ := h
  exact ⟨_,hp.comp (ComputableInPolyTime.fst eA encUnary),fun x _ _ => he x⟩

theorem realize (h : Run eA ρ eB out m) {budget : E → ℕ}
    (hb : Realize eA ρ encUnary budget) (ht : ∀ x, (m x).time ≤ budget x) :
    Realize eA ρ eB (fun x => out x (m x).val) := by
  obtain ⟨p,hp,he⟩ := h
  obtain ⟨q,hq,hq'⟩ := (Realize.raw ρ eA).pair hb
  exact ⟨_,hp.comp hq,fun x => (congrArg p (hq' x)).trans (he x _ (ht x))⟩

theorem changeInput {D : Type} {eD : D ↪ List Bool} {σ : E → D}
    (h : Run eA ρ eB out m) (hi : Realize eD σ eA ρ) : Run eD σ eB out m := by
  obtain ⟨p,hp,he⟩ := h
  obtain ⟨u,hu,hw⟩ := hi
  refine ⟨_,hp.comp ((hu.comp (ComputableInPolyTime.fst eD encUnary)).prod
    (ComputableInPolyTime.snd eD encUnary)),?_⟩
  intro x t ht
  change p (u (σ x),t) = _
  rw [hw,he x t ht]

theorem bind {f : ∀ x, α x → TimeM (β x)}
    (ha : Run eA ρ eB out m)
    (hb : Run (encProd eA eB) (fun x => (ρ x, out x (m x).val)) eC res
      (fun x => f x (m x).val)) :
    Run eA ρ eC res (fun x => m x >>= f x) := by
  obtain ⟨p,hp,he⟩ := ha
  obtain ⟨q,hq,hv⟩ := hb
  refine ⟨_,hq.comp (((ComputableInPolyTime.fst eA encUnary).prod hp).prod
    (ComputableInPolyTime.snd eA encUnary)),?_⟩
  intro x t ht
  rw [TimeM.time_bind] at ht
  change q ((ρ x,p (ρ x,t)),t) = _
  rw [he x t (Nat.le_of_add_right_le ht)]
  exact hv x t (Nat.le_of_add_left_le ht)

theorem branch {test : E → Bool} {u v : ∀ x, TimeM (α x)}
    (hc : Realize eA ρ encBool test)
    (ht : Run (α := fun z : {x // test x = true} => α z.val)
      eA (fun z => ρ z.val) eB (fun z => out z.val) (fun z => u z.val))
    (hf : Run (α := fun z : {x // test x = false} => α z.val)
      eA (fun z => ρ z.val) eB (fun z => out z.val) (fun z => v z.val)) :
    Run eA ρ eB out (fun x => if test x then u x else v x) := by
  obtain ⟨p,hp,he⟩ := hc
  obtain ⟨q,hq,hv⟩ := ht
  obtain ⟨r,hr,hw⟩ := hf
  refine ⟨_,ComputableInPolyTime.ite (hp.comp (ComputableInPolyTime.fst eA encUnary)) hq hr,?_⟩
  intro x t h
  change (if p (ρ x) then q (ρ x,t) else r (ρ x,t)) = _
  rw [he]
  cases e : test x with
  | true =>
    simp only [e,if_true] at h ⊢
    exact hv ⟨x,e⟩ t h
  | false =>
    simp only [e,Bool.false_eq_true,if_false] at h ⊢
    exact hw ⟨x,e⟩ t h

end Run
end FPTASBoth
