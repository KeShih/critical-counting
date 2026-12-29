import FPTASBoth.Realize

/-! Iteration with an explicit length guard on the output of every step.
For indices in the environment the guard follows from the supplied bound on states.
On all other raw inputs it keeps the computation polynomial. -/
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

namespace FPTASBoth.Realize
variable {E A S : Type} {eA : A ↪ List Bool} {eS : S ↪ List Bool}
  {ρ : E → A} {n : E → ℕ} {state : E → ℕ → S}

theorem trace
    (hn : Realize eA ρ encUnary n)
    (h₀ : Realize eA ρ eS (fun x => state x 0))
    (hnext : Realize (encProd eA eS)
      (fun z : {z : E × ℕ // z.2 < n z.1} => (ρ z.val.1, state z.val.1 z.val.2))
      eS (fun z => state z.val.1 (z.val.2+1)))
    (bound : Polynomial ℕ)
    (hs : ∀ x i, i ≤ n x → (eS (state x i)).length ≤ bound.eval (eA (ρ x)).length) :
    Realize eA ρ eS (fun x => state x (n x)) := by
  obtain ⟨count,hcount,hn⟩ := hn
  obtain ⟨init,hinit,hi⟩ := h₀
  obtain ⟨next,hstep,hnext⟩ := hnext
  let cap (a : A) := bound.eval (eA a).length + (eS (init a)).length
  have hc : ComputableInPolyTime cap eA encUnary :=
    unary_add' ((unary_eval bound).comp (encoding_length eA)) ((encoding_length eS).comp hinit)
  have hcap : PolyBounded (fun a => (eA a).length) cap := by
    simpa only [encUnary_apply,List.length_replicate] using hc.polyBounded_length
  let step (a : A) (s : S) :=
    if decide ((eS (next (a,s))).length ≤ cap a) then next (a,s) else s
  have hu : ComputableInPolyTime (fun t : A × S => step t.1 t.2) (encProd eA eS) eS :=
    ComputableInPolyTime.ite (unary_le' ((encoding_length eS).comp hstep)
      (hc.comp (ComputableInPolyTime.fst eA eS))) hstep (ComputableInPolyTime.snd eA eS)
  have hsize (a : A) (i : ℕ) : (eS ((step a)^[i] (init a))).length ≤ cap a := by
    induction i with
    | zero => exact Nat.le_add_left _ _
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      unfold step
      split
      · rename_i h
        exact of_decide_eq_true h
      · exact ih
  have hrun := iterateWith (step := step) (par := id)
    ComputableInPolyTime.id' hcount hinit hu hcap (fun a i _ => hsize a i)
  refine ⟨_,hrun,?_⟩
  intro x
  have heq (i : ℕ) (h : i ≤ n x) : (step (ρ x))^[i] (init (ρ x)) = state x i := by
    induction i with
    | zero => exact hi x
    | succ i ih =>
      rw [Function.iterate_succ_apply', ih (by omega)]
      have hq : next (ρ x, state x i) = state x (i + 1) := hnext ⟨(x,i),h⟩
      have hok : (eS (state x (i+1))).length ≤ cap (ρ x) :=
        (hs x _ h).trans (Nat.le_add_right _ _)
      simp only [step,hq,decide_eq_true hok,if_true]
  change (step (ρ x))^[count (ρ x)] (init (ρ x)) = _
  rw [hn,heq _ le_rfl]

end FPTASBoth.Realize

