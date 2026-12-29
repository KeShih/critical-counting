import FPTASBoth.Transfer
open Computability Turing Function Polynomial
namespace FPTASBoth.Wire
variable {α β : Type} {ea : α → List Γ'} {eb : β → List Γ'} {f : α → β}

noncomputable def cost (t r : Polynomial ℕ) : Polynomial ℕ :=
  C 4 * X + t.comp (C 3 * X) + r.comp (C 3 * X) + C 4

noncomputable def transfer
    (h : TM2ComputableInPolyTime (pack ∘ ea) (pack ∘ eb) f)
    (r : Polynomial ℕ) (hr : ∀ a, (pack (eb (f a))).length ≤ r.eval (pack (ea a)).length) :
    TM2ComputableInPolyTime ea eb f where
  tm := machine h.toTM2ComputableAux
  inputAlphabet := Equiv.refl Γ'
  outputAlphabet := Equiv.refl Γ'
  time := cost h.time r
  outputsFun a := by
    let H := h.outputsFun a
    refine ⟨⟨4 * (ea a).length + H.steps + 2 * (eb (f a)).length + 4, ?_⟩, ?_⟩
    · change go h.toTM2ComputableAux (4 * (ea a).length + H.steps + 2 * (eb (f a)).length + 4)
        (initList (machine h.toTM2ComputableAux) ((ea a).map id)) =
        some (haltList (machine h.toTM2ComputableAux) ((eb (f a)).map id))
      erw [List.map_id, List.map_id]
      exact total_run h.toTM2ComputableAux (ea a) (eb (f a)) H.steps H.evals_in_steps
    · have h₁ := H.steps_le_m
      have h₂ := hr a
      simp only [Function.comp_apply, cost, eval_add, eval_C_mul, eval_comp, eval_X,
        eval_C, length_pack] at h₁ h₂ ⊢
      omega

theorem transfer_finite
    (h : TM2ComputableInPolyTime (pack ∘ ea) (pack ∘ eb) f)
    (r : Polynomial ℕ) (hr : ∀ a, (pack (eb (f a))).length ≤ r.eval (pack (ea a)).length)
    (hfin : ∀ k, Finite (h.tm.Γ k)) :
    ∀ k, Finite ((transfer h r hr).tm.Γ k) :=
  finite h.toTM2ComputableAux hfin

end FPTASBoth.Wire

