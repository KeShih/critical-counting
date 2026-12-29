import FPTASBoth.Phases

/-! The exact cost of input and output is 4*L + 2*R + 4 additional steps. -/
open Computability Turing Function Polynomial
namespace FPTASBoth.Wire

theorem init_eq (T : FinTM2) (x : List (T.Γ T.k₀)) :
    initList T x = (⟨some T.main, T.initialState, onlyAt T T.k₀ x⟩ : TM2.Cfg T.Γ T.Λ T.σ) := by
  unfold initList
  congr 1
  funext i
  by_cases h : i = T.k₀
  · subst i; rw [only_self, dite_eq_left rfl]; rfl
  · rw [onlyAt, update_of_ne h, dite_eq_right h]; rfl

theorem halt_eq (T : FinTM2) (x : List (T.Γ T.k₁)) :
    haltList T x = (⟨none, T.initialState, onlyAt T T.k₁ x⟩ : TM2.Cfg T.Γ T.Λ T.σ) := by
  unfold haltList
  congr 1
  funext i
  by_cases h : i = T.k₁
  · subst i; rw [only_self, dite_eq_left rfl]; rfl
  · rw [onlyAt, update_of_ne h, dite_eq_right h]; rfl

variable (b : B)

theorem only_ext (x : List Γ') :
    onlyAt (machine b) (machine b).k₀ x = cells b.tm x [] (blank b.tm) := by
  have hb : blank (machine b) = cells b.tm [] [] (blank b.tm) := by
    funext i
    change K b.tm at i
    rcases i with (i|i)
    · cases i <;> rfl
    · rfl
  unfold onlyAt
  rw [hb]
  exact update_ext b.tm [] [] x _

theorem begin_eq (x : List Γ') : initList (machine b) x = rCfg b x [] := by
  erw [init_eq (machine b) x, only_ext b x]; rfl

theorem end_eq (y : List Γ') : haltList (machine b) y = stopAll b y := by
  erw [halt_eq (machine b) y]
  have he : onlyAt (machine b) (machine b).k₁ y = cells b.tm y [] (blank b.tm) := only_ext b y
  erw [he]; rfl

theorem input_run (x : List Γ') :
    go b (4 * x.length + 2) (initList (machine b) x) =
      some (liftCfg b.tm (initList b.tm ((pack x).map b.inputAlphabet.symm))) := by
  rw [begin_eq, init_eq]
  have h := more b (read_all b x []) (send_all b ((pack x).reverse ++ []) [])
  rw [List.append_nil, List.reverse_reverse, List.append_nil, List.length_reverse, length_pack] at h
  rw [show 4 * x.length + 2 = 3 * x.length + 1 + (x.length + 1) by omega]
  exact h

theorem output_run (y : List Γ') :
    go b (2 * y.length + 2)
      (liftCfg b.tm (haltList b.tm ((pack y).map b.outputAlphabet.symm))) =
        some (haltList (machine b) y) := by
  rw [end_eq, halt_eq]
  have h := more b (decode_all b y []) (write_all b (y.reverse ++ []) [])
  rw [List.append_nil, List.reverse_reverse, List.append_nil, List.length_reverse] at h
  rw [show 2 * y.length + 2 = y.length + 1 + (y.length + 1) by omega]
  exact h

theorem total_run (x y : List Γ') (n : ℕ)
    (h : run (T := b.tm) b.tm.m n
      (initList b.tm ((pack x).map b.inputAlphabet.symm))
      = some (haltList b.tm ((pack y).map b.outputAlphabet.symm))) :
    go b (4 * x.length + n + 2 * y.length + 4)
      (initList (machine b) x) = some (haltList (machine b) y) := by
  rw [show 4 * x.length + n + 2 * y.length + 4 =
      2 * y.length + 2 + (n + (4 * x.length + 2)) by omega]
  exact more b (more b (input_run b x) (simulate b _ _ _ h)) (output_run b y)

end FPTASBoth.Wire
