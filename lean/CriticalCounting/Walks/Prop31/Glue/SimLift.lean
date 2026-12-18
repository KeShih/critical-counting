import CriticalCounting.Walks.Prop31.Glue.Unitary
import CriticalCounting.Walks.Prop31.FC.AO

/-!
# Glue/SimLift: L8's abstract lifts as similarity lifts; L7's `LiftSetting` from weighted data

Lane L12 (glue). Paper (§6, tex 484–486):

> Use the adjoints for real symbols as `f̃⁻`, extending complex linearly. An unspecified tilde
> permits either sign. Products and analytic identities are preserved.

and B3 I-Lift: "for each sign, `f ↦ f̃` is a unital `ℂ`-algebra homomorphism … of the form
`f̃ = Φ_± M_f Φ_±⁻¹` (similarity; `Φ_- = Φ^{-*}`)". Lane L8 axiomatizes the lifts as a
`Sec8.LiftSys` on the weighted space; lane L7 states its functional calculus for `liftCLM Ψ` on
`EuclideanSpace ℂ ι`. Here:

* `pullOp_liftCLM`: lifts are conjugations, transported. `IsSimLift Λ s Ψ`: the sign-`s` lift of `Λ` is
  `pullOp (liftCLM Ψ ·)`.
* `ofSim hw Ψ`: **the `LiftSys` of one similarity** (`L true = Ψ`-lift, `L false = dualSim Ψ`-lift);
  all four fields proved (`map_mul`, `map_add`, `map_const`, `adj`).
* `isSimLift_not`: in any `LiftSys` with positive weights, if one sign is a similarity lift by `Ψ`
  then the other sign is the lift by `dualSim Ψ = (Ψ⁻¹)†` (forced by the adjoint pairing).
* `errC Λ s g = g̃ − g` (complex symbols), `err_eq_errC`, `errC_eq` (transport), `errC_not_eq`
  (the opposite-sign error of `ḡ` is the transported adjoint), `opLe_err_iff`.
* `mkSetting`: L7's `LiftSetting` built from weighted data — inputs `z_l` real, lifted inputs the
  lifts `z̃_l` of the same symbols (`w_l = z_l`), closeness `OpLe w (Λ.err s (z l)) γ` (L8's
  operator-norm form); `pullOp_setting_lift`, `pullOp_setting_err`.

## Deviations
None.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset ComplexConjugate

namespace CriticalCounting.Walks.Prop31.Glue

open Transport Sec8 FC

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {w : ι → ℝ}

local notation "E" => EuclideanSpace ℂ ι

/-- Operator-norm bound transported, without a sign condition on the bound. -/
lemma opLe_pullOp_of_norm_le (hw : ∀ a, 0 < w a) {T : E →L[ℂ] E} {β : ℝ} (h : ‖T‖ ≤ β) :
    OpLe w (pullOp w T) β := by
  intro u
  rw [nrm_pullOp hw, ← norm_toW (fun a => (hw a).le)]
  exact (T.le_opNorm _).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))

lemma star_eq_conj (g : ι → ℂ) : star g = fun a => conj (g a) := rfl

/-- **Lifts are conjugations, transported**: `pullOp (Ψ diag g Ψ⁻¹) = pullOp Ψ ∘ M_g ∘ pullOp Ψ⁻¹`. -/
lemma pullOp_liftCLM (hw : ∀ a, 0 < w a) (Ψ : E ≃L[ℂ] E) (g : ι → ℂ) :
    pullOp w (liftCLM Ψ g) =
      pullOp w (Ψ : E →L[ℂ] E) ∘ₗ mulL g ∘ₗ pullOp w (Ψ.symm : E →L[ℂ] E) := by
  have e : liftCLM Ψ g = (Ψ : E →L[ℂ] E) * diagCLM g * (Ψ.symm : E →L[ℂ] E) := rfl
  rw [e, pullOp_mul hw, pullOp_mul hw, pullOp_diagCLM hw, LinearMap.comp_assoc]

/-- The sign-`s` lift of `Λ` is conjugation by the similarity `Ψ` (in orthonormal coordinates). -/
def IsSimLift (Λ : LiftSys ι w) (s : Bool) (Ψ : E ≃L[ℂ] E) : Prop :=
  ∀ g, Λ.L s g = pullOp w (liftCLM Ψ g)

/-- **The `LiftSys` of one similarity**: plus = lift by `Ψ`, minus = lift by `dualSim Ψ`. -/
def ofSim (hw : ∀ a, 0 < w a) (Ψ : E ≃L[ℂ] E) : LiftSys ι w where
  L s g := pullOp w (liftCLM (cond s Ψ (dualSim Ψ)) g)
  map_mul s f g := by
    rw [show f * g = fun i => f i * g i from rfl, liftCLM_mul, pullOp_mul hw]
  map_add s f g := by
    rw [show f + g = fun i => f i + g i from rfl, liftCLM_add, pullOp_add]
  map_const s c := by rw [liftCLM_const, pullOp_smul, pullOp_one hw]
  adj s f u z := by
    rw [ip_pullOp_adjoint hw, adjoint_liftCLM, star_eq_conj]
    cases s
    · simp only [cond_false, Bool.not_false, cond_true]
      rw [liftCLM_dualSim_dualSim]
    · rfl

lemma isSimLift_ofSim_true (hw : ∀ a, 0 < w a) (Ψ : E ≃L[ℂ] E) :
    IsSimLift (ofSim hw Ψ) true Ψ := fun _ => rfl

lemma isSimLift_ofSim_false (hw : ∀ a, 0 < w a) (Ψ : E ≃L[ℂ] E) :
    IsSimLift (ofSim hw Ψ) false (dualSim Ψ) := fun _ => rfl

/-- **The other sign is forced**: if the sign-`s` lift is the `Ψ`-lift, the sign-`¬s` lift is the
`dualSim Ψ`-lift (from the adjoint pairing of `LiftSys` and nondegeneracy). -/
lemma isSimLift_not (hw : ∀ a, 0 < w a) {Λ : LiftSys ι w} {s : Bool} {Ψ : E ≃L[ℂ] E}
    (h : IsSimLift Λ s Ψ) : IsSimLift Λ (!s) (dualSim Ψ) := by
  intro g
  refine LinearMap.ext fun z => eq_of_ip_eq hw fun u => ?_
  have hadj := Λ.adj s (star g) u z
  rw [star_star] at hadj
  have e : (fun a => conj ((star g) a)) = g := by funext a; simp
  rw [← hadj, h, ip_pullOp_adjoint hw, adjoint_liftCLM, e]

/-! ### Lift errors -/

/-- The complex lift error `g̃^s − g`. -/
def errC (Λ : LiftSys ι w) (s : Bool) (g : ι → ℂ) : Op ι := Λ.L s g - mulL g

lemma err_eq_errC (Λ : LiftSys ι w) (s : Bool) (k : ι → ℝ) : Λ.err s k = errC Λ s (cx k) := by
  unfold LiftSys.err LiftSys.Lr errC; rw [dgL_eq_mulL]

lemma errC_eq (hw : ∀ a, 0 < w a) {Λ : LiftSys ι w} {s : Bool} {Ψ : E ≃L[ℂ] E}
    (h : IsSimLift Λ s Ψ) (g : ι → ℂ) :
    errC Λ s g = pullOp w (liftCLM Ψ g - diagCLM g) := by
  rw [errC, h, pullOp_sub, pullOp_diagCLM hw]

/-- The opposite-sign error of `ḡ` is the transported adjoint of the error of `g`. -/
lemma errC_not_eq (hw : ∀ a, 0 < w a) {Λ : LiftSys ι w} {s : Bool} {Ψ : E ≃L[ℂ] E}
    (h : IsSimLift Λ s Ψ) (g : ι → ℂ) :
    errC Λ (!s) (star g) =
      pullOp w (ContinuousLinearMap.adjoint (liftCLM Ψ g - diagCLM g)) := by
  rw [errC_eq hw (isSimLift_not hw h), adjoint_liftErr, star_eq_conj]

lemma err_eq (hw : ∀ a, 0 < w a) {Λ : LiftSys ι w} {s : Bool} {Ψ : E ≃L[ℂ] E}
    (h : IsSimLift Λ s Ψ) (k : ι → ℝ) :
    Λ.err s k = pullOp w (liftCLM Ψ (cx k) - diagCLM (cx k)) := by
  rw [err_eq_errC, errC_eq hw h]

/-- For a real symbol the opposite-sign error is the transported adjoint (I-Lift(b)). -/
lemma err_not_eq (hw : ∀ a, 0 < w a) {Λ : LiftSys ι w} {s : Bool} {Ψ : E ≃L[ℂ] E}
    (h : IsSimLift Λ s Ψ) (k : ι → ℝ) :
    Λ.err (!s) k = pullOp w (ContinuousLinearMap.adjoint (liftCLM Ψ (cx k) - diagCLM (cx k))) := by
  rw [← errC_not_eq hw h, err_eq_errC, LiftSys.star_cx]

/-- L8's operator-norm closeness `‖k̃ − k‖ ≤ γ` is L7's `‖liftCLM Ψ k − diag k‖ ≤ γ`. -/
lemma opLe_err_iff (hw : ∀ a, 0 < w a) {Λ : LiftSys ι w} {s : Bool} {Ψ : E ≃L[ℂ] E}
    (h : IsSimLift Λ s Ψ) {γ : ℝ} (hγ : 0 ≤ γ) (k : ι → ℝ) :
    OpLe w (Λ.err s k) γ ↔ ‖liftCLM Ψ (cx k) - diagCLM (cx k)‖ ≤ γ := by
  rw [err_eq hw h]; exact opLe_pullOp_iff hw hγ

/-! ### L7's setting from weighted data -/

/-- **L7's `LiftSetting` from weighted data**: real inputs `z_l` in boxes, lifted inputs = the
sign-`s` lifts of the same symbols, closeness in L8's operator-norm form. -/
def mkSetting (hw : ∀ a, 0 < w a) {Λ : LiftSys ι w} {s : Bool} {Ψ : E ≃L[ℂ] E}
    (hΨ : IsSimLift Λ s Ψ) {N : ℕ} (lo hi : Fin N → ℝ) (ρ γ : ℝ) (z : Fin N → ι → ℝ)
    (hρ : 0 < ρ) (hγ0 : 0 ≤ γ) (hγ : γ ≤ ρ / 2) (hlh : ∀ l, lo l ≤ hi l)
    (hz : ∀ l a, z l a ∈ Set.Icc (lo l) (hi l)) (hzw : ∀ l, OpLe w (Λ.err s (z l)) γ) :
    LiftSetting ι N where
  Ψ := Ψ
  lo := lo
  hi := hi
  ρ := ρ
  γ := γ
  z := z
  w := fun l a => (z l a : ℂ)
  hρ := hρ
  hγ0 := hγ0
  hγ := hγ
  hlh := hlh
  hz := hz
  hzw l := (opLe_err_iff hw hΨ hγ0 (z l)).1 (hzw l)

/-- `f(z) = fun a => f(z(a))`, the symbol of a function of the inputs. -/
def symOf {N : ℕ} (z : Fin N → ι → ℝ) (f : (Fin N → ℂ) → ℂ) : ι → ℂ :=
  fun a => f (fun l => (z l a : ℂ))

section Setting

variable {N : ℕ} (S : LiftSetting ι N)

/-- If the lifted inputs are the lifts of the inputs, `f(z̃) = liftCLM Ψ (f ∘ z)`. -/
lemma setting_lift_eq (hSw : ∀ l a, S.w l a = (S.z l a : ℂ)) (f : (Fin N → ℂ) → ℂ) :
    S.lift f = liftCLM S.Ψ (symOf S.z f) := by
  unfold LiftSetting.lift symOf
  congr 1; funext a; congr 1; funext l; exact hSw l a

lemma setting_diag_eq (f : (Fin N → ℂ) → ℂ) : S.diag f = diagCLM (symOf S.z f) := rfl

variable (hw : ∀ a, 0 < w a) {Λ : LiftSys ι w} {s : Bool}

/-- The lifted function `f(z̃)` of L7 is the sign-`s` lift of the symbol `f ∘ z`. -/
lemma pullOp_setting_lift (hΨ : IsSimLift Λ s S.Ψ) (hSw : ∀ l a, S.w l a = (S.z l a : ℂ))
    (f : (Fin N → ℂ) → ℂ) : pullOp w (S.lift f) = Λ.L s (symOf S.z f) := by
  rw [setting_lift_eq S hSw, hΨ]

include hw in
/-- `f(z̃) − f(z)` of L7 is the lift error of the symbol `f ∘ z`. -/
lemma pullOp_setting_err (hΨ : IsSimLift Λ s S.Ψ) (hSw : ∀ l a, S.w l a = (S.z l a : ℂ))
    (f : (Fin N → ℂ) → ℂ) : pullOp w (S.lift f - S.diag f) = errC Λ s (symOf S.z f) := by
  rw [setting_lift_eq S hSw, setting_diag_eq, errC_eq hw hΨ]

include hw in
/-- Its adjoint is the opposite-sign error of the conjugate symbol. -/
lemma pullOp_setting_err_adj (hΨ : IsSimLift Λ s S.Ψ) (hSw : ∀ l a, S.w l a = (S.z l a : ℂ))
    (f : (Fin N → ℂ) → ℂ) :
    pullOp w (ContinuousLinearMap.adjoint (S.lift f - S.diag f)) =
      errC Λ (!s) (star (symOf S.z f)) := by
  rw [setting_lift_eq S hSw, setting_diag_eq, errC_not_eq hw hΨ]

end Setting

lemma mkSetting_Ψ (hw : ∀ a, 0 < w a) {Λ : LiftSys ι w} {s : Bool} {Ψ : E ≃L[ℂ] E}
    (hΨ : IsSimLift Λ s Ψ) {N : ℕ} (lo hi : Fin N → ℝ) (ρ γ : ℝ) (z : Fin N → ι → ℝ)
    (hρ : 0 < ρ) (hγ0 : 0 ≤ γ) (hγ : γ ≤ ρ / 2) (hlh : ∀ l, lo l ≤ hi l)
    (hz : ∀ l a, z l a ∈ Set.Icc (lo l) (hi l)) (hzw : ∀ l, OpLe w (Λ.err s (z l)) γ) :
    (mkSetting hw hΨ lo hi ρ γ z hρ hγ0 hγ hlh hz hzw).Ψ = Ψ := rfl


end CriticalCounting.Walks.Prop31.Glue
