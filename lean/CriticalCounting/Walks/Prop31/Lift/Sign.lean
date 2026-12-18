import CriticalCounting.Walks.Prop31.Lift.Transport

/-!
# Walks Prop 3.1, lane L6: both signs as common similarities (blueprint B2 S6.3, S6.4, S6.7)

Paper (*Critical Ising and hard-core counting by compressing walks*, §6, tex 484–486):

> Use the adjoints for real symbols as `f̃⁻`, extending complex linearly. An unspecified tilde
> permits either sign. Products and analytic identities are preserved.

Blueprint B2 S6.3 (EXPANDED): `f̃⁻ = Ψ M_f Ψ⁻¹`, `Ψ = (Φ^†)⁻¹`, equal to `(f̄̃⁺)^†`; S6.4: each sign
is a unital algebra homomorphism (conjugation by a fixed similarity); S6.7: for real `f`,
`(f̃⁺ − M_f)^† = f̃⁻ − M_f`.

## Contents (orthonormal coordinates of `Transport.lean`)

* `inner_toE`: `⟪toE w, toE v⟫ = ip ρ s w v` (`toE` is unitary from `ℋ_s`).
* `toE_liftM`: `toE (f̃⁻ u) = (liftCLM Φ̂ f̄)^† (toE u)` (S6.3(i) in operator form).
* `psiCLE : E ≃L[ℂ] E`, `Ψ̂ = (Φ̂⁻¹)^†`; `liftCLM_psiCLE`: `liftCLM Ψ̂ g = (liftCLM Φ̂ ḡ)^†`;
  `liftCLM_psiCLE_toE`: `liftCLM Ψ̂ (f ∘ val) (toE u) = toE (f̃⁻ u)` — the minus lift is L7's
  `liftCLM` by the common similarity `Ψ̂` (S6.3/S6.4, both signs in FC.0 form).
* `simE σ` and `liftCLM_simE`: one statement for both signs, `liftCLM (simE σ) (f ∘ val) (toE u)
  = toE (lift ρ α s σ f u)`; consequences `toE_lift_mul` (products preserved, S6.4),
  `toE_lift_comm` (same-sign lifts commute).
* `ip_liftM_real` (S6.7): for real `f`, `f̃⁻` is the `ℋ_s`-adjoint of `f̃⁺`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CriticalCounting.Walks.Prop31.Lift

open Asg FC ComplexConjugate

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*}
  [∀ j, DecidableEq (Ω j)] [∀ j, Fintype (Ω j)]
  {ρ : ∀ j, Ω j → ℝ} (hρ : ∀ j ω, 0 < ρ j ω) (s : ℕ)

include hρ in
/-- `toE` is unitary: `⟪toE w, toE v⟫ = ip ρ s w v`. -/
lemma inner_toE (w v : Asg Ω → ℂ) :
    inner ℂ (toE ρ s w) (toE ρ s v) = ip ρ s w v := by
  rw [PiLp.inner_apply, ip]
  rw [Finset.sum_subtype (As s) (p := fun a : Asg Ω => sz a ≤ s) (fun a => mem_As)]
  refine sum_congr rfl fun a _ => ?_
  rw [toE_apply, toE_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  have h := Real.mul_self_sqrt (wt_pos hρ a.1).le
  have : ((√(wt ρ a.1) : ℝ) : ℂ) * ((√(wt ρ a.1) : ℝ) : ℂ) = (wt ρ a.1 : ℂ) := by
    exact_mod_cast h
  rw [← this]; ring

variable {α : ℝ} (hα : 0 < α)

include hα in
/-- **S6.3(i)** in operator form: the minus lift is the adjoint of the plus lift of `f̄`. -/
theorem toE_liftM (f u : Asg Ω → ℂ) :
    toE ρ s (liftM ρ α s f u)
      = ContinuousLinearMap.adjoint (liftCLM (phiCLE hρ s hα) (fun a : AsgS Ω s => conj (f a.1)))
          (toE ρ s u) := by
  refine ext_inner_left ℂ fun x => ?_
  rw [← toE_fromE s hρ x, ContinuousLinearMap.adjoint_inner_right,
    liftCLM_phiCLE hρ s hα (fun c => conj (f c)), inner_toE hρ, inner_toE hρ, ip_liftM hρ]

/-- `Ψ̂ = (Φ̂⁻¹)^†`, the similarity of the minus sign (`Ψ = (Φ^†)⁻¹`, B2 O9). -/
def psiCLE : EuclideanSpace ℂ (AsgS Ω s) ≃L[ℂ] EuclideanSpace ℂ (AsgS Ω s) :=
  ContinuousLinearEquiv.equivOfInverse
    (ContinuousLinearMap.adjoint ((phiCLE hρ s hα).symm : _ →L[ℂ] _))
    (ContinuousLinearMap.adjoint ((phiCLE hρ s hα) : _ →L[ℂ] _))
    (fun x => ext_inner_left ℂ fun v => by
      rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right]
      simp)
    (fun x => ext_inner_left ℂ fun v => by
      rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right]
      simp)

/-- The minus lift by `Ψ̂` is the adjoint of the plus lift of the conjugate symbol. -/
theorem liftCLM_psiCLE (g : AsgS Ω s → ℂ) :
    liftCLM (psiCLE hρ s hα) g
      = ContinuousLinearMap.adjoint (liftCLM (phiCLE hρ s hα) (fun a => conj (g a))) := by
  ext1 x
  refine ext_inner_left ℂ fun v => ?_
  rw [ContinuousLinearMap.adjoint_inner_right, liftCLM_apply, liftCLM_apply]
  change inner ℂ v (ContinuousLinearMap.adjoint ((phiCLE hρ s hα).symm : _ →L[ℂ] _)
    (diagCLM g (ContinuousLinearMap.adjoint ((phiCLE hρ s hα) : _ →L[ℂ] _) x))) = _
  rw [ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.adjoint_inner_left
    (diagCLM g), adjoint_diagCLM, ContinuousLinearMap.adjoint_inner_right]
  rfl

/-- **The minus lift is L7's `liftCLM` by the common similarity `Ψ̂`** (S6.3, S6.4). -/
theorem liftCLM_psiCLE_toE (f u : Asg Ω → ℂ) :
    liftCLM (psiCLE hρ s hα) (fun a : AsgS Ω s => f a.1) (toE ρ s u)
      = toE ρ s (liftM ρ α s f u) := by
  rw [liftCLM_psiCLE, toE_liftM hρ s hα]

/-- The similarity of a sign. -/
def simE : Sgn → EuclideanSpace ℂ (AsgS Ω s) ≃L[ℂ] EuclideanSpace ℂ (AsgS Ω s)
  | .plus => phiCLE hρ s hα
  | .minus => psiCLE hρ s hα

/-- **Both signs** (S6.4): `liftCLM (simE σ) (f ∘ val) (toE u) = toE (f̃^σ u)`. -/
theorem liftCLM_simE (σ : Sgn) (f u : Asg Ω → ℂ) :
    liftCLM (simE hρ s hα σ) (fun a : AsgS Ω s => f a.1) (toE ρ s u)
      = toE ρ s (lift ρ α s σ f u) := by
  cases σ with
  | plus => exact liftCLM_phiCLE hρ s hα f u
  | minus => exact liftCLM_psiCLE_toE hρ s hα f u

include hρ hα in
/-- Products are preserved, each sign (S6.4): `(fg)~ = f̃ g̃` on `ℋ_s`. -/
theorem toE_lift_mul (σ : Sgn) (f g u : Asg Ω → ℂ) :
    toE ρ s (lift ρ α s σ (fun a => f a * g a) u)
      = toE ρ s (lift ρ α s σ f (lift ρ α s σ g u)) := by
  rw [← liftCLM_simE hρ s hα, ← liftCLM_simE hρ s hα, ← liftCLM_simE hρ s hα,
    liftCLM_mul]
  rfl

include hρ hα in
/-- Lifts of one sign commute (S6.4(a)). -/
theorem toE_lift_comm (σ : Sgn) (f g u : Asg Ω → ℂ) :
    toE ρ s (lift ρ α s σ f (lift ρ α s σ g u))
      = toE ρ s (lift ρ α s σ g (lift ρ α s σ f u)) := by
  rw [← toE_lift_mul hρ s hα, ← toE_lift_mul hρ s hα]
  congr 2; funext a; ring

omit hρ in
include hρ in
/-- **S6.7**: for a real symbol the minus lift is the `ℋ_s`-adjoint of the plus lift. -/
theorem ip_liftM_real (f : Asg Ω → ℝ) (w v : Asg Ω → ℂ) :
    ip ρ s w (liftM ρ α s (fun a => (f a : ℂ)) v) = ip ρ s (liftP α (fun a => (f a : ℂ)) w) v := by
  rw [ip_liftM hρ]
  congr 2
  funext a; exact Complex.conj_ofReal _

end CriticalCounting.Walks.Prop31.Lift
