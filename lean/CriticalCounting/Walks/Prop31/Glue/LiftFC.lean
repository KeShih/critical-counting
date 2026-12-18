import CriticalCounting.Walks.Prop31.Glue.AOW
import CriticalCounting.Walks.Prop31.Glue.LiftL6
import CriticalCounting.Walks.Prop31.Sec8.TransFC
import CriticalCounting.Walks.Prop31.Join.ConvLift

/-!
# Glue/LiftFC: discharging the functional-calculus interfaces of L8 (`LiftFC`) and L9 (`ConvBound`)

Lane L12 (glue). Paper (§7, "Checking the perturbation bounds"; §8, end):

> … by the product Cauchy formula and Neumann series on contours inside the tubes.
> Disjoint contours and (eq:trial) bound the lifted conversion factors.

Lane L8 (`Sec8/TransFC.lean`) states the functional calculus for its abstract `LiftSys` as the
cross-lane hypothesis `Sec8.LiftFC Λ` (consumer form of L7's FC.8(iii)); lane L9
(`Join/Convert.lean`) states the lifted conversion bounds as `Join.ConvBound Λ s Y¹ Y² C_r C_m`
and proves them for L7's `liftCLM Ψ` (`Join.conv_lift_bounds`). Both are discharged here for every
`LiftSys` one of whose signs is a similarity lift (`IsSimLift`), in particular for L6's lifts.

## Main statements
* `exists_sim`: if one sign is a similarity lift, so is every sign.
* `liftFC_of_sim`: `IsSimLift Λ s₀ Ψ → LiftFC Λ` (from L7's `lifted_fun_bounds` via `AOW`).
* `liftFC_liftSysL6`: `LiftFC (liftSysL6 hρ s hα)` — **L8's `LiftFC` for L6's lifts**.
* `convBound_of_sim`: from `Join.conv_lift_bounds`: there are `γ₀ > 0`, `C_r`, `C_m` such that every
  `LiftSys` with a similarity sign `s` and inputs `Y¹, Y²` in `{0} ∪ [y₀, A]` that are `γ ≤ γ₀`
  close to their lifts (L8's `OpLe` form, i.e. (eq:trial) in operator norm) satisfies
  `Join.ConvBound Λ s Y¹ Y² C_r C_m`.

## Deviations
None.
-/

noncomputable section

set_option linter.unusedSectionVars false

universe u

open Finset

namespace CriticalCounting.Walks.Prop31.Glue

open Transport Sec8 FC

/-- If one sign is a similarity lift, every sign is. -/
lemma exists_sim {ι : Type*} [Fintype ι] [DecidableEq ι] {w : ι → ℝ} (hw : ∀ a, 0 < w a)
    {Λ : LiftSys ι w} {s₀ : Bool} {Ψ : EuclideanSpace ℂ ι ≃L[ℂ] EuclideanSpace ℂ ι}
    (h : IsSimLift Λ s₀ Ψ) (s : Bool) :
    ∃ Ψ' : EuclideanSpace ℂ ι ≃L[ℂ] EuclideanSpace ℂ ι, IsSimLift Λ s Ψ' := by
  by_cases hs : s = s₀
  · subst hs; exact ⟨Ψ, h⟩
  · have e : s = !s₀ := by cases s <;> cases s₀ <;> simp_all
    subst e; exact ⟨_, isSimLift_not hw h⟩

/-- **L8's `LiftFC` for every `LiftSys` with a similarity sign.** -/
theorem liftFC_of_sim {ι : Type} [Fintype ι] [DecidableEq ι] {w : ι → ℝ} (hw : ∀ a, 0 < w a)
    {Λ : LiftSys ι w} {s₀ : Bool} {Ψ : EuclideanSpace ℂ ι ≃L[ℂ] EuclideanSpace ℂ ι}
    (h : IsSimLift Λ s₀ Ψ) : LiftFC Λ := by
  intro s N lo hi ρ γ M X κ U hρ hγ0 hγ hlh hX hzw hU hRU hκ hM
  obtain ⟨Ψs, hs⟩ := exists_sim hw h s
  have hγ2 : γ ≤ ρ / 2 := by linarith
  obtain ⟨h1, h2⟩ := lifted_fun_bounds_w hw (mkSetting hw hs lo hi ρ γ X hρ hγ0 hγ2 hlh hX hzw)
    hs (fun _ _ => rfl) hU hRU hκ hM
  exact ⟨h1, h2⟩

/-- **L8's `LiftFC` for L6's lifts** on `ℋ_s`. -/
theorem liftFC_liftSysL6 {κ : Type} [Fintype κ] [DecidableEq κ] {Ω : κ → Type}
    [∀ j, DecidableEq (Ω j)] [∀ j, Fintype (Ω j)] {ρ : ∀ j, Ω j → ℝ} (hρ : ∀ j ω, 0 < ρ j ω)
    (s : ℕ) {α : ℝ} (hα : 0 < α) : LiftFC (liftSysL6 hρ s hα) :=
  liftFC_of_sim (piW_pos hρ s) (isSimLift_plus hρ s hα)

/-- **L9's `ConvBound` for every `LiftSys` with a similarity sign** (from `Join.conv_lift_bounds`;
closeness of the inputs in L8's operator-norm form). -/
theorem convBound_of_sim {y₀ A : ℝ} (hy₀ : 0 < y₀) (hA : y₀ ≤ A) :
    ∃ γ₀ > 0, ∃ Cr Cm : ℝ, ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] {w : ι → ℝ},
      (∀ a, 0 < w a) → ∀ (Λ : LiftSys ι w) (s : Bool)
        (Ψ : EuclideanSpace ℂ ι ≃L[ℂ] EuclideanSpace ℂ ι), IsSimLift Λ s Ψ →
      ∀ (Y₁ Y₂ : ι → ℝ) (γ : ℝ), 0 ≤ γ → γ ≤ γ₀ →
      (∀ a, Join.InK y₀ (Y₁ a) ∧ Y₁ a ≤ A) → (∀ a, Join.InK y₀ (Y₂ a) ∧ Y₂ a ≤ A) →
      OpLe w (Λ.err s Y₁) γ → OpLe w (Λ.err s Y₂) γ → Join.ConvBound Λ s Y₁ Y₂ Cr Cm := by
  obtain ⟨γ₀, hγ₀, Cr, Cm, h⟩ := Join.conv_lift_bounds.{u} hy₀ hA
  refine ⟨γ₀, hγ₀, Cr, Cm, ?_⟩
  intro ι _ _ w hw Λ s Ψ hΨ Y₁ Y₂ γ hγ0 hγ h1 h2 hc1 hc2
  obtain ⟨b1, b2⟩ := h Ψ Y₁ Y₂ γ hγ h1 h2 ((opLe_err_iff hw hΨ hγ0 Y₁).1 hc1)
    ((opLe_err_iff hw hΨ hγ0 Y₂).1 hc2)
  refine ⟨?_, ?_⟩
  · unfold LiftSys.Lr; rw [hΨ]; exact opLe_pullOp_of_norm_le hw b1
  · unfold LiftSys.Lr; rw [hΨ]; exact opLe_pullOp_of_norm_le hw b2

end CriticalCounting.Walks.Prop31.Glue
