import CriticalCounting.Walks.Prop31.Final.Defs
import CriticalCounting.Walks.Prop31.Lift.Crude

/-!
# Walks Prop 3.1, lane L18 (helper M): the crude bound of one term of (eq:one) (`hcrude`)

Paper (*Critical Ising and hard-core counting by compressing walks*, §6, tex 480 and §9.2):

> [after (eq:blocks)] crude bounds give `‖f̃‖ ≤ e^{O(L²)} ‖f‖_∞`. [...] Exceptional words may use
> the crude bound on the whole change.

Blueprint B4.2.14 (1) / I3: the integrand `‖(Ỹ^{D ∪ D_χ}_p − Ỹ^D_p) u‖²` of (eq:one) is at most
`C_cr = 4 (8(m+1))^s ‖u‖²`.

## What is proved
* `angAt_mem`: every §6 angle lies in `[0, A₀] ⊆ [0, 2]`.
* **`crude_term`**: for every outer prefix `p`, type `j` and word `χ`,
  `termOf p j χ ≤ 4 (8(m+1))^s ‖u‖²` (L6's `lift_crude` applied to the difference `Y¹ − Y⁰`,
  `|Y¹ − Y⁰| ≤ 2`, through the additivity `lift_sub` of the lift).
* **`hcrude_of`**: L17's hypothesis `hcrude` in the exact form of `oneWord_wired`.

## Deviations
None. (The lift is applied to the difference `Y¹ − Y⁰` directly, which gives the constant `4` instead
of the `16` of `nrm2(f − g) ≤ 2 nrm2 f + 2 nrm2 g`; no support condition on `χ` is needed.)
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CriticalCounting.Walks.Prop31.Final

open CriticalCounting CriticalCounting.Walks.HardCore CriticalCounting.Walks.Prop31.Lift
  CriticalCounting.Walks.Prop31.Scale CriticalCounting.Walks.Prop31.Word

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} (P : PortNumbering G d) (Sst : Finset V) {m : ℕ} {ℓ : Fin m → ℕ}
  (σ : Fin m → Dart V d) (q : Fin m → V) (ρ : Anova.PW (fun j => Word d (ℓ j)))
  (c0 : Ctx V d (Supp ρ))

/-- Every §6 angle lies in `[0, A₀]`. -/
lemma angAt_mem (hd : 2 ≤ d) (st : HState V d) (p : Pref d) (E : Finset V) :
    0 ≤ angAt P st p E ∧ angAt P st p E ≤ A0 d := by
  rw [angAt_eq]
  exact hcAngle_mem hd _ _

/-- The word laws restricted to their supports have total mass one. -/
lemma sum_rhoS_le_one (j : Fin m) : ∑ ω, rhoS ρ j ω ≤ 1 := by
  have h := sum_supp_eq (ρ.p j) (fun _ => (1 : ℝ))
  simp only [mul_one] at h
  rw [ρ.sum_one] at h
  refine le_of_eq (Eq.trans ?_ h)
  rfl

/-- **The crude bound of one term of (eq:one)** (I3, L6's `lift_crude`). -/
theorem crude_term (hd : 2 ≤ d) (hρw : c0.ρw = rhoS ρ) (hα : 0 < c0.α) (hα1 : c0.α ≤ 1)
    (p : Pref d) (j : Fin m) (χ : Word d (ℓ j)) :
    termOf P Sst σ q ρ c0 p j χ ≤ 4 * (8 * ((m : ℝ) + 1)) ^ c0.s * nrm2 c0.ρw c0.s c0.u := by
  have hρ : ∀ j ω, 0 < c0.ρw j ω := by rw [hρw]; exact rhoS_pos ρ
  have hρ1 : ∀ j, ∑ ω, c0.ρw j ω ≤ 1 := by rw [hρw]; exact sum_rhoS_le_one ρ
  set A := sysOf P Sst ℓ σ q ρ
  set F : Lift.Asg (Supp ρ) → ℂ := A.Y c0.st p (c0.D ∪ wErase P (some (σ j)) χ) - A.Y c0.st p c0.D
  have hsub : (fun a => lift c0.ρw c0.α c0.s c0.sg (A.Y c0.st p (c0.D ∪ wErase P (some (σ j)) χ))
        c0.u a - lift c0.ρw c0.α c0.s c0.sg (A.Y c0.st p c0.D) c0.u a) =
      lift c0.ρw c0.α c0.s c0.sg F c0.u := by
    rw [lift_sub]; rfl
  have hF : ∀ a, Lift.Asg.sz a ≤ c0.s → ‖F a‖ ≤ 2 := by
    intro a _
    have e : F a = ((angAt P c0.st p ((c0.D ∪ wErase P (some (σ j)) χ) ∪ Lift.Asg.U A.Dw a) -
        angAt P c0.st p (c0.D ∪ Lift.Asg.U A.Dw a) : ℝ) : ℂ) := by
      simp only [F, Pi.sub_apply, Sys.Y, priorFn, A, sysOf]
      push_cast; rfl
    rw [e, Complex.norm_real, Real.norm_eq_abs]
    have h1 := angAt_mem P hd c0.st p ((c0.D ∪ wErase P (some (σ j)) χ) ∪ Lift.Asg.U A.Dw a)
    have h2 := angAt_mem P hd c0.st p (c0.D ∪ Lift.Asg.U A.Dw a)
    have h3 := A0_lt_two hd
    rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have h := lift_crude hρ hρ1 hα hα1 c0.s c0.sg F (M := 2) (by norm_num) hF c0.u
  unfold termOf
  rw [hsub]
  refine h.trans (le_of_eq ?_)
  rw [Fintype.card_fin]
  ring

/-- **`hcrude`** of L17's `oneWord_wired` with `C_cr = 4 (8(m+1))^s ‖u‖²`. -/
theorem hcrude_of (hd : 2 ≤ d) (hρw : c0.ρw = rhoS ρ) (hα : 0 < c0.α) (hα1 : c0.α ≤ 1) :
    ∀ p j χ, ρ.p j χ ≠ 0 →
      termOf P Sst σ q ρ c0 p j χ ≤ 4 * (8 * ((m : ℝ) + 1)) ^ c0.s * nrm2 c0.ρw c0.s c0.u :=
  fun p j χ _ => crude_term P Sst σ q ρ c0 hd hρw hα hα1 p j χ

end CriticalCounting.Walks.Prop31.Final
