import CriticalCounting.Walks.Prop31.Wire9.OneWord
import CriticalCounting.Walks.Prop31.Moment.All

/-!
# Walks Prop 3.1, lane L17 (Wire9): the calibrated recursion at a residual node (B4.1.2)

Paper (§9.1, tex 707–712):

> Set `W = e^{h(X)}(Y¹ − Y⁰)` [...] Then `−W = E_i K_i W_i` with
> `K_i = (1 − J²) b_i(y, y') e^{h(X^{live}) − h(X_i)}`.

Blueprint B4.1.2 (calibrated recursion), O7 (nodes, ordinary nodes, live-parent formula).

A node of L13's continuation is a residual set `W` (everything alive) and a dart `β`; its two
compared angles are `angO W y` and `angO (W.erase v) y` (L13 `nodeW`), its candidate children are
`chRes W β i` at the slot neighbours `slotNbO β i`.

## Main statements
* `angO_gibbs`: the hard-core recursion `Y = F(children)` at a node whose site is alive and whose
  predecessor is not.
* `cal_symbol`: the scalar calibrated recursion
  `calW((1−J)F(y), (1−J)F(y')) = −d⁻¹ Σ_i calibK(y, y', J)_i · calW(y_i, y'_i)` for `J ∈ {0,1}`.

## Deviations
None (`calibK` is L10's `K_i`; `calH = calibH` definitionally).
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CriticalCounting.Walks.Prop31.Wire9

open CriticalCounting CriticalCounting.Walks.HardCore CriticalCounting.Walks.Prop31.Lift
  CriticalCounting.Walks.Prop31.Scale CriticalCounting.Walks.Prop31.Word
  CriticalCounting.Walks.Prop31.Moment

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} (P : PortNumbering G d)

/-- The angle of a child state is `angO` of the child residual at the slot neighbour. -/
lemma stAngle_child_res (W : Finset V) (β : Dart V d) (k : Fin d) :
    PortNumbering.stAngle G (lamC d) (P.child ⟨W, β.1, β.2⟩ k) =
      angO G d (chRes P W (some β) k) (slotNbO P (some β) k) := by
  rw [child_eq P ⟨W, β.1, β.2⟩ k]
  simp only [slotNbO, slotNb, chRes, erD, erO]
  rcases P.nbr β.1 (β.2.succAbove k) with _ | c
  · rfl
  · simp only [Option.bind_some]
    split_ifs with h
    · rfl
    · simp only [PortNumbering.stAngle, angO, hcAngle, h, if_false]

/-- **The hard-core recursion at a residual node**: site alive, predecessor not alive. -/
lemma angO_gibbs (hd : 2 ≤ d) {W : Finset V} {β : Dart V d} (hy : β.1 ∈ W)
    (hpred : ∀ u, P.nbr β.1 β.2 = some u → u ∉ W) :
    angO G d W (some β.1) =
      angF (lamC d) (fun k => angO G d (chRes P W (some β) k) (slotNbO P (some β) k)) := by
  have hg : P.Good ⟨W, β.1, β.2⟩ := ⟨hy, hpred⟩
  have h := P.gibbs (lamC_pos hd).le hg
  simp only at h
  rw [angO, h]
  congr 1
  funext k
  exact stAngle_child_res P W β k

/-- `calH = calibH` (same formula). -/
lemma calH_eq (κ₀ b x₁ x₂ : ℝ) : calH κ₀ b x₁ x₂ = calibH κ₀ b x₁ x₂ := rfl

/-- **B4.1.2, scalar form**: `W = −d⁻¹ Σ_i K_i W_i` with `W = calW(Y⁰, Y¹)`,
`Y^κ = (1 − J) F(child tuple κ)`, `K_i = calibK`. -/
theorem cal_symbol (hd : 2 ≤ d) (κ₀ b : ℝ) (y y' : Fin d → ℝ) {J : ℝ} (hJ : J = 0 ∨ J = 1) :
    calW d κ₀ b ((1 - J) * angF (lamC d) y) ((1 - J) * angF (lamC d) y') =
      -∑ i, (d : ℝ)⁻¹ * calibK d κ₀ b y y' J i * calW d κ₀ b (y i) (y' i) := by
  rcases hJ with rfl | rfl
  · simp only [sub_zero, one_mul]
    have hcore := AngularLoss.RealPair.core_eq hd y y'
    unfold AngularLoss.RealPair.core AngularLoss.slotAvg AngularLoss.RealPair.diff at hcore
    unfold calW calibK lcorr
    simp only [zero_pow two_ne_zero, sub_zero, one_mul, ← calH_eq]
    rw [hcore]
    set A := calH κ₀ b (angF (lamC d) y - yStar d) (angF (lamC d) y' - yStar d)
    have e : ∀ x, (d : ℝ)⁻¹ * (AngularLoss.RealPair.secant y y' x *
        Real.exp (A - calH κ₀ b (y x - yStar d) (y' x - yStar d))) *
        (Real.exp (calH κ₀ b (y x - yStar d) (y' x - yStar d)) * (y' x - y x)) =
        Real.exp A * ((d : ℝ)⁻¹ * (AngularLoss.RealPair.secant y y' x * (y' x - y x))) := by
      intro x; rw [Real.exp_sub]; field_simp
    rw [sum_congr rfl fun x _ => e x, ← mul_sum, ← mul_sum, div_eq_inv_mul]
    ring
  · simp [calW, calibK]

end CriticalCounting.Walks.Prop31.Wire9
