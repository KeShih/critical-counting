import CriticalCounting.Walks.Prop31.Wire9.CalBridge2

/-!
# Walks Prop 3.1, lane L17 (Wire9): (eq:rbound) on the continuation tree = L13's `ExtHyps.RB`

Paper (§9.2, tex 813–818): "Use (eq:rbound) with `a = M_t` when positive. The weight on the left is
precisely the one in `Q_t`. [...] The factor `M_t^{2−r}` cancels `a^{r−2}` on the right."

Blueprint B4.1.12 (eq:rbound, L10 `rbound`), B4.2.13, B4.3.3 (`I_s`, `Π`-bound).

## The tree row functional
`Itr y = 1[y = []] ‖Z_y‖² + c (M₀(y)‖Z_y‖² + 2 Σ_{z∈S_*} K(y_s,z) ‖J̃_z Z_y‖²)` (B4.3.3: `I_0 = ‖Z_0‖²`;
the markers `M₀ = K(y,D) + K(y,A_χ) + r_s + q_p`).

## Main statements
* `K_le`, `B_le`: `0 ≤ K_i ≤ 1 + 3√C_R`, `0 ≤ B ≤ 3` on the calibrated rows.
* `hrow_cal`: L10's per-row hypothesis `hrow` of `rbound` at every nonstopped row, from the
  markers (`hmark`, B4.3.2) and (eq:highmoment).
* **`rb_tree`**: given L4's `THyp` for the calibrated continuation tree (`cal_THyp_sys`), the
  markers, `b'² ≤ C_b S'` before the stop (`hbp`), `Itr ≤ I` before the stop (`hIdom`) and L10's
  smallness: `Q̂_t ≤ C_b·rbConst·(E_γ ‖Z_σ‖^r + M_t^{r−2} E_γ Σ_{s<σ} I_s)` with `r = 1 + 2/P₁`.
  This is L13's `ExtHyps.RB` (at `M_t > 0`).
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CriticalCounting.Walks.Prop31.Wire9

open CriticalCounting CriticalCounting.Walks.HardCore CriticalCounting.Walks.Prop31.Lift
  CriticalCounting.Walks.Prop31.Scale CriticalCounting.Walks.Prop31.Word
  CriticalCounting.Walks.Prop31.Transport CriticalCounting.Walks.Prop31.Glue
  CriticalCounting.Walks.Prop31.Sec8 CriticalCounting.Walks.Prop31.Predict
  CriticalCounting.Walks.Prop31.Moment

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} (P : PortNumbering G d)

namespace Ctx'

variable {m : ℕ} {ℓ : Fin m → ℕ} {ρ : Anova.PW (fun j => Word d (ℓ j))}
  (c : Ctx V d (Supp ρ)) {L : ℕ} (χ : Word d L) (t : ℕ) (hρw : c.ρw = rhoS ρ) (hα : 0 < c.α)
  (Sst : Finset V) (R₀ : ℕ)

/-- The rows of the continuation tree on L6's `ℋ_s`. -/
abbrev Rt' : List (Fin d) → Row d (AsgS (Supp ρ) c.s) :=
  calRow P c χ t (liftSysL6 (rhoS_pos ρ) c.s hα) (sgnB c.sg) (DsL P ρ hα c.s c χ t Sst R₀)

/-- **The tree row functional** (B4.3.3). -/
def Itr (cc : ℝ) (M0 : List (Fin d) → ℝ) (y : List (Fin d)) : ℝ :=
  (if y = [] then nsq (piW (rhoS ρ) c.s) (Zt P c χ t hα y) else 0) +
    cc * (M0 y * nsq (piW (rhoS ρ) c.s) (Zt P c χ t hα y) + 2 * ∑ z ∈ Sst,
      kW P c χ t Sst R₀ y z * nsq (piW (rhoS ρ) c.s)
        ((liftSysL6 (rhoS_pos ρ) c.s hα).L (sgnB c.sg) (cx (maskS c.Dw ∅ z c.s)) (Zt P c χ t hα y)))

lemma K_le (hd : 2 ≤ d) (hκ0 : 0 < c.κ₀) (hκ : c.κ₀ ≤ kap d) (hb : 0 < c.b) (y : List (Fin d))
    (i : Fin d) (a : AsgS (Supp ρ) c.s) :
    |(Rt' P c χ t hα Sst R₀ y).K i a| ≤ 1 + 3 * √(CR d) := by
  have hbox0 : AngularLoss.Chord.Box (fun k => cY0 P c.s (tWf P c χ t y) (tβ P c χ t y) k a) :=
    fun k => angO_box hd _ _
  have hbox1 : AngularLoss.Chord.Box
      (fun k => cY1 P c.s (c.vT P) (tWf P c χ t y) (tβ P c χ t y) k a) := fun k => angO_box hd _ _
  have : NeZero d := ⟨by omega⟩
  obtain ⟨h0, -, h2, -⟩ := realcal hd hκ0 hκ hb hbox0 hbox1 (nJ_01 c.Dw c.s _ a)
  have hB := B0sq_le_eight hd hbox0 hbox1
  have hJ1 : nJ c.Dw c.s (tβ P c χ t y) a ≤ 1 := by
    rcases nJ_01 c.Dw c.s (tβ P c χ t y) a with h | h <;> rw [h] <;> norm_num
  have hCR : 0 ≤ CR d := by unfold CR Cl2; positivity
  set K := calibK d c.κ₀ c.b (fun k => cY0 P c.s (tWf P c χ t y) (tβ P c χ t y) k a)
    (fun k => cY1 P c.s (c.vT P) (tWf P c χ t y) (tβ P c χ t y) k a) (nJ c.Dw c.s (tβ P c χ t y) a) i
  have hK0 : 0 ≤ K := h0 i
  have hsq : (1 - K) ^ 2 ≤ (3 * √(CR d)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hCR]
    have := h2 i
    nlinarith
  change |K| ≤ _
  rw [abs_of_nonneg hK0]
  have hs0 := Real.sqrt_nonneg (CR d)
  by_contra hcon
  push Not at hcon
  have h1 : 3 * √(CR d) < K - 1 := by linarith
  have h2 : (3 * √(CR d)) ^ 2 < (K - 1) ^ 2 := by
    have := mul_lt_mul'' h1 h1 (by positivity) (by positivity)
    nlinarith
  nlinarith

lemma B_le (hd : 2 ≤ d) (y : List (Fin d)) (a : AsgS (Supp ρ) c.s) :
    |(Rt' P c χ t hα Sst R₀ y).B a| ≤ 3 := by
  have hbox0 : AngularLoss.Chord.Box (fun k => cY0 P c.s (tWf P c χ t y) (tβ P c χ t y) k a) :=
    fun k => angO_box hd _ _
  have hbox1 : AngularLoss.Chord.Box
      (fun k => cY1 P c.s (c.vT P) (tWf P c χ t y) (tβ P c χ t y) k a) := fun k => angO_box hd _ _
  have hB := B0sq_le_eight hd hbox0 hbox1
  have hJ1 : nJ c.Dw c.s (tβ P c χ t y) a ≤ 1 := by
    rcases nJ_01 c.Dw c.s (tβ P c χ t y) a with h | h <;> rw [h] <;> norm_num
  change |√(_)| ≤ 3
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  rw [show (3 : ℝ) = √9 by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  exact Real.sqrt_le_sqrt (by linarith)

end Ctx'

end CriticalCounting.Walks.Prop31.Wire9
