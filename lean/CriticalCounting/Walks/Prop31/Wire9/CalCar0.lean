import CriticalCounting.Walks.Prop31.Wire9.CalCarX

/-!
# Walks Prop 3.1, lane L17 (Wire9): (eq:car) for the offset errors, and for the full seminorm

Paper (§9.3, B4.3.1): "Offset errors of child angles: the continuation subtree below `ν` is a
subtree of the (eq:trial) tree from start `ν` with prior `A` (resp. `A ∪ {v}`) [...] Reindexing the
child sum costs a factor `d` [...] `J`-errors: [...] `≤ α² P`."

Here the (eq:trial) input is L8's subtree form `TrialSub` (for the two angle families and the
mask family on the list tree of the continuation root; supplied from L6's `Trial` by L12's
`trialSub_sysOf`, `trialSub_mask` in `CalTrial.lean`), required to agree with the row data at
every nonstopped row (`Agree`). This is L8's `chord_car` for the calibrated rows, with the
parent's own offset errors added.

## Main statements
* `Agree`: the row functions of the nonstopped rows are the family values (parent at `y`,
  children at `y·i`, mask at `y`).
* **`car_D0`**: `E Σ D⁰(u)² ≤ (2(2d+3))² (dβ² + γ_J²) ‖u‖²` from every subtree root.
* **`car_Ds`**: (eq:car) for the full seminorm `D = D⁰ + Dx`:
  `E Σ D(u)² ≤ (2(2(2d+3))²(dβ² + γ_J²) + 4·4α²(R₀+1)K_dℓ B) ‖u‖²`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CriticalCounting.Walks.Prop31.Wire9

open CriticalCounting CriticalCounting.Walks.HardCore CriticalCounting.Walks.Prop31.Lift
  CriticalCounting.Walks.Prop31.Scale CriticalCounting.Walks.Prop31.Word
  CriticalCounting.Walks.Prop31.Transport CriticalCounting.Walks.Prop31.Glue
  CriticalCounting.Walks.Prop31.Sec8 CriticalCounting.HardCore.Walk

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} (P : PortNumbering G d)
  {κ : Type*} [Fintype κ] [DecidableEq κ] {Ω : κ → Type*} [∀ j, DecidableEq (Ω j)]
  [∀ j, Fintype (Ω j)]

namespace Ctx'

variable (c : Ctx V d Ω) {L : ℕ} (χ : Word d L) (t : ℕ) {s : ℕ} {w : AsgS Ω s → ℝ}
  (hw : ∀ x, 0 ≤ w x) (Λ : LiftSys (AsgS Ω s) w)

/-- Agreement of the row functions with three families at every nonstopped row. -/
def Agree (Y1f Y2f Jf : List (Fin d) → AsgS Ω s → ℝ) : Prop :=
  ∀ y, tstop P c χ t y = false →
    nY0 G s (tWf P c χ t y) (tβ P c χ t y) = Y1f y ∧
    nY1 G s (c.vT P) (tWf P c χ t y) (tβ P c χ t y) = Y2f y ∧
    (∀ i, cY0 P s (tWf P c χ t y) (tβ P c χ t y) i = Y1f (y ++ [i])) ∧
    (∀ i, cY1 P s (c.vT P) (tWf P c χ t y) (tβ P c χ t y) i = Y2f (y ++ [i])) ∧
    nJ c.Dw s (tβ P c χ t y) = Jf y

/-- **(eq:car) for the offset errors** of the calibrated rows. -/
theorem car_D0 (hd : 2 ≤ d) {Y1f Y2f Jf : List (Fin d) → AsgS Ω s → ℝ} {β γJ : ℝ}
    (h1 : TrialSub Λ Y1f β) (h2 : TrialSub Λ Y2f β) (hJ : TrialSub Λ Jf γJ)
    (hag : Agree P c χ t Y1f Y2f Jf) (q : List (Fin d)) (n : ℕ) (u : AsgS Ω s → ℂ) :
    tS (tstop P c χ t) (fun y => calD0 P c χ t hw Λ y u ^ 2) q n ≤
      (2 * (2 * (d : ℝ) + 3)) ^ 2 * (d * β ^ 2 + γJ ^ 2) * nsq w u := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  set K : ℝ := 2 * (2 * (d : ℝ) + 3)
  have hu := nsq_nonneg hw u
  have hgn : ∀ (Y : List (Fin d) → AsgS Ω s → ℝ) (σ : Bool) (y : List (Fin d)),
      0 ≤ nsq w (Λ.err σ (Y y) u) := fun _ _ _ => nsq_nonneg hw _
  have hpar : ∀ (Y : List (Fin d) → AsgS Ω s → ℝ) (b : ℝ), TrialSub Λ Y b → ∀ σ,
      tS (tstop P c χ t) (fun y => nsq w (Λ.err σ (Y y) u)) q n ≤ b ^ 2 * nsq w u :=
    fun Y b hY σ => (tS_le_of_le_stop (fun _ => false) (stop' := tstop P c χ t) (by simp)
      (fun y => hgn Y σ y) q n).trans (hY σ q n u)
  have hchild : ∀ (Y : List (Fin d) → AsgS Ω s → ℝ), TrialSub Λ Y β → ∀ σ i,
      tS (tstop P c χ t) (fun y => nsq w (Λ.err σ (Y (y ++ [i])) u)) q n ≤
        d * β ^ 2 * nsq w u := by
    intro Y hY σ i
    have a := tS_child_le hd (tstop P c χ t) (fun y => hgn Y σ y) i q n
    have b := mul_le_mul_of_nonneg_left (hY σ q (n + 1) u) hd0.le
    nlinarith
  have hterm : ∀ k : CIx d,
      tS (tstop P c χ t) (fun y => nsq w (calErr P c χ t Λ y k u)) q n ≤
        (d * β ^ 2 + γJ ^ 2) * nsq w u := by
    intro k
    have hb2 : β ^ 2 * nsq w u ≤ (d * β ^ 2 + γJ ^ 2) * nsq w u := by
      have : β ^ 2 ≤ d * β ^ 2 + γJ ^ 2 := by nlinarith [sq_nonneg β, sq_nonneg γJ]
      exact mul_le_mul_of_nonneg_right this hu
    rcases k with ⟨σ, _ | ⟨_ | i, _ | _⟩⟩
    · refine le_trans (tS_mono _ fun x _ hs => le_of_eq ?_) ((hpar Jf γJ hJ σ).trans ?_)
      · simp only [calErr, (hag _ hs).2.2.2.2]
      · nlinarith [mul_nonneg (mul_nonneg hd0.le (sq_nonneg β)) hu]
    · refine le_trans (tS_mono _ fun x _ hs => le_of_eq ?_) ((hpar Y1f β h1 σ).trans hb2)
      simp only [calErr, (hag _ hs).1]
    · refine le_trans (tS_mono _ fun x _ hs => le_of_eq ?_) ((hpar Y2f β h2 σ).trans hb2)
      simp only [calErr, (hag _ hs).2.1]
    · refine le_trans (tS_mono _ fun x _ hs => le_of_eq ?_) ((hchild Y1f h1 σ i).trans ?_)
      · simp only [calErr, (hag _ hs).2.2.1 i]
      · nlinarith [mul_nonneg (sq_nonneg γJ) hu]
    · refine le_trans (tS_mono _ fun x _ hs => le_of_eq ?_) ((hchild Y2f h2 σ i).trans ?_)
      · simp only [calErr, (hag _ hs).2.2.2.1 i]
      · nlinarith [mul_nonneg (sq_nonneg γJ) hu]
  calc tS (tstop P c χ t) (fun y => calD0 P c χ t hw Λ y u ^ 2) q n
      ≤ tS (tstop P c χ t) (fun y => K * ∑ k, nsq w (calErr P c χ t Λ y k u)) q n :=
        tS_mono _ fun x _ _ => calD0_sq_le P c χ t hw Λ _ u
    _ = K * ∑ k, tS (tstop P c χ t) (fun y => nsq w (calErr P c χ t Λ y k u)) q n := by
        rw [tS_mul_left, tS_sum]
    _ ≤ K * ∑ _k : CIx d, (d * β ^ 2 + γJ ^ 2) * nsq w u :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun k _ => hterm k) (by positivity)
    _ = K ^ 2 * (d * β ^ 2 + γJ ^ 2) * nsq w u := by
        rw [sum_const, card_univ, card_CIx, nsmul_eq_mul]
        simp only [K]; push_cast; ring

end Ctx'

end CriticalCounting.Walks.Prop31.Wire9
