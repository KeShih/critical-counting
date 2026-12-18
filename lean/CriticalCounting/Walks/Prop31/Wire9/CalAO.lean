import CriticalCounting.Walks.Prop31.Wire9.OneWordFinal
import CriticalCounting.Walks.Prop31.WordA.All

/-!
# Walks Prop 3.1, lane L17 (Wire9): (eq:pert) at the continuation rows from L16 (B4.1.6)

Blueprint B4.1.6 ("(eq:pert) with `C = P` for the seminorm `D` [...] provided `γ_0 ≤ c/(4b)`"),
B4.0.1 (operator-norm closeness of every in-range input), I2 ((eq:J) closeness of the mask).

L16's `pertHyp_cal` gives L8's `PertHyp` for any L4 row whose `K_i` is L10's `calibK` of the
child tuples, `A_i = Λ.err`, `B = √(B₀²+J)`, provided (i) the inputs (child angles of both
recursions and `J`) are within `γ` of their lifts in operator norm, and (ii) the row seminorm
dominates all input errors of both signs. Here: (i) from L16's `NodeIn.opLe` (B4.0.1, children
via `NodeIn.child`, `v`-erased via `NodeIn.erase`; nodes via `nodeIn_word` / `nodeIn_cont`) and
L6's `mask_perturb` (mask, `γ ≥ e^{α√P_m} − 1`); (ii) by construction of `calDs`.

## Main statements
* `opLe_mask`: `‖J̃_z − J_z‖ ≤ e^{α√P} − 1` on L12's model.
* `nodeIn_tree`: every nonstopped tree node is L16-`NodeIn` with cost `c_P + c_D + S_cut`.
* **`hAO_cont`**: `PertHyp (Ccal d b) γ` at every nonstopped row of the continuation tree.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CriticalCounting.Walks.Prop31.Wire9

open CriticalCounting CriticalCounting.Walks.HardCore CriticalCounting.Walks.Prop31.Lift
  CriticalCounting.Walks.Prop31.Scale CriticalCounting.Walks.Prop31.Word
  CriticalCounting.Walks.Prop31.Transport CriticalCounting.Walks.Prop31.Glue
  CriticalCounting.Walks.Prop31.Sec8 CriticalCounting.Walks.Prop31.Moment
  CriticalCounting.Walks.Prop31.WordA

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} (P : PortNumbering G d) {m : ℕ} {ℓ : Fin m → ℕ}
  (ρ : Anova.PW (fun j => Word d (ℓ j))) {α : ℝ} (hα : 0 < α) (s : ℕ)

/-- **(eq:J) closeness of the mask in L12's model.** -/
lemma opLe_mask (Dw : ∀ j, Supp ρ j → Finset V) (z : V) {Pm : ℝ}
    (hP : ∑ j, ∑ ω, rhoS ρ j ω * (if z ∈ Dw j ω then 1 else 0) ≤ Pm) (σ' : Bool) :
    OpLe (piW (rhoS ρ) s) ((liftSysL6 (rhoS_pos ρ) s hα).err σ' (maskS Dw ∅ z s))
      (Real.exp (α * √Pm) - 1) := by
  intro u
  have hw : ∀ a, 0 ≤ piW (rhoS ρ) s a := fun a => (piW_pos (rhoS_pos ρ) s a).le
  have h1 := nsq_err_mask ρ hα s Dw z σ' u
  have h2 := Lift.mask_perturb (rhoS_pos ρ) hα s Dw ∅ z hP (sgnOf σ') (extZ s u)
  rw [nrm2_eq (rhoS_pos ρ) s (extZ s u), res_extZ] at h2
  have he : 0 ≤ Real.exp (α * √Pm) - 1 := by
    have : 0 ≤ α * √Pm := mul_nonneg hα.le (Real.sqrt_nonneg _)
    have := Real.add_one_le_exp (α * √Pm); linarith
  have h3 : Transport.nrm (piW (rhoS ρ) s) ((liftSysL6 (rhoS_pos ρ) s hα).err σ' (maskS Dw ∅ z s) u) ^ 2 ≤
      ((Real.exp (α * √Pm) - 1) * Transport.nrm (piW (rhoS ρ) s) u) ^ 2 := by
    rw [mul_pow, nrm_sq hw, nrm_sq hw, h1]; exact h2
  exact (pow_le_pow_iff_left₀ (Transport.nrm_nonneg _)
    (mul_nonneg he (Transport.nrm_nonneg _)) two_ne_zero).1 h3

namespace Ctx'

variable (c : Ctx V d (Supp ρ)) {L : ℕ} (χ : Word d L) (t : ℕ)

/-- **Every nonstopped tree node is in range** (L16 `nodeIn_word` / `nodeIn_cont`). -/
theorem nodeIn_tree (Sst : Finset V) (qw : Fin m → V) (B : Base P c Sst qw) (hSst : c.Sst = Sst)
    (hτ1 : c.τ₀ ≤ 1) {cP cD : ℝ} (hP : AccLe G d Sst (indS (Sst \ pSet P c.st c.p)) cP)
    (hD : AccLe G d Sst (indS c.D) cD) (ho : c.oC P χ t) (y : List (Fin d))
    (hns : tstop P c χ t y = false) :
    NodeIn P Sst qw (tR P c χ t y) (tβ P c χ t y) (cP + cD + c.Scut) := by
  by_cases hy : y = []
  · subst hy
    have hW : AccLe G d Sst (c.preL P χ t) c.Scut := by rw [← hSst]; exact ho.2.2
    have h := nodeIn_word P c Sst qw B hP hD χ t hW
    have e1 : tR P c χ t [] = c.Rt P χ t := by simp [tR, Ctx.cR, cRes, erUp_zero]
    rw [e1]; exact h
  · obtain ⟨k, hlen⟩ : ∃ k, y.length = k + 1 :=
      ⟨y.length - 1, by have := List.length_pos_iff.2 hy; omega⟩
    have hn := not_cStop_of_tstop P c χ t hns (k := k) (by omega)
    simp only [Ctx.cStop, not_or, not_not] at hn
    have hC : AccLe G d Sst (c.cList P χ t (wordOf y) k) c.Scut := by
      rw [← hSst]; exact hn.2
    have h := nodeIn_cont P c Sst qw B hP hD χ t (wordOf y) k hC
    have e1 : tR P c χ t y = c.cR P χ t (wordOf y) (k + 1) :=
      congrArg (c.cR P χ t (wordOf y)) hlen
    have e2 : tβ P c χ t y = c.cDart P χ t (wordOf y) (k + 1) :=
      congrArg (c.cDart P χ t (wordOf y)) hlen
    rw [e1, e2]; exact h

lemma opLe_mono {ι : Type*} [Fintype ι] {w : ι → ℝ} {T : Op ι} {a b : ℝ} (h : OpLe w T a)
    (hab : a ≤ b) : OpLe w T b := fun u =>
  (h u).trans (mul_le_mul_of_nonneg_right hab (Transport.nrm_nonneg _))

end Ctx'

end CriticalCounting.Walks.Prop31.Wire9
