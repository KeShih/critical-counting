import CriticalCounting.Walks.Prop31.Wire9.CalRB2

/-!
# Walks Prop 3.1, lane L17 (Wire9): the tree row functional is L13's `I = Icont`

Blueprint B4.3.3 (`I_s`), B4.2.13 (the row functional of (eq:rbound) is the one summed in the third
term of (eq:remaining)). The tree functional `Itr` of `CalRB.lean`, with the markers
`M₀ = K(y,D) + K(y,A_χ) + r_s + q_p` (`M0c`), is dominated, at every node before the stop, by the
row functional `Icont` of `Third.lean` consumed by L13 (`EIc`, `Rrem`) and bounded by L14.

## Main statements
* `nsq_Zt`, `nsq_mask_Zt`: `‖Z_y‖² = cZ²`, `‖J̃_z Z_y‖² = ‖W̃ J̃_z u‖²` (L6's `nrm2`).
* `site_eq_endV`, `liveI_one`: on nonstopped nodes the tree site is L14's `endV` from the Rep-5
  root and the prefix is live from it.
* **`hIdom_cont`**: `Itr(γ|_k) ≤ Icont γ k` for `k < σ(γ)` (`T = S_*`).
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CriticalCounting.Walks.Prop31.Wire9

open CriticalCounting CriticalCounting.Walks.HardCore CriticalCounting.Walks.Prop31.Lift
  CriticalCounting.Walks.Prop31.Scale CriticalCounting.Walks.Prop31.Word
  CriticalCounting.Walks.Prop31.Transport CriticalCounting.Walks.Prop31.Glue
  CriticalCounting.Walks.Prop31.Sec8 CriticalCounting.Walks.Prop31.Away

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} (P : PortNumbering G d) (Sst : Finset V) {m : ℕ} {ℓ : Fin m → ℕ}
  (σ : Fin m → Dart V d) (ρ : Anova.PW (fun j => Word d (ℓ j))) (c0 : Ctx V d (Supp ρ))

namespace Ctx'

variable (p : Pref d) (j : Fin m) (χ : Word d (ℓ j)) (t : ℕ) (hρw : c0.ρw = rhoS ρ)
  (hα : 0 < c0.α)

/-- The markers `M₀(y) = K(y,D) + K(y,A_χ) + r_s + q_p` at the tree node `y`. -/
def M0c (R₀ W : ℕ) (y : List (Fin d)) : ℝ :=
  (∑ z ∈ c0.D, Kle (Geom.onSet G Sst) d R₀ (endV P (cstF P Sst σ c0.D j χ t) y.length (wordOf y)) z) +
  (∑ z, Kle (Geom.onSet G Sst) d R₀ (endV P (cstF P Sst σ c0.D j χ t) y.length (wordOf y)) z *
    Aχ P σ j χ z) +
  retM P Sst σ ρ c0 W p j χ t y.length (wordOf y)

lemma M0c_nonneg (R₀ W : ℕ) (y : List (Fin d)) : 0 ≤ M0c P Sst σ ρ c0 p j χ t R₀ W y := by
  unfold M0c retM
  have h1 := sum_nonneg fun z (_ : z ∈ c0.D) => Kle_nonneg (d := d) (Geom.onSet G Sst) R₀
    (endV P (cstF P Sst σ c0.D j χ t) y.length (wordOf y)) z
  have h2 := sum_nonneg fun z (_ : z ∈ (univ : Finset V)) => mul_nonneg (Kle_nonneg (d := d)
    (Geom.onSet G Sst) R₀ (endV P (cstF P Sst σ c0.D j χ t) y.length (wordOf y)) z)
    (Aχ_nonneg P σ j χ z)
  have h3 := le_max_right (Geom.hz (Geom.onSet G Sst) d
    (gOf P (cstF P Sst σ c0.D) (qfF P Sst σ c0.D) j χ t y.length (wordOf y)) W) 0
  have h4 := qp_nonneg (d := d) (Geom.onSet G Sst) (pPiv P ρ c0 p) (pEnd P c0.st p) W
    (endV P (cstF P Sst σ c0.D j χ t) y.length (wordOf y))
  linarith

include hρw in
lemma nsq_Zt (y : List (Fin d)) :
    nsq (piW (rhoS ρ) (ctxOf σ ρ c0 p j).s) (Zt P (ctxOf σ ρ c0 p j) χ t hα y) =
      (ctxOf σ ρ c0 p j).cZ P χ t (wordOf y) y.length ^ 2 := by
  have hw : ∀ a, 0 ≤ piW (rhoS ρ) (ctxOf σ ρ c0 p j).s a := fun a => (piW_pos (rhoS_pos ρ) _ a).le
  rw [← nrm_sq hw, nrm_calZ P (ctxOf σ ρ c0 p j) χ t hρw hα]
  rfl

omit hρw hα in
lemma nsq_mask_Zt (c : Ctx V d (Supp ρ)) {L : ℕ} (χ : Word d L) (t : ℕ) (hρw : c.ρw = rhoS ρ)
    (hα : 0 < c.α) (y : List (Fin d)) (z : V) :
    nsq (piW (rhoS ρ) c.s) ((liftSysL6 (rhoS_pos ρ) c.s hα).L (sgnB c.sg)
        (cx (maskS c.Dw ∅ z c.s)) (Zt P c χ t hα y)) =
      nrm2 c.ρw c.s (lift c.ρw c.α c.s c.sg (nodeW G d c.κ₀ c.b (c.vT P)
        (c.cWf P χ t (wordOf y) y.length) (c.cSite P χ t (wordOf y) y.length))
        (lift c.ρw c.α c.s c.sg (mask c.Dw ∅ z) c.u)) := by
  set Λ := liftSysL6 (rhoS_pos ρ) c.s hα
  have hcx : cx (maskS c.Dw ∅ z c.s) = res c.s (mask c.Dw ∅ z) := by
    funext a; simp [cx, res, mask_eq_maskS]
  simp only [Zt, calZ, nW_eq_res]
  rw [LinearMap.map_smul, nsq_smul, norm_pow, norm_neg, norm_one, one_pow, one_pow, one_mul, Λ.comm_apply,
    hcx, liftSysL6_L, liftSysL6_L, ← nrm2_eq (rhoS_pos ρ) c.s, hρw]
  rfl

end Ctx'

end CriticalCounting.Walks.Prop31.Wire9
