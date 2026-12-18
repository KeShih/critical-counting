import CriticalCounting.Walks.Prop31.Away.ProbeBound
import CriticalCounting.Walks.Prop31.Transport.Hilb
import CriticalCounting.Walks.Prop31.Lift.All

/-!
# Away/PiBound: the definition of `I_s` and `‖Π Z_s‖² ⪯ I_s + D_s(Z_s)²` (B4.3.2–B4.3.3)

Lane L14 (paper §9.3, blueprint B4.3.2 (conclusion), B4.3.3, review R-B4b). Paper (§9.3):

> At `s = 0` take `I_s = ‖Z_s‖²`. Otherwise probe the two real recursions from `y` for `R_0` steps.
> [...] On the diagonal event `Π = 1`, failure has combined mass at least `4λ_0` by (eq:neutral).
> Probes reaching `v` at or before first failure cost at most `τ_0` per recursion by the stopping
> rule. On either recursion the remaining first failures have mass at most a constant times
> (eq:markers). [...] Multiply (eq:markers) by the squared coordinates of `Z_s` and sum. For the
> `J_z` term replace `J_z Z_s` by `J̃_z Z_s` using (eq:Jextra), then commute `J̃_z` to the original
> input `u`. Let `I_s` consist of the resulting charges, leaving the error in `D_s(Z_s)²`. This
> gives `‖Π Z_s‖² ⪯ I_s + D_s(Z_s)²` as required.

## Results
* `markers_of_fail` (B4.3.2, conclusion): if the two failure masses satisfy `4λ₀ ≤ f⁰ + f¹`
  (B4.2.7, on `Π = 1`) and `f^κ ≤ τ₀ + C·M` with `τ₀ ≤ λ₀/4`, then `1 ≤ (2C/λ₀) M`.
* `pi_bound` (B4.3.3, abstract, in L4's weighted `ℓ²` model `nsq w`, the model of L10's `rbound`):
  if `Π ∈ {0,1}`, the masks `J_z ∈ {0,1}`, and pointwise `Π = 1 ⇒ 1 ≤ c (M₀ + Σ_z K_z J_z)`, then
  `‖Π Z‖² ≤ c M₀ ‖Z‖² + 2c Σ_z K_z ‖JZ_z‖² + 2c Σ_z K_z ‖JZ_z − J_z Z‖²` for any vectors `JZ_z`.
* **`pi_bound_rb`**: the same in **exactly the form of L10's per-row hypothesis** `hPiI`:
  `nsq w (dg Π Z) ≤ P_Π (D² + I)` with `I = c M₀ ‖Z‖² + 2c Σ_z K_z ‖JZ_z‖² ≥ 0` and any
  `D² ≥ Σ_z K_z ‖JZ_z − J_z Z‖²` (the enlarged seminorm (eq:Jextra)), `P_Π = max(1, 2c)`.
* `pi_bound_lift` (B4.3.3 on L6's `ℋ_s`): with `Z = W̃ u`, the commuted charges
  `‖J̃_z Z‖ = ‖W̃ J̃_z u‖` (same-sign lifts commute, L6 `toE_lift_comm`), so `I_s` is the paper's
  `c (M₀ ‖Z_s‖² + 2 Σ_z K(y_s,z) ‖W̃_s J̃_z u‖²)`.

## Deviations
`P_Π = max(1, 2c)` with `c = C_9/λ₀`, `C_9 = 2(d+1)` from `probe_le` (`C_d = d + 1`).
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset
open scoped Classical

namespace CriticalCounting.Walks.Prop31.Away

open CriticalCounting.Walks.Prop31.Transport

/-- **(B4.3.2, conclusion)** Failure lower bound plus marker upper bounds give the marker
lower bound `1 ≤ (2C/λ₀) M`. -/
theorem markers_of_fail {f0 f1 lam0 tau0 C M : ℝ} (hlam : 0 < lam0)
    (hfail : 4 * lam0 ≤ f0 + f1) (htau : tau0 ≤ lam0 / 4) (h0 : f0 ≤ tau0 + C * M)
    (h1 : f1 ≤ tau0 + C * M) : 1 ≤ 2 * C / lam0 * M := by
  rw [div_mul_eq_mul_div, le_div_iff₀ hlam]
  nlinarith

section Abstract

variable {ι κ : Type*} [Fintype ι] {w : ι → ℝ}

lemma nsq_dg_le_of (hw : ∀ x, 0 ≤ w x) {a b : ι → ℝ} (hab : ∀ x, a x ^ 2 ≤ b x) (u : ι → ℂ) :
    nsq w (dg a u) ≤ ∑ x, w x * b x * ‖u x‖ ^ 2 := by
  unfold nsq dg
  refine sum_le_sum fun x _ => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hab x) (hw x)) (sq_nonneg _)

/-- **(B4.3.3, abstract)** The `Π`-bound from pointwise markers. -/
theorem pi_bound (hw : ∀ x, 0 ≤ w x) (Pi : ι → ℝ) (hPi : ∀ x, Pi x = 0 ∨ Pi x = 1)
    (Zs : Finset κ) (K : κ → ℝ) (hK : ∀ z, 0 ≤ K z) (J : κ → ι → ℝ)
    (hJ : ∀ z x, J z x = 0 ∨ J z x = 1) {c M0 : ℝ} (hc : 0 ≤ c) (hM0 : 0 ≤ M0)
    (hmark : ∀ x, Pi x = 1 → 1 ≤ c * (M0 + ∑ z ∈ Zs, K z * J z x)) (Z : ι → ℂ)
    (JZ : κ → ι → ℂ) :
    nsq w (dg Pi Z) ≤ c * M0 * nsq w Z + 2 * c * ∑ z ∈ Zs, K z * nsq w (JZ z) +
      2 * c * ∑ z ∈ Zs, K z * nsq w (JZ z - dg (J z) Z) := by
  have hJ0 : ∀ z x, 0 ≤ J z x := fun z x => by rcases hJ z x with h | h <;> rw [h] <;> norm_num
  -- pointwise: `Π² ≤ c (M₀ + Σ K J)`
  have hpt : ∀ x, Pi x ^ 2 ≤ c * M0 + c * ∑ z ∈ Zs, K z * J z x := by
    intro x
    rcases hPi x with h | h
    · rw [h]; have : 0 ≤ ∑ z ∈ Zs, K z * J z x := sum_nonneg fun z _ => mul_nonneg (hK z) (hJ0 z x)
      nlinarith
    · rw [h]; have := hmark x h; nlinarith
  refine (nsq_dg_le_of hw hpt Z).trans ?_
  have hsplit : ∑ x, w x * (c * M0 + c * ∑ z ∈ Zs, K z * J z x) * ‖Z x‖ ^ 2 =
      c * M0 * nsq w Z + c * ∑ z ∈ Zs, K z * nsq w (dg (J z) Z) := by
    have hJsq : ∀ z, nsq w (dg (J z) Z) = ∑ x, w x * J z x * ‖Z x‖ ^ 2 := by
      intro z
      unfold nsq dg
      refine sum_congr rfl fun x _ => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
      rcases hJ z x with h | h <;> rw [h] <;> ring
    have e1 : ∀ x, w x * (c * M0 + c * ∑ z ∈ Zs, K z * J z x) * ‖Z x‖ ^ 2 =
        c * M0 * (w x * ‖Z x‖ ^ 2) + ∑ z ∈ Zs, c * K z * (w x * J z x * ‖Z x‖ ^ 2) := by
      intro x
      rw [mul_sum, mul_add, add_mul, mul_sum, sum_mul]
      congr 1
      · ring
      · exact sum_congr rfl fun z _ => by ring
    calc ∑ x, w x * (c * M0 + c * ∑ z ∈ Zs, K z * J z x) * ‖Z x‖ ^ 2
        = ∑ x, (c * M0 * (w x * ‖Z x‖ ^ 2) +
            ∑ z ∈ Zs, c * K z * (w x * J z x * ‖Z x‖ ^ 2)) := sum_congr rfl fun x _ => e1 x
      _ = c * M0 * ∑ x, w x * ‖Z x‖ ^ 2 +
            ∑ z ∈ Zs, c * K z * ∑ x, w x * J z x * ‖Z x‖ ^ 2 := by
          rw [sum_add_distrib, Finset.sum_comm (s := (univ : Finset ι)) (t := Zs), ← mul_sum]
          congr 1
          exact sum_congr rfl fun z _ => (mul_sum _ _ _).symm
      _ = c * M0 * nsq w Z + c * ∑ z ∈ Zs, K z * nsq w (dg (J z) Z) := by
          congr 1
          rw [mul_sum]
          exact sum_congr rfl fun z _ => by rw [hJsq]; ring
  rw [hsplit]
  have h2 : ∀ z ∈ Zs, K z * nsq w (dg (J z) Z) ≤
      2 * (K z * nsq w (JZ z)) + 2 * (K z * nsq w (JZ z - dg (J z) Z)) := by
    intro z _
    have := nsq_sub_le hw (JZ z) (JZ z - dg (J z) Z)
    rw [sub_sub_cancel] at this
    nlinarith [hK z]
  have h3 := sum_le_sum h2
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at h3
  nlinarith

/-- **(B4.3.3) in the form of L10's `rbound` per-row hypothesis**:
`nsq w (dg Π Z) ≤ P_Π (D² + I)`, `I = c M₀ ‖Z‖² + 2c Σ_z K_z ‖JZ_z‖² ≥ 0`. -/
theorem pi_bound_rb (hw : ∀ x, 0 ≤ w x) (Pi : ι → ℝ) (hPi : ∀ x, Pi x = 0 ∨ Pi x = 1)
    (Zs : Finset κ) (K : κ → ℝ) (hK : ∀ z, 0 ≤ K z) (J : κ → ι → ℝ)
    (hJ : ∀ z x, J z x = 0 ∨ J z x = 1) {c M0 : ℝ} (hc : 0 ≤ c) (hM0 : 0 ≤ M0)
    (hmark : ∀ x, Pi x = 1 → 1 ≤ c * (M0 + ∑ z ∈ Zs, K z * J z x)) (Z : ι → ℂ)
    (JZ : κ → ι → ℂ) {D2 PPi : ℝ} (hD : ∑ z ∈ Zs, K z * nsq w (JZ z - dg (J z) Z) ≤ D2)
    (hP1 : 1 ≤ PPi) (hP2 : 2 * c ≤ PPi) :
    0 ≤ c * M0 * nsq w Z + 2 * c * ∑ z ∈ Zs, K z * nsq w (JZ z) ∧
    nsq w (dg Pi Z) ≤
      PPi * (D2 + (c * M0 * nsq w Z + 2 * c * ∑ z ∈ Zs, K z * nsq w (JZ z))) := by
  have hI : 0 ≤ c * M0 * nsq w Z + 2 * c * ∑ z ∈ Zs, K z * nsq w (JZ z) := by
    have := nsq_nonneg hw Z
    have := sum_nonneg fun z (_ : z ∈ Zs) => mul_nonneg (hK z) (nsq_nonneg hw (JZ z))
    positivity
  refine ⟨hI, ?_⟩
  have h := pi_bound hw Pi hPi Zs K hK J hJ hc hM0 hmark Z JZ
  have hE : 0 ≤ ∑ z ∈ Zs, K z * nsq w (JZ z - dg (J z) Z) :=
    sum_nonneg fun z _ => mul_nonneg (hK z) (nsq_nonneg hw _)
  nlinarith

end Abstract

section Lifted

open CriticalCounting.Walks.Prop31.Lift Asg

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Ω : ι → Type}
  [∀ j, DecidableEq (Ω j)] [∀ j, Fintype (Ω j)] {V : Type*} [DecidableEq V]

/-- The real vacancy mask `J_z(a) = 1[z ∈ U(a)]`. -/
def maskR (Dw : ∀ j, Ω j → Finset V) (z : V) : Asg Ω → ℝ :=
  fun a => if z ∈ U Dw a then 1 else 0

lemma mask_eq_maskR (Dw : ∀ j, Ω j → Finset V) (z : V) (a : Asg Ω) :
    mask Dw ∅ z a = (maskR Dw z a : ℂ) := by
  simp only [mask, priorFn, ind1, empty_union, maskR]
  split_ifs <;> simp

/-- Same-sign lifts commute in norm: `‖J̃ (W̃ u)‖ = ‖W̃ (J̃ u)‖` on `ℋ_s`. -/
lemma nrm2_lift_comm {ρ : ∀ j, Ω j → ℝ} (hρ : ∀ j ω, 0 < ρ j ω) {α : ℝ} (hα : 0 < α) (s : ℕ)
    (σ : Sgn) (f g u : Asg Ω → ℂ) :
    nrm2 ρ s (lift ρ α s σ f (lift ρ α s σ g u)) = nrm2 ρ s (lift ρ α s σ g (lift ρ α s σ f u)) := by
  rw [← norm_toE_sq s hρ, ← norm_toE_sq s hρ, toE_lift_comm hρ s hα]

/-- **(B4.3.3) on `ℋ_s`**: with `Z = W̃ u`, the `Π`-bound in the form of L10's per-row
hypothesis, with `I = c M₀ ‖Z‖² + 2c Σ_z K_z ‖W̃ J̃_z u‖²` (the charges commuted to the input). -/
theorem pi_bound_lift {ρ : ∀ j, Ω j → ℝ} (hρ : ∀ j ω, 0 < ρ j ω) {α : ℝ} (hα : 0 < α)
    (s : ℕ) (σ : Sgn) (Dw : ∀ j, Ω j → Finset V) (Pi : Asg Ω → ℝ)
    (hPi : ∀ a, Pi a = 0 ∨ Pi a = 1) (Zs : Finset V) (K : V → ℝ) (hK : ∀ z, 0 ≤ K z)
    {c M0 : ℝ} (hc : 0 ≤ c) (hM0 : 0 ≤ M0)
    (hmark : ∀ a, Pi a = 1 → 1 ≤ c * (M0 + ∑ z ∈ Zs, K z * maskR Dw z a))
    (Wf u : Asg Ω → ℂ) {D2 PPi : ℝ}
    (hD : ∑ z ∈ Zs, K z * nrm2 ρ s (fun a => lift ρ α s σ (mask Dw ∅ z) (lift ρ α s σ Wf u) a -
      mulF (mask Dw ∅ z) (lift ρ α s σ Wf u) a) ≤ D2)
    (hP1 : 1 ≤ PPi) (hP2 : 2 * c ≤ PPi) :
    0 ≤ c * M0 * nrm2 ρ s (lift ρ α s σ Wf u) +
        2 * c * ∑ z ∈ Zs, K z * nrm2 ρ s (lift ρ α s σ Wf (lift ρ α s σ (mask Dw ∅ z) u)) ∧
    nsq (wS ρ s) (dg Pi (lift ρ α s σ Wf u)) ≤ PPi * (D2 +
      (c * M0 * nrm2 ρ s (lift ρ α s σ Wf u) +
        2 * c * ∑ z ∈ Zs, K z * nrm2 ρ s (lift ρ α s σ Wf (lift ρ α s σ (mask Dw ∅ z) u)))) := by
  have hw : ∀ a, 0 ≤ wS ρ s a := fun a => by
    unfold wS; split_ifs
    · exact (wt_pos hρ a).le
    · exact le_rfl
  set Z := lift ρ α s σ Wf u
  have hJ : ∀ z a, maskR Dw z a = 0 ∨ maskR Dw z a = 1 := fun z a => by
    unfold maskR; split_ifs <;> simp
  have hJZ : ∀ z, nrm2 ρ s (lift ρ α s σ Wf (lift ρ α s σ (mask Dw ∅ z) u)) =
      nsq (wS ρ s) (lift ρ α s σ (mask Dw ∅ z) Z) := fun z => by
    rw [← nrm2_eq_nsq, nrm2_lift_comm hρ hα]
  have hErr : ∀ z, nsq (wS ρ s) (lift ρ α s σ (mask Dw ∅ z) Z - dg (maskR Dw z) Z) =
      nrm2 ρ s (fun a => lift ρ α s σ (mask Dw ∅ z) Z a - mulF (mask Dw ∅ z) Z a) := fun z => by
    rw [nrm2_eq_nsq]
    congr 1
    funext a
    simp only [_root_.Pi.sub_apply, dg, mulF, mask_eq_maskR]
  have hZ : nrm2 ρ s Z = nsq (wS ρ s) Z := nrm2_eq_nsq ρ s Z
  simp only [hJZ, hZ]
  refine pi_bound_rb hw Pi hPi Zs K hK (maskR Dw) hJ hc hM0 hmark Z
    (fun z => lift ρ α s σ (mask Dw ∅ z) Z) ?_ hP1 hP2
  simp only [hErr]
  exact hD

end Lifted

end CriticalCounting.Walks.Prop31.Away
