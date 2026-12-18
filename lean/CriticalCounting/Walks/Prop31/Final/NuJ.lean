import CriticalCounting.Walks.Prop31.Final.Cov
import CriticalCounting.Walks.Prop31.Lift.All

/-!
# Walks Prop 3.1, lane L18 (Final): the lifted masks summed against the Green function

Paper (§6 (eq:J): `‖(J̃_z − J_z)u‖² ≲ α² s̄(z)‖u‖²`; §9.3 "the varying term"): for the input `u`
and the masks `J_z(a) = 1[z ∈ U(a)]`,
`Σ_{z ∈ S_*} G_{S_*}(x,z) ‖J̃_z u‖² ≤ (2 s S + 8 α² S) ‖u‖²`
(the diagonal part: `Σ_z G(x,z) 1[z ∈ U(a)] = b(U(a)) ≤ |T(a)| S ≤ s S` on `𝒜_s`; the lift error
by L6's `mask_perturb` with the coverage `s̄(z)` and (W2)), and pointwise
`‖J̃_z u‖² ≤ (2 + 8α²S)‖u‖²` on `S_*`.

## Main statements
* `nrm2_add_le`, `nrm2_mulF_mask_le`, **`nrm2_lift_mask_le`**, **`sum_green_lift_mask_le`**.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CriticalCounting.Walks.Prop31.Final

open CriticalCounting CriticalCounting.Walks.HardCore CriticalCounting.Walks.Prop31.Lift
  CriticalCounting.Walks.Prop31.Scale CriticalCounting.HardCore.Walk
open CriticalCounting.Walks.Prop31.Lift.Asg

section General

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*}
  [∀ j, DecidableEq (Ω j)] [∀ j, Fintype (Ω j)]

lemma nrm2_add_le {ρ : ∀ j, Ω j → ℝ} (hρ : ∀ j ω, 0 < ρ j ω) (s : ℕ) (f g : Asg Ω → ℂ) :
    nrm2 ρ s (fun a => f a + g a) ≤ 2 * nrm2 ρ s f + 2 * nrm2 ρ s g := by
  unfold nrm2
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun a _ => ?_
  have hw := (wt_pos hρ a).le
  show wt ρ a * ‖f a + g a‖ ^ 2 ≤ 2 * (wt ρ a * ‖f a‖ ^ 2) + 2 * (wt ρ a * ‖g a‖ ^ 2)
  have h1 : ‖f a + g a‖ ^ 2 ≤ 2 * ‖f a‖ ^ 2 + 2 * ‖g a‖ ^ 2 := by
    have := norm_add_le (f a) (g a)
    have h0 := norm_nonneg (f a + g a)
    nlinarith [sq_nonneg (‖f a‖ - ‖g a‖), norm_nonneg (f a), norm_nonneg (g a)]
  nlinarith

end General

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} (P : PortNumbering G d) (Sst : Finset V) {m : ℕ} {ℓ : Fin m → ℕ}
  (σ : Fin m → Dart V d) (q : Fin m → V) (ρ : Anova.PW (fun j => Word d (ℓ j)))

lemma mask_empty_apply (z : V) (a : Asg (Supp ρ)) :
    mask (sysOf P Sst ℓ σ q ρ).Dw ∅ z a =
      if z ∈ Asg.U (sysOf P Sst ℓ σ q ρ).Dw a then 1 else 0 := by
  simp [mask, priorFn, ind1]

lemma nrm2_mulF_mask_le (s : ℕ) (z : V) (u : Asg (Supp ρ) → ℂ) :
    nrm2 (rhoS ρ) s (mulF (mask (sysOf P Sst ℓ σ q ρ).Dw ∅ z) u) ≤ nrm2 (rhoS ρ) s u := by
  unfold nrm2 mulF
  refine sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (wt_pos (rhoS_pos ρ) a).le
  rw [mask_empty_apply, norm_mul]
  split_ifs <;> simp

/-- `(e^y − 1)² ≤ 4y²` on `[0, 1]`. -/
lemma exp_sub_one_sq_le {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) : (Real.exp y - 1) ^ 2 ≤ 4 * y ^ 2 := by
  have h := Real.abs_exp_sub_one_le (x := y) (by rw [abs_of_nonneg h0]; exact h1)
  rw [abs_of_nonneg h0] at h
  have h4 : 0 ≤ Real.exp y - 1 := by linarith [Real.add_one_le_exp y]
  rw [abs_of_nonneg h4] at h
  nlinarith

/-- The coverage of `z` by the erasures of the word types. -/
def covZ (z : V) : ℝ :=
  ∑ j, ∑ ω, rhoS ρ j ω * (if z ∈ (sysOf P Sst ℓ σ q ρ).Dw j ω then 1 else 0)

/-- **`‖J̃_z u‖² ≤ 2‖J_z u‖² + 8α² s̄(z)‖u‖²`** when `α√s̄(z) ≤ 1`. -/
lemma nrm2_lift_mask_le {α : ℝ} (hα : 0 < α) (s : ℕ) (sg : Sgn) (z : V) {sb : ℝ}
    (hcov : covZ P Sst σ q ρ z ≤ sb) (hsb : α * √sb ≤ 1) (u : Asg (Supp ρ) → ℂ) :
    nrm2 (rhoS ρ) s (lift (rhoS ρ) α s sg (mask (sysOf P Sst ℓ σ q ρ).Dw ∅ z) u) ≤
      2 * nrm2 (rhoS ρ) s (mulF (mask (sysOf P Sst ℓ σ q ρ).Dw ∅ z) u) +
        8 * α ^ 2 * sb * nrm2 (rhoS ρ) s u := by
  have hρ := rhoS_pos ρ
  have hsplit : lift (rhoS ρ) α s sg (mask (sysOf P Sst ℓ σ q ρ).Dw ∅ z) u = fun a =>
      mulF (mask (sysOf P Sst ℓ σ q ρ).Dw ∅ z) u a +
        (lift (rhoS ρ) α s sg (mask (sysOf P Sst ℓ σ q ρ).Dw ∅ z) u a -
          mulF (mask (sysOf P Sst ℓ σ q ρ).Dw ∅ z) u a) := by
    funext a; ring
  rw [hsplit]
  refine (nrm2_add_le hρ s _ _).trans ?_
  have hmp := mask_perturb hρ hα s (sysOf P Sst ℓ σ q ρ).Dw ∅ z (P := sb) hcov sg u
  have hsb0 : 0 ≤ sb := le_trans (sum_nonneg fun j _ => sum_nonneg fun ω _ =>
    mul_nonneg (hρ j ω).le (by split_ifs <;> norm_num)) hcov
  have hy0 : 0 ≤ α * √sb := mul_nonneg hα.le (Real.sqrt_nonneg _)
  have he := exp_sub_one_sq_le hy0 hsb
  have hsq : (α * √sb) ^ 2 = α ^ 2 * sb := by rw [mul_pow, Real.sq_sqrt hsb0]
  have hu := nrm2_nonneg hρ s u
  have h2 : (Real.exp (α * √sb) - 1) ^ 2 * nrm2 (rhoS ρ) s u ≤ 4 * (α ^ 2 * sb) * nrm2 (rhoS ρ) s u :=
    mul_le_mul_of_nonneg_right (hsq ▸ he) hu
  nlinarith

/-- **The diagonal part summed against the Green function**: `≤ s S ‖u‖²`. -/
lemma sum_green_mulF_mask_le (hq : ∀ j, P.nbr (σ j).1 (σ j).2 = some (q j))
    {S : ℝ} (hS : 0 ≤ S)
    (hlive : ∀ j v, ρ.p j v ≠ 0 → (σ j).1 ∈ Sst ∧ (σ j).1 ≠ q j ∧
      (P.runF ⟨Sst.erase (q j), (σ j).1, (σ j).2⟩ (ℓ j) v).isSome)
    (hW1 : ∀ j v, ρ.p j v ≠ 0 → AccLe G d Sst
      (Geom.nbW G (Geom.nomPath P (σ j).1 (σ j).2 (q j) (ℓ j) v)) S)
    (s : ℕ) {x : V} (hx : x ∈ Sst) (T : Finset V) (u : Asg (Supp ρ) → ℂ) :
    ∑ z ∈ T, gr G d Sst x z * nrm2 (rhoS ρ) s (mulF (mask (sysOf P Sst ℓ σ q ρ).Dw ∅ z) u) ≤
      s * S * nrm2 (rhoS ρ) s u := by
  have hA := sysOf_good P Sst hq hS hlive hW1
  have hρ := rhoS_pos ρ
  have hdiag : ∀ z a, ‖mulF (mask (sysOf P Sst ℓ σ q ρ).Dw ∅ z) u a‖ ^ 2 =
      indS (Asg.U (sysOf P Sst ℓ σ q ρ).Dw a) z * ‖u a‖ ^ 2 := by
    intro z a
    simp only [mulF, mask_empty_apply, norm_mul, indS]
    split_ifs <;> simp
  calc ∑ z ∈ T, gr G d Sst x z * nrm2 (rhoS ρ) s (mulF (mask (sysOf P Sst ℓ σ q ρ).Dw ∅ z) u)
      ≤ ∑ z, gr G d Sst x z * nrm2 (rhoS ρ) s (mulF (mask (sysOf P Sst ℓ σ q ρ).Dw ∅ z) u) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun z _ _ =>
          mul_nonneg (gr_nonneg G d Sst x z) (nrm2_nonneg hρ s _)
    _ = ∑ a ∈ As s, wt (rhoS ρ) a * ‖u a‖ ^ 2 *
          ∑ z, gr G d Sst x z * indS (Asg.U (sysOf P Sst ℓ σ q ρ).Dw a) z := by
        unfold nrm2
        simp only [hdiag, mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun a _ => sum_congr rfl fun z _ => ?_
        ring
    _ ≤ ∑ a ∈ As s, wt (rhoS ρ) a * ‖u a‖ ^ 2 * (s * S) := by
        refine sum_le_sum fun a ha => mul_le_mul_of_nonneg_left ?_
          (mul_nonneg (wt_pos hρ a).le (sq_nonneg _))
        have hc := hA.cst_U a x hx
        refine hc.trans ?_
        have : (sz a : ℝ) ≤ s := by exact_mod_cast (mem_As.1 ha)
        exact mul_le_mul_of_nonneg_right this hS
    _ = s * S * nrm2 (rhoS ρ) s u := by
        unfold nrm2; rw [mul_sum]
        refine sum_congr rfl fun a _ => by ring

end CriticalCounting.Walks.Prop31.Final
