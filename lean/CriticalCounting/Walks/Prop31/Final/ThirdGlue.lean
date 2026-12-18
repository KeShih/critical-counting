import CriticalCounting.Walks.Prop31.Final.ThirdFin
import CriticalCounting.Walks.Prop31.Final.Tiny2
import CriticalCounting.Walks.Prop31.Final.JMul

/-!
# Walks Prop 3.1, lane L18 (Final): the third term on the concrete data

`thirdRHS` evaluated at the data of `oneWord_le_rhs` (unit input, `M = calK(b) C₈ L^{K₈}`,
`ε₀ = 2(n+2)e^{-L²}`, `E_b` of L18-J, `ν_z = ‖J̃_z u‖²`) is `≤ cmain L^{16+K₈} S² + 1`.

## Main statements
`sum_D_green_le`, `nuJ_sum_le`, **`third_le`**.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset Real

namespace CriticalCounting.Walks.Prop31.Final

open CriticalCounting CriticalCounting.Walks.HardCore CriticalCounting.Walks.Prop31.Lift
  CriticalCounting.Walks.Prop31.Scale CriticalCounting.Walks.Prop31.Word
  CriticalCounting.Walks.Prop31.Wire9 CriticalCounting.HardCore.Walk

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} (P : PortNumbering G d) (Sst : Finset V) {m : ℕ} {ℓ : Fin m → ℕ}
  (σ : Fin m → Dart V d) (q : Fin m → V) (ρ : Anova.PW (fun j => Word d (ℓ j)))

lemma sum_D_green_le {D : Finset V} {Vb : ℝ} (hD : AccLe G d Sst (indS D) Vb) {x : V}
    (hx : x ∈ Sst) : ∑ z ∈ D, green (Geom.onSet G Sst) d x z ≤ Vb := by
  refine le_trans (le_of_eq ?_) (hD x hx)
  rw [← sum_filter_add_sum_filter_not univ (· ∈ D)]
  simp only [indS, mul_ite, mul_one, mul_zero]
  rw [sum_ite_of_true (fun z hz => (mem_filter.1 hz).2),
    sum_ite_of_false (fun z hz => (mem_filter.1 hz).2), sum_const_zero, add_zero]
  congr 1
  ext z; simp

/-- **The lifted masses `ν_z = ‖J̃_z u‖²`** (unit input): `Σ_{z ∈ S_*} ν_z G(x,z) ≤ 2sS + 8α²S` and
`Σ_{z∈S_*} ν_z ≤ 10(n+2)S`. -/
lemma nuJ_sum_le (hq : ∀ j, P.nbr (σ j).1 (σ j).2 = some (q j))
    (hlive : ∀ j v, ρ.p j v ≠ 0 → (σ j).1 ∈ Sst ∧ (σ j).1 ≠ q j ∧
      (P.runF ⟨Sst.erase (q j), (σ j).1, (σ j).2⟩ (ℓ j) v).isSome)
    {S : ℝ} (hS1 : 1 ≤ S)
    (hW1 : ∀ j v, ρ.p j v ≠ 0 → AccLe G d Sst
      (Geom.nbW G (Geom.nomPath P (σ j).1 (σ j).2 (q j) (ℓ j) v)) S)
    (hW2 : AccLe G d Sst (fun z => ∑ j, ∑ v, ρ.p j v *
      Geom.nbW G (Geom.nomPath P (σ j).1 (σ j).2 (q j) (ℓ j) v) z) S)
    {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hαS : α * √S ≤ 1) (s : ℕ) (sg : Sgn)
    (u : Asg (Supp ρ) → ℂ) (hu : nrm2 (rhoS ρ) s u = 1) {x : V} (hx : x ∈ Sst) :
    ∑ z ∈ Sst, nrm2 (rhoS ρ) s (lift (rhoS ρ) α s sg (mask (sysOf P Sst ℓ σ q ρ).Dw ∅ z) u) *
        green (Geom.onSet G Sst) d x z ≤ 2 * s * S + 8 * S ∧
      ∑ z ∈ Sst, nrm2 (rhoS ρ) s (lift (rhoS ρ) α s sg (mask (sysOf P Sst ℓ σ q ρ).Dw ∅ z) u) ≤
        10 * ((Fintype.card V : ℝ) + 2) * S := by
  have hS0 : 0 ≤ S := by linarith
  have hpt : ∀ z ∈ Sst, nrm2 (rhoS ρ) s
      (lift (rhoS ρ) α s sg (mask (sysOf P Sst ℓ σ q ρ).Dw ∅ z) u) ≤
      2 * nrm2 (rhoS ρ) s (mulF (mask (sysOf P Sst ℓ σ q ρ).Dw ∅ z) u) +
        8 * α ^ 2 * sbarW P σ q ρ z := by
    intro z hz
    have hcov := cov_le_sbarW P σ q ρ Sst hq (fun j v hv => (hlive j v hv).2.2) z
    have hsb : α * √(sbarW P σ q ρ z) ≤ 1 :=
      le_trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (sbarW_le P σ q ρ hW2 hz)) hα.le) hαS
    have h := nrm2_lift_mask_le P Sst σ q ρ hα s sg z hcov hsb u
    rw [hu, mul_one] at h
    exact h
  have hα2 : α ^ 2 ≤ 1 := by nlinarith
  constructor
  · have hG := fun z => green_nonneg (G := Geom.onSet G Sst) (d := d) x z
    have h1 := sum_green_mulF_mask_le P Sst σ q ρ hq hS0 hlive hW1 s hx Sst u
    rw [hu, mul_one] at h1
    have h2 : ∑ z ∈ Sst, sbarW P σ q ρ z * green (Geom.onSet G Sst) d x z ≤ S := by
      refine le_trans ?_ (green_sbarW_le P σ q ρ hW2 x hx)
      refine le_trans (le_of_eq (sum_congr rfl fun z _ => mul_comm _ _)) ?_
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun z _ _ =>
        mul_nonneg (hG z) (sbarW_nonneg P σ q ρ z)
    calc ∑ z ∈ Sst, nrm2 (rhoS ρ) s
          (lift (rhoS ρ) α s sg (mask (sysOf P Sst ℓ σ q ρ).Dw ∅ z) u) *
          green (Geom.onSet G Sst) d x z
        ≤ ∑ z ∈ Sst, (2 * nrm2 (rhoS ρ) s (mulF (mask (sysOf P Sst ℓ σ q ρ).Dw ∅ z) u) +
            8 * α ^ 2 * sbarW P σ q ρ z) * green (Geom.onSet G Sst) d x z :=
          sum_le_sum fun z hz => mul_le_mul_of_nonneg_right (hpt z hz) (hG z)
      _ = 2 * ∑ z ∈ Sst, gr G d Sst x z *
            nrm2 (rhoS ρ) s (mulF (mask (sysOf P Sst ℓ σ q ρ).Dw ∅ z) u) +
          8 * α ^ 2 * ∑ z ∈ Sst, sbarW P σ q ρ z * green (Geom.onSet G Sst) d x z := by
          rw [mul_sum, mul_sum, ← sum_add_distrib]
          refine sum_congr rfl fun z _ => ?_
          simp only [gr]; ring
      _ ≤ 2 * (s * S) + 8 * α ^ 2 * S := by gcongr
      _ ≤ 2 * s * S + 8 * S := by nlinarith
  · have hmul : ∀ z, nrm2 (rhoS ρ) s (mulF (mask (sysOf P Sst ℓ σ q ρ).Dw ∅ z) u) ≤ 1 := by
      intro z; have := nrm2_mulF_mask_le P Sst σ q ρ s z u; rwa [hu] at this
    calc ∑ z ∈ Sst, nrm2 (rhoS ρ) s
          (lift (rhoS ρ) α s sg (mask (sysOf P Sst ℓ σ q ρ).Dw ∅ z) u)
        ≤ ∑ _z ∈ Sst, (10 * S) := by
          refine sum_le_sum fun z hz => (hpt z hz).trans ?_
          have := sbarW_le P σ q ρ hW2 hz
          have := hmul z
          nlinarith
      _ = Sst.card * (10 * S) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ((Fintype.card V : ℝ) + 2) * (10 * S) := by
          gcongr
          have : (Sst.card : ℝ) ≤ Fintype.card V := by exact_mod_cast card_le_univ Sst
          linarith
      _ = _ := by ring

end CriticalCounting.Walks.Prop31.Final
