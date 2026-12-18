import CriticalCounting.Walks.Prop31.Away.Terms

/-!
# Away/Vary: accessibility of the varying list `z ↦ ‖J̃_z u‖²` (B4.3.4, varying term)

Lane L14 (paper §9.3, blueprint B4.3.4 "Varying term"). Paper (§9.3):

> The same applies to the varying term. Indeed the list `z ↦ ‖J̃_z u‖²` has polynomial
> accessibility by (eq:J) and the fact that every realized `U` is covered by at most `R` lists of
> accessibility `≤ S`.

## Result
**`vary_input`**: on L6's `ℋ_s`, for `x ∈ S_*`, if every realized vacancy set of an assignment of
size `≤ s` has `b_{S_*}(1_{U(a)}) ≤ |a| S` (L6 `Sys.Good.cst_U` for `sysOf`), and the coverage
bound and smallness of (eq:J) hold on `S_*`, then
`Σ_{z ∈ S_*} G(x,z) ‖J̃_z u‖² ≤ 2 s S ‖u‖² + 8 α² (Σ_z G(x,z) s̄(z)) ‖u‖²`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset
open scoped Classical

namespace CriticalCounting.Walks.Prop31.Away

open CriticalCounting CriticalCounting.Walks.HardCore CriticalCounting.Walks.Prop31.Scale
  CriticalCounting.HardCore.Walk CriticalCounting.HardCore.Geometry CriticalCounting.Walks.Prop31.Geom
  CriticalCounting.Walks.Prop31.Lift Asg

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {Ω : ι → Type}
  [∀ j, DecidableEq (Ω j)] [∀ j, Fintype (Ω j)]

lemma nrm2_add_le {ρ : ∀ j, Ω j → ℝ} (hρ : ∀ j ω, 0 < ρ j ω) (s : ℕ) (u w : Asg Ω → ℂ) :
    nrm2 ρ s (fun a => u a + w a) ≤ 2 * nrm2 ρ s u + 2 * nrm2 ρ s w := by
  unfold nrm2
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun a _ => ?_
  have hw := (wt_pos hρ a).le
  have h1 : ‖u a + w a‖ ^ 2 ≤ 2 * ‖u a‖ ^ 2 + 2 * ‖w a‖ ^ 2 := by
    have h0 := norm_add_le (u a) (w a)
    have h0' : ‖u a + w a‖ ^ 2 ≤ (‖u a‖ + ‖w a‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h0 2
    nlinarith [sq_nonneg (‖u a‖ - ‖w a‖)]
  nlinarith

/-- **Accessibility of the varying list** (B4.3.4). -/
theorem vary_input {ρ : ∀ j, Ω j → ℝ} (hρ : ∀ j ω, 0 < ρ j ω) {α : ℝ} (hα : 0 < α) (s : ℕ)
    (σ : Sgn) (Dw : ∀ j, Ω j → Finset V) (Sst : Finset V) {x : V} (hx : x ∈ Sst) {S : ℝ}
    (hS : 0 ≤ S) (hU : ∀ a : Asg Ω, sz a ≤ s → AccLe G d Sst (indS (U Dw a)) (sz a * S))
    (sb : V → ℝ) (hsb : ∀ z, 0 ≤ sb z)
    (hcov : ∀ z ∈ Sst, ∑ j, ∑ ω, ρ j ω * (if z ∈ Dw j ω then 1 else 0) ≤ sb z)
    (hsmall : ∀ z ∈ Sst, α * √(sb z) ≤ 1) (u : Asg Ω → ℂ) :
    ∑ z ∈ Sst, green (Geom.onSet G Sst) d x z * nrm2 ρ s (lift ρ α s σ (mask Dw ∅ z) u) ≤
      2 * s * S * nrm2 ρ s u +
        8 * α ^ 2 * (∑ z ∈ Sst, green (Geom.onSet G Sst) d x z * sb z) * nrm2 ρ s u := by
  set H := Geom.onSet G Sst
  have hu := nrm2_nonneg hρ s u
  -- `‖J̃u‖² ≤ 2‖Ju‖² + 2‖(J̃ − J)u‖²`
  have h1 : ∀ z ∈ Sst, nrm2 ρ s (lift ρ α s σ (mask Dw ∅ z) u) ≤
      2 * nrm2 ρ s (mulF (mask Dw ∅ z) u) + 2 * (4 * α ^ 2 * sb z * nrm2 ρ s u) := by
    intro z hz
    have e : lift ρ α s σ (mask Dw ∅ z) u = fun a => mulF (mask Dw ∅ z) u a +
        (lift ρ α s σ (mask Dw ∅ z) u a - mulF (mask Dw ∅ z) u a) := by funext a; ring
    rw [e]
    refine (nrm2_add_le hρ s _ _).trans ?_
    have := mask_err_le hρ hα s σ Dw z (hsb z) (hcov z hz) (hsmall z hz) u
    linarith
  -- the realized vacancy sets
  have h2 : ∑ z ∈ Sst, green H d x z * nrm2 ρ s (mulF (mask Dw ∅ z) u) ≤ s * S * nrm2 ρ s u := by
    have e : ∑ z ∈ Sst, green H d x z * nrm2 ρ s (mulF (mask Dw ∅ z) u) =
        ∑ a ∈ As s, wt ρ a * ‖u a‖ ^ 2 * ∑ z ∈ Sst, green H d x z * indS (U Dw a) z := by
      unfold nrm2
      simp only [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun a _ => sum_congr rfl fun z _ => ?_
      simp only [mulF, mask_eq_maskR, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow,
        sq_abs, maskR, indS]
      split_ifs <;> ring
    rw [e, nrm2, mul_sum]
    refine sum_le_sum fun a ha => ?_
    have hsz : sz a ≤ s := (mem_filter.1 ha).2
    have hacc := hU a hsz x hx
    have hsub : ∑ z ∈ Sst, green H d x z * indS (U Dw a) z ≤ sz a * S := by
      refine le_trans ?_ hacc
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun z _ _ =>
        mul_nonneg (green_nonneg _ _) (indS_nonneg _ _)
    have hw : 0 ≤ wt ρ a * ‖u a‖ ^ 2 := mul_nonneg (wt_pos hρ a).le (sq_nonneg _)
    calc wt ρ a * ‖u a‖ ^ 2 * ∑ z ∈ Sst, green H d x z * indS (U Dw a) z
        ≤ wt ρ a * ‖u a‖ ^ 2 * (sz a * S) := mul_le_mul_of_nonneg_left hsub hw
      _ ≤ wt ρ a * ‖u a‖ ^ 2 * (s * S) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ hS) hw
          exact_mod_cast hsz
      _ = s * S * (wt ρ a * ‖u a‖ ^ 2) := by ring
  calc ∑ z ∈ Sst, green H d x z * nrm2 ρ s (lift ρ α s σ (mask Dw ∅ z) u)
      ≤ ∑ z ∈ Sst, green H d x z *
          (2 * nrm2 ρ s (mulF (mask Dw ∅ z) u) + 2 * (4 * α ^ 2 * sb z * nrm2 ρ s u)) :=
        sum_le_sum fun z hz => mul_le_mul_of_nonneg_left (h1 z hz) (green_nonneg _ _)
    _ = 2 * ∑ z ∈ Sst, green H d x z * nrm2 ρ s (mulF (mask Dw ∅ z) u) +
          8 * α ^ 2 * (∑ z ∈ Sst, green H d x z * sb z) * nrm2 ρ s u := by
        simp only [mul_add, sum_add_distrib, mul_sum, sum_mul]
        congr 1
        · exact sum_congr rfl fun z _ => by ring
        · exact sum_congr rfl fun z _ => by ring
    _ ≤ 2 * (s * S * nrm2 ρ s u) +
          8 * α ^ 2 * (∑ z ∈ Sst, green H d x z * sb z) * nrm2 ρ s u := by linarith
    _ = _ := by ring

end CriticalCounting.Walks.Prop31.Away
