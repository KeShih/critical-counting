import CriticalCounting.Ising.WalkNorm.SlideBack

/-!
# The walk-norm estimate (3): assembly

Section 1.3 of *Critical Ising and Hard-Core Counting: compact self-contained proof*:

> For a nonnegative vertex function `R`, let `M(R)` be the supremum, over loose starts and
> incoming darts, of the expected sum of `R` before the first repeated vertex or kill in the
> proposal above. Write `r_R(x) = ∑_{C ∋ x} w(C) exp(∑_{v ∈ C} R(v))`. For `M(R) < 1` we use
> `M(r_R) ≤ C_Δ (1 − M(R))^{−2}`. (3)
> [...] This proves (3). In particular `M` also bounds the supremum norm, by counting the
> starting site.

## Main results

* `walkNorm_of_caseC`: **(3) with the explicit constant**
  `C_Δ = 3d (1 + K_B) + 2d² (1/2 + K_B)`, `K_B = d (d + (d+1)/(d−1))`, for `Δ ≥ 3`, from the
  bound `CaseCBound` for the cycles that avoid the incoming edge and meet the older prefix.
* `le_M_of_mem`: `M` bounds the supremum norm, `R x ≤ M(R)` for every residual port `x`.

## The case-(c) step

`CaseCBound` is the paper's claim for the cycles avoiding the incoming edge whose other vertices
meet the older prefix ("Otherwise, number the positions in the raw walk [...] This proves a
constant charge for the avoid-incoming cycles"), with the constant produced by the paper's
argument: each oriented cycle and its reverse are coupled by forcing the reverse of the incoming
dart after the cycle (probability `w(C) w(a) h(ā)/h(a) ≥ w(C)/d²`), the charged events are
disjoint by the jump-interval argument, and the weight is paid by the exponential moment of two
successive simple epochs (`≤ (1 − M)^{−2}`); with oriented sums this gives `2 d² (1 − M)^{−2}`.
It is **proved** in `CriticalCounting.Ising.WalkNorm.CaseC` (`caseCBound`), which also states the
unconditional estimate (`walkNorm`, `rR_le`).  Here it is the hypothesis of the assembly, which
collects (i) the killed walk, `M` and `r_R` (`Epoch`, `Proposal`), (ii) inherited prefixes, (iii)
the exponential moment of one epoch (`Epoch`), (iv) the first-return charges (`FirstReturn`,
`Charges.chargeF_le`), (v) the slide-back charge (`SlideBack.chargeB_le`), (vi) the assembly.

## Deviations

* See the docstrings of the imported files.  `r_R` is half the sum over oriented rooted cycle
  words.  The constant differs from the paper's unspecified `C_Δ`; for `Δ = 3` it is `150`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CriticalCounting.Ising.WalkNorm

open CriticalCounting.Ising.Proposal WeightedMultigraph

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] {Δ : ℕ}
variable (H : WeightedMultigraph V E) (pf ps : E → Fin Δ) (hΔ : 2 ≤ Δ)
  (hinj : Function.Injective (H.endPort pf ps)) (U : Finset (V × Fin Δ))

local notation "K" => propChain H pf ps hΔ hinj U

/-- The slide-back constant `K_B = d (d + (d+1)/(d−1))`. -/
def constB (Δ : ℕ) : ℝ := dR Δ * (dR Δ + sExt Δ)

/-- The constant of (3): `C_Δ = 3d (1 + K_B) + 2d² (1/2 + K_B)`. -/
def constWalk (Δ : ℕ) : ℝ := 3 * dR Δ * (1 + constB Δ) + 2 * dR Δ ^ 2 * (1 / 2 + constB Δ)

/-- **The case-(c) bound** (proved in `CaseC.caseCBound`). For every
nonnegative `R` with `M(R) < 1` and every valid start, the expected sum over the epoch of the
`wexp`-mass of the oriented cycles at the current vertex that avoid the edge of the incoming dart
(first dart `≠ rev a`, last dart `≠ a`) and whose other vertices meet the older history is at most
`2 d² (1 − M(R))^{−2}`. -/
def CaseCBound : Prop :=
  ∀ R : V × Fin Δ → ℝ, (∀ v, 0 ≤ R v) → (K).M R < 1 →
    ∀ p₀ : (V × Fin Δ) ⊕ XDart V E Δ, (K).valid p₀ →
      chargeC H pf ps hΔ hinj U p₀ R ≤ 2 * dR Δ ^ 2 * ((1 - (K).M R)⁻¹) ^ 2

lemma constB_nonneg (hΔ3 : 3 ≤ Δ) : 0 ≤ constB Δ := by
  have hd2 : (2 : ℝ) ≤ dR Δ := by unfold dR; exact_mod_cast (show 2 ≤ Δ - 1 by omega)
  have : 0 ≤ sExt Δ := div_nonneg (by linarith) (by linarith)
  unfold constB; positivity

/-- For `Δ = 3`, `C_Δ = 150`. -/
lemma constWalk_three : constWalk 3 = 150 := by
  norm_num [constWalk, constB, sExt, dR]

/-- **The walk-norm estimate (3)** for the proposal on the port expansion, with an explicit
constant, assuming `CaseCBound`: for nonnegative `R` with `M(R) < 1`,
`M(r_R) ≤ C_Δ (1 − M(R))^{−2}`. -/
theorem walkNorm_of_caseC (hΔ3 : 3 ≤ Δ) (hC : CaseCBound H pf ps hΔ hinj U)
    (R : V × Fin Δ → ℝ) (hR : ∀ v, 0 ≤ R v) (hM : (K).M R < 1) :
    (K).M (rR H pf ps U R) ≤ constWalk Δ * ((1 - (K).M R)⁻¹) ^ 2 := by
  have hd := dR_pos hΔ
  have hKB := constB_nonneg hΔ3
  have hM0 := (K).M_nonneg hR
  have ha : 0 < 1 - (K).M R := sub_pos.mpr hM
  set Φ := (1 - (K).M R)⁻¹ with hΦ
  have hΦ1 : 1 ≤ Φ := by
    rw [hΦ]; exact one_le_inv₀ ha |>.mpr (by linarith)
  have hΦΦ : Φ ≤ Φ ^ 2 := by nlinarith
  refine (K).M_le (by unfold constWalk; positivity) fun p₀ hp₀ => ?_
  have h1 := val_rR_le_charges H pf ps hΔ hinj U p₀ R
  have hF := chargeF_le H pf ps hΔ hinj U p₀ hp₀ R hR hM
  have hCc := hC R hR hM p₀ hp₀
  have hB := chargeB_le H pf ps hΔ hinj U hΔ3 p₀ R
  have hF0 := charge_nonneg H pf ps hΔ hinj U (ClassF H pf ps hΔ hinj U p₀) p₀ R
  have hC0 := charge_nonneg H pf ps hΔ hinj U (ClassC H pf ps hΔ hinj U p₀) p₀ R
  change (K).val (rR H pf ps U R) (Fintype.card (V × Fin Δ)) ∅ p₀ ≤ _
  rw [chargeF] at hF h1 hB
  rw [chargeC] at hCc h1 hB
  rw [← constB] at hB
  set cF := charge H pf ps hΔ hinj U (ClassF H pf ps hΔ hinj U p₀) p₀ R
  set cC := charge H pf ps hΔ hinj U (ClassC H pf ps hΔ hinj U p₀) p₀ R
  calc (K).val (rR H pf ps U R) (Fintype.card (V × Fin Δ)) ∅ p₀
      ≤ cF + cC / 2 + constB Δ * (cF + cC) := by linarith
    _ = (1 + constB Δ) * cF + (1 / 2 + constB Δ) * cC := by ring
    _ ≤ (1 + constB Δ) * (3 * dR Δ * Φ) + (1 / 2 + constB Δ) * (2 * dR Δ ^ 2 * Φ ^ 2) := by
        gcongr
    _ ≤ (1 + constB Δ) * (3 * dR Δ * Φ ^ 2) + (1 / 2 + constB Δ) * (2 * dR Δ ^ 2 * Φ ^ 2) := by
        gcongr
    _ = constWalk Δ * Φ ^ 2 := by unfold constWalk; ring

/-- **`M` bounds the supremum norm**, by counting the starting site: `R x ≤ M(R)` for every port
`x` of the residual. -/
theorem le_M_of_mem {R : V × Fin Δ → ℝ} (hR : ∀ v, 0 ≤ R v) {x : V × Fin Δ} (hx : x ∈ U) :
    R x ≤ (K).M R :=
  (K).le_M_of_valid hR (p := Sum.inl x) hx

/-- The supremum-norm consequence of (3): under `CaseCBound`, `r_R(x) ≤ C_Δ (1 − M(R))^{−2}` for
every residual port `x`. -/
theorem rR_le_of_caseC (hΔ3 : 3 ≤ Δ) (hC : CaseCBound H pf ps hΔ hinj U)
    (R : V × Fin Δ → ℝ) (hR : ∀ v, 0 ≤ R v) (hM : (K).M R < 1) {x : V × Fin Δ} (hx : x ∈ U) :
    rR H pf ps U R x ≤ constWalk Δ * ((1 - (K).M R)⁻¹) ^ 2 :=
  (le_M_of_mem H pf ps hΔ hinj U (fun v => rR_nonneg H pf ps hΔ U R v) hx).trans
    (walkNorm_of_caseC H pf ps hΔ hinj U hΔ3 hC R hR hM)

end CriticalCounting.Ising.WalkNorm
