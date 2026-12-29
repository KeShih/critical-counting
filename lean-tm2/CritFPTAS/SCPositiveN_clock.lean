import CritFPTAS.SCPositiveSplit
import CritFPTAS.SCPositiveN_nlcore

/-!
# SC-POSITIVE node `[CLOCK]` (sorry-free)

Design report: `formalization/reports/SCPOSITIVE-design.md` §14 (node `clock`, Split:277
`PosClockStmt`). Source (positive.md §5): "use independent exponential reveal times with rates `ρ_x`
… They are independent of all spins." AI work, not human-reviewed.

Proves `clock_proof : PosClockStmt` (no `may_assume`). For `Ψ(t) = Σ_J revealP ρ t J · F J`
(the expectation of `F(J_t)` for the unrevealed set `J_t`):

1. `revealP ρ t J = Π_y p_y(J, t)` with `p_y = e^{−ρ_y t}` on `J` and `1 − e^{−ρ_y t}` off `J`
   (`clock_revealP_eq`); each factor is differentiable (`clock_hasDerivAt_fac`), hence
   `d/dt revealP(J) = Σ_x p'_x Π_{y≠x} p_y` (`HasDerivAt.fun_finsetProd`).
2. `Ψ'(t) = −Σ_x ρ_x Σ_{J∋x} revealP(J)(F J − F(J−x))` (`clock_deriv_eq`): for fixed `x` the terms
   with `x ∈ J` give `−ρ_x revealP(J) F J`, those with `x ∉ J` are reindexed by `J = K − x`,
   `K ∋ x` (`Finset.sum_nbij'`), using that `Π_{y≠x} p_y(J)` only sees `J − x`.
3. `Ψ(0) = F univ` (`clock_psi_zero`: `revealP ρ 0 J = [J = univ]`) and `Ψ(t) → F{ρ = 0}`
   (`clock_tendsto_psi`: each factor tends to `[y ∈ J ↔ ρ_y = 0]`, `Finset.prod_boole`).
4. The integrand is `≥ 0` on `t > 0` (monotonicity of `F`, `revealP_nonneg`), so
   `integral_Ioi_of_hasDerivAt_of_nonneg'` / `integrableOn_Ioi_deriv_of_nonneg'` applied to `−Ψ`
   and `ofReal_integral_eq_lintegral_ofReal` give the identity, hence the stated `≤`.

Reused: `revealP` (`SCPositiveDefs`), `revealP_nonneg` (`SCPositiveN_nlcore`); Mathlib
`HasDerivAt.fun_finsetProd`, `HasDerivAt.fun_sum`, `HasDerivAt.exp`, `HasDerivAt.const_mul`,
`HasDerivAt.fun_neg`, `HasDerivAt.const_sub`, `HasDerivAt.congr_deriv`, `HasDerivAt.mul_const`,
`hasDerivAt_id'`, `Finset.prod_ite`, `Finset.mul_prod_erase`, `Finset.sum_nbij'`,
`Finset.sum_filter_add_sum_filter_not`, `Finset.sum_comm`, `Finset.prod_boole`, `tendsto_finsetSum`,
`tendsto_finsetProd`, `Real.tendsto_exp_neg_atTop_nhds_zero`, `Filter.Tendsto.const_mul_atTop`,
`MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg'`,
`MeasureTheory.integrableOn_Ioi_deriv_of_nonneg'`, `MeasureTheory.ofReal_integral_eq_lintegral_ofReal`,
`MeasureTheory.ae_restrict_of_forall_mem`.

New helpers (namespace `CritFPTAS.SCPositive`, prefix `clock`): `clockFac`, `clockFacD`,
`clock_revealP_eq`, `clock_hasDerivAt_fac`, `clock_hasDerivAt_revealP`, `clock_hasDerivAt_psi`,
`clock_Q_congr`, `clock_revealP_mem`, `clock_deriv_eq`, `clock_psi_zero`, `clock_tendsto_fac`,
`clock_tendsto_psi`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCPositive

open Finset Filter Topology MeasureTheory

section clock

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The factor of site `y` in `revealP ρ t J`: `e^{−ρ_y t}` if `y ∈ J` (still unrevealed), else
`1 − e^{−ρ_y t}`. -/
def clockFac (ρ : V → ℝ) (J : Finset V) (t : ℝ) (y : V) : ℝ :=
  if y ∈ J then Real.exp (-(ρ y * t)) else 1 - Real.exp (-(ρ y * t))

/-- The time derivative of `clockFac ρ J · y` at `t`. -/
def clockFacD (ρ : V → ℝ) (J : Finset V) (t : ℝ) (y : V) : ℝ :=
  if y ∈ J then -(ρ y * Real.exp (-(ρ y * t))) else ρ y * Real.exp (-(ρ y * t))

lemma clock_revealP_eq (ρ : V → ℝ) (t : ℝ) (J : Finset V) :
    revealP ρ t J = ∏ y, clockFac ρ J t y := by
  unfold revealP clockFac
  rw [Finset.prod_ite]
  congr 2
  · ext y; simp
  · ext y; simp

lemma clock_hasDerivAt_fac (ρ : V → ℝ) (J : Finset V) (t : ℝ) (y : V) :
    HasDerivAt (fun s => clockFac ρ J s y) (clockFacD ρ J t y) t := by
  have h0 : HasDerivAt (fun s => ρ y * s) (ρ y) t := by
    simpa using (hasDerivAt_id' (x := t)).const_mul (ρ y)
  have h1 : HasDerivAt (fun s => -(ρ y * s)) (-(ρ y)) t := h0.fun_neg
  have he : HasDerivAt (fun s => Real.exp (-(ρ y * s))) (-(ρ y * Real.exp (-(ρ y * t)))) t :=
    h1.exp.congr_deriv (by ring)
  by_cases hy : y ∈ J
  · have hf : (fun s => clockFac ρ J s y) = fun s => Real.exp (-(ρ y * s)) := by
      funext s
      simp [clockFac, hy]
    rw [hf]
    simpa [clockFacD, hy] using he
  · have hf : (fun s => clockFac ρ J s y) = fun s => 1 - Real.exp (-(ρ y * s)) := by
      funext s
      simp [clockFac, hy]
    rw [hf]
    simpa [clockFacD, hy] using he.const_sub 1

lemma clock_hasDerivAt_revealP (ρ : V → ℝ) (J : Finset V) (t : ℝ) :
    HasDerivAt (fun s => revealP ρ s J)
      (∑ x, (∏ y ∈ univ.erase x, clockFac ρ J t y) * clockFacD ρ J t x) t := by
  have h := HasDerivAt.fun_finsetProd (u := (univ : Finset V)) (f := fun y s => clockFac ρ J s y)
    (f' := fun y => clockFacD ρ J t y) (x := t) (fun y _ => clock_hasDerivAt_fac ρ J t y)
  simp only [smul_eq_mul] at h
  have hf : (fun s => revealP ρ s J) = fun s => ∏ y, clockFac ρ J s y :=
    funext fun s => clock_revealP_eq ρ s J
  rw [hf]
  exact h

lemma clock_hasDerivAt_psi (ρ : V → ℝ) (F : Finset V → ℝ) (t : ℝ) :
    HasDerivAt (fun s => ∑ J : Finset V, revealP ρ s J * F J)
      (∑ J : Finset V, (∑ x, (∏ y ∈ univ.erase x, clockFac ρ J t y) * clockFacD ρ J t x) * F J)
      t :=
  HasDerivAt.fun_sum (u := (univ : Finset (Finset V)))
    (fun J _ => (clock_hasDerivAt_revealP ρ J t).mul_const (F J))

/-- The product over the sites other than `x` only sees `J − x`. -/
lemma clock_Q_congr (ρ : V → ℝ) (t : ℝ) (x : V) (J K : Finset V)
    (h : ∀ y, y ≠ x → (y ∈ J ↔ y ∈ K)) :
    ∏ y ∈ univ.erase x, clockFac ρ J t y = ∏ y ∈ univ.erase x, clockFac ρ K t y := by
  refine Finset.prod_congr rfl fun y hy => ?_
  simp only [clockFac, h y (Finset.ne_of_mem_erase hy)]

lemma clock_revealP_mem (ρ : V → ℝ) (t : ℝ) (x : V) (J : Finset V) (hx : x ∈ J) :
    revealP ρ t J = Real.exp (-(ρ x * t)) * ∏ y ∈ univ.erase x, clockFac ρ J t y := by
  rw [clock_revealP_eq, ← Finset.mul_prod_erase univ _ (mem_univ x)]
  simp only [clockFac, hx, if_true]

/-- **The derivative of `Ψ`**: each unrevealed site `x` leaves at rate `ρ_x`. -/
lemma clock_deriv_eq (ρ : V → ℝ) (F : Finset V → ℝ) (t : ℝ) :
    ∑ J : Finset V, (∑ x, (∏ y ∈ univ.erase x, clockFac ρ J t y) * clockFacD ρ J t x) * F J =
      -(∑ x, ρ x * ∑ J ∈ univ.filter (fun J : Finset V => x ∈ J),
          revealP ρ t J * (F J - F (J.erase x))) := by
  have hswap : ∑ J : Finset V, (∑ x, (∏ y ∈ univ.erase x, clockFac ρ J t y) *
      clockFacD ρ J t x) * F J =
      ∑ x, ∑ J : Finset V, (∏ y ∈ univ.erase x, clockFac ρ J t y) * clockFacD ρ J t x * F J := by
    simp_rw [Finset.sum_mul]
    exact Finset.sum_comm
  rw [hswap, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_filter_add_sum_filter_not univ (fun J : Finset V => x ∈ J)]
  have h1 : ∀ J ∈ univ.filter (fun J : Finset V => x ∈ J),
      (∏ y ∈ univ.erase x, clockFac ρ J t y) * clockFacD ρ J t x * F J =
        -(ρ x * (revealP ρ t J * F J)) := by
    intro J hJ
    have hx : x ∈ J := (mem_filter.mp hJ).2
    rw [clock_revealP_mem ρ t x J hx]
    simp only [clockFacD, hx, if_true]
    ring
  have h2 : ∑ J ∈ univ.filter (fun J : Finset V => ¬ x ∈ J),
      (∏ y ∈ univ.erase x, clockFac ρ J t y) * clockFacD ρ J t x * F J =
        ∑ K ∈ univ.filter (fun K : Finset V => x ∈ K), ρ x * (revealP ρ t K * F (K.erase x)) := by
    refine Finset.sum_nbij' (fun J => insert x J) (fun K => K.erase x) ?_ ?_ ?_ ?_ ?_
    · intro J _
      simp
    · intro K _
      simp
    · intro J hJ
      exact Finset.erase_insert (mem_filter.mp hJ).2
    · intro K hK
      exact Finset.insert_erase (mem_filter.mp hK).2
    · intro J hJ
      have hx : x ∉ J := (mem_filter.mp hJ).2
      rw [clock_revealP_mem ρ t x (insert x J) (mem_insert_self x J), Finset.erase_insert hx,
        clock_Q_congr ρ t x (insert x J) J (fun y hy => by simp [hy])]
      simp only [clockFacD, hx, if_false]
      ring
  rw [Finset.sum_congr rfl h1, h2, ← Finset.sum_add_distrib, Finset.mul_sum,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun J _ => ?_
  ring

lemma clock_psi_zero (ρ : V → ℝ) (F : Finset V → ℝ) :
    ∑ J : Finset V, revealP ρ 0 J * F J = F univ := by
  rw [Finset.sum_eq_single (univ : Finset V)]
  · simp [revealP]
  · intro J _ hJ
    obtain ⟨y, hy⟩ : ∃ y, y ∉ J := by
      by_contra h
      push Not at h
      exact hJ (eq_univ_of_forall h)
    have h0 : revealP ρ 0 J = 0 := by
      unfold revealP
      apply mul_eq_zero_of_right
      apply Finset.prod_eq_zero (mem_compl.mpr hy)
      simp
    rw [h0, zero_mul]
  · intro h
    exact absurd (mem_univ _) h

lemma clock_tendsto_fac (ρ : V → ℝ) (hρ : ∀ x, 0 ≤ ρ x) (J : Finset V) (y : V) :
    Tendsto (fun s => clockFac ρ J s y) atTop
      (𝓝 (if (y ∈ J ↔ ρ y = 0) then (1 : ℝ) else 0)) := by
  rcases (hρ y).eq_or_lt with h0 | hpos
  · have hc : (fun s => clockFac ρ J s y) = fun _ => if y ∈ J then (1 : ℝ) else 0 := by
      funext s
      by_cases hy : y ∈ J <;> simp [clockFac, ← h0, hy]
    rw [hc]
    by_cases hy : y ∈ J <;> simp [hy, ← h0]
  · have he : Tendsto (fun s => Real.exp (-(ρ y * s))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hpos)
    by_cases hy : y ∈ J
    · simp only [clockFac, hy, if_true, true_iff, hpos.ne', if_false]
      exact he
    · simp only [clockFac, hy, if_false, hpos.ne', if_true]
      simpa using he.const_sub 1

lemma clock_tendsto_psi (ρ : V → ℝ) (hρ : ∀ x, 0 ≤ ρ x) (F : Finset V → ℝ) :
    Tendsto (fun s => ∑ J : Finset V, revealP ρ s J * F J) atTop
      (𝓝 (F (univ.filter (fun x => ρ x = 0)))) := by
  have hlim : Tendsto (fun s => ∑ J : Finset V, revealP ρ s J * F J) atTop
      (𝓝 (∑ J : Finset V, (∏ y, if (y ∈ J ↔ ρ y = 0) then (1 : ℝ) else 0) * F J)) := by
    apply tendsto_finsetSum
    intro J _
    apply Tendsto.mul_const
    simp_rw [clock_revealP_eq]
    exact tendsto_finsetProd _ fun y _ => clock_tendsto_fac ρ hρ J y
  convert hlim using 2
  rw [Finset.sum_eq_single (univ.filter (fun x => ρ x = 0))]
  · rw [Finset.prod_boole, if_pos (fun y _ => by simp)]
    ring
  · intro J _ hJ
    rw [Finset.prod_boole, if_neg, zero_mul]
    intro hall
    apply hJ
    ext y
    simpa using hall y (mem_univ y)
  · intro h
    exact absurd (mem_univ _) h

/-- **[CLOCK]** (positive.md §5: "use independent exponential reveal times with rates `ρ_x` … They
are independent of all spins."). Proved with equality; the frozen statement asks for `≤`. -/
theorem clock_proof : PosClockStmt := by
  intro V _ _ ρ hρ F hF
  set g : ℝ → ℝ := fun t => ∑ x, ρ x * ∑ J ∈ univ.filter (fun J : Finset V => x ∈ J),
    revealP ρ t J * (F J - F (J.erase x)) with hg
  have hderiv : ∀ t, HasDerivAt (fun s => -(∑ J : Finset V, revealP ρ s J * F J)) (g t) t := by
    intro t
    have := (clock_hasDerivAt_psi ρ F t).neg
    rw [clock_deriv_eq, neg_neg] at this
    exact this
  have hpos : ∀ t ∈ Set.Ioi (0 : ℝ), 0 ≤ g t := by
    intro t ht
    refine Finset.sum_nonneg fun x _ => mul_nonneg (hρ x) (Finset.sum_nonneg fun J hJ => ?_)
    exact mul_nonneg (revealP_nonneg hρ (le_of_lt ht) J)
      (sub_nonneg.mpr (hF J x (mem_filter.mp hJ).2))
  have hlim : Tendsto (fun s => -(∑ J : Finset V, revealP ρ s J * F J)) atTop
      (𝓝 (-F (univ.filter (fun x => ρ x = 0)))) :=
    (clock_tendsto_psi ρ hρ F).neg
  have hint := integrableOn_Ioi_deriv_of_nonneg' (fun t _ => hderiv t) hpos hlim
  have heq := integral_Ioi_of_hasDerivAt_of_nonneg' (fun t _ => hderiv t) hpos hlim
  rw [clock_psi_zero] at heq
  have hval : F univ - F (univ.filter (fun x => ρ x = 0)) = ∫ t in Set.Ioi (0 : ℝ), g t := by
    rw [heq]
    ring
  rw [hval, ofReal_integral_eq_lintegral_ofReal hint
    (ae_restrict_of_forall_mem measurableSet_Ioi hpos)]

end clock

end CritFPTAS.SCPositive
