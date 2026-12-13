import CriticalCounting.HardCore.Nonlinear.Identity

/-!
# The hypotheses of `nonlin_of_contour` are satisfiable

A conditional theorem is vacuous if its hypotheses are contradictory.  This file checks that the
hypotheses of `nonlin_of_contour` (`Identity.lean`) hold, with `ε₁ = ε₂ = β = 0`, for the *exact*
readouts `v_i(z, ω) = R_i(z, C(q)(ω)) = ∏_{i ≤ j < d} (z_j − C(q_j)(ω))^{-1}` and the exact
response `p = F(C(q))`, whenever the next-time function `g` takes values in `[0, 2]` (so that
`C(q) = q`).  It is only a consistency check (no projection is involved).

* `exactReadout_slot`: `(z_i − c_i) R_i − R_{i+1} = 0` on the contour.
* `nonlin_hypotheses_consistent`: every hypothesis of `nonlin_of_contour` holds for the exact
  readouts, with `V = (8d)^d √(Σ_ω ν(ω))`.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CriticalCounting.Nonlinear

open Complex Finset Set

variable {Ω : Type*} [Fintype Ω]

/-- The `i`-th slot factor `z_i − c_i(ω)` (`1` for `i ≥ d`). -/
def slotFactor {d : ℕ} (c : Ω → Fin d → ℝ) (i : ℕ) (x : Fin d → ℂ) (ω : Ω) : ℂ :=
  if h : i < d then x ⟨i, h⟩ - (c ω ⟨i, h⟩ : ℂ) else 1

/-- The exact readouts `R_i(z, c(ω)) = ∏_{i ≤ j < d} (z_j − c_j(ω))^{-1}`. -/
def exactReadout {d : ℕ} (c : Ω → Fin d → ℝ) (i : ℕ) (x : Fin d → ℂ) (ω : Ω) : ℂ :=
  ∏ j ∈ Ico i d, (slotFactor c j x ω)⁻¹

lemma exactReadout_last {d : ℕ} (c : Ω → Fin d → ℝ) (x : Fin d → ℂ) (ω : Ω) :
    exactReadout c d x ω = 1 := by
  simp [exactReadout]

lemma exactReadout_zero {d : ℕ} (c : Ω → Fin d → ℝ) (x : Fin d → ℂ) (ω : Ω) :
    exactReadout c 0 x ω = readout x (c ω) := by
  unfold exactReadout readout
  rw [← Finset.range_eq_Ico, ← Fin.prod_univ_eq_prod_range (fun i => (slotFactor c i x ω)⁻¹) d]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp only [slotFactor, dif_pos j.isLt, Fin.eta]

lemma slotFactor_ne_zero {d : ℕ} (hd : 2 ≤ d) (c : Ω → Fin d → ℝ)
    (hc : ∀ ω j, c ω j ∈ Icc (0 : ℝ) 2) {x : Fin d → ℂ}
    (hx : x ∈ bdryPi (corner0 d) (corner1 d) d) (i : ℕ) (ω : Ω) : slotFactor c i x ω ≠ 0 := by
  unfold slotFactor
  split_ifs with hi
  · intro h0
    have hη := etaD_pos hd
    have hb := hx ⟨i, hi⟩ (mem_univ _)
    have hyj := hc ω ⟨i, hi⟩
    rw [sub_eq_zero] at h0
    rw [h0] at hb
    rcases hb with ⟨-, h2 | h2⟩ | ⟨-, h2 | h2⟩ <;>
      simp only [corner0, corner1, Complex.ofReal_re, Complex.ofReal_im] at h2 <;>
      linarith [hyj.1, hyj.2]
  · exact one_ne_zero

/-- The exact readouts satisfy the slot identity `(z_i − c_i) R_i = R_{i+1}` on the contour. -/
lemma exactReadout_slot {d : ℕ} (hd : 2 ≤ d) (c : Ω → Fin d → ℝ)
    (hc : ∀ ω j, c ω j ∈ Icc (0 : ℝ) 2) {x : Fin d → ℂ}
    (hx : x ∈ bdryPi (corner0 d) (corner1 d) d) {i : ℕ} (hi : i < d) (ω : Ω) :
    (x ⟨i, hi⟩ - (c ω ⟨i, hi⟩ : ℂ)) * exactReadout c i x ω - exactReadout c (i + 1) x ω = 0 := by
  have hne := slotFactor_ne_zero hd c hc hx i ω
  have e : x ⟨i, hi⟩ - (c ω ⟨i, hi⟩ : ℂ) = slotFactor c i x ω := by
    simp only [slotFactor, dif_pos hi]
  unfold exactReadout
  rw [Finset.prod_eq_prod_Ico_succ_bot hi, e, ← mul_assoc, mul_inv_cancel₀ hne, one_mul, sub_self]

lemma norm_exactReadout_le {d : ℕ} (hd : 2 ≤ d) (c : Ω → Fin d → ℝ)
    (hc : ∀ ω j, c ω j ∈ Icc (0 : ℝ) 2) {x : Fin d → ℂ}
    (hx : x ∈ bdryPi (corner0 d) (corner1 d) d) (i : ℕ) (ω : Ω) :
    ‖exactReadout c i x ω‖ ≤ (8 * (d : ℝ)) ^ d := by
  have h1 : (1 : ℝ) ≤ 8 * d := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  unfold exactReadout
  rw [norm_prod]
  calc ∏ j ∈ Ico i d, ‖(slotFactor c j x ω)⁻¹‖ ≤ ∏ _j ∈ Ico i d, (8 * (d : ℝ)) := by
        refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun j hj => ?_
        rw [Finset.mem_Ico] at hj
        simp only [slotFactor, dif_pos hj.2]
        exact norm_inv_sub_le hd (hx ⟨j, hj.2⟩ (mem_univ _)) (hc ω ⟨j, hj.2⟩)
    _ = (8 * (d : ℝ)) ^ (Finset.Ico i d).card := Finset.prod_const _
    _ ≤ (8 * (d : ℝ)) ^ d := by
        apply pow_le_pow_right₀ h1
        rw [Nat.card_Ico]; omega

lemma pullFn_mem {d : ℕ} (pull : Ω → Fin d → Option Ω) {g : Ω → ℝ}
    (hg : ∀ ω, g ω ∈ Icc (0 : ℝ) 2) (k : Fin d) (ω : Ω) : pullFn pull g k ω ∈ Icc (0 : ℝ) 2 := by
  unfold pullFn
  rcases pull ω k with _ | ω'
  · exact ⟨le_rfl, by norm_num⟩
  · exact hg ω'

/-- **Consistency of the hypotheses of `nonlin_of_contour`**: for `g` with values in `[0, 2]`,
the exact readouts `v_i = R_i(·, q)` and `p = F(C(q))` satisfy all of them with
`ε₁ = ε₂ = β = 0` and `V = (8d)^d √(Σ_ω ν(ω))`. -/
theorem nonlin_hypotheses_consistent {d : ℕ} (hd : 2 ≤ d) {ν : Ω → ℝ} (hν : ∀ ω, 0 ≤ ν ω)
    (pull : Ω → Fin d → Option Ω) (g : Ω → ℝ) (hg : ∀ ω, g ω ∈ Icc (0 : ℝ) 2) :
    let c : Ω → Fin d → ℝ := fun ω k => clip02 (pullFn pull g k ω)
    let v := exactReadout c
    let p := response d pull g
    (∀ x ω, v d x ω = 1) ∧
    (∀ ω, ContinuousOn (fun x => v 0 x ω) (bdryPi (corner0 d) (corner1 d) d)) ∧
    (∀ x ∈ bdryPi (corner0 d) (corner1 d) d, ∀ (i : ℕ) (hi : i < d),
      l1 ν (fun ω => (x ⟨i, hi⟩ - (pullFn pull g ⟨i, hi⟩ ω : ℂ)) * v i x ω - v (i + 1) x ω)
        ≤ 0) ∧
    (∀ (i : Fin d), l2 ν (fun ω =>
      ((pullFn pull g i ω - clip02 (pullFn pull g i ω) : ℝ) : ℂ)) ≤ 0) ∧
    (∀ x ∈ bdryPi (corner0 d) (corner1 d) d, ∀ i < d,
      l2 ν (v i x) ≤ (8 * (d : ℝ)) ^ d * Real.sqrt (∑ ω, ν ω)) ∧
    (∀ ω, (p ω : ℂ) = ((2 * Real.pi * I) ^ d)⁻¹ *
      iterRect (corner0 d) (corner1 d) d (fun x => angFc (lamC d) x * v 0 x ω)) ∧
    wnorm ν (fun ω => p ω - clip02 (p ω)) ≤ 0 := by
  intro c v p
  have hq : ∀ k ω, clip02 (pullFn pull g k ω) = pullFn pull g k ω := fun k ω =>
    clip02_eq_self (pullFn_mem pull hg k ω).1 (pullFn_mem pull hg k ω).2
  have hc : ∀ ω j, c ω j ∈ Icc (0 : ℝ) 2 := fun ω j => clip02_mem _
  refine ⟨fun x ω => exactReadout_last c x ω, fun ω => ?_, fun x hx i hi => ?_, fun i => ?_,
    fun x hx i _ => ?_, fun ω => ?_, ?_⟩
  · have e : (fun x => v 0 x ω) = fun x => readout x (c ω) := by
      funext x; exact exactReadout_zero c x ω
    rw [e]
    exact continuousOn_readout hd (c ω) (hc ω)
  · unfold l1
    refine le_of_eq (Finset.sum_eq_zero fun ω _ => ?_)
    have h := exactReadout_slot hd c hc hx hi ω
    have hcq : (c ω ⟨i, hi⟩ : ℂ) = (pullFn pull g ⟨i, hi⟩ ω : ℂ) := by
      simp only [c, hq]
    beta_reduce
    rw [← hcq]
    simp only [v]
    rw [h, norm_zero, mul_zero]
  · unfold l2
    simp [hq]
  · unfold l2
    rw [Real.sqrt_le_left (by positivity)]
    · rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun ω _ => hν ω), Finset.mul_sum]
      refine Finset.sum_le_sum fun ω _ => ?_
      have hn := norm_exactReadout_le hd c hc hx i ω
      have : ‖v i x ω‖ ^ 2 ≤ ((8 * (d : ℝ)) ^ d) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hn 2
      nlinarith [hν ω]
  · have e : (fun x => angFc (lamC d) x * v 0 x ω)
        = fun x => angFc (lamC d) x * ∏ j, (x j - (c ω j : ℂ))⁻¹ := by
      funext x
      simp only [v]
      rw [exactReadout_zero]
      rfl
    rw [e, angF_eq_iterRect hd (c ω) (hc ω)]
    rfl
  · have h0 : ∀ ω, p ω - clip02 (p ω) = 0 := fun ω => by
      have hr := angF_mem_Ico hd (fun k => clip02 (pullFn pull g k ω))
      simp only [p, response]
      rw [clip02_eq_self hr.1 hr.2.le, sub_self]
    simp [wnorm, h0]

end CriticalCounting.Nonlinear
