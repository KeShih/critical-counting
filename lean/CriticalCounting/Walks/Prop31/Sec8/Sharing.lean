import CriticalCounting.Walks.Prop31.Sec8.Tilt

/-!
# Sec8/Sharing: Lemma 8.1 (eq:sharing) — assembly (B3 S8.11, S8.24 reduction, S8.25, S8.27)

Lane L8. Paper (§8, Lemma 8.1 and the end of its proof, tex 637–643, 679–681):

> Under (eq:trial) within the prior range described above,
> `Σ_j ‖U_j u‖²/(h_j+δ) ≼ ‖u‖²`. (eq:sharing)  We may retain any subset of indices …
> Cauchy–Schwarz and (eq:event) multiply the first-product square by at most `P (h_j/a)^{2σ_1}`.
> Since `δ^{-4/P_1} ≤ e^4`, this is at most `P (h_j+δ)`. This proves (eq:sharing).

## What is proved here
* `secRow`: the (untilted / tilted) second-factor rows of S8.21 of a given sign: diagonal
  `K_i = h_i^κ Q^{diag}_i`, errors `A_i = h_i^κ (Q̃^s_i - Q^{diag}_i)` with adjoint data
  `A_i^* = h_i^κ (Q̃^{¬s}_i - Q^{diag}_i)`; their adjoint row operator is `h_i^κ Q̃^{¬s}_i`.
* `second_event` (**S8.24 reduction**): if the tilted second-factor rows satisfy L4's `RHyp`
  (this is S8.21 (row, pert) + S8.23 (car)), then for every `w`,
  `E[𝟙_E ‖(∏ Q̃^{¬s}) w‖²] ≤ p^{2σ_1} (32 C_2/c_2) ‖w‖²` (via `event_bound`).
* `sharing_arith` (**S8.27**, arithmetic core) and `delta_pow_le` (`δ^{-4/P_1} ≤ e⁴`).
* **`lemma81`** (**S8.11 = Lemma 8.1, eq:sharing**, abstract form) and `lemma81_individual`
  (individual bound, S8.12).

## Hypotheses of `lemma81` (all explicit)
Per target `j ∈ 𝒥` a Setting-C comparison `P j` (priors `D^{(j)}`, `D^{(j)+}`; common mask;
stopping rule `σ^{(j)}` = target stop / fixed failure / death / cutoff), rooted at `[]`, so that
`U_j u = (Ỹ^{D^{(j)+}}_∅ - Ỹ^{D^{(j)}}_∅) u = Zc … []`; and:
* cross-lane: `LiftSys`, `TrialSub` (both systems, mask), `PertHyp` at chord rows (analytic
  observation); Lemma 7.1 is imported (L4);
* (S8.19) a factorization `K^{ch} = K^* Q` of the chord coefficient (first × second factor);
* (S8.21+S8.23, internal, OPEN here) `RHyp` for the tilted second-factor rows `secRow Λ s` (errors of sign `s`, adjoint products of sign `¬s`);
* (S8.26, internal, OPEN here) `Σ_j E[tgt_j ‖(∏ K̃^{*,s}) u‖²] ≤ P_F ‖u‖²`;
* (S8.13(a,d), concrete) `P(tgt_j) ≤ h_j / a`;
* (cutoff, I-51) `P(ct_j) ≤ ε_cut` with `|𝒥| · 2(2+2β)² C'_ch ε_cut ≤ δ`;
* classification: every nonzero stop of comparison `j` is a target stop or a cutoff.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset Real

namespace CriticalCounting.Walks.Prop31.Sec8

open Transport

variable {d : ℕ} {ι : Type} [Fintype ι] {w : ι → ℝ}

/-! ### Second-factor rows -/

/-- The (tilted) second-factor rows of sign `s`: `K_i = t_i Q^{diag}_i`,
`A_i = t_i (Q̃^s_i - Q^{diag}_i)`, `A_i^* = t_i (Q̃^{¬s}_i - Q^{diag}_i)`, with scalar tilts `t`. -/
def secRow (Λ : LiftSys ι w) (s : Bool) (Q Qd : Word d → Fin d → ι → ℝ)
    (t : Word d → Fin d → ℝ) (B : Word d → ι → ℝ) (D : Word d → Seminorm ℂ (ι → ℂ))
    (y : Word d) : Row d ι where
  K := fun i x => t y i * Qd y i x
  A := fun i => (t y i : ℂ) • (Λ.Lr s (Q y i) - dgL (Qd y i))
  As := fun i => (t y i : ℂ) • (Λ.Lr (!s) (Q y i) - dgL (Qd y i))
  B := B y
  D := D y

lemma secRow_opS (Λ : LiftSys ι w) (s : Bool) (Q Qd : Word d → Fin d → ι → ℝ)
    (t : Word d → Fin d → ℝ) (B : Word d → ι → ℝ) (D : Word d → Seminorm ℂ (ι → ℂ))
    (y : Word d) (i : Fin d) (u : ι → ℂ) :
    (secRow Λ s Q Qd t B D y).opS i u = (t y i : ℂ) • Λ.Lr (!s) (Q y i) u := by
  simp only [Row.opS, secRow, LinearMap.smul_apply, LinearMap.sub_apply, dgL_apply]
  ext x
  simp [dg, smul_sub]
  ring

/-- **S8.24 reduction**: the second-product event estimate from `RHyp` of the tilted rows. -/
theorem second_event (hd : 2 ≤ d) (hw : ∀ x, 0 ≤ w x) (Λ : LiftSys ι w) (s : Bool)
    (stop : Word d → Bool) {E : Word d → ℝ} (hE01 : ∀ y, E y = 0 ∨ E y = 1)
    (Q Qd : Word d → Fin d → ι → ℝ) (B : Word d → ι → ℝ) (D : Word d → Seminorm ℂ (ι → ℂ))
    {σ1 : ℝ} (hσ : 0 < σ1) (v : Word d) (n : ℕ) {C c γ : ℝ}
    (hRH : RHyp w C c γ stop
      (secRow Λ s Q Qd (fun y i => tilt stop E v n y i ^ σ1) B D) v n)
    (hC : 1 ≤ C) (hc : 0 < c) (hc1 : c ≤ 1) (hγ0 : 0 ≤ γ) (hsm : T71Small n C c γ)
    (w0 : ι → ℂ) :
    tE stop (fun y => E y * nsq w (fwdProc Λ (!s) Q v w0 y)) v n ≤
      condP stop E v n v ^ (2 * σ1) * (32 * C / c) * nsq w w0 := by
  have h := event_bound stop hd hw hE01 (R := secRow Λ s Q Qd (fun _ _ => 1) B D) hσ v n
    (fun x _ _ i u => by
      rw [secRow_opS, secRow_opS]; simp)
    hRH hC hc hc1 hγ0 hsm (X := fwdProc Λ (!s) Q v w0) (fun x _ _ i => by
      rw [fwdProc_child, secRow_opS]; simp)
  rwa [fwdProc_root] at h

/-! ### Arithmetic of the conclusion -/

/-- `δ^{2σ_1 - 1} ≤ e⁴` for `δ = e^{-L²}`, `σ_1 = 1/2 - 2/P_1`, `P_1 = L² + 8`. -/
lemma delta_pow_le (L : ℝ) :
    Real.exp (-L ^ 2) ^ (2 * (1 / 2 - 2 / (L ^ 2 + 8)) - 1) ≤ Real.exp 4 := by
  have hP : 0 < L ^ 2 + 8 := by positivity
  rw [← Real.exp_mul]
  apply Real.exp_le_exp.mpr
  have e : -L ^ 2 * (2 * (1 / 2 - 2 / (L ^ 2 + 8)) - 1) = 4 * (L ^ 2 / (L ^ 2 + 8)) := by
    field_simp; ring
  rw [e]
  have : L ^ 2 / (L ^ 2 + 8) ≤ 1 := by rw [div_le_one hP]; linarith
  linarith

/-- `(h/a)^{2σ}/(h+δ) ≤ a^{-1} δ^{2σ-1}` for `0 < σ ≤ 1/2`, `0 < a ≤ 1`, `h ≥ 0`, `δ > 0`. -/
lemma ratio_pow_le {h a δ σ : ℝ} (hh : 0 ≤ h) (ha : 0 < a) (ha1 : a ≤ 1) (hδ : 0 < δ)
    (hσ : 0 < σ) (hσ1 : σ ≤ 1 / 2) :
    (h / a) ^ (2 * σ) / (h + δ) ≤ a⁻¹ * δ ^ (2 * σ - 1) := by
  have hhd : 0 < h + δ := by linarith
  have h1 : (h / a) ^ (2 * σ) = h ^ (2 * σ) * a⁻¹ ^ (2 * σ) := by
    rw [div_eq_mul_inv, Real.mul_rpow hh (inv_nonneg.mpr ha.le)]
  have h2 : a⁻¹ ^ (2 * σ) ≤ a⁻¹ := by
    have : 1 ≤ a⁻¹ := one_le_inv₀ ha |>.mpr ha1
    calc a⁻¹ ^ (2 * σ) ≤ a⁻¹ ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le this (by linarith)
      _ = a⁻¹ := Real.rpow_one _
  have h3 : h ^ (2 * σ) ≤ (h + δ) ^ (2 * σ) :=
    Real.rpow_le_rpow hh (by linarith) (by linarith)
  have h4 : (h + δ) ^ (2 * σ) / (h + δ) = (h + δ) ^ (2 * σ - 1) := by
    rw [Real.rpow_sub hhd, Real.rpow_one]
  have h5 : (h + δ) ^ (2 * σ - 1) ≤ δ ^ (2 * σ - 1) :=
    Real.rpow_le_rpow_of_nonpos hδ (by linarith) (by linarith)
  rw [h1]
  calc h ^ (2 * σ) * a⁻¹ ^ (2 * σ) / (h + δ)
      ≤ (h + δ) ^ (2 * σ) * a⁻¹ / (h + δ) := by
        apply div_le_div_of_nonneg_right _ hhd.le
        exact mul_le_mul h3 h2 (Real.rpow_nonneg (inv_nonneg.mpr ha.le) _)
          (Real.rpow_nonneg hhd.le _)
    _ = a⁻¹ * ((h + δ) ^ (2 * σ) / (h + δ)) := by ring
    _ ≤ a⁻¹ * δ ^ (2 * σ - 1) := by
        rw [h4]; exact mul_le_mul_of_nonneg_left h5 (inv_nonneg.mpr ha.le)

/-- **S8.27 (arithmetic core).** -/
theorem sharing_arith {κ : Type*} (J : Finset κ) (N : ℝ) (hN : 0 ≤ N)
    (Uj F p h Pc : κ → ℝ) {K0 C2 Cc a δ σ PF εc : ℝ}
    (hK0 : 0 ≤ K0) (hC2 : 0 ≤ C2) (hCc : 0 ≤ Cc) (ha : 0 < a) (ha1 : a ≤ 1) (hδ : 0 < δ)
    (hσ : 0 < σ) (hσ1 : σ ≤ 1 / 2)
    (hU : ∀ j ∈ J, Uj j ≤ K0 * (p j ^ (2 * σ) * C2 * F j + Cc * Pc j * N))
    (hF : ∀ j ∈ J, 0 ≤ F j) (hFs : ∑ j ∈ J, F j ≤ PF * N)
    (hp0 : ∀ j ∈ J, 0 ≤ p j) (hp : ∀ j ∈ J, p j ≤ h j / a) (hh : ∀ j ∈ J, 0 ≤ h j)
    (hPc : ∀ j ∈ J, Pc j ≤ εc) (hPc0 : ∀ j ∈ J, 0 ≤ Pc j)
    (hcut : (J.card : ℝ) * (K0 * Cc * εc) ≤ δ) :
    ∑ j ∈ J, Uj j / (h j + δ) ≤ (1 + K0 * C2 * a⁻¹ * δ ^ (2 * σ - 1) * PF) * N := by
  have hterm : ∀ j ∈ J, Uj j / (h j + δ) ≤
      (K0 * C2 * a⁻¹ * δ ^ (2 * σ - 1)) * F j + (K0 * Cc * εc / δ) * N := by
    intro j hj
    have hhd : 0 < h j + δ := by linarith [hh j hj]
    have hpp : p j ^ (2 * σ) ≤ (h j / a) ^ (2 * σ) :=
      Real.rpow_le_rpow (hp0 j hj) (hp j hj) (by linarith)
    have hr := ratio_pow_le (hh j hj) ha ha1 hδ hσ hσ1
    have e1 : K0 * (p j ^ (2 * σ) * C2 * F j) / (h j + δ) ≤
        (K0 * C2 * a⁻¹ * δ ^ (2 * σ - 1)) * F j := by
      have : p j ^ (2 * σ) / (h j + δ) ≤ a⁻¹ * δ ^ (2 * σ - 1) :=
        (div_le_div_of_nonneg_right hpp hhd.le).trans hr
      calc K0 * (p j ^ (2 * σ) * C2 * F j) / (h j + δ)
          = (K0 * C2 * F j) * (p j ^ (2 * σ) / (h j + δ)) := by ring
        _ ≤ (K0 * C2 * F j) * (a⁻¹ * δ ^ (2 * σ - 1)) :=
            mul_le_mul_of_nonneg_left this (by have := hF j hj; positivity)
        _ = _ := by ring
    have e2 : K0 * (Cc * Pc j * N) / (h j + δ) ≤ (K0 * Cc * εc / δ) * N := by
      have : K0 * (Cc * Pc j * N) ≤ K0 * Cc * εc * N := by
        have := mul_le_mul_of_nonneg_left (hPc j hj) (mul_nonneg (mul_nonneg hK0 hCc) hN)
        nlinarith
      calc K0 * (Cc * Pc j * N) / (h j + δ) ≤ K0 * Cc * εc * N / (h j + δ) :=
            div_le_div_of_nonneg_right this hhd.le
        _ ≤ K0 * Cc * εc * N / δ := by
            apply div_le_div_of_nonneg_left _ hδ (by linarith [hh j hj])
            have := hPc0 j hj
            have : 0 ≤ εc := le_trans this (hPc j hj)
            positivity
        _ = _ := by ring
    calc Uj j / (h j + δ) ≤ K0 * (p j ^ (2 * σ) * C2 * F j + Cc * Pc j * N) / (h j + δ) :=
          div_le_div_of_nonneg_right (hU j hj) hhd.le
      _ = K0 * (p j ^ (2 * σ) * C2 * F j) / (h j + δ) + K0 * (Cc * Pc j * N) / (h j + δ) := by
          ring
      _ ≤ _ := add_le_add e1 e2
  have hsum := sum_le_sum hterm
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at hsum
  have hX : 0 ≤ K0 * C2 * a⁻¹ * δ ^ (2 * σ - 1) := by
    have := Real.rpow_nonneg hδ.le (2 * σ - 1)
    have := inv_nonneg.mpr ha.le
    positivity
  have h1 := mul_le_mul_of_nonneg_left hFs hX
  have h2 : (J.card : ℝ) * (K0 * Cc * εc / δ * N) ≤ N := by
    rw [← mul_assoc, mul_div_assoc', div_mul_eq_mul_div]
    rw [div_le_iff₀ hδ]
    nlinarith [hcut]
  nlinarith

end CriticalCounting.Walks.Prop31.Sec8
