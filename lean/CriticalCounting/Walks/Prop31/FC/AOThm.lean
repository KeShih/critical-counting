import CriticalCounting.Walks.Prop31.FC.AO

/-!
# FC/AOThm: the analytic observation ⇒ (eq:pert) (S7.2)

Lane L7 of the Prop 3.1 campaign. Blueprint B2 §6, S7.2, with review R-B2 MINOR 3 applied. Paper
(`critical-counting-walks.tex`), §7, "Checking the perturbation bounds" (see `AO.lean` for the
quotation). The setting and the coefficient hypotheses are in `AO.lean`; the algebra is in
`AOCore.lean`.

* `ao_row`: `‖A u‖ + ‖A† u‖ ≤ 2n (K₀+K₁) M₁ (1+c_B⁻¹) (D(u) + γ‖Bu‖)` for `A = κ(Z̃) − κ(Z)`,
  `κ = κ⁰ + Σ_j C_j ξ_j` on the polyrectangle (hypothesis (A1)).
* `offsetErr_affine`: for affine offsets, input-error bounds give the offset-error hypothesis
  (`D = Λ D'`, `Λ ≥ Σ_l |lam_{jl}|`), review R-B2 MINOR 3(b).
* `ao_mean`: `|⟪v, Ā u⟫| ≤ (n+1)² (K₀+K₁)(M'+M₂)(1+c_B⁻¹)² (D(v)D(u) + ‖Bv‖D(u) + D(v)‖Bu‖ +
  γ‖Bv‖‖Bu‖)` for `Ā = κ̄(Z̃) − κ̄(Z)`, `κ̄ = κ̄⁰ + Σ_j c_j ξ_j + Σ_{j,k} ξ_j C_{jk} ξ_k` (hypothesis (A2)).

The constants are polynomial in `1/ρ` (through `K₀`, `K₁`), the coefficient bounds and `c_B⁻¹`
(fixed number of inputs and offsets), and fixed when these are fixed.

## Deviations

See `AO.lean` (per-offset hypotheses, constants with `n`, `(n+1)²`). `M₁, M', M₂, l ≥ 0` are
assumed explicitly.
-/

noncomputable section

namespace CriticalCounting.Walks.Prop31.FC

open Complex Set CriticalCounting.Nonlinear ComplexConjugate

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}

namespace LiftSetting

variable (S : LiftSetting ι N)

/-- The diagonal offsets are controlled by `B`: `‖ξ_j(Z) u‖, ‖ξ_j(Z)† u‖ ≤ c_B⁻¹ ‖B u‖`. -/
lemma offset_le {f : (Fin N → ℂ) → ℂ} (bB : ι → ℝ) {cB : ℝ} (hcB : 0 < cB)
    (hB : ∀ a, cB * ‖f (fun l => (S.z l a : ℂ))‖ ≤ bB a) (u : EuclideanSpace ℂ ι) :
    ‖S.diag f u‖ ≤ cB⁻¹ * ‖diagCLM (fun a => (bB a : ℂ)) u‖ ∧
      ‖ContinuousLinearMap.adjoint (S.diag f) u‖ ≤ cB⁻¹ * ‖diagCLM (fun a => (bB a : ℂ)) u‖ := by
  have hpt : ∀ a, ‖f (fun l => (S.z l a : ℂ))‖ ≤ cB⁻¹ * ‖((bB a : ℝ) : ℂ)‖ := by
    intro a
    rw [Complex.norm_real, Real.norm_eq_abs, le_inv_mul_iff₀ hcB]
    exact (hB a).trans (le_abs_self _)
  refine ⟨norm_diagCLM_apply_le_of_le (inv_nonneg.mpr hcB.le) hpt u, ?_⟩
  rw [diag, adjoint_diagCLM]
  exact norm_diagCLM_apply_le_of_le (inv_nonneg.mpr hcB.le) (fun a => by
    rw [RCLike.norm_conj]; exact hpt a) u

/-- `l ‖u‖ ≤ c_B⁻¹ ‖B u‖` from `c_B l ≤ b`. -/
lemma l_le (bB : ι → ℝ) {cB l : ℝ} (hcB : 0 < cB) (hl : 0 ≤ l) (hBl : ∀ a, cB * l ≤ bB a)
    (u : EuclideanSpace ℂ ι) : l * ‖u‖ ≤ cB⁻¹ * ‖diagCLM (fun a => (bB a : ℂ)) u‖ := by
  have h := norm_diagCLM_apply_le_of_le (g := fun _ => (l : ℂ)) (h := fun a => (bB a : ℂ))
    (inv_nonneg.mpr hcB.le) (fun a => by
      rw [Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hl, Real.norm_eq_abs,
        le_inv_mul_iff₀ hcB]
      exact (hBl a).trans (le_abs_self _)) u
  rwa [diagCLM_const, smul_apply, one_apply_eq_self, norm_smul,
    Complex.norm_real, Real.norm_of_nonneg hl] at h

/-- **S7.2, row part ((eq:pert), first half).** -/
theorem ao_row {n : ℕ} (ξ : Fin n → (Fin N → ℂ) → ℂ) (κ : (Fin N → ℂ) → ℂ) (κ0 : ℂ)
    (G : Fin n → ℝ → (Fin N → ℂ) → ℂ) {M1 : ℝ} (hM1 : 0 ≤ M1)
    (hκ : ∀ ζ ∈ polyRect S.lo S.hi S.ρ,
      κ ζ = κ0 + ∑ j, (∫ t in (0 : ℝ)..1, G j t ζ) * ξ j ζ)
    (hG : ∀ j, IsCoeffFamily S.lo S.hi S.ρ (G j) M1)
    (bB : ι → ℝ) {cB : ℝ} (hcB : 0 < cB)
    (hB : ∀ a j, cB * ‖ξ j (fun l => (S.z l a : ℂ))‖ ≤ bB a)
    (D : EuclideanSpace ℂ ι → ℝ) (hD0 : ∀ u, 0 ≤ D u)
    (hD : ∀ j u, ‖(S.lift (ξ j) - S.diag (ξ j)) u‖ ≤ D u ∧
      ‖ContinuousLinearMap.adjoint (S.lift (ξ j) - S.diag (ξ j)) u‖ ≤ D u)
    (u : EuclideanSpace ℂ ι) :
    ‖(S.lift κ - S.diag κ) u‖ + ‖ContinuousLinearMap.adjoint (S.lift κ - S.diag κ) u‖ ≤
      2 * n * (K0 S.lo S.hi S.ρ + K1 S.lo S.hi S.ρ) * M1 * (1 + cB⁻¹) *
        (D u + S.γ * ‖diagCLM (fun a => (bB a : ℂ)) u‖) := by
  set Cf : Fin n → (Fin N → ℂ) → ℂ := fun j ζ => ∫ t in (0 : ℝ)..1, G j t ζ with hCf
  have hlift : S.lift κ = κ0 • (1 : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) +
      ∑ j, S.lift (Cf j) * S.lift (ξ j) := by
    rw [S.lift_congr (g := fun ζ => κ0 + ∑ j, Cf j ζ * ξ j ζ) hκ,
      S.lift_add (fun _ => κ0) (fun ζ => ∑ j, Cf j ζ * ξ j ζ), S.lift_const,
      S.lift_sum Finset.univ (fun j ζ => Cf j ζ * ξ j ζ)]
    simp_rw [S.lift_mul]
  have hdiag : S.diag κ = κ0 • (1 : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) +
      ∑ j, S.diag (Cf j) * S.diag (ξ j) := by
    rw [S.diag_congr (g := fun ζ => κ0 + ∑ j, Cf j ζ * ξ j ζ) hκ,
      S.diag_add (fun _ => κ0) (fun ζ => ∑ j, Cf j ζ * ξ j ζ), S.diag_const,
      S.diag_sum Finset.univ (fun j ζ => Cf j ζ * ξ j ζ)]
    simp_rw [S.diag_mul]
  have hK0 := K0_nonneg S.hρ.le S.hlh
  have hK1 := K1_nonneg S.hρ.le S.hlh
  have hβ : 0 ≤ cB⁻¹ := inv_nonneg.mpr hcB.le
  have key := core_row (fun j => S.lift (ξ j)) (fun j => S.diag (ξ j))
    (fun j => S.lift (ξ j) - S.diag (ξ j)) (fun j => S.lift (Cf j)) (fun j => S.diag (Cf j)) κ0
    (fun j => by abel) (fun j => S.lift_comm _ _) (fun j => S.diag_comm _ _)
    (a0 := K0 S.lo S.hi S.ρ * M1) (a1 := K1 S.lo S.hi S.ρ * M1) (β := cB⁻¹) (γ := S.γ)
    (by positivity) (by positivity) S.hγ0
    (fun j => (S.family_bounds (hG j)).1) (fun j => (S.family_bounds (hG j)).2)
    (fun u => ‖diagCLM (fun a => (bB a : ℂ)) u‖) D
    (fun j u => S.offset_le bB hcB (fun a => hB a j) u) hD u
  rw [hlift, hdiag]
  refine key.trans ?_
  have hbu : 0 ≤ ‖diagCLM (fun a => (bB a : ℂ)) u‖ := norm_nonneg _
  have hDu := hD0 u
  have hγ := S.hγ0
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have e1 : K0 S.lo S.hi S.ρ * M1 * D u ≤
      (K0 S.lo S.hi S.ρ + K1 S.lo S.hi S.ρ) * M1 * (1 + cB⁻¹) * D u := by
    have : K0 S.lo S.hi S.ρ * M1 ≤ (K0 S.lo S.hi S.ρ + K1 S.lo S.hi S.ρ) * M1 * (1 + cB⁻¹) := by
      nlinarith [mul_nonneg (mul_nonneg hK0 hM1) hβ, mul_nonneg hK1 hM1,
        mul_nonneg (mul_nonneg hK1 hM1) hβ]
    exact mul_le_mul_of_nonneg_right this hDu
  have e2 : K1 S.lo S.hi S.ρ * M1 * cB⁻¹ * S.γ * ‖diagCLM (fun a => (bB a : ℂ)) u‖ ≤
      (K0 S.lo S.hi S.ρ + K1 S.lo S.hi S.ρ) * M1 * (1 + cB⁻¹) *
        (S.γ * ‖diagCLM (fun a => (bB a : ℂ)) u‖) := by
    have : K1 S.lo S.hi S.ρ * M1 * cB⁻¹ ≤
        (K0 S.lo S.hi S.ρ + K1 S.lo S.hi S.ρ) * M1 * (1 + cB⁻¹) := by
      nlinarith [mul_nonneg (mul_nonneg hK0 hM1) hβ, mul_nonneg hK0 hM1, mul_nonneg hK1 hM1]
    have := mul_le_mul_of_nonneg_right this (mul_nonneg hγ hbu)
    linarith
  calc 2 * n * (K0 S.lo S.hi S.ρ * M1 * D u + K1 S.lo S.hi S.ρ * M1 * cB⁻¹ * S.γ *
        ‖diagCLM (fun a => (bB a : ℂ)) u‖)
      ≤ 2 * n * ((K0 S.lo S.hi S.ρ + K1 S.lo S.hi S.ρ) * M1 * (1 + cB⁻¹) * D u +
          (K0 S.lo S.hi S.ρ + K1 S.lo S.hi S.ρ) * M1 * (1 + cB⁻¹) *
            (S.γ * ‖diagCLM (fun a => (bB a : ℂ)) u‖)) := by gcongr
    _ = _ := by ring

/-- **S7.2, mean part ((eq:pert), second half).** -/
theorem ao_mean {n : ℕ} (ξ : Fin n → (Fin N → ℂ) → ℂ) (κb : (Fin N → ℂ) → ℂ) (κb0 : ℂ)
    (c : Fin n → (Fin N → ℂ) → ℂ) (H : Fin n → Fin n → ℝ → (Fin N → ℂ) → ℂ)
    {M' M2 l : ℝ} (hM' : 0 ≤ M') (hM2 : 0 ≤ M2) (hl : 0 ≤ l)
    (hκb : ∀ ζ ∈ polyRect S.lo S.hi S.ρ, κb ζ = κb0 + ∑ j, c j ζ * ξ j ζ +
      ∑ j, ∑ k, ξ j ζ * (∫ t in (0 : ℝ)..1, H j k t ζ) * ξ k ζ)
    (hc : ∀ j, IsCoeffFun S.lo S.hi S.ρ (c j) (M' * l))
    (hH : ∀ j k, IsCoeffFamily S.lo S.hi S.ρ (H j k) M2)
    (bB : ι → ℝ) {cB : ℝ} (hcB : 0 < cB)
    (hB : ∀ a j, cB * ‖ξ j (fun l => (S.z l a : ℂ))‖ ≤ bB a) (hBl : ∀ a, cB * l ≤ bB a)
    (D : EuclideanSpace ℂ ι → ℝ) (hD0 : ∀ u, 0 ≤ D u)
    (hD : ∀ j u, ‖(S.lift (ξ j) - S.diag (ξ j)) u‖ ≤ D u ∧
      ‖ContinuousLinearMap.adjoint (S.lift (ξ j) - S.diag (ξ j)) u‖ ≤ D u)
    (u v : EuclideanSpace ℂ ι) :
    ‖inner ℂ v ((S.lift κb - S.diag κb) u)‖ ≤
      (n + 1) ^ 2 * (K0 S.lo S.hi S.ρ + K1 S.lo S.hi S.ρ) * (M' + M2) * (1 + cB⁻¹) ^ 2 *
        (D v * D u + ‖diagCLM (fun a => (bB a : ℂ)) v‖ * D u +
          D v * ‖diagCLM (fun a => (bB a : ℂ)) u‖ +
          S.γ * ‖diagCLM (fun a => (bB a : ℂ)) v‖ * ‖diagCLM (fun a => (bB a : ℂ)) u‖) := by
  set Cf : Fin n → Fin n → (Fin N → ℂ) → ℂ := fun j k ζ => ∫ t in (0 : ℝ)..1, H j k t ζ
    with hCf
  have hlift : S.lift κb = κb0 • (1 : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) +
      ∑ j, S.lift (c j) * S.lift (ξ j) +
      ∑ j, ∑ k, S.lift (ξ j) * S.lift (Cf j k) * S.lift (ξ k) := by
    rw [S.lift_congr (g := fun ζ => (κb0 + ∑ j, c j ζ * ξ j ζ) +
      ∑ j, ∑ k, ξ j ζ * Cf j k ζ * ξ k ζ) hκb,
      S.lift_add (fun ζ => κb0 + ∑ j, c j ζ * ξ j ζ) (fun ζ => ∑ j, ∑ k, ξ j ζ * Cf j k ζ * ξ k ζ),
      S.lift_add (fun _ => κb0) (fun ζ => ∑ j, c j ζ * ξ j ζ), S.lift_const,
      S.lift_sum Finset.univ (fun j ζ => c j ζ * ξ j ζ),
      S.lift_sum Finset.univ (fun j ζ => ∑ k, ξ j ζ * Cf j k ζ * ξ k ζ)]
    simp_rw [S.lift_sum, S.lift_mul]
  have hdiag : S.diag κb = κb0 • (1 : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) +
      ∑ j, S.diag (c j) * S.diag (ξ j) +
      ∑ j, ∑ k, S.diag (ξ j) * S.diag (Cf j k) * S.diag (ξ k) := by
    rw [S.diag_congr (g := fun ζ => (κb0 + ∑ j, c j ζ * ξ j ζ) +
      ∑ j, ∑ k, ξ j ζ * Cf j k ζ * ξ k ζ) hκb,
      S.diag_add (fun ζ => κb0 + ∑ j, c j ζ * ξ j ζ) (fun ζ => ∑ j, ∑ k, ξ j ζ * Cf j k ζ * ξ k ζ),
      S.diag_add (fun _ => κb0) (fun ζ => ∑ j, c j ζ * ξ j ζ), S.diag_const,
      S.diag_sum Finset.univ (fun j ζ => c j ζ * ξ j ζ),
      S.diag_sum Finset.univ (fun j ζ => ∑ k, ξ j ζ * Cf j k ζ * ξ k ζ)]
    simp_rw [S.diag_sum, S.diag_mul]
  have hK0 := K0_nonneg S.hρ.le S.hlh
  have hK1 := K1_nonneg S.hρ.le S.hlh
  have hβ : 0 ≤ cB⁻¹ := inv_nonneg.mpr hcB.le
  have hcb : ∀ j, ‖S.lift (c j)‖ ≤ K0 S.lo S.hi S.ρ * M' * l ∧
      ‖S.lift (c j) - S.diag (c j)‖ ≤ K1 S.lo S.hi S.ρ * M' * l * S.γ := by
    intro j
    obtain ⟨⟨U, hU, hRU, hd⟩, hb⟩ := hc j
    obtain ⟨h1, h2⟩ := S.fun_bounds hU hRU hd hb
    exact ⟨h1.trans_eq (by ring), h2.trans_eq (by ring)⟩
  have key := core_mean (fun j => S.lift (ξ j)) (fun j => S.diag (ξ j))
    (fun j => S.lift (ξ j) - S.diag (ξ j)) (fun j => S.lift (c j)) (fun j => S.diag (c j))
    (fun j k => S.lift (Cf j k)) (fun j k => S.diag (Cf j k)) κb0 (fun j => by abel)
    (a0 := K0 S.lo S.hi S.ρ * M2) (a1 := K1 S.lo S.hi S.ρ * M2)
    (b0 := K0 S.lo S.hi S.ρ * M') (b1 := K1 S.lo S.hi S.ρ * M') (β := cB⁻¹) (γ := S.γ) (l := l)
    (by positivity) (by positivity) (by positivity) (by positivity) hβ S.hγ0 hl
    (fun j => (hcb j).1) (fun j => (hcb j).2)
    (fun j k => (S.family_bounds (hH j k)).1) (fun j k => (S.family_bounds (hH j k)).2)
    (fun u => ‖diagCLM (fun a => (bB a : ℂ)) u‖) D (fun _ => norm_nonneg _) hD0
    (fun j u => S.offset_le bB hcB (fun a => hB a j) u) hD
    (fun u => l_le bB hcB hl hBl u) u v
  rw [hlift, hdiag]
  refine key.trans (le_of_eq ?_)
  ring

/-- **Offset errors from input errors** (review R-B2, MINOR 3(b)): for affine offsets
`ξ_j(ζ) = Σ_l lam_{jl} ζ_l + μ_j` with `Σ_l |lam_{jl}| ≤ Λ`, a bound `D'` on the *input* errors
`‖(Z̃_l − Z_l) u‖, ‖(Z̃_l − Z_l)† u‖ ≤ D'(u)` gives the offset-error hypothesis of `ao_row`/`ao_mean`
with `D = Λ D'`. -/
lemma offsetErr_affine {n : ℕ} (lam : Fin n → Fin N → ℂ) (μ : Fin n → ℂ) {Λ : ℝ}
    (hΛ : ∀ j, ∑ l, ‖lam j l‖ ≤ Λ) (D' : EuclideanSpace ℂ ι → ℝ) (hD'0 : ∀ u, 0 ≤ D' u)
    (hD' : ∀ l u, ‖(liftCLM S.Ψ (S.w l) - diagCLM (fun a => (S.z l a : ℂ))) u‖ ≤ D' u ∧
      ‖ContinuousLinearMap.adjoint (liftCLM S.Ψ (S.w l) - diagCLM (fun a => (S.z l a : ℂ))) u‖
        ≤ D' u) (j : Fin n) (u : EuclideanSpace ℂ ι) :
    ‖(S.lift (fun ζ => ∑ l, lam j l * ζ l + μ j) - S.diag (fun ζ => ∑ l, lam j l * ζ l + μ j)) u‖
        ≤ Λ * D' u ∧
      ‖ContinuousLinearMap.adjoint (S.lift (fun ζ => ∑ l, lam j l * ζ l + μ j) -
        S.diag (fun ζ => ∑ l, lam j l * ζ l + μ j)) u‖ ≤ Λ * D' u := by
  set T : Fin N → (EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) := fun l =>
    liftCLM S.Ψ (S.w l) - diagCLM (fun a => (S.z l a : ℂ)) with hT
  have he : S.lift (fun ζ => ∑ l, lam j l * ζ l + μ j) - S.diag (fun ζ => ∑ l, lam j l * ζ l + μ j)
      = ∑ l, lam j l • T l := by
    rw [S.lift_add (fun ζ => ∑ l, lam j l * ζ l) (fun _ => μ j),
      S.diag_add (fun ζ => ∑ l, lam j l * ζ l) (fun _ => μ j), S.lift_const, S.diag_const,
      S.lift_sum Finset.univ (fun l ζ => lam j l * ζ l),
      S.diag_sum Finset.univ (fun l ζ => lam j l * ζ l)]
    simp only [hT, smul_sub, Finset.sum_sub_distrib]
    have h1 : ∀ l, S.lift (fun ζ => lam j l * ζ l) = lam j l • liftCLM S.Ψ (S.w l) := fun l =>
      liftCLM_smul S.Ψ (lam j l) (S.w l)
    have h2 : ∀ l, S.diag (fun ζ => lam j l * ζ l) =
        lam j l • diagCLM (fun a => (S.z l a : ℂ)) := fun l =>
      diagCLM_smul (lam j l) (fun a => (S.z l a : ℂ))
    simp only [h1, h2]
    abel
  have hΛ0 : ∀ g : Fin N → ℝ, (∀ l, g l ≤ D' u) → ∑ l, ‖lam j l‖ * g l ≤ Λ * D' u := by
    intro g hg
    calc ∑ l, ‖lam j l‖ * g l ≤ ∑ l, ‖lam j l‖ * D' u :=
          Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (hg l) (norm_nonneg _)
      _ = (∑ l, ‖lam j l‖) * D' u := by rw [Finset.sum_mul]
      _ ≤ Λ * D' u := mul_le_mul_of_nonneg_right (hΛ j) (hD'0 u)
  rw [he]
  constructor
  · rw [sum_apply]
    refine (norm_sum_le _ _).trans ?_
    simp only [smul_apply, norm_smul]
    exact hΛ0 _ fun l => (hD' l u).1
  · rw [map_sum, sum_apply]
    refine (norm_sum_le _ _).trans ?_
    simp only [map_smulₛₗ, smul_apply, norm_smul, starRingEnd_apply,
      norm_star]
    exact hΛ0 _ fun l => (hD' l u).2

end LiftSetting

end CriticalCounting.Walks.Prop31.FC
