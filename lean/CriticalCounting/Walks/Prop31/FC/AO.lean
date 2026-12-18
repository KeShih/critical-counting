import CriticalCounting.Walks.Prop31.FC.Lifted
import CriticalCounting.Walks.Prop31.FC.AOCore

/-!
# FC/AO: the analytic observation, structured operator form (S7.2)

Lane L7 of the Prop 3.1 campaign. Blueprint B2 §6, S7.2 (with the corrections of review R-B2,
MINOR 3). Paper (`critical-counting-walks.tex`), §7, "Checking the perturbation bounds":

> Here is the local analytic observation used throughout. Suppose each entry of a row is analytic
> on a tube of width `r` about the real box … Replace the inputs by commuting operators differing
> by at most `γ ≤ r/4` in norm … include each offset error on `u` and its adjoint in `D(u)` by root
> sum of squares. Then the new row minus the original satisfies (eq:pert), with constants
> polynomial in the bounds and `1/r`. … If the domains and bounds are fixed, the constants in
> (eq:pert) are fixed.

Setting (`LiftSetting`): FC.0 — one similarity `Ψ` (same-sign lifts, B2 C2), real inputs
`z l : ι → [lo_l, hi_l]`, lifted symbols `w l` with `‖lift w_l − diag z_l‖ ≤ γ ≤ ρ/2`. For a
function `f` of the inputs, `S.lift f = lift (f ∘ w)` (`= f(Z̃)`) and `S.diag f = diag (f ∘ z)`
(`= f(Z)`).

Coefficient functions are allowed in *integral form* `C(ζ) = ∫₀¹ G(t, ζ) dt` with each `G(t, ·)`
holomorphic near the polyrectangle (`IsCoeffFamily`); this is exactly what the Taylor formulas of
S7.3 produce, and FC.8 is applied to each `G(t, ·)` separately (no parametric holomorphy is
needed). A holomorphic `C` is the special case `G(t, ·) = C`.

* `ao_row` (S7.2, first half of (eq:pert)): if `κ = κ⁰ + Σ_j C_j ξ_j` on the polyrectangle, then
  `A = κ(Z̃) − κ(Z)` satisfies `‖A u‖ + ‖A† u‖ ≤ C_row (D(u) + γ ‖B u‖)`,
  `C_row = 2 n (K₀ + K₁) M₁ (1 + c_B⁻¹)`.
* `ao_mean` (S7.2, second half of (eq:pert)): if `κ̄ = κ̄⁰ + Σ_j c_j ξ_j + Σ_{j,k} ξ_j C_{jk} ξ_k`
  with `|c_j| ≤ M' l`, then `|⟪v, Ā u⟫| ≤ C_mean (D(v)D(u) + ‖Bv‖D(u) + D(v)‖Bu‖ + γ‖Bv‖‖Bu‖)`,
  `C_mean = (n+1)² (K₀ + K₁)(M' + M₂)(1 + c_B⁻¹)²`.

Hypotheses on `B = diag b` and `D` (the forms that are actually true, R-B2 MINOR 3):
`c_B |ξ_j(z(a))| ≤ b(a)` for every `j` (implied by the paper's `B² ≥ c(|X|² + l²)`), `c_B l ≤ b(a)`;
`‖E_j u‖ ≤ D(u)` and `‖E_j† u‖ ≤ D(u)` for the offset errors `E_j = ξ_j(Z̃) − ξ_j(Z)`.
For affine offsets the offset errors are controlled by the input errors (`AOAffine.lean`).

## Deviations

* Per-offset hypotheses (rather than root-sum-of-squares ones); the constants therefore carry
  `n` and `(n+1)²` (`n` = number of offsets) in place of B2's `√n`, `n`. Polynomial either way.
* Offsets `ξ_j` may be arbitrary functions (affineness is not used in the operator algebra).
-/

noncomputable section

namespace CriticalCounting.Walks.Prop31.FC

open Complex Set CriticalCounting.Nonlinear ComplexConjugate intervalIntegral
open scoped Interval

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}

/-- The setting FC.0 of the functional calculus: one similarity, real inputs in boxes, lifted
symbols within `γ ≤ ρ/2` of the inputs in operator norm. -/
structure LiftSetting (ι : Type*) [Fintype ι] [DecidableEq ι] (N : ℕ) where
  Ψ : EuclideanSpace ℂ ι ≃L[ℂ] EuclideanSpace ℂ ι
  lo : Fin N → ℝ
  hi : Fin N → ℝ
  ρ : ℝ
  γ : ℝ
  z : Fin N → ι → ℝ
  w : Fin N → ι → ℂ
  hρ : 0 < ρ
  hγ0 : 0 ≤ γ
  hγ : γ ≤ ρ / 2
  hlh : ∀ l, lo l ≤ hi l
  hz : ∀ l a, z l a ∈ Icc (lo l) (hi l)
  hzw : ∀ l, ‖liftCLM Ψ (w l) - diagCLM (fun a => (z l a : ℂ))‖ ≤ γ

namespace LiftSetting

variable (S : LiftSetting ι N)

/-- `f(Z̃) = lift (f ∘ w)`. -/
def lift (f : (Fin N → ℂ) → ℂ) : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι :=
  liftCLM S.Ψ (fun a => f (fun l => S.w l a))

/-- `f(Z) = diag (f ∘ z)`. -/
def diag (f : (Fin N → ℂ) → ℂ) : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι :=
  diagCLM (fun a => f (fun l => (S.z l a : ℂ)))

/-- The lifted points `w(a)` lie in the polyrectangle (FC.3). -/
lemma w_mem (a : ι) : (fun l => S.w l a) ∈ polyRect S.lo S.hi S.ρ := by
  intro l
  obtain ⟨b, hb⟩ := exists_near_of_lift S.Ψ _ _ (S.hzw l) a
  obtain ⟨h1, h2, h3, h4⟩ := inOpenRect_of_near (ρ := S.ρ) (γ := S.γ) (by linarith [S.hγ, S.hρ]) (S.hz l b) hb
  simp only [cLo, cHi] at h1 h2 h3 h4
  exact ⟨⟨h1.le, h2.le⟩, ⟨h3.le, h4.le⟩⟩

lemma z_mem (a : ι) : (fun l => (S.z l a : ℂ)) ∈ polyRect S.lo S.hi S.ρ := by
  intro l
  have := S.hz l a
  simp only [Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨⟨by linarith [this.1, S.hρ], by linarith [this.2, S.hρ]⟩, ⟨by linarith [S.hρ],
    S.hρ.le⟩⟩

lemma lift_congr {f g : (Fin N → ℂ) → ℂ} (h : EqOn f g (polyRect S.lo S.hi S.ρ)) :
    S.lift f = S.lift g := by
  unfold lift; congr 1; funext a; exact h (S.w_mem a)

lemma diag_congr {f g : (Fin N → ℂ) → ℂ} (h : EqOn f g (polyRect S.lo S.hi S.ρ)) :
    S.diag f = S.diag g := by
  unfold diag; congr 1; funext a; exact h (S.z_mem a)

lemma lift_mul (f g : (Fin N → ℂ) → ℂ) : S.lift (fun ζ => f ζ * g ζ) = S.lift f * S.lift g :=
  liftCLM_mul _ _ _

lemma diag_mul (f g : (Fin N → ℂ) → ℂ) : S.diag (fun ζ => f ζ * g ζ) = S.diag f * S.diag g :=
  diagCLM_mul _ _

lemma lift_add (f g : (Fin N → ℂ) → ℂ) : S.lift (fun ζ => f ζ + g ζ) = S.lift f + S.lift g :=
  liftCLM_add _ _ _

lemma diag_add (f g : (Fin N → ℂ) → ℂ) : S.diag (fun ζ => f ζ + g ζ) = S.diag f + S.diag g :=
  diagCLM_add _ _

lemma lift_const (c : ℂ) : S.lift (fun _ => c) = c • 1 := liftCLM_const _ c

lemma diag_const (c : ℂ) : S.diag (fun _ => c) = c • 1 := diagCLM_const c

lemma lift_sum {κ : Type*} (s : Finset κ) (f : κ → (Fin N → ℂ) → ℂ) :
    S.lift (fun ζ => ∑ k ∈ s, f k ζ) = ∑ k ∈ s, S.lift (f k) := liftCLM_sum _ _ _

lemma diag_sum {κ : Type*} (s : Finset κ) (f : κ → (Fin N → ℂ) → ℂ) :
    S.diag (fun ζ => ∑ k ∈ s, f k ζ) = ∑ k ∈ s, S.diag (f k) := diagCLM_sum _ _

lemma lift_comm (f g : (Fin N → ℂ) → ℂ) : S.lift f * S.lift g = S.lift g * S.lift f :=
  liftCLM_comm _ _ _

lemma diag_comm (f g : (Fin N → ℂ) → ℂ) : S.diag f * S.diag g = S.diag g * S.diag f := by
  rw [← diag_mul, ← diag_mul]; simp_rw [mul_comm]

/-- FC.8 in the setting, for a holomorphic coefficient function. -/
lemma fun_bounds {f : (Fin N → ℂ) → ℂ} {U : Set (Fin N → ℂ)} (hU : IsOpen U)
    (hRU : polyRect S.lo S.hi S.ρ ⊆ U) (hf : DifferentiableOn ℂ f U) {M : ℝ}
    (hM : ∀ ζ ∈ polyBdry S.lo S.hi S.ρ, ‖f ζ‖ ≤ M) :
    ‖S.lift f‖ ≤ K0 S.lo S.hi S.ρ * M ∧
      ‖S.lift f - S.diag f‖ ≤ K1 S.lo S.hi S.ρ * M * S.γ :=
  lifted_fun_bounds S.Ψ S.hρ S.hγ S.hlh S.z S.w S.hz S.hzw hU hRU hf hM

end LiftSetting

/-- A coefficient function given in integral form `C(ζ) = ∫₀¹ G(t, ζ) dt`: each `G(t, ·)`
(`t ∈ [0,1]`) is holomorphic on an open set containing the polyrectangle and bounded by `M` on
the contours, and `t ↦ G(t, ζ)` is continuous on `[0,1]` for `ζ` in the polyrectangle. -/
def IsCoeffFamily (lo hi : Fin N → ℝ) (ρ : ℝ) (G : ℝ → (Fin N → ℂ) → ℂ) (M : ℝ) : Prop :=
  (∀ t ∈ Icc (0 : ℝ) 1, ∃ U, IsOpen U ∧ polyRect lo hi ρ ⊆ U ∧ DifferentiableOn ℂ (G t) U) ∧
  (∀ t ∈ Icc (0 : ℝ) 1, ∀ ζ ∈ polyBdry lo hi ρ, ‖G t ζ‖ ≤ M) ∧
  (∀ ζ ∈ polyRect lo hi ρ, ContinuousOn (fun t => G t ζ) (Icc 0 1))

/-- A holomorphic coefficient function bounded by `M` on the contours. -/
def IsCoeffFun (lo hi : Fin N → ℝ) (ρ : ℝ) (c : (Fin N → ℂ) → ℂ) (M : ℝ) : Prop :=
  (∃ U, IsOpen U ∧ polyRect lo hi ρ ⊆ U ∧ DifferentiableOn ℂ c U) ∧
  (∀ ζ ∈ polyBdry lo hi ρ, ‖c ζ‖ ≤ M)

lemma IsCoeffFun.const_family {lo hi : Fin N → ℝ} {ρ : ℝ} {c : (Fin N → ℂ) → ℂ} {M : ℝ}
    (h : IsCoeffFun lo hi ρ c M) : IsCoeffFamily lo hi ρ (fun _ => c) M :=
  ⟨fun _ _ => h.1, fun _ _ => h.2, fun _ _ => continuousOn_const⟩

/-- Lifting commutes with the `t`-integral (finite dimensions). -/
lemma liftCLM_intervalIntegral (Ψ : EuclideanSpace ℂ ι ≃L[ℂ] EuclideanSpace ℂ ι)
    (g : ℝ → ι → ℂ) (hg : ∀ a, ContinuousOn (fun t => g t a) (Icc 0 1)) :
    liftCLM Ψ (fun a => ∫ t in (0 : ℝ)..1, g t a) = ∫ t in (0 : ℝ)..1, liftCLM Ψ (g t) ∧
      IntervalIntegrable (fun t => liftCLM Ψ (g t)) MeasureTheory.volume 0 1 := by
  have hgc : ContinuousOn g (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]; exact continuousOn_pi.mpr hg
  have hgi : IntervalIntegrable g MeasureTheory.volume 0 1 := hgc.intervalIntegrable
  set L : (ι → ℂ) →L[ℂ] (EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) :=
    LinearMap.toContinuousLinearMap (liftLM Ψ)
  have hL : ∀ f, L f = liftCLM Ψ f := fun _ => rfl
  have hpt : (fun a => ∫ t in (0 : ℝ)..1, g t a) = ∫ t in (0 : ℝ)..1, g t := by
    funext a
    have := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) a).intervalIntegral_comp_comm
      hgi
    simpa using this
  refine ⟨?_, ?_⟩
  · rw [hpt, ← hL, ← L.intervalIntegral_comp_comm hgi]
    simp only [hL]
  · exact (L.continuous.comp_continuousOn hgc).intervalIntegrable

namespace LiftSetting

variable (S : LiftSetting ι N)

/-- FC.8 for a coefficient function in integral form. -/
lemma family_bounds {G : ℝ → (Fin N → ℂ) → ℂ} {M : ℝ}
    (hG : IsCoeffFamily S.lo S.hi S.ρ G M) :
    ‖S.lift (fun ζ => ∫ t in (0 : ℝ)..1, G t ζ)‖ ≤ K0 S.lo S.hi S.ρ * M ∧
      ‖S.lift (fun ζ => ∫ t in (0 : ℝ)..1, G t ζ) - S.diag (fun ζ => ∫ t in (0 : ℝ)..1, G t ζ)‖
        ≤ K1 S.lo S.hi S.ρ * M * S.γ := by
  obtain ⟨hGd, hGb, hGc⟩ := hG
  obtain ⟨e1, i1⟩ := liftCLM_intervalIntegral S.Ψ (fun t a => G t (fun l => S.w l a))
    (fun a => hGc _ (S.w_mem a))
  obtain ⟨e2, i2⟩ := liftCLM_intervalIntegral (ContinuousLinearEquiv.refl ℂ _)
    (fun t a => G t (fun l => (S.z l a : ℂ))) (fun a => hGc _ (S.z_mem a))
  simp only [liftCLM_refl] at e2 i2
  have hb : ∀ t ∈ Icc (0 : ℝ) 1, ‖S.lift (G t)‖ ≤ K0 S.lo S.hi S.ρ * M ∧
      ‖S.lift (G t) - S.diag (G t)‖ ≤ K1 S.lo S.hi S.ρ * M * S.γ := by
    intro t ht
    obtain ⟨U, hU, hRU, hd⟩ := hGd t ht
    exact S.fun_bounds hU hRU hd (hGb t ht)
  have hsub : ∀ t ∈ Ι (0 : ℝ) 1, t ∈ Icc (0 : ℝ) 1 := fun t ht => by
    rw [uIoc_of_le zero_le_one] at ht; exact ⟨ht.1.le, ht.2⟩
  constructor
  · unfold lift
    rw [e1]
    refine (norm_integral_le_of_norm_le_const fun t ht => (hb t (hsub t ht)).1).trans ?_
    simp
  · unfold lift diag
    rw [e1, e2, ← intervalIntegral.integral_sub i1 i2]
    refine (norm_integral_le_of_norm_le_const fun t ht => (hb t (hsub t ht)).2).trans ?_
    simp

end LiftSetting

end CriticalCounting.Walks.Prop31.FC
