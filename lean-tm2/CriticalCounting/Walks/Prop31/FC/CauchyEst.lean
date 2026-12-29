import CriticalCounting.Walks.Prop31.FC.Iter
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-!
# FC/CauchyEst: Cauchy estimates for directional derivatives on polyrectangles (S7.3)

Lane L7 of the Prop 3.1 campaign. Blueprint B2 §6, S7.3 (proof, "Cauchy estimates"): for
`w ∈ R_{r/2}` the disc of radius `r/2` about `w` in each coordinate direction lies in `R_r`, so the
one-variable Cauchy estimate gives `|∂_l κ(w)| ≤ 2M/r`; applying it twice with radii `r/4` gives
`|∂_l ∂_m κ| ≤ 16 M / r²` on `R_{r/2}`.

* `norm_fderiv_le_of_disc`: if `f` is holomorphic on an open `U`, and for every coordinate `l`
  the closed disc `{y + s e_l : |s| ≤ δ}` lies in `U` with `|f| ≤ K` there, then
  `|Df(y)[v]| ≤ ‖v‖₁ K / δ`.
* `polyRect_mono`, `add_single_mem_polyRect`, `polyRect_convex_comb` (geometry of `R_ρ`).
* `norm_D1_le`: `|Df(y)[v]| ≤ ‖v‖₁ K / δ` for `y ∈ R_a`, `|f| ≤ K` on `R_b ⊆ U`, `a + δ ≤ b`.
* `norm_D2_le`: `|D(Df(·)[b])(y)[a]| ≤ ‖a‖₁ ‖b‖₁ 16 M / r²` for `y ∈ R_{r/2}`, `|f| ≤ M` on `R_r`.
* `fderiv_D1_eq`: `D(Df(·)[b])(y)[a] = D²f(y)[a][b]`.

## Deviations

* `κ` is assumed `AnalyticOnNhd` (not merely `DifferentiableOn`) where derivatives of derivatives
  are needed, as B2 S7.3 recommends (Mathlib has no Osgood/Hartogs lemma).
-/

noncomputable section

namespace CriticalCounting.Walks.Prop31.FC

open Complex Set Metric

variable {N : ℕ}

/-- The `ℓ¹` norm of a direction. -/
def l1n (v : Fin N → ℂ) : ℝ := ∑ l, ‖v l‖

lemma l1n_nonneg (v : Fin N → ℂ) : 0 ≤ l1n v := Finset.sum_nonneg fun _ _ => norm_nonneg _

/-- **One-variable Cauchy estimates, coordinatewise.** -/
lemma norm_fderiv_le_of_disc {f : (Fin N → ℂ) → ℂ} {U : Set (Fin N → ℂ)} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) {y : Fin N → ℂ} {δ K : ℝ} (hδ : 0 < δ)
    (hdisc : ∀ l (s : ℂ), ‖s‖ ≤ δ →
      y + s • Pi.single l (1 : ℂ) ∈ U ∧ ‖f (y + s • Pi.single l (1 : ℂ))‖ ≤ K)
    (v : Fin N → ℂ) : ‖fderiv ℂ f y v‖ ≤ l1n v * (K / δ) := by
  -- each partial derivative
  have hpart : ∀ l : Fin N, ‖fderiv ℂ f y (Pi.single l 1)‖ ≤ K / δ := by
    intro l
    have hyU : y ∈ U := by simpa using (hdisc l 0 (by simp [hδ.le])).1
    set g : ℂ → ℂ := fun s => f (y + s • Pi.single l (1 : ℂ)) with hg
    set Ug : Set ℂ := {s | y + s • Pi.single l (1 : ℂ) ∈ U}
    have hUg : IsOpen Ug := hU.preimage (by fun_prop)
    have hgd : DifferentiableOn ℂ g Ug := by
      intro s hs
      exact ((hf.differentiableAt (hU.mem_nhds hs)).comp s
        (by fun_prop : DifferentiableAt ℂ (fun s : ℂ => y + s • Pi.single l (1 : ℂ)) s)
        ).differentiableWithinAt
    have hball : closedBall (0 : ℂ) δ ⊆ Ug := fun s hs =>
      (hdisc l s (by simpa using hs)).1
    have hderiv : deriv g 0 = fderiv ℂ f y (Pi.single l 1) := by
      have h1 : HasFDerivAt f (fderiv ℂ f y) (y + (0 : ℂ) • Pi.single l (1 : ℂ)) := by
        simpa using (hf.differentiableAt (hU.mem_nhds hyU)).hasFDerivAt
      have h2 : HasDerivAt (fun s : ℂ => y + s • Pi.single l (1 : ℂ)) (Pi.single l 1) 0 := by
        simpa using ((hasDerivAt_id (0 : ℂ)).smul_const (Pi.single l (1 : ℂ))).const_add y
      exact (h1.comp_hasDerivAt 0 h2).deriv
    rw [← hderiv]
    exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hδ (hgd.diffContOnCl_ball hball)
      fun s hs => (hdisc l s (by rw [mem_sphere_zero_iff_norm] at hs; exact hs.le)).2
  have hv : v = ∑ l, v l • Pi.single l (1 : ℂ) := by
    conv_lhs => rw [← Finset.univ_sum_single v]
    refine Finset.sum_congr rfl fun l _ => ?_
    ext j; by_cases h : j = l <;> simp [h]
  have hsum : fderiv ℂ f y v = ∑ l, v l * fderiv ℂ f y (Pi.single l 1) := by
    conv_lhs => rw [hv]
    rw [map_sum]
    simp only [map_smul, smul_eq_mul]
  rw [hsum]
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul]
  rw [l1n, Finset.sum_mul]
  exact Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (hpart l) (norm_nonneg _)

/-! ### Geometry of the polyrectangles -/

lemma polyRect_mono {lo hi : Fin N → ℝ} {a b : ℝ} (hab : a ≤ b) :
    polyRect lo hi a ⊆ polyRect lo hi b := fun ζ hζ l => by
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := hζ l
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

lemma add_single_mem_polyRect {lo hi : Fin N → ℝ} {a δ : ℝ} {y : Fin N → ℂ}
    (hy : y ∈ polyRect lo hi a) (l : Fin N) {s : ℂ} (hs : ‖s‖ ≤ δ) :
    y + s • Pi.single l (1 : ℂ) ∈ polyRect lo hi (a + δ) := by
  intro j
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := hy j
  have hre := (abs_le.mp ((Complex.abs_re_le_norm s).trans hs))
  have him := (abs_le.mp ((Complex.abs_im_le_norm s).trans hs))
  by_cases h : j = l
  · subst h
    simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one,
      Complex.add_re, Complex.add_im]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · have hδ : 0 ≤ δ := (norm_nonneg s).trans hs
    simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne h, smul_zero, add_zero]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- `R_ρ` is convex (in the form used for Taylor segments). -/
lemma polyRect_convex_comb {lo hi : Fin N → ℝ} {ρ : ℝ} {x y : Fin N → ℂ}
    (hx : x ∈ polyRect lo hi ρ) (hy : y ∈ polyRect lo hi ρ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    x + t • (y - x) ∈ polyRect lo hi ρ := by
  intro l
  obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩⟩ := hx l
  obtain ⟨⟨b1, b2⟩, ⟨b3, b4⟩⟩ := hy l
  obtain ⟨t0, t1⟩ := ht
  have hre : (x l + t • (y l - x l)).re = (1 - t) * (x l).re + t * (y l).re := by
    simp [Complex.real_smul]; ring
  have him : (x l + t • (y l - x l)).im = (1 - t) * (x l).im + t * (y l).im := by
    simp [Complex.real_smul]; ring
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply]
  rw [hre, him]
  refine ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩

/-- Cauchy estimate on polyrectangles: `|Df(y)[v]| ≤ ‖v‖₁ K / δ` for `y ∈ R_a`, `a + δ ≤ b`,
`|f| ≤ K` on `R_b ⊆ U`. -/
lemma norm_D1_le {lo hi : Fin N → ℝ} {f : (Fin N → ℂ) → ℂ} {U : Set (Fin N → ℂ)}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) {a b δ K : ℝ} (hδ : 0 < δ) (hab : a + δ ≤ b)
    (hRU : polyRect lo hi b ⊆ U) (hK : ∀ ζ ∈ polyRect lo hi b, ‖f ζ‖ ≤ K)
    {y : Fin N → ℂ} (hy : y ∈ polyRect lo hi a) (v : Fin N → ℂ) :
    ‖fderiv ℂ f y v‖ ≤ l1n v * (K / δ) :=
  norm_fderiv_le_of_disc hU hf hδ (fun l _ hs =>
    have hm := polyRect_mono hab (add_single_mem_polyRect hy l hs)
    ⟨hRU hm, hK _ hm⟩) v

/-- `D(Df(·)[b])(y)[a] = D²f(y)[a][b]`. -/
lemma fderiv_D1_eq {f : (Fin N → ℂ) → ℂ} {y : Fin N → ℂ}
    (hd : DifferentiableAt ℂ (fderiv ℂ f) y) (a b : Fin N → ℂ) :
    fderiv ℂ (fun z => fderiv ℂ f z b) y a = fderiv ℂ (fderiv ℂ f) y a b := by
  have h := hd.hasFDerivAt.clm_apply (hasFDerivAt_const b y)
  rw [h.fderiv]
  simp

/-- Analyticity of the directional derivative `y ↦ Df(y)[b]`. -/
lemma analyticOnNhd_D1 {f : (Fin N → ℂ) → ℂ} {U : Set (Fin N → ℂ)}
    (hf : AnalyticOnNhd ℂ f U) (b : Fin N → ℂ) :
    AnalyticOnNhd ℂ (fun z => fderiv ℂ f z b) U := fun y hy =>
  ((ContinuousLinearMap.apply ℂ ℂ b).analyticAt _).comp (hf.fderiv y hy)

/-- Second Cauchy estimate: `|D(Df(·)[b])(y)[a]| ≤ ‖a‖₁ ‖b‖₁ 16 M / r²` on `R_{r/2}`. -/
lemma norm_D2_le {lo hi : Fin N → ℝ} {f : (Fin N → ℂ) → ℂ} {U : Set (Fin N → ℂ)}
    (hU : IsOpen U) (hf : AnalyticOnNhd ℂ f U) {r M : ℝ} (hr : 0 < r)
    (hRU : polyRect lo hi r ⊆ U) (hM : ∀ ζ ∈ polyRect lo hi r, ‖f ζ‖ ≤ M)
    {y : Fin N → ℂ} (hy : y ∈ polyRect lo hi (r / 2)) (a b : Fin N → ℂ) :
    ‖fderiv ℂ (fun z => fderiv ℂ f z b) y a‖ ≤ l1n a * l1n b * (16 * M / r ^ 2) := by
  have h1 : ∀ ζ ∈ polyRect lo hi (3 * r / 4), ‖fderiv ℂ f ζ b‖ ≤ l1n b * (M / (r / 4)) :=
    fun ζ hζ => norm_D1_le hU hf.differentiableOn (by positivity) (by linarith) hRU hM hζ b
  have h2 := norm_D1_le hU (analyticOnNhd_D1 hf b).differentiableOn (δ := r / 4)
    (b := 3 * r / 4) (by positivity) (by linarith) ((polyRect_mono (by linarith)).trans hRU) h1
    hy a
  refine h2.trans (le_of_eq ?_)
  field_simp
  ring

end CriticalCounting.Walks.Prop31.FC
