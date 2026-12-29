import CriticalCounting.Walks.Prop31.FC.Iter
import Mathlib.Analysis.Analytic.CPolynomial
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Topology.ContinuousMap.Units
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Sec8/HoloAnalytic: holomorphic functions of several variables are analytic

Lane L8 (analytic inputs of §8). Paper (`critical-counting-walks.tex`, §8, "Two factors", tex 656):

> The formulas are analytic on fixed tubes, with ordinary squares.

and B3 S8.3(g): "`b_i` extends holomorphically and boundedly to a fixed complex tube". The
analytic observation (`FC.analytic_observation`) consumes `AnalyticOnNhd ℂ κ U` for functions of
`N` complex variables. Mathlib proves "complex differentiable ⇒ analytic" only for functions of one
complex variable (`DifferentiableOn.analyticOnNhd`). This file proves it for `(Fin N → ℂ) → ℂ`:

* `analyticAt_of_differentiableOn`, `analyticOnNhd_of_differentiableOn`: if `F` is complex
  (Fréchet) differentiable on an open `U ⊆ ℂ^N`, then `F` is analytic on `U`.

Proof: by L7's iterated Cauchy formula on a product of squares (`FC.polyInt_cauchy`),
`F(y) = (2πi)^{-N} M(k(y_1), …, k(y_N))` near the centre, where `k(λ) = (ζ ↦ (ζ - λ)⁻¹)` takes values
in the Banach algebra `C(∂Q, ℂ)` (`∂Q` the square contour, compact) and
`M(φ_1, …, φ_N) = ∮⋯∮ F(x) ∏_l φ_l(x_l) dx` is a continuous multilinear map. `k = Ring.inverse ∘
(affine)` is analytic (`analyticAt_inverse`), continuous multilinear maps are analytic, and
compositions of analytic maps are analytic. No power series are written by hand.

## Deviations

None: this is a standard fact the paper uses implicitly ("analytic on fixed tubes").
-/

noncomputable section

namespace CriticalCounting.Walks.Prop31.Sec8.Holo

open Complex Set CriticalCounting.Nonlinear CriticalCounting.Walks.Prop31.FC

/-! ### The contour as a compact space -/

lemma isClosed_rectBdry (z w : ℂ) : IsClosed (rectBdry z w) := by
  have hu : ∀ a b : ℝ, IsClosed (uIcc a b) := fun a b => isClosed_Icc
  have e1 : IsClosed {ζ : ℂ | ζ.re ∈ uIcc z.re w.re} := (hu _ _).preimage continuous_re
  have e2 : IsClosed {ζ : ℂ | ζ.im = z.im ∨ ζ.im = w.im} :=
    (isClosed_eq continuous_im continuous_const).union (isClosed_eq continuous_im continuous_const)
  have e3 : IsClosed {ζ : ℂ | ζ.im ∈ uIcc z.im w.im} := (hu _ _).preimage continuous_im
  have e4 : IsClosed {ζ : ℂ | ζ.re = z.re ∨ ζ.re = w.re} :=
    (isClosed_eq continuous_re continuous_const).union (isClosed_eq continuous_re continuous_const)
  exact (e1.inter e2).union (e3.inter e4)

lemma isCompact_rectBdry (z w : ℂ) : IsCompact (rectBdry z w) :=
  (isCompact_uIcc.reProdIm isCompact_uIcc).of_isClosed_subset (isClosed_rectBdry z w)
    rectBdry_subset

instance (z w : ℂ) : CompactSpace (rectBdry z w) :=
  isCompact_iff_compactSpace.mp (isCompact_rectBdry z w)

lemma isCompact_bdryPiV {N : ℕ} (z w : Fin N → ℂ) : IsCompact (bdryPiV z w) :=
  isCompact_univ_pi fun l => isCompact_rectBdry (z l) (w l)

variable (z w : ℂ)

/-! ### Evaluation on the contour -/

open Classical in
/-- Extension by zero of a continuous function on the contour. -/
def ext0 (φ : C(rectBdry z w, ℂ)) (x : ℂ) : ℂ :=
  if h : x ∈ rectBdry z w then φ ⟨x, h⟩ else 0

lemma ext0_of_mem (φ : C(rectBdry z w, ℂ)) {x : ℂ} (h : x ∈ rectBdry z w) :
    ext0 z w φ x = φ ⟨x, h⟩ := by
  unfold ext0; exact dif_pos h

lemma ext0_of_not_mem (φ : C(rectBdry z w, ℂ)) {x : ℂ} (h : x ∉ rectBdry z w) :
    ext0 z w φ x = 0 := by
  unfold ext0; exact dif_neg h

lemma continuousOn_ext0 (φ : C(rectBdry z w, ℂ)) : ContinuousOn (ext0 z w φ) (rectBdry z w) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have : (rectBdry z w).domRestrict (ext0 z w φ) = φ := by
    funext x; simp only [Set.domRestrict_apply, ext0_of_mem z w φ x.2]
  rw [this]; exact φ.continuous

lemma norm_ext0_le (φ : C(rectBdry z w, ℂ)) (x : ℂ) : ‖ext0 z w φ x‖ ≤ ‖φ‖ := by
  by_cases h : x ∈ rectBdry z w
  · rw [ext0_of_mem z w φ h]; exact φ.norm_coe_le_norm _
  · rw [ext0_of_not_mem z w φ h, norm_zero]; exact norm_nonneg _

/-- Evaluation at `x` (extended by zero), as a linear map. -/
def evL (x : ℂ) : C(rectBdry z w, ℂ) →ₗ[ℂ] ℂ where
  toFun φ := ext0 z w φ x
  map_add' φ ψ := by
    by_cases h : x ∈ rectBdry z w
    · simp only [ext0_of_mem z w _ h, ContinuousMap.add_apply]
    · simp only [ext0_of_not_mem z w _ h, add_zero]
  map_smul' c φ := by
    by_cases h : x ∈ rectBdry z w
    · simp only [ext0_of_mem z w _ h, ContinuousMap.smul_apply, RingHom.id_apply]
    · simp only [ext0_of_not_mem z w _ h, smul_zero]

variable {N : ℕ}

/-- The product `∏_l φ_l(x_l)`, multilinear in `φ`. -/
def Px (x : Fin N → ℂ) : MultilinearMap (RingHom.id ℂ) (fun _ : Fin N => C(rectBdry z w, ℂ)) ℂ :=
  (MultilinearMap.mkPiAlgebra ℂ (Fin N) ℂ).compLinearMap (fun l => evL z w (x l))

lemma Px_apply (x : Fin N → ℂ) (φ : Fin N → C(rectBdry z w, ℂ)) :
    Px z w x φ = ∏ l, ext0 z w (φ l) (x l) := by
  simp [Px, MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply, evL]

lemma continuousOn_Px (φ : Fin N → C(rectBdry z w, ℂ)) :
    ContinuousOn (fun x => Px z w x φ) (bdryPiV (fun _ => z) (fun _ => w)) := by
  simp_rw [Px_apply]
  refine continuousOn_finsetProd _ fun l _ => ?_
  exact (continuousOn_ext0 z w (φ l)).comp (continuous_apply l).continuousOn
    fun x hx => hx l (mem_univ l)

lemma norm_Px_le (x : Fin N → ℂ) (φ : Fin N → C(rectBdry z w, ℂ)) :
    ‖Px z w x φ‖ ≤ ∏ l, ‖φ l‖ := by
  rw [Px_apply, norm_prod]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun l _ => norm_ext0_le z w _ _

/-! ### The Cauchy multilinear map -/

/-- `M(φ) = ∮⋯∮ F(x) ∏_l φ_l(x_l) dx`. -/
def Mlin (F : (Fin N → ℂ) → ℂ) (hF : ContinuousOn F (bdryPiV (fun _ => z) (fun _ => w))) :
    MultilinearMap (RingHom.id ℂ) (fun _ : Fin N => C(rectBdry z w, ℂ)) ℂ where
  toFun φ := iterRectV N (fun _ => z) (fun _ => w) (fun x => F x * Px z w x φ)
  map_update_add' φ l a b := by
    rw [← iterRectV_add (G₁ := fun x => F x * Px z w x (Function.update φ l a))
      (G₂ := fun x => F x * Px z w x (Function.update φ l b))
      (by exact hF.mul (continuousOn_Px z w _)) (by exact hF.mul (continuousOn_Px z w _))]
    congr 1; funext x; rw [(Px z w x).map_update_add, mul_add]
  map_update_smul' φ l c a := by
    rw [RingHom.id_apply, smul_eq_mul, ← iterRectV_const_mul]
    congr 1; funext x; rw [(Px z w x).map_update_smul, RingHom.id_apply, smul_eq_mul]; ring

/-- The continuous version of `Mlin`, for a bound `B` of `F` on the contour product. -/
def Mcont (F : (Fin N → ℂ) → ℂ) (hF : ContinuousOn F (bdryPiV (fun _ => z) (fun _ => w)))
    (B : ℝ) (hB : ∀ x ∈ bdryPiV (fun _ => z) (fun _ => w), ‖F x‖ ≤ B) :
    ContinuousMultilinearMap ℂ (fun _ : Fin N => C(rectBdry z w, ℂ)) ℂ :=
  (Mlin z w F hF).mkContinuous (B * ∏ _l : Fin N, rectPerim z w) fun φ => by
    have h := norm_iterRectV_le (z := fun _ => z) (w := fun _ => w)
      (G := fun x => F x * Px z w x φ) (B := B * ∏ l, ‖φ l‖) fun x hx => by
        rw [norm_mul]
        exact mul_le_mul (hB x hx) (norm_Px_le z w x φ) (norm_nonneg _)
          ((norm_nonneg _).trans (hB x hx))
    calc ‖Mlin z w F hF φ‖ ≤ B * (∏ l, ‖φ l‖) * ∏ _l : Fin N, rectPerim z w := h
      _ = _ := by ring

lemma Mcont_apply (F : (Fin N → ℂ) → ℂ) (hF : ContinuousOn F (bdryPiV (fun _ => z) (fun _ => w)))
    (B : ℝ) (hB : ∀ x ∈ bdryPiV (fun _ => z) (fun _ => w), ‖F x‖ ≤ B)
    (φ : Fin N → C(rectBdry z w, ℂ)) :
    Mcont z w F hF B hB φ = iterRectV N (fun _ => z) (fun _ => w) (fun x => F x * Px z w x φ) :=
  rfl

/-- Continuous multilinear maps are analytic. -/
lemma analyticAt_cmm {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    (M : ContinuousMultilinearMap ℂ (fun _ : Fin N => A) ℂ) (x : Fin N → A) :
    AnalyticAt ℂ M x := by
  let f : ℂ →L[ℂ] ContinuousMultilinearMap ℂ (fun _ : Fin N => A) ℂ :=
    ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) M
  have h := f.analyticAt_uncurry_of_multilinear (x := ((1 : ℂ), x))
  have h2 : AnalyticAt ℂ (fun y : Fin N → A => ((1 : ℂ), y)) x :=
    analyticAt_const.prod analyticAt_id
  have h3 := h.comp h2
  have e : ((fun p : ℂ × (Fin N → A) => f p.1 p.2) ∘ fun y : Fin N → A => ((1 : ℂ), y)) = M := by
    funext y; simp [f]
  rwa [e] at h3

/-! ### The Cauchy kernel as a Banach-algebra valued analytic function -/

/-- The coordinate `ζ ↦ ζ` on the contour. -/
def coordC : C(rectBdry z w, ℂ) := ⟨Subtype.val, continuous_subtype_val⟩

/-- `k(y) = (ζ ↦ (ζ - y)⁻¹)` on the contour, as a ring inverse in `C(∂R, ℂ)`. -/
def kern (y : ℂ) : C(rectBdry z w, ℂ) := Ring.inverse (coordC z w - y • (1 : C(rectBdry z w, ℂ)))

lemma isUnit_kern_arg {y : ℂ} (hy : y ∉ rectBdry z w) :
    IsUnit (coordC z w - y • (1 : C(rectBdry z w, ℂ))) := by
  rw [ContinuousMap.isUnit_iff_forall_ne_zero]
  intro x
  simp only [ContinuousMap.sub_apply, ContinuousMap.smul_apply, ContinuousMap.one_apply,
    smul_eq_mul, mul_one, coordC, ContinuousMap.coe_mk]
  intro h
  exact hy (by rw [← sub_eq_zero.mp h]; exact x.2)

lemma kern_apply {y : ℂ} (hy : y ∉ rectBdry z w) (x : rectBdry z w) :
    kern z w y x = ((x : ℂ) - y)⁻¹ := by
  have hu := isUnit_kern_arg z w hy
  have h := congrArg (fun f : C(rectBdry z w, ℂ) => f x) (Ring.mul_inverse_cancel _ hu)
  simp only [ContinuousMap.mul_apply, ContinuousMap.one_apply, ContinuousMap.sub_apply,
    ContinuousMap.smul_apply, smul_eq_mul, mul_one, coordC, ContinuousMap.coe_mk] at h
  exact eq_inv_of_mul_eq_one_right h

lemma analyticAt_kern {y0 : ℂ} (hy0 : y0 ∉ rectBdry z w) : AnalyticAt ℂ (kern z w) y0 := by
  have hu := isUnit_kern_arg z w hy0
  have h1 : AnalyticAt ℂ (fun y : ℂ => coordC z w - y • (1 : C(rectBdry z w, ℂ))) y0 :=
    analyticAt_const.sub (analyticAt_id.smul analyticAt_const)
  have h2 := analyticAt_inverse (𝕜 := ℂ) hu.unit
  rw [hu.unit_spec] at h2
  exact AnalyticAt.comp (g := Ring.inverse)
    (f := fun y : ℂ => coordC z w - y • (1 : C(rectBdry z w, ℂ))) h2 h1

/-! ### The main theorem -/

/-- Cauchy representation near the centre `0` of the square `[-ρ, ρ]²`. -/
lemma analyticAt_zero_of_differentiableOn {G : (Fin N → ℂ) → ℂ} {V : Set (Fin N → ℂ)}
    (hV : IsOpen V) (hG : DifferentiableOn ℂ G V) {ρ : ℝ} (hρ : 0 < ρ)
    (hRV : polyRect (fun _ => 0) (fun _ => 0) ρ ⊆ V) : AnalyticAt ℂ G 0 := by
  set z := cLo 0 ρ
  set w := cHi 0 ρ
  have hlh : ∀ l : Fin N, (fun _ => (0 : ℝ)) l ≤ (fun _ => (0 : ℝ)) l := fun _ => le_rfl
  have hbd : bdryPiV (fun _ : Fin N => z) (fun _ => w) ⊆ V :=
    (polyBdry_subset_polyRect hρ.le hlh).trans hRV
  have hGc : ContinuousOn G (bdryPiV (fun _ : Fin N => z) (fun _ => w)) :=
    hG.continuousOn.mono hbd
  obtain ⟨B, hB⟩ := (isCompact_bdryPiV (fun _ : Fin N => z) (fun _ => w)).exists_bound_of_continuousOn
    hGc
  set Mc := Mcont z w G hGc B hB
  set Φ : (Fin N → ℂ) → (Fin N → C(rectBdry z w, ℂ)) := fun y l => kern z w (y l)
  -- the open box where the Cauchy formula applies
  have hopen : ∀ y : Fin N → ℂ, (∀ l, ‖y l‖ < ρ) → ∀ l, InOpenRect z w (y l) := by
    intro y hy l
    have h1 := Complex.abs_re_le_norm (y l)
    have h2 := Complex.abs_im_le_norm (y l)
    have := hy l
    simp only [z, w, inOpenRect_corners]
    rw [abs_le] at h1 h2
    refine ⟨by linarith [h1.1], by linarith [h1.2], by linarith [h2.1], by linarith [h2.2]⟩
  have hrep : ∀ y : Fin N → ℂ, (∀ l, ‖y l‖ < ρ) →
      G y = ((2 * Real.pi * I) ^ N)⁻¹ * Mc (Φ y) := by
    intro y hy
    have hy' := hopen y hy
    have hc := polyInt_cauchy hρ.le hlh hV hRV hG (y := y) hy'
    have hcong : Mc (Φ y) = polyInt (fun _ => 0) (fun _ => 0) ρ
        (fun x => G x * ∏ l, (x l - y l)⁻¹) := by
      rw [Mcont_apply]
      unfold polyInt
      refine iterRectV_congr fun x hx => ?_
      congr 1
      rw [Px_apply]
      refine Finset.prod_congr rfl fun l _ => ?_
      have hxl : x l ∈ rectBdry z w := hx l (mem_univ l)
      obtain ⟨a1, a2, a3, a4⟩ := hy' l
      rw [ext0_of_mem z w _ hxl, kern_apply z w (not_mem_rectBdry a1 a2 a3 a4)]
    rw [hcong, hc]
    have hne : (2 * Real.pi * I) ^ N ≠ 0 :=
      pow_ne_zero _ (mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero))
        I_ne_zero)
    field_simp
  -- analyticity of the representation
  have h0 : ∀ l : Fin N, (0 : ℂ) ∉ rectBdry z w := by
    intro l
    have := hopen 0 (fun l => by simp [hρ]) l
    obtain ⟨a1, a2, a3, a4⟩ := this
    exact not_mem_rectBdry a1 a2 a3 a4
  have hΦ : AnalyticAt ℂ Φ 0 := by
    refine AnalyticAt.pi fun l => ?_
    have hk := analyticAt_kern z w (h0 l)
    have hp : AnalyticAt ℂ (fun y : Fin N → ℂ => y l) 0 :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N => ℂ) l).analyticAt 0
    exact AnalyticAt.comp_of_eq (g := kern z w) (f := fun y : Fin N → ℂ => y l) hk hp (by simp)
  have hM : AnalyticAt ℂ (fun y => ((2 * Real.pi * I) ^ N)⁻¹ * Mc (Φ y)) 0 :=
    analyticAt_const.mul ((analyticAt_cmm Mc (Φ 0)).comp hΦ)
  refine hM.congr ?_
  have hnhds : {y : Fin N → ℂ | ‖y‖ < ρ} ∈ nhds (0 : Fin N → ℂ) := by
    have := Metric.ball_mem_nhds (0 : Fin N → ℂ) hρ
    simpa [Metric.ball, dist_zero_right] using this
  filter_upwards [hnhds] with y hy
  have hy' : ∀ l, ‖y l‖ < ρ := fun l => lt_of_le_of_lt (norm_le_pi_norm y l) hy
  exact (hrep y hy').symm

/-- **Holomorphic ⇒ analytic in several variables.** -/
theorem analyticAt_of_differentiableOn {F : (Fin N → ℂ) → ℂ} {U : Set (Fin N → ℂ)}
    (hU : IsOpen U) (hF : DifferentiableOn ℂ F U) {y0 : Fin N → ℂ} (hy0 : y0 ∈ U) :
    AnalyticAt ℂ F y0 := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU y0 hy0
  set G : (Fin N → ℂ) → ℂ := fun x => F (x + y0)
  set V : Set (Fin N → ℂ) := (fun x => x + y0) ⁻¹' U
  have hV : IsOpen V := hU.preimage (continuous_id.add continuous_const)
  have hG : DifferentiableOn ℂ G V :=
    hF.comp (differentiable_id.add_const y0).differentiableOn fun x hx => hx
  have hρ : 0 < ε / 4 := by positivity
  have hRV : polyRect (fun _ : Fin N => (0 : ℝ)) (fun _ => 0) (ε / 4) ⊆ V := by
    intro x hx
    show x + y0 ∈ U
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_right, pi_norm_lt_iff hε]
    intro l
    obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩⟩ := hx l
    have h1 : |(x l).re| ≤ ε / 4 := abs_le.mpr ⟨by linarith, by linarith⟩
    have h2 : |(x l).im| ≤ ε / 4 := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith [Complex.norm_le_abs_re_add_abs_im (x l)]
  have hGa := analyticAt_zero_of_differentiableOn hV hG hρ hRV
  have e : F = fun y => G (y - y0) := by funext y; simp [G]
  rw [e]
  have hG' : AnalyticAt ℂ G (y0 - y0) := by rwa [sub_self]
  exact AnalyticAt.comp (g := G) (f := fun y : Fin N → ℂ => y - y0) hG'
    (analyticAt_id.sub analyticAt_const : AnalyticAt ℂ (fun y : Fin N → ℂ => y - y0) y0)

theorem analyticOnNhd_of_differentiableOn {F : (Fin N → ℂ) → ℂ} {U : Set (Fin N → ℂ)}
    (hU : IsOpen U) (hF : DifferentiableOn ℂ F U) : AnalyticOnNhd ℂ F U :=
  fun _ hy => analyticAt_of_differentiableOn hU hF hy

end CriticalCounting.Walks.Prop31.Sec8.Holo
