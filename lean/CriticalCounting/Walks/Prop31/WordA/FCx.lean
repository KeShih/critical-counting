import CriticalCounting.Walks.Prop31.WordA.HFac
import CriticalCounting.Walks.Prop31.Sec8.HoloGlue

/-!
# Walks Prop 3.1, lane L16: the complex recursion `F` and its Lipschitz control on tubes

Paper (*Critical Ising and hard-core counting by compressing walks*, §9.1, "Analytic extension"):

> The functions `K_i` are analytic on a polynomially thin tube: `F` is analytic on a fixed tube,
> and for `|Im X| ≤ c/b` the square root in `h` is analytic.

Blueprint B4.1.6 with R-B4a MINOR 1: "`X^{live} = (F(y) − y_*, F(y') − y_*)` is a function of the
complex child inputs, so `|Im F(y)| ≤ C_F·(input tube)`; take the input polyrectangle of width
`r = c/(C_F b)`."

## Main statements
* `FC d w = log(s + (1 + s²)^{1/2})`, `s = √λ ∏ sech w_j` (L8's `sC`): complex `F = arsinh s`;
  `FC_ofReal`: `FC (x) = angF λ x` at every real point.
* `DomF` (open), real points in `DomF`, `exists_rF` (a fixed tube `polyRect 0 2 r_F ⊆ DomF`),
  `analyticOnNhd_FC`, `KF` (bound on `‖DF‖` over `polyRect 0 2 (r_F/2)`, compactness).
* **`FC_near_real`**: for `ζ ∈ polyRect 0 2 r`, `r ≤ r_F/2`:
  `‖FC ζ − angF(Re ζ)‖ ≤ K_F r`, hence `|Im FC ζ| ≤ K_F r` and `|Re FC ζ − y_*| ≤ 2 + K_F r`.

## Deviations
`r_F`, `K_F` are fixed existential constants (compactness), as in L8's `HoloSlope`/`HoloTube`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Complex Set Finset

namespace CriticalCounting.Walks.Prop31.WordA

open CriticalCounting CriticalCounting.Walks.Prop31.FC CriticalCounting.Walks.Prop31.Sec8.Holo

variable (d : ℕ)

/-- `(1 + s²)^{1/2}` (principal branch). -/
def rtF (w : Fin d → ℂ) : ℂ := (1 + sC d w ^ 2) ^ (1 / 2 : ℂ)

/-- **Complex `F`**: `F(w) = log(s + √(1+s²))`, `s = √λ ∏ sech w_j`. -/
def FC (w : Fin d → ℂ) : ℂ := Complex.log (sC d w + rtF d w)

/-- The domain of `FC`. -/
def DomF : Set (Fin d → ℂ) := {w | w ∈ DomS d ∧ sC d w + rtF d w ∈ slitPlane}

variable {d}

lemma differentiableAt_rtF {w : Fin d → ℂ} (hw : w ∈ DomS d) : DifferentiableAt ℂ (rtF d) w :=
  ((differentiableAt_const _).add ((differentiableAt_sC (DomS_sub_DomC hw)).pow 2)).cpow_const hw.2

lemma continuousOn_rtF (d : ℕ) : ContinuousOn (rtF d) (DomS d) :=
  fun _ hw => (differentiableAt_rtF hw).continuousAt.continuousWithinAt

variable (d) in
lemma isOpen_DomF : IsOpen (DomF d) :=
  (((continuousOn_sC d).mono DomS_sub_DomC).add (continuousOn_rtF d)).isOpen_inter_preimage
    (isOpen_DomS d) Complex.isOpen_slitPlane

lemma differentiableAt_FC {w : Fin d → ℂ} (hw : w ∈ DomF d) : DifferentiableAt ℂ (FC d) w :=
  ((differentiableAt_sC (DomS_sub_DomC hw.1)).add (differentiableAt_rtF hw.1)).clog hw.2

variable (d) in
lemma differentiableOn_FC : DifferentiableOn ℂ (FC d) (DomF d) :=
  fun _ hw => (differentiableAt_FC hw).differentiableWithinAt

variable (d) in
lemma analyticOnNhd_FC : AnalyticOnNhd ℂ (FC d) (DomF d) :=
  analyticOnNhd_of_differentiableOn (isOpen_DomF d) (differentiableOn_FC d)

/-! ### Real points -/

lemma sC_ofReal_pos (x : Fin d → ℝ) :
    0 < √(lamC d) * ∏ j, (Real.cosh (x j))⁻¹ ∨ lamC d ≤ 0 := by
  by_cases h : 0 < lamC d
  · exact Or.inl (mul_pos (Real.sqrt_pos.2 h) (prod_sech_pos x))
  · exact Or.inr (not_lt.1 h)

lemma rtF_ofReal (x : Fin d → ℝ) :
    rtF d (ofRealV x) = ((√(1 + (√(lamC d) * ∏ j, (Real.cosh (x j))⁻¹) ^ 2) : ℝ) : ℂ) := by
  rw [rtF, sC_ofReal]
  set s := √(lamC d) * ∏ j, (Real.cosh (x j))⁻¹
  have h0 : (0 : ℝ) ≤ 1 + s ^ 2 := by positivity
  rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow h0]
  push_cast; ring_nf

/-- **Real agreement**: `FC (x) = angF λ x`. -/
theorem FC_ofReal (x : Fin d → ℝ) : FC d (ofRealV x) = (angF (lamC d) x : ℂ) := by
  rw [FC, sC_ofReal, rtF_ofReal, angF, Real.arsinh]
  set s := √(lamC d) * ∏ j, (Real.cosh (x j))⁻¹
  have hpos : 0 < s + √(1 + s ^ 2) := by
    have h1 : |s| < √(1 + s ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
    linarith [neg_abs_le s]
  rw [← Complex.ofReal_add, ← Complex.ofReal_log hpos.le]

lemma ofRealV_mem_DomF (x : Fin d → ℝ) : ofRealV x ∈ DomF d := by
  refine ⟨ofRealV_mem_DomS x, ?_⟩
  rw [sC_ofReal, rtF_ofReal]
  set s := √(lamC d) * ∏ j, (Real.cosh (x j))⁻¹
  have hpos : 0 < s + √(1 + s ^ 2) := by
    have h1 : |s| < √(1 + s ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
    linarith [neg_abs_le s]
  rw [← Complex.ofReal_add]
  exact Complex.ofReal_mem_slitPlane.2 hpos

/-! ### A fixed tube and the derivative bound -/

variable (d) in
lemma exists_rF : ∃ r > 0, polyRect (lo0 d) (hi2 d) r ⊆ DomF d :=
  exists_polyRect_subset (lo_le_hi2 d) (isOpen_DomF d) fun ζ hζ => by
    have : ζ = ofRealV (fun l => (ζ l).re) := by
      funext l
      obtain ⟨-, h3, h4⟩ := hζ l
      apply Complex.ext <;> simp [ofRealV] <;> linarith
    rw [this]; exact ofRealV_mem_DomF _

variable (d) in
/-- The fixed tube of `F`. -/
def rF : ℝ := Classical.choose (exists_rF d)

lemma rF_pos : 0 < rF d := (Classical.choose_spec (exists_rF d)).1

lemma polyRect_rF : polyRect (lo0 d) (hi2 d) (rF d) ⊆ DomF d :=
  (Classical.choose_spec (exists_rF d)).2

lemma polyRect_mono {N : ℕ} {lo hi : Fin N → ℝ} {r r' : ℝ} (h : r ≤ r') :
    polyRect lo hi r ⊆ polyRect lo hi r' := fun ζ hζ l => by
  obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩⟩ := hζ l
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

variable (d) in
lemma exists_KF : ∃ K, 0 ≤ K ∧ ∀ x ∈ polyRect (lo0 d) (hi2 d) (rF d / 2), ‖fderiv ℂ (FC d) x‖ ≤ K := by
  obtain ⟨K, hK⟩ := (isCompact_polyRect (lo0 d) (hi2 d) (rF d / 2)).exists_bound_of_continuousOn
    ((analyticOnNhd_FC d).fderiv.continuousOn.mono
      ((polyRect_mono (by linarith [rF_pos (d := d)])).trans polyRect_rF))
  exact ⟨max K 0, le_max_right _ _, fun x hx => (hK x hx).trans (le_max_left _ _)⟩

variable (d) in
/-- The fixed derivative bound `K_F` of `F` on `polyRect 0 2 (r_F/2)`. -/
def KF : ℝ := Classical.choose (exists_KF d)

lemma KF_nonneg : 0 ≤ KF d := (Classical.choose_spec (exists_KF d)).1

lemma norm_fderiv_FC_le {x : Fin d → ℂ} (hx : x ∈ polyRect (lo0 d) (hi2 d) (rF d / 2)) :
    ‖fderiv ℂ (FC d) x‖ ≤ KF d := (Classical.choose_spec (exists_KF d)).2 x hx

lemma convex_polyRect {N : ℕ} (lo hi : Fin N → ℝ) (r : ℝ) : Convex ℝ (polyRect lo hi r) := by
  intro x hx y hy a b ha hb hab l
  obtain ⟨⟨x1, x2⟩, ⟨x3, x4⟩⟩ := hx l
  obtain ⟨⟨y1, y2⟩, ⟨y3, y4⟩⟩ := hy l
  simp only [Pi.add_apply, Pi.smul_apply, Complex.add_re, Complex.add_im, Complex.real_smul,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    add_zero]
  have e1 := mul_le_mul_of_nonneg_left x1 ha
  have e2 := mul_le_mul_of_nonneg_left x2 ha
  have e3 := mul_le_mul_of_nonneg_left x3 ha
  have e4 := mul_le_mul_of_nonneg_left x4 ha
  have f1 := mul_le_mul_of_nonneg_left y1 hb
  have f2 := mul_le_mul_of_nonneg_left y2 hb
  have f3 := mul_le_mul_of_nonneg_left y3 hb
  have f4 := mul_le_mul_of_nonneg_left y4 hb
  have hb' : b = 1 - a := by linarith
  subst hb'
  refine ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩

/-- The real part of a complex tuple. -/
def reV (ζ : Fin d → ℂ) : Fin d → ℝ := fun l => (ζ l).re

lemma ofRealV_reV_mem {r : ℝ} (hr : 0 ≤ r) {ζ : Fin d → ℂ}
    (hζ : ζ ∈ polyRect (lo0 d) (hi2 d) r) : ofRealV (reV ζ) ∈ polyRect (lo0 d) (hi2 d) r :=
  fun l => by
    obtain ⟨⟨a1, a2⟩, -⟩ := hζ l
    simp only [ofRealV, reV, ofReal_re, ofReal_im]
    exact ⟨⟨a1, a2⟩, ⟨by linarith, hr⟩⟩

lemma norm_sub_reV_le {r : ℝ} (hr : 0 ≤ r) {ζ : Fin d → ℂ}
    (hζ : ζ ∈ polyRect (lo0 d) (hi2 d) r) : ‖ζ - ofRealV (reV ζ)‖ ≤ r := by
  refine (pi_norm_le_iff_of_nonneg hr).2 fun l => ?_
  obtain ⟨-, ⟨a3, a4⟩⟩ := hζ l
  have e : (ζ - ofRealV (reV ζ)) l = ((ζ l).im : ℂ) * I := by
    apply Complex.ext <;> simp [ofRealV, reV]
  rw [e, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  exact abs_le.2 ⟨a3, a4⟩

/-- **`F` near real points**: `‖F(ζ) − angF(Re ζ)‖ ≤ K_F r` on `polyRect 0 2 r`, `r ≤ r_F/2`. -/
theorem FC_near_real {r : ℝ} (hr : 0 ≤ r) (hrF : r ≤ rF d / 2) {ζ : Fin d → ℂ}
    (hζ : ζ ∈ polyRect (lo0 d) (hi2 d) r) :
    ‖FC d ζ - (angF (lamC d) (reV ζ) : ℂ)‖ ≤ KF d * r := by
  have hs : polyRect (lo0 d) (hi2 d) (rF d / 2) ⊆ DomF d :=
    (polyRect_mono (by linarith [rF_pos (d := d)])).trans polyRect_rF
  have hζ' := polyRect_mono hrF hζ
  have hx' := polyRect_mono hrF (ofRealV_reV_mem hr hζ)
  rw [← FC_ofReal]
  refine ((convex_polyRect _ _ _).norm_image_sub_le_of_norm_fderiv_le
    (fun x hx => differentiableAt_FC (hs hx)) (fun x hx => norm_fderiv_FC_le hx) hx' hζ').trans ?_
  exact mul_le_mul_of_nonneg_left (norm_sub_reV_le hr hζ) KF_nonneg

/-- `angF` takes values in `[0, 2)`. -/
lemma angF_mem_02 (hd : 2 ≤ d) (x : Fin d → ℝ) : 0 ≤ angF (lamC d) x ∧ angF (lamC d) x ≤ 2 := by
  refine ⟨angF_nonneg _ x, ?_⟩
  refine le_trans ?_ (Walks.HardCore.A0_lt_two hd).le
  unfold angF Walks.HardCore.A0
  refine Real.arsinh_le_arsinh.2 ?_
  calc √(lamC d) * ∏ i, (Real.cosh (x i))⁻¹ ≤ √(lamC d) * 1 :=
        mul_le_mul_of_nonneg_left (prod_sech_le_one x) (Real.sqrt_nonneg _)
    _ = √(lamC d) := mul_one _

/-- On the thin tube: `|Im F| ≤ K_F r` and `|Re F − y_*| ≤ 2 + K_F r`. -/
lemma FC_tube_facts (hd : 2 ≤ d) {r : ℝ} (hr : 0 ≤ r) (hrF : r ≤ rF d / 2) {ζ : Fin d → ℂ}
    (hζ : ζ ∈ polyRect (lo0 d) (hi2 d) r) :
    |(FC d ζ - yStar d).im| ≤ KF d * r ∧ |(FC d ζ - yStar d).re| ≤ 2 + KF d * r := by
  have h := FC_near_real hr hrF hζ
  obtain ⟨a1, a2⟩ := angF_mem_02 hd (reV ζ)
  have hy0 := yStar_pos hd
  have hy2 := yStar_lt_two hd
  have him : |(FC d ζ - yStar d).im| ≤ ‖FC d ζ - (angF (lamC d) (reV ζ) : ℂ)‖ := by
    have : (FC d ζ - yStar d).im = (FC d ζ - (angF (lamC d) (reV ζ) : ℂ)).im := by simp
    rw [this]; exact abs_im_le_norm _
  have hre : |(FC d ζ - (angF (lamC d) (reV ζ) : ℂ)).re| ≤ KF d * r :=
    (abs_re_le_norm _).trans h
  refine ⟨him.trans h, ?_⟩
  have e : (FC d ζ - yStar d).re = (FC d ζ - (angF (lamC d) (reV ζ) : ℂ)).re +
      (angF (lamC d) (reV ζ) - yStar d) := by simp
  rw [e]
  refine (abs_add_le _ _).trans ?_
  have : |angF (lamC d) (reV ζ) - yStar d| ≤ 2 := abs_le.2 ⟨by linarith, by linarith⟩
  linarith

end CriticalCounting.Walks.Prop31.WordA
