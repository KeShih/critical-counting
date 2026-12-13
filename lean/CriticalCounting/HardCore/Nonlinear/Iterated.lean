import CriticalCounting.HardCore.Nonlinear.Rect
import CriticalCounting.HardCore.Nonlinear.ComplexAngle

/-!
# The product Cauchy formula for `F` over a product of rectangles

Paper, §2: "Take fixed rectangular complex contours around `[0, 2]` inside a domain of
analyticity of `F`. For `z` on their product let `R_i(z, y) = ∏_{j=i}^d (z_j − y_j)^{-1}` ...
Integrate the product Cauchy formula for `F`."

* `iterRect z w d G` — the iterated boundary integral `∮_{∂R} ⋯ ∮_{∂R} G(z_1, …, z_d) dz_1 ⋯ dz_d`
  over `d` copies of the boundary of the rectangle with corners `z`, `w` (defined by recursion
  on `d`, integrating the first variable last); `bdryPi z w d = (∂R)^d`.
* Properties: `iterRect_congr` (only values on `(∂R)^d` matter), `iterRect_const_mul`,
  `norm_iterRect_le` (`‖∮⋯∮ G‖ ≤ B · perimeter^d` when `‖G‖ ≤ B` on `(∂R)^d`),
  `continuousOn_iterRect` (parametric continuity), `iterRect_add`, `iterRect_sum`
  (linearity on integrands continuous on `(∂R)^d`).
* `iterRect_cauchy`: **product Cauchy formula** — for `F` holomorphic on `U^d`, `U` open
  containing the closed rectangle, and `y` in the open rectangle in every coordinate,
  `∮⋯∮ F(z) ∏_j (z_j − y_j)^{-1} dz = (2πi)^d F(y)`.  Proof: induction on `d`, using the
  one-variable formula `rectInt_cauchy` and homogeneity only (no Fubini).
* Specialisation to `F = angFc (lamC d)` with the explicit rectangle
  `R_d = [−η_d/2, 2 + η_d/2] × [−η_d/2, η_d/2]`, `η_d = 1/(4d)` (inside the strip of
  `ComplexAngle.lean`):
  - `angF_eq_iterRect`: `F(y) = (2πi)^{-d} ∮⋯∮ F(z) ∏_j (z_j − y_j)^{-1} dz` for
    `y ∈ [0, 2]^d`;
  - `norm_inv_sub_le`: `|z_j − y_j|^{-1} ≤ 8d` for `z_j ∈ ∂R_d`, `y_j ∈ [0, 2]`;
  - `norm_integrand_le`: the integrand is bounded by `(8 + π) (8d)^d` on `(∂R_d)^d`.

## Deviations

* The paper's "fixed rectangular contours" are made explicit as `∂R_d` above; the contour
  integral over a product of rectangles is the iterated integral `iterRect`.
-/

noncomputable section

namespace CriticalCounting.Nonlinear

open Complex Set
open scoped Interval

variable {z w : ℂ}

/-- Iterated boundary integral over `(∂R)^d`, `R` the rectangle with corners `z`, `w`. -/
def iterRect (z w : ℂ) : (d : ℕ) → ((Fin d → ℂ) → ℂ) → ℂ
  | 0, G => G Fin.elim0
  | d + 1, G => rectInt (fun ζ => iterRect z w d (fun z' => G (Fin.cons ζ z'))) z w

/-- The product of `d` copies of the rectangle boundary. -/
def bdryPi (z w : ℂ) (d : ℕ) : Set (Fin d → ℂ) := Set.univ.pi fun _ => rectBdry z w

lemma iterRect_zero_dim (G : (Fin 0 → ℂ) → ℂ) : iterRect z w 0 G = G Fin.elim0 := rfl

lemma iterRect_succ {d : ℕ} (G : (Fin (d + 1) → ℂ) → ℂ) :
    iterRect z w (d + 1) G = rectInt (fun ζ => iterRect z w d (fun z' => G (Fin.cons ζ z'))) z w :=
  rfl

lemma cons_mem_bdryPi {d : ℕ} {ζ : ℂ} (hζ : ζ ∈ rectBdry z w) {z' : Fin d → ℂ}
    (hz' : z' ∈ bdryPi z w d) : (Fin.cons ζ z' : Fin (d + 1) → ℂ) ∈ bdryPi z w (d + 1) := by
  intro i _
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa using hζ
  · simpa using hz' j (mem_univ j)

lemma continuous_finCons' {X : Type*} [TopologicalSpace X] {d : ℕ} {f : X → ℂ}
    {g : X → Fin d → ℂ} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun x => (Fin.cons (f x) (g x) : Fin (d + 1) → ℂ) := by
  apply continuous_pi
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [Fin.cons_zero]; exact hf
  · simp only [Fin.cons_succ]; exact (continuous_apply j).comp hg

lemma continuous_cons_right {d : ℕ} (ζ : ℂ) :
    Continuous fun v : Fin d → ℂ => (Fin.cons ζ v : Fin (d + 1) → ℂ) :=
  continuous_finCons' continuous_const continuous_id

lemma differentiable_cons_left {d : ℕ} (v : Fin d → ℂ) :
    Differentiable ℂ fun ζ : ℂ => (Fin.cons ζ v : Fin (d + 1) → ℂ) := by
  rw [differentiable_pi]
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [Fin.cons_zero]; exact differentiable_id
  · simp

lemma differentiable_cons_right {d : ℕ} (ζ : ℂ) :
    Differentiable ℂ fun v : Fin d → ℂ => (Fin.cons ζ v : Fin (d + 1) → ℂ) := by
  rw [differentiable_pi]
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp
  · simpa using differentiable_apply j

/-! ### Elementary properties -/

lemma iterRect_congr {d : ℕ} {G G' : (Fin d → ℂ) → ℂ} (h : EqOn G G' (bdryPi z w d)) :
    iterRect z w d G = iterRect z w d G' := by
  induction d with
  | zero => exact h (show (Fin.elim0 : Fin 0 → ℂ) ∈ bdryPi z w 0 from fun i _ => Fin.elim0 i)
  | succ d ih =>
    rw [iterRect_succ, iterRect_succ]
    exact rectInt_congr fun ζ hζ => ih fun z' hz' => h (cons_mem_bdryPi hζ hz')

lemma iterRect_const_mul {d : ℕ} (c : ℂ) (G : (Fin d → ℂ) → ℂ) :
    iterRect z w d (fun x => c * G x) = c * iterRect z w d G := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [iterRect_succ, iterRect_succ]
    simp_rw [ih]
    exact rectInt_const_mul c _

lemma iterRect_zero_fun {d : ℕ} : iterRect z w d (fun _ => 0) = 0 := by
  have := iterRect_const_mul (z := z) (w := w) (d := d) 0 (fun _ => 0)
  simpa using this

/-- `‖∮⋯∮ G‖ ≤ B · perimeter^d` when `‖G‖ ≤ B` on `(∂R)^d`. -/
lemma norm_iterRect_le {d : ℕ} {G : (Fin d → ℂ) → ℂ} {B : ℝ}
    (hB : ∀ x ∈ bdryPi z w d, ‖G x‖ ≤ B) : ‖iterRect z w d G‖ ≤ B * rectPerim z w ^ d := by
  induction d with
  | zero =>
    rw [iterRect_zero_dim, pow_zero, mul_one]
    exact hB _ (fun i _ => Fin.elim0 i)
  | succ d ih =>
    rw [iterRect_succ]
    have h := norm_rectInt_le (z := z) (w := w)
      (f := fun ζ => iterRect z w d (fun z' => G (Fin.cons ζ z'))) (B := B * rectPerim z w ^ d)
      fun ζ hζ => ih fun z' hz' => hB _ (cons_mem_bdryPi hζ hz')
    rw [pow_succ, ← mul_assoc]
    exact h

/-- Parametric continuity of iterated boundary integrals. -/
lemma continuousOn_iterRect {d : ℕ} {X : Type*} [TopologicalSpace X] {S : Set X}
    {G : X → (Fin d → ℂ) → ℂ}
    (hG : ContinuousOn (fun p : X × (Fin d → ℂ) => G p.1 p.2) (S ×ˢ bdryPi z w d)) :
    ContinuousOn (fun x => iterRect z w d (G x)) S := by
  induction d generalizing X with
  | zero =>
    simp only [iterRect_zero_dim]
    refine hG.comp (continuousOn_id.prodMk continuousOn_const) fun x hx => ?_
    exact ⟨hx, fun i => Fin.elim0 i⟩
  | succ d ih =>
    simp only [iterRect_succ]
    apply continuousOn_rectInt (H := fun x ζ => iterRect z w d (fun z' => G x (Fin.cons ζ z')))
    apply ih (X := X × ℂ) (S := S ×ˢ rectBdry z w)
      (G := fun p z' => G p.1 (Fin.cons p.2 z'))
    have hc : Continuous fun q : (X × ℂ) × (Fin d → ℂ) =>
        (q.1.1, (Fin.cons q.1.2 q.2 : Fin (d + 1) → ℂ)) :=
      continuous_fst.fst.prodMk (continuous_finCons' continuous_fst.snd continuous_snd)
    refine hG.comp hc.continuousOn fun q hq => ?_
    exact ⟨hq.1.1, cons_mem_bdryPi hq.1.2 hq.2⟩

lemma continuousOn_cons_slice {d : ℕ} {G : (Fin (d + 1) → ℂ) → ℂ}
    (hG : ContinuousOn G (bdryPi z w (d + 1))) {ζ : ℂ} (hζ : ζ ∈ rectBdry z w) :
    ContinuousOn (fun z' : Fin d → ℂ => G (Fin.cons ζ z')) (bdryPi z w d) :=
  hG.comp (continuous_cons_right ζ).continuousOn fun _ hz' => cons_mem_bdryPi hζ hz'

lemma continuousOn_slice_integral {d : ℕ} {G : (Fin (d + 1) → ℂ) → ℂ}
    (hG : ContinuousOn G (bdryPi z w (d + 1))) :
    ContinuousOn (fun ζ => iterRect z w d (fun z' => G (Fin.cons ζ z'))) (rectBdry z w) := by
  apply continuousOn_iterRect (X := ℂ) (G := fun ζ z' => G (Fin.cons ζ z'))
  have hc : Continuous fun p : ℂ × (Fin d → ℂ) => (Fin.cons p.1 p.2 : Fin (d + 1) → ℂ) :=
    continuous_finCons' continuous_fst continuous_snd
  exact hG.comp hc.continuousOn fun p hp => cons_mem_bdryPi hp.1 hp.2

/-- Additivity of iterated boundary integrals on integrands continuous on `(∂R)^d`. -/
lemma iterRect_add {d : ℕ} {G₁ G₂ : (Fin d → ℂ) → ℂ} (h₁ : ContinuousOn G₁ (bdryPi z w d))
    (h₂ : ContinuousOn G₂ (bdryPi z w d)) :
    iterRect z w d (fun x => G₁ x + G₂ x) = iterRect z w d G₁ + iterRect z w d G₂ := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [iterRect_succ, iterRect_succ, iterRect_succ]
    rw [rectInt_congr (g := fun ζ => iterRect z w d (fun z' => G₁ (Fin.cons ζ z'))
      + iterRect z w d (fun z' => G₂ (Fin.cons ζ z'))) fun ζ hζ =>
        ih (continuousOn_cons_slice h₁ hζ) (continuousOn_cons_slice h₂ hζ)]
    exact rectInt_add (continuousOn_slice_integral h₁) (continuousOn_slice_integral h₂)

lemma iterRect_sub {d : ℕ} {G₁ G₂ : (Fin d → ℂ) → ℂ} (h₁ : ContinuousOn G₁ (bdryPi z w d))
    (h₂ : ContinuousOn G₂ (bdryPi z w d)) :
    iterRect z w d (fun x => G₁ x - G₂ x) = iterRect z w d G₁ - iterRect z w d G₂ := by
  have h2' : ContinuousOn (fun x => (-1 : ℂ) * G₂ x) (bdryPi z w d) := continuousOn_const.mul h₂
  have h := iterRect_add (G₂ := fun x => (-1 : ℂ) * G₂ x) h₁ h2'
  rw [iterRect_const_mul] at h
  have e : (fun x => G₁ x + -1 * G₂ x) = fun x => G₁ x - G₂ x := by funext x; ring
  rw [e] at h
  rw [h]; ring

/-- Finite sums of integrands continuous on `(∂R)^d`. -/
lemma iterRect_sum {d : ℕ} {ι : Type*} (s : Finset ι) (G : ι → (Fin d → ℂ) → ℂ)
    (h : ∀ i ∈ s, ContinuousOn (G i) (bdryPi z w d)) :
    iterRect z w d (fun x => ∑ i ∈ s, G i x) = ∑ i ∈ s, iterRect z w d (G i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using iterRect_zero_fun
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [iterRect_add (h a (Finset.mem_insert_self a s))
      (continuousOn_finsetSum _ fun i hi => h i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => h i (Finset.mem_insert_of_mem hi)]

/-! ### The product Cauchy formula -/

/-- **Product Cauchy formula** over `(∂R)^d`: for `F` holomorphic on `U^d` (`U` open,
containing the closed rectangle) and `y` in the open rectangle in every coordinate,
`∮⋯∮ F(z) ∏_j (z_j − y_j)^{-1} dz = (2πi)^d F(y)`. -/
theorem iterRect_cauchy {U : Set ℂ} (hU : IsOpen U) (hKU : [[z.re, w.re]] ×ℂ [[z.im, w.im]] ⊆ U)
    {d : ℕ} {F : (Fin d → ℂ) → ℂ} (hF : DifferentiableOn ℂ F (Set.univ.pi fun _ => U))
    {y : Fin d → ℂ}
    (hy : ∀ j, z.re < (y j).re ∧ (y j).re < w.re ∧ z.im < (y j).im ∧ (y j).im < w.im) :
    iterRect z w d (fun x => F x * ∏ j, (x j - y j)⁻¹) = (2 * Real.pi * I) ^ d * F y := by
  induction d with
  | zero =>
    rw [iterRect_zero_dim]
    simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one, pow_zero, one_mul]
    congr 1
    exact Subsingleton.elim _ _
  | succ d ih =>
    have hyU : ∀ j, y j ∈ U := fun j => hKU (by
      rw [mem_reProdIm]
      obtain ⟨h1, h2, h3, h4⟩ := hy j
      exact ⟨Set.mem_uIcc.mpr (Or.inl ⟨h1.le, h2.le⟩), Set.mem_uIcc.mpr (Or.inl ⟨h3.le, h4.le⟩)⟩)
    have hbU : rectBdry z w ⊆ U := rectBdry_subset.trans hKU
    rw [iterRect_succ]
    -- the inner integral, for `ζ` on the boundary
    have inner : EqOn (fun ζ => iterRect z w d (fun z' => F (Fin.cons ζ z') *
        ∏ j, ((Fin.cons ζ z' : Fin (d + 1) → ℂ) j - y j)⁻¹))
        (fun ζ => (2 * Real.pi * I) ^ d * ((ζ - y 0)⁻¹ * F (Fin.cons ζ (Fin.tail y))))
        (rectBdry z w) := by
      intro ζ hζ
      have hζU : ζ ∈ U := hbU hζ
      have e : (fun z' : Fin d → ℂ => F (Fin.cons ζ z') *
          ∏ j, ((Fin.cons ζ z' : Fin (d + 1) → ℂ) j - y j)⁻¹)
          = fun z' => (ζ - y 0)⁻¹ * (F (Fin.cons ζ z') * ∏ j, (z' j - Fin.tail y j)⁻¹) := by
        funext z'
        rw [Fin.prod_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, Fin.tail]
        ring
      simp only
      rw [e, iterRect_const_mul]
      have hF' : DifferentiableOn ℂ (fun z' : Fin d → ℂ => F (Fin.cons ζ z'))
          (Set.univ.pi fun _ => U) := by
        refine hF.comp (differentiable_cons_right ζ).differentiableOn fun z' hz' => ?_
        intro i _
        refine Fin.cases ?_ (fun j => ?_) i
        · simpa using hζU
        · simpa using hz' j (mem_univ j)
      rw [ih hF' (y := Fin.tail y) fun j => hy j.succ]
      ring
    rw [rectInt_congr inner, rectInt_const_mul]
    have hf : DifferentiableOn ℂ (fun ζ => F (Fin.cons ζ (Fin.tail y))) U := by
      refine hF.comp (differentiable_cons_left _).differentiableOn fun ζ hζ => ?_
      intro i _
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using hζ
      · simpa [Fin.tail] using hyU j.succ
    obtain ⟨h1, h2, h3, h4⟩ := hy 0
    rw [rectInt_cauchy hU hKU hf h1 h2 h3 h4, Fin.cons_self_tail, pow_succ]
    ring

/-! ### Specialisation to `F` -/

/-- Lower-left corner of the contour rectangle `R_d = [−η_d/2, 2 + η_d/2] × [−η_d/2, η_d/2]`. -/
def corner0 (d : ℕ) : ℂ := ⟨-(etaD d / 2), -(etaD d / 2)⟩

/-- Upper-right corner of the contour rectangle `R_d`. -/
def corner1 (d : ℕ) : ℂ := ⟨2 + etaD d / 2, etaD d / 2⟩

lemma rect_subset_strip {d : ℕ} (hd : 2 ≤ d) :
    [[(corner0 d).re, (corner1 d).re]] ×ℂ [[(corner0 d).im, (corner1 d).im]] ⊆ strip (etaD d) := by
  intro ζ hζ
  rw [mem_reProdIm] at hζ
  have hη := etaD_pos hd
  have h2 := hζ.2
  simp only [corner0, corner1] at h2
  rw [Set.uIcc_of_le (by linarith), mem_Icc] at h2
  show |ζ.im| < etaD d
  rw [abs_lt]; constructor <;> linarith [h2.1, h2.2]

lemma rectPerim_corner {d : ℕ} (hd : 2 ≤ d) :
    rectPerim (corner0 d) (corner1 d) = 4 + 4 * etaD d := by
  have hη := etaD_pos hd
  unfold rectPerim corner0 corner1
  simp only
  rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]
  ring

/-- **Product Cauchy formula for `F`** (target (b)): for `y ∈ [0, 2]^d`,
`F(y) = (2πi)^{-d} ∮_{∂R_d} ⋯ ∮_{∂R_d} F(z) ∏_j (z_j − y_j)^{-1} dz_1 ⋯ dz_d`. -/
theorem angF_eq_iterRect {d : ℕ} (hd : 2 ≤ d) (y : Fin d → ℝ) (hy : ∀ j, y j ∈ Icc (0 : ℝ) 2) :
    ((2 * Real.pi * I) ^ d)⁻¹ * iterRect (corner0 d) (corner1 d) d
      (fun x => angFc (lamC d) x * ∏ j, (x j - (y j : ℂ))⁻¹) = (angF (lamC d) y : ℂ) := by
  have hη := etaD_pos hd
  have h := iterRect_cauchy (isOpen_strip (etaD d)) (rect_subset_strip hd)
    (F := angFc (lamC d)) (differentiableOn_angFc hd) (y := fun j => (y j : ℂ))
    (fun j => by
      have := hy j
      simp only [corner0, corner1, Complex.ofReal_re, Complex.ofReal_im]
      refine ⟨by linarith [this.1], by linarith [this.2], by linarith, by linarith⟩)
  rw [h, angFc_ofReal, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ (by simp [Real.pi_ne_zero])),
    one_mul]

/-- On the contour, `|z_j − y_j|^{-1} ≤ 8d` for `y_j ∈ [0, 2]`. -/
lemma norm_inv_sub_le {d : ℕ} (hd : 2 ≤ d) {ζ : ℂ} (hζ : ζ ∈ rectBdry (corner0 d) (corner1 d))
    {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 2) : ‖(ζ - y)⁻¹‖ ≤ 8 * d := by
  have hη := etaD_pos hd
  have hd' : (0 : ℝ) < d := by have : (2 : ℝ) ≤ d := by exact_mod_cast hd
                               linarith
  have hlow : etaD d / 2 ≤ ‖ζ - y‖ := by
    rcases hζ with ⟨-, h | h⟩ | ⟨-, h | h⟩ <;> simp only [corner0, corner1] at h
    · refine le_trans ?_ (Complex.abs_im_le_norm _)
      rw [Complex.sub_im, Complex.ofReal_im, sub_zero, h, abs_neg, abs_of_pos (by linarith)]
    · refine le_trans ?_ (Complex.abs_im_le_norm _)
      rw [Complex.sub_im, Complex.ofReal_im, sub_zero, h, abs_of_pos (by linarith)]
    · refine le_trans ?_ (Complex.abs_re_le_norm _)
      rw [Complex.sub_re, Complex.ofReal_re, h, abs_of_neg (by linarith [hy.1])]
      linarith [hy.1]
    · refine le_trans ?_ (Complex.abs_re_le_norm _)
      rw [Complex.sub_re, Complex.ofReal_re, h, abs_of_pos (by linarith [hy.2])]
      linarith [hy.2]
  have hpos : 0 < ‖ζ - y‖ := lt_of_lt_of_le (by linarith) hlow
  rw [norm_inv, inv_le_comm₀ hpos (by positivity)]
  refine le_trans (le_of_eq ?_) hlow
  unfold etaD
  field_simp
  ring

lemma bdryPi_subset_stripPi {d : ℕ} (hd : 2 ≤ d) :
    bdryPi (corner0 d) (corner1 d) d ⊆ stripPi d (etaD d) := fun _ hx i _ =>
  rect_subset_strip hd (rectBdry_subset (hx i (mem_univ i)))

/-- The Cauchy integrand is uniformly bounded on the contour: `‖F(z) ∏_j (z_j − y_j)^{-1}‖
≤ (8 + π) (8d)^d` for `z ∈ (∂R_d)^d`, `y ∈ [0, 2]^d`. -/
theorem norm_integrand_le {d : ℕ} (hd : 2 ≤ d) {x : Fin d → ℂ}
    (hx : x ∈ bdryPi (corner0 d) (corner1 d) d) (y : Fin d → ℝ) (hy : ∀ j, y j ∈ Icc (0 : ℝ) 2) :
    ‖angFc (lamC d) x * ∏ j, (x j - (y j : ℂ))⁻¹‖ ≤ (8 + Real.pi) * (8 * d) ^ d := by
  rw [norm_mul, norm_prod]
  apply mul_le_mul (norm_angFc_le hd (bdryPi_subset_stripPi hd hx)) _
    (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
  calc ∏ j, ‖(x j - (y j : ℂ))⁻¹‖ ≤ ∏ _j : Fin d, (8 * (d : ℝ)) :=
        Finset.prod_le_prod (fun _ _ => norm_nonneg _)
          fun j _ => norm_inv_sub_le hd (hx j (mem_univ j)) (hy j)
    _ = (8 * d) ^ d := by simp

end CriticalCounting.Nonlinear
