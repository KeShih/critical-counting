import CriticalCounting.HardCore.Nonlinear.Rect

/-!
# FC/Iter: iterated Cauchy formula on a product of (different) rectangles

Lane L7 of the Prop 3.1 campaign. Blueprint B2 §4, FC.4–FC.7. Paper (`critical-counting-walks.tex`),
proof of Lemma 4.1, last paragraph: "Integrate the joint resolvents on fixed contours inside the
analytic domain." and §7 "Checking the perturbation bounds": "by the product Cauchy formula and
Neumann series on contours inside the tubes".

The one-variable Cauchy formula on a rectangle (FC.5) is already in the project:
`CriticalCounting.Nonlinear.rectInt_cauchy` (`HardCore/Nonlinear/Rect.lean`). The project's
`HardCore/Nonlinear/Iterated.lean` iterates it over `d` copies of the *same* rectangle and asks
for holomorphy on a product `U^d`; here every coordinate has its own rectangle and the domain of
holomorphy is an arbitrary open `U ⊆ ℂ^N` containing the closed polyrectangle (B2 FC.6).

* `iterRectV z w G` — `∮_{∂R_1} ⋯ ∮_{∂R_N} G`, `R_l` the rectangle with corners `z l`, `w l`
  (recursion on `N`, the first variable integrated last).
* `iterRectV_cauchy` (**FC.6**): for `F` complex differentiable on an open `U ⊇ ∏_l R_l` and `y` in
  the open polyrectangle, `∮⋯∮ F(x) ∏_l (x_l − y_l)⁻¹ dx = (2πi)^N F(y)`. Only one-variable
  Cauchy theory on slices is used (no Fubini, no Osgood).
* `norm_iterRectV_le`, `iterRectV_sum`, `iterRectV_sub`, `iterRectV_const_mul` (**FC.7**).
* FC.4: the contour `Γ(lo, hi, ρ)` = boundary of `[lo − ρ, hi + ρ] × [−ρ, ρ]`
  (`cLo lo ρ`, `cHi hi ρ` corners; `polyRect lo hi ρ`, `polyBdry lo hi ρ`); every point of the
  contour is at distance `≥ ρ` from `[lo, hi]` (`le_norm_sub_of_mem_bdry`); the perimeter is
  `2 (hi − lo) + 8ρ` (`rectPerim_corners`).

## Deviations

None: B2's FC.4–FC.7 are proved as stated (FC.7(b) for finite sums of integrands continuous on
the contour product).
-/

noncomputable section

namespace CriticalCounting.Walks.Prop31.FC

open Complex Set CriticalCounting.Nonlinear
open scoped Interval

/-! ### Iterated boundary integrals -/

/-- Iterated boundary integral over `∏_l ∂R_l`, `R_l` the rectangle with corners `z l`, `w l`. -/
def iterRectV : (N : ℕ) → (Fin N → ℂ) → (Fin N → ℂ) → ((Fin N → ℂ) → ℂ) → ℂ
  | 0, _, _, G => G Fin.elim0
  | N + 1, z, w, G =>
      rectInt (fun ζ => iterRectV N (Fin.tail z) (Fin.tail w) (fun z' => G (Fin.cons ζ z')))
        (z 0) (w 0)

/-- The product of the rectangle boundaries. -/
def bdryPiV {N : ℕ} (z w : Fin N → ℂ) : Set (Fin N → ℂ) :=
  Set.univ.pi fun l => rectBdry (z l) (w l)

/-- The product of the closed rectangles. -/
def rectPiV {N : ℕ} (z w : Fin N → ℂ) : Set (Fin N → ℂ) :=
  Set.univ.pi fun l => [[(z l).re, (w l).re]] ×ℂ [[(z l).im, (w l).im]]

/-- `y` lies in the open rectangle with lower-left corner `z` and upper-right corner `w`. -/
def InOpenRect (z w y : ℂ) : Prop :=
  z.re < y.re ∧ y.re < w.re ∧ z.im < y.im ∧ y.im < w.im

variable {N : ℕ}

lemma iterRectV_zero (z w : Fin 0 → ℂ) (G : (Fin 0 → ℂ) → ℂ) :
    iterRectV 0 z w G = G Fin.elim0 := rfl

lemma iterRectV_succ (z w : Fin (N + 1) → ℂ) (G : (Fin (N + 1) → ℂ) → ℂ) :
    iterRectV (N + 1) z w G =
      rectInt (fun ζ => iterRectV N (Fin.tail z) (Fin.tail w) (fun z' => G (Fin.cons ζ z')))
        (z 0) (w 0) := rfl

lemma inOpenRect_mem_rect {z w y : ℂ} (h : InOpenRect z w y) :
    y ∈ [[z.re, w.re]] ×ℂ [[z.im, w.im]] := by
  rw [mem_reProdIm]
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨Set.mem_uIcc.mpr (Or.inl ⟨h1.le, h2.le⟩), Set.mem_uIcc.mpr (Or.inl ⟨h3.le, h4.le⟩)⟩

lemma cons_mem_bdryPiV {z w : Fin (N + 1) → ℂ} {ζ : ℂ} (hζ : ζ ∈ rectBdry (z 0) (w 0))
    {z' : Fin N → ℂ} (hz' : z' ∈ bdryPiV (Fin.tail z) (Fin.tail w)) :
    (Fin.cons ζ z' : Fin (N + 1) → ℂ) ∈ bdryPiV z w := by
  intro i _
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa using hζ
  · simpa [Fin.tail] using hz' j (mem_univ j)

lemma cons_mem_rectPiV {z w : Fin (N + 1) → ℂ} {ζ : ℂ}
    (hζ : ζ ∈ [[(z 0).re, (w 0).re]] ×ℂ [[(z 0).im, (w 0).im]])
    {z' : Fin N → ℂ} (hz' : z' ∈ rectPiV (Fin.tail z) (Fin.tail w)) :
    (Fin.cons ζ z' : Fin (N + 1) → ℂ) ∈ rectPiV z w := by
  intro i _
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa using hζ
  · simpa [Fin.tail] using hz' j (mem_univ j)

lemma bdryPiV_subset_rectPiV (z w : Fin N → ℂ) : bdryPiV z w ⊆ rectPiV z w :=
  fun _ hx l _ => rectBdry_subset (hx l (mem_univ l))

lemma continuous_finCons'' {X : Type*} [TopologicalSpace X] {f : X → ℂ}
    {g : X → Fin N → ℂ} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun x => (Fin.cons (f x) (g x) : Fin (N + 1) → ℂ) := by
  apply continuous_pi
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [Fin.cons_zero]; exact hf
  · simp only [Fin.cons_succ]; exact (continuous_apply j).comp hg

lemma differentiable_consL (v : Fin N → ℂ) :
    Differentiable ℂ fun ζ : ℂ => (Fin.cons ζ v : Fin (N + 1) → ℂ) := by
  rw [differentiable_pi]
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [Fin.cons_zero]; exact differentiable_id
  · simp

lemma differentiable_consR (ζ : ℂ) :
    Differentiable ℂ fun v : Fin N → ℂ => (Fin.cons ζ v : Fin (N + 1) → ℂ) := by
  rw [differentiable_pi]
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp
  · simpa using differentiable_apply j

/-! ### FC.7: congruence, linearity, bound, continuity -/

lemma iterRectV_congr : ∀ {N : ℕ} {z w : Fin N → ℂ} {G G' : (Fin N → ℂ) → ℂ},
    EqOn G G' (bdryPiV z w) → iterRectV N z w G = iterRectV N z w G'
  | 0, _, _, _, _, h => h (show (Fin.elim0 : Fin 0 → ℂ) ∈ _ from fun i _ => Fin.elim0 i)
  | N + 1, z, w, G, G', h => by
    rw [iterRectV_succ, iterRectV_succ]
    exact rectInt_congr fun ζ hζ => iterRectV_congr fun z' hz' => h (cons_mem_bdryPiV hζ hz')

lemma iterRectV_const_mul : ∀ {N : ℕ} {z w : Fin N → ℂ} (c : ℂ) (G : (Fin N → ℂ) → ℂ),
    iterRectV N z w (fun x => c * G x) = c * iterRectV N z w G
  | 0, _, _, _, _ => rfl
  | N + 1, z, w, c, G => by
    rw [iterRectV_succ, iterRectV_succ]
    simp_rw [iterRectV_const_mul c]
    exact rectInt_const_mul c _

lemma iterRectV_zero_fun {z w : Fin N → ℂ} : iterRectV N z w (fun _ => 0) = 0 := by
  simpa using iterRectV_const_mul (z := z) (w := w) 0 (fun _ => 0)

/-- **FC.7(a)**: `‖∮⋯∮ G‖ ≤ B · ∏_l perimeter_l` when `‖G‖ ≤ B` on `∏_l ∂R_l`. -/
lemma norm_iterRectV_le : ∀ {N : ℕ} {z w : Fin N → ℂ} {G : (Fin N → ℂ) → ℂ} {B : ℝ},
    (∀ x ∈ bdryPiV z w, ‖G x‖ ≤ B) →
      ‖iterRectV N z w G‖ ≤ B * ∏ l, rectPerim (z l) (w l)
  | 0, _, _, _, _, hB => by
    rw [iterRectV_zero, Finset.univ_eq_empty, Finset.prod_empty, mul_one]
    exact hB _ (fun i _ => Fin.elim0 i)
  | N + 1, z, w, G, B, hB => by
    rw [iterRectV_succ]
    have h := norm_rectInt_le (z := z 0) (w := w 0)
      (f := fun ζ => iterRectV N (Fin.tail z) (Fin.tail w) (fun z' => G (Fin.cons ζ z')))
      (B := B * ∏ l, rectPerim (Fin.tail z l) (Fin.tail w l))
      fun ζ hζ => norm_iterRectV_le fun z' hz' => hB _ (cons_mem_bdryPiV hζ hz')
    rw [Fin.prod_univ_succ]
    calc _ ≤ _ := h
      _ = _ := by simp only [Fin.tail]; ring

/-- Parametric continuity of iterated boundary integrals. -/
lemma continuousOn_iterRectV : ∀ {N : ℕ} {z w : Fin N → ℂ} {X : Type*} [TopologicalSpace X]
    {S : Set X} {G : X → (Fin N → ℂ) → ℂ},
    ContinuousOn (fun p : X × (Fin N → ℂ) => G p.1 p.2) (S ×ˢ bdryPiV z w) →
      ContinuousOn (fun x => iterRectV N z w (G x)) S
  | 0, _, _, X, _, S, G, hG => by
    simp only [iterRectV_zero]
    refine hG.comp (continuousOn_id.prodMk continuousOn_const) fun x hx => ?_
    exact ⟨hx, fun i => Fin.elim0 i⟩
  | N + 1, z, w, X, _, S, G, hG => by
    simp only [iterRectV_succ]
    apply continuousOn_rectInt
      (H := fun x ζ => iterRectV N (Fin.tail z) (Fin.tail w) (fun z' => G x (Fin.cons ζ z')))
    apply continuousOn_iterRectV (X := X × ℂ) (S := S ×ˢ rectBdry (z 0) (w 0))
      (G := fun p z' => G p.1 (Fin.cons p.2 z'))
    have hc : Continuous fun q : (X × ℂ) × (Fin N → ℂ) =>
        (q.1.1, (Fin.cons q.1.2 q.2 : Fin (N + 1) → ℂ)) :=
      continuous_fst.fst.prodMk (continuous_finCons'' continuous_fst.snd continuous_snd)
    refine hG.comp hc.continuousOn fun q hq => ?_
    exact ⟨hq.1.1, cons_mem_bdryPiV hq.1.2 hq.2⟩

lemma continuousOn_slice_integralV {z w : Fin (N + 1) → ℂ} {G : (Fin (N + 1) → ℂ) → ℂ}
    (hG : ContinuousOn G (bdryPiV z w)) :
    ContinuousOn (fun ζ => iterRectV N (Fin.tail z) (Fin.tail w) (fun z' => G (Fin.cons ζ z')))
      (rectBdry (z 0) (w 0)) := by
  apply continuousOn_iterRectV (X := ℂ) (G := fun ζ z' => G (Fin.cons ζ z'))
  have hc : Continuous fun p : ℂ × (Fin N → ℂ) => (Fin.cons p.1 p.2 : Fin (N + 1) → ℂ) :=
    continuous_finCons'' continuous_fst continuous_snd
  exact hG.comp hc.continuousOn fun p hp => cons_mem_bdryPiV hp.1 hp.2

lemma continuousOn_cons_sliceV {z w : Fin (N + 1) → ℂ} {G : (Fin (N + 1) → ℂ) → ℂ}
    (hG : ContinuousOn G (bdryPiV z w)) {ζ : ℂ} (hζ : ζ ∈ rectBdry (z 0) (w 0)) :
    ContinuousOn (fun z' : Fin N → ℂ => G (Fin.cons ζ z')) (bdryPiV (Fin.tail z) (Fin.tail w)) :=
  hG.comp (continuous_finCons'' continuous_const continuous_id).continuousOn
    fun _ hz' => cons_mem_bdryPiV hζ hz'

/-- **FC.7(b)**, additivity on integrands continuous on the contour product. -/
lemma iterRectV_add : ∀ {N : ℕ} {z w : Fin N → ℂ} {G₁ G₂ : (Fin N → ℂ) → ℂ},
    ContinuousOn G₁ (bdryPiV z w) → ContinuousOn G₂ (bdryPiV z w) →
      iterRectV N z w (fun x => G₁ x + G₂ x) = iterRectV N z w G₁ + iterRectV N z w G₂
  | 0, _, _, _, _, _, _ => rfl
  | N + 1, z, w, G₁, G₂, h₁, h₂ => by
    rw [iterRectV_succ, iterRectV_succ, iterRectV_succ]
    rw [rectInt_congr (g := fun ζ => iterRectV N (Fin.tail z) (Fin.tail w)
      (fun z' => G₁ (Fin.cons ζ z')) + iterRectV N (Fin.tail z) (Fin.tail w)
        (fun z' => G₂ (Fin.cons ζ z'))) fun ζ hζ =>
        iterRectV_add (continuousOn_cons_sliceV h₁ hζ) (continuousOn_cons_sliceV h₂ hζ)]
    exact rectInt_add (continuousOn_slice_integralV h₁) (continuousOn_slice_integralV h₂)

lemma iterRectV_sub {z w : Fin N → ℂ} {G₁ G₂ : (Fin N → ℂ) → ℂ}
    (h₁ : ContinuousOn G₁ (bdryPiV z w)) (h₂ : ContinuousOn G₂ (bdryPiV z w)) :
    iterRectV N z w (fun x => G₁ x - G₂ x) = iterRectV N z w G₁ - iterRectV N z w G₂ := by
  have h2' : ContinuousOn (fun x => (-1 : ℂ) * G₂ x) (bdryPiV z w) := continuousOn_const.mul h₂
  have h := iterRectV_add (G₂ := fun x => (-1 : ℂ) * G₂ x) h₁ h2'
  rw [iterRectV_const_mul] at h
  have e : (fun x => G₁ x + -1 * G₂ x) = fun x => G₁ x - G₂ x := by funext x; ring
  rw [e] at h
  rw [h]; ring

/-- **FC.7(b)**, finite sums of integrands continuous on the contour product. -/
lemma iterRectV_sum {z w : Fin N → ℂ} {ι : Type*} (s : Finset ι) (G : ι → (Fin N → ℂ) → ℂ)
    (h : ∀ i ∈ s, ContinuousOn (G i) (bdryPiV z w)) :
    iterRectV N z w (fun x => ∑ i ∈ s, G i x) = ∑ i ∈ s, iterRectV N z w (G i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using iterRectV_zero_fun
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [iterRectV_add (h a (Finset.mem_insert_self a s))
      (continuousOn_finsetSum _ fun i hi => h i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => h i (Finset.mem_insert_of_mem hi)]

/-! ### FC.6: the iterated Cauchy formula -/

/-- **FC.6, product Cauchy formula** over `∏_l ∂R_l`: for `F` complex differentiable on an open
`U ⊇ ∏_l R_l` and `y` in the open polyrectangle,
`∮⋯∮ F(x) ∏_l (x_l − y_l)⁻¹ dx = (2πi)^N F(y)`. -/
theorem iterRectV_cauchy : ∀ {N : ℕ} {z w : Fin N → ℂ} {U : Set (Fin N → ℂ)}, IsOpen U →
    rectPiV z w ⊆ U → ∀ {F : (Fin N → ℂ) → ℂ}, DifferentiableOn ℂ F U →
    ∀ {y : Fin N → ℂ}, (∀ l, InOpenRect (z l) (w l) (y l)) →
      iterRectV N z w (fun x => F x * ∏ l, (x l - y l)⁻¹) = (2 * Real.pi * I) ^ N * F y
  | 0, _, _, _, _, _, F, _, y, _ => by
    rw [iterRectV_zero]
    simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one, pow_zero, one_mul]
    congr 1
    exact Subsingleton.elim _ _
  | N + 1, z, w, U, hU, hKU, F, hF, y, hy => by
    rw [iterRectV_succ]
    have inner : EqOn (fun ζ => iterRectV N (Fin.tail z) (Fin.tail w) (fun z' =>
        F (Fin.cons ζ z') * ∏ l, ((Fin.cons ζ z' : Fin (N + 1) → ℂ) l - y l)⁻¹))
        (fun ζ => (2 * Real.pi * I) ^ N * ((ζ - y 0)⁻¹ * F (Fin.cons ζ (Fin.tail y))))
        (rectBdry (z 0) (w 0)) := by
      intro ζ hζ
      have e : (fun z' : Fin N → ℂ => F (Fin.cons ζ z') *
          ∏ l, ((Fin.cons ζ z' : Fin (N + 1) → ℂ) l - y l)⁻¹)
          = fun z' => (ζ - y 0)⁻¹ * (F (Fin.cons ζ z') * ∏ l, (z' l - Fin.tail y l)⁻¹) := by
        funext z'
        rw [Fin.prod_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, Fin.tail]
        ring
      simp only
      rw [e, iterRectV_const_mul]
      have hU' : IsOpen {z' : Fin N → ℂ | (Fin.cons ζ z' : Fin (N + 1) → ℂ) ∈ U} :=
        hU.preimage (continuous_finCons'' continuous_const continuous_id)
      have hK' : rectPiV (Fin.tail z) (Fin.tail w) ⊆
          {z' : Fin N → ℂ | (Fin.cons ζ z' : Fin (N + 1) → ℂ) ∈ U} :=
        fun z' hz' => hKU (cons_mem_rectPiV (rectBdry_subset hζ) hz')
      have hF' : DifferentiableOn ℂ (fun z' : Fin N → ℂ => F (Fin.cons ζ z'))
          {z' : Fin N → ℂ | (Fin.cons ζ z' : Fin (N + 1) → ℂ) ∈ U} :=
        hF.comp (differentiable_consR ζ).differentiableOn fun _ hz' => hz'
      rw [iterRectV_cauchy hU' hK' hF' (y := Fin.tail y) fun l => hy l.succ]
      ring
    rw [rectInt_congr inner, rectInt_const_mul]
    have hU0 : IsOpen {ζ : ℂ | (Fin.cons ζ (Fin.tail y) : Fin (N + 1) → ℂ) ∈ U} :=
      hU.preimage (continuous_finCons'' continuous_id continuous_const)
    have hK0 : [[(z 0).re, (w 0).re]] ×ℂ [[(z 0).im, (w 0).im]] ⊆
        {ζ : ℂ | (Fin.cons ζ (Fin.tail y) : Fin (N + 1) → ℂ) ∈ U} := by
      intro ζ hζ
      exact hKU (cons_mem_rectPiV hζ fun l _ => inOpenRect_mem_rect (hy l.succ))
    have hf : DifferentiableOn ℂ (fun ζ => F (Fin.cons ζ (Fin.tail y)))
        {ζ : ℂ | (Fin.cons ζ (Fin.tail y) : Fin (N + 1) → ℂ) ∈ U} :=
      hF.comp (differentiable_consL _).differentiableOn fun _ hζ => hζ
    obtain ⟨h1, h2, h3, h4⟩ := hy 0
    rw [rectInt_cauchy hU0 hK0 hf h1 h2 h3 h4, Fin.cons_self_tail, pow_succ]
    ring

/-! ### FC.4: the contours `Γ(lo, hi, ρ)` -/

/-- Lower-left corner `(lo − ρ) − iρ` of the contour rectangle. -/
def cLo (lo ρ : ℝ) : ℂ := ⟨lo - ρ, -ρ⟩

/-- Upper-right corner `(hi + ρ) + iρ` of the contour rectangle. -/
def cHi (hi ρ : ℝ) : ℂ := ⟨hi + ρ, ρ⟩

/-- The closed polyrectangle `∏_l [lo_l − ρ, hi_l + ρ] × [−ρ, ρ]`. -/
def polyRect (lo hi : Fin N → ℝ) (ρ : ℝ) : Set (Fin N → ℂ) :=
  {ζ | ∀ l, (ζ l).re ∈ Icc (lo l - ρ) (hi l + ρ) ∧ (ζ l).im ∈ Icc (-ρ) ρ}

/-- The contour product `∏_l Γ(lo_l, hi_l, ρ)`. -/
def polyBdry (lo hi : Fin N → ℝ) (ρ : ℝ) : Set (Fin N → ℂ) :=
  bdryPiV (fun l => cLo (lo l) ρ) (fun l => cHi (hi l) ρ)

/-- The iterated contour integral `∮_{Γ_1} ⋯ ∮_{Γ_N}` over the contours `Γ(lo_l, hi_l, ρ)`. -/
def polyInt (lo hi : Fin N → ℝ) (ρ : ℝ) (G : (Fin N → ℂ) → ℂ) : ℂ :=
  iterRectV N (fun l => cLo (lo l) ρ) (fun l => cHi (hi l) ρ) G

/-- `y` lies in the open rectangle `(lo − ρ, hi + ρ) × (−ρ, ρ)`. -/
lemma inOpenRect_corners {lo hi ρ : ℝ} {y : ℂ} :
    InOpenRect (cLo lo ρ) (cHi hi ρ) y ↔
      lo - ρ < y.re ∧ y.re < hi + ρ ∧ -ρ < y.im ∧ y.im < ρ := Iff.rfl

lemma rectPiV_corners {lo hi : Fin N → ℝ} {ρ : ℝ} (hρ : 0 ≤ ρ) (hlh : ∀ l, lo l ≤ hi l) :
    rectPiV (fun l => cLo (lo l) ρ) (fun l => cHi (hi l) ρ) = polyRect lo hi ρ := by
  ext ζ
  simp only [rectPiV, polyRect, Set.mem_pi, mem_univ, true_implies, mem_reProdIm, cLo, cHi,
    Set.mem_ofPred_eq]
  have e : ∀ l, [[lo l - ρ, hi l + ρ]] = Icc (lo l - ρ) (hi l + ρ) := fun l =>
    Set.uIcc_of_le (by linarith [hlh l])
  have e' : [[-ρ, ρ]] = Icc (-ρ) ρ := Set.uIcc_of_le (by linarith)
  simp only [e, e']

lemma polyBdry_subset_polyRect {lo hi : Fin N → ℝ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hlh : ∀ l, lo l ≤ hi l) : polyBdry lo hi ρ ⊆ polyRect lo hi ρ := by
  rw [← rectPiV_corners hρ hlh]; exact bdryPiV_subset_rectPiV _ _

/-- The perimeter of `Γ(lo, hi, ρ)` is `2 (hi − lo) + 8ρ`. -/
lemma rectPerim_corners {lo hi ρ : ℝ} (hρ : 0 ≤ ρ) (hlh : lo ≤ hi) :
    rectPerim (cLo lo ρ) (cHi hi ρ) = 2 * (hi - lo) + 8 * ρ := by
  unfold rectPerim cLo cHi
  simp only
  rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
  ring

/-- **FC.4**: every point of `Γ(lo, hi, ρ)` is at distance `≥ ρ` from every `x ∈ [lo, hi]`. -/
lemma le_norm_sub_of_mem_bdry {lo hi ρ : ℝ} (hρ : 0 ≤ ρ) {ζ : ℂ}
    (hζ : ζ ∈ rectBdry (cLo lo ρ) (cHi hi ρ)) {x : ℝ} (hx : x ∈ Icc lo hi) :
    ρ ≤ ‖ζ - x‖ := by
  rcases hζ with ⟨-, h | h⟩ | ⟨-, h | h⟩ <;> simp only [cLo, cHi] at h
  · refine le_trans ?_ (Complex.abs_im_le_norm _)
    rw [Complex.sub_im, Complex.ofReal_im, sub_zero, h, abs_neg, abs_of_nonneg hρ]
  · refine le_trans ?_ (Complex.abs_im_le_norm _)
    rw [Complex.sub_im, Complex.ofReal_im, sub_zero, h, abs_of_nonneg hρ]
  · refine le_trans ?_ (Complex.abs_re_le_norm _)
    rw [Complex.sub_re, Complex.ofReal_re, h, abs_of_nonpos (by linarith [hx.1])]
    linarith [hx.1]
  · refine le_trans ?_ (Complex.abs_re_le_norm _)
    rw [Complex.sub_re, Complex.ofReal_re, h, abs_of_nonneg (by linarith [hx.2])]
    linarith [hx.2]

/-- A point within `γ < ρ` of `[lo, hi]` lies in the open rectangle of `Γ(lo, hi, ρ)`. -/
lemma inOpenRect_of_near {lo hi ρ γ : ℝ} (hγ : γ < ρ) {x : ℝ} (hx : x ∈ Icc lo hi) {y : ℂ}
    (hy : ‖y - x‖ ≤ γ) : InOpenRect (cLo lo ρ) (cHi hi ρ) y := by
  rw [inOpenRect_corners]
  have h1 : |y.re - x| ≤ γ := by
    have := Complex.abs_re_le_norm (y - x)
    rw [Complex.sub_re, Complex.ofReal_re] at this; linarith
  have h2 : |y.im| ≤ γ := by
    have := Complex.abs_im_le_norm (y - x)
    rw [Complex.sub_im, Complex.ofReal_im, sub_zero] at this; linarith
  rw [abs_le] at h1 h2
  refine ⟨by linarith [hx.1], by linarith [hx.2], by linarith, by linarith⟩

/-- **FC.6 for the contours `Γ(lo_l, hi_l, ρ)`.** -/
theorem polyInt_cauchy {lo hi : Fin N → ℝ} {ρ : ℝ} (hρ : 0 ≤ ρ) (hlh : ∀ l, lo l ≤ hi l)
    {U : Set (Fin N → ℂ)} (hU : IsOpen U) (hRU : polyRect lo hi ρ ⊆ U)
    {F : (Fin N → ℂ) → ℂ} (hF : DifferentiableOn ℂ F U) {y : Fin N → ℂ}
    (hy : ∀ l, InOpenRect (cLo (lo l) ρ) (cHi (hi l) ρ) (y l)) :
    polyInt lo hi ρ (fun x => F x * ∏ l, (x l - y l)⁻¹) = (2 * Real.pi * I) ^ N * F y :=
  iterRectV_cauchy hU ((rectPiV_corners hρ hlh).symm ▸ hRU) hF hy

/-- **FC.7(a) for the contours**: `‖∮⋯∮ G‖ ≤ B ∏_l (2 (hi_l − lo_l) + 8ρ)`. -/
lemma norm_polyInt_le {lo hi : Fin N → ℝ} {ρ : ℝ} (hρ : 0 ≤ ρ) (hlh : ∀ l, lo l ≤ hi l)
    {G : (Fin N → ℂ) → ℂ} {B : ℝ} (hB : ∀ x ∈ polyBdry lo hi ρ, ‖G x‖ ≤ B) :
    ‖polyInt lo hi ρ G‖ ≤ B * ∏ l, (2 * (hi l - lo l) + 8 * ρ) := by
  have h := norm_iterRectV_le hB
  simp only [rectPerim_corners hρ (hlh _)] at h
  exact h

end CriticalCounting.Walks.Prop31.FC
