import CriticalCounting.Walks.Prop31.FC.Iter

/-!
# FC/MIter: Cauchy formula on unions of disjoint rectangles (review R-B2, M1: FC.4′–FC.7′)

Lane L7 of the Prop 3.1 campaign. Review R-B2 (MAJOR M1): the §8 conversion factors (paper
`critical-counting-walks.tex`, §8 "Joining two paths": "Disjoint contours and (eq:trial) bound the
lifted conversion factors") need, in each coordinate, a contour made of the boundaries of several
disjoint rectangles around a finite family of disjoint real intervals, the function being
holomorphic only near the union of the products of those rectangles.

Data: for each coordinate `l : Fin N` a family of `m l` intervals `[lo l k, hi l k]`,
`k : Fin (m l)`, with gaps `> 2ρ` (`Sep lo hi ρ`). A *choice* `k : (l : Fin N) → Fin (m l)` picks one
interval per coordinate.

* `iterRectV_cauchy_gen`: for one product of rectangles and a point `y` that, coordinatewise, is
  either inside the open rectangle or outside the closed one,
  `∮⋯∮ F(x) ∏_l (x_l − y_l)⁻¹ dx = (2πi)^N (∏_l [y_l inside]) F(y)` (inside: FC.5; outside:
  Cauchy–Goursat), for `F` holomorphic on an open set containing `∏_l (R_l ∪ {y_l})`.
* `mInt lo hi ρ G = Σ_k ∮_{∂R(k_1)} ⋯ ∮_{∂R(k_N)} G` — the integral over the product of the
  contours `Γ_l = Σ_k ∂Rect([lo l k, hi l k], ρ)`.
* `mInt_cauchy` (**FC.6′**): for `F` holomorphic on an open `U ⊇ mRect lo hi ρ` (the union of all
  products of rectangles) and `y` with `y_l` in the open rectangle of some interval of coordinate
  `l`: `mInt (F(x) ∏_l (x_l − y_l)⁻¹) = (2πi)^N F(y)`.
* `norm_mInt_le` (**FC.7′(a)**): `‖mInt G‖ ≤ B ∏_l Σ_k (2 (hi l k − lo l k) + 8ρ)`;
  `mInt_sum`, `mInt_sub`, `mInt_const_mul` (**FC.7′(b)**).
* `le_norm_sub_of_mem_mbdry` (**FC.4′**): a point of the boundary of any rectangle of coordinate
  `l` is at distance `≥ ρ` from every interval of coordinate `l`.

## Deviations

None in substance. The product contour is written as the sum over choices `k` of the products of
single rectangle boundaries (equal to the iterated integral over the sums by linearity).
-/

noncomputable section

namespace CriticalCounting.Walks.Prop31.FC

open Complex Set CriticalCounting.Nonlinear
open scoped Interval Classical

/-! ### Points inside or outside: the general one-rectangle-per-coordinate formula -/

/-- `1` if `y` is in the open rectangle with corners `z`, `w`, else `0`. -/
def wind (z w y : ℂ) : ℂ := if InOpenRect z w y then 1 else 0

theorem iterRectV_cauchy_gen : ∀ {N : ℕ} {z w : Fin N → ℂ} {U : Set (Fin N → ℂ)}, IsOpen U →
    ∀ {F : (Fin N → ℂ) → ℂ}, DifferentiableOn ℂ F U → ∀ {y : Fin N → ℂ},
    (∀ x : Fin N → ℂ, (∀ l, x l ∈ [[(z l).re, (w l).re]] ×ℂ [[(z l).im, (w l).im]] ∨ x l = y l) →
      x ∈ U) →
    (∀ l, InOpenRect (z l) (w l) (y l) ∨ y l ∉ [[(z l).re, (w l).re]] ×ℂ [[(z l).im, (w l).im]]) →
      iterRectV N z w (fun x => F x * ∏ l, (x l - y l)⁻¹) =
        (2 * Real.pi * I) ^ N * (∏ l, wind (z l) (w l) (y l)) * F y
  | 0, _, _, _, _, F, _, y, _, _ => by
    rw [iterRectV_zero]
    simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one, pow_zero, one_mul]
    congr 1
    exact Subsingleton.elim _ _
  | N + 1, z, w, U, hU, F, hF, y, hcov, hy => by
    rw [iterRectV_succ]
    have inner : EqOn (fun ζ => iterRectV N (Fin.tail z) (Fin.tail w) (fun z' =>
        F (Fin.cons ζ z') * ∏ l, ((Fin.cons ζ z' : Fin (N + 1) → ℂ) l - y l)⁻¹))
        (fun ζ => (2 * Real.pi * I) ^ N * (∏ l : Fin N, wind (z l.succ) (w l.succ) (y l.succ)) *
          ((ζ - y 0)⁻¹ * F (Fin.cons ζ (Fin.tail y))))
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
      have hF' : DifferentiableOn ℂ (fun z' : Fin N → ℂ => F (Fin.cons ζ z'))
          {z' : Fin N → ℂ | (Fin.cons ζ z' : Fin (N + 1) → ℂ) ∈ U} :=
        hF.comp (differentiable_consR ζ).differentiableOn fun _ hz' => hz'
      have hcov' : ∀ x' : Fin N → ℂ, (∀ l, x' l ∈ [[(Fin.tail z l).re, (Fin.tail w l).re]] ×ℂ
          [[(Fin.tail z l).im, (Fin.tail w l).im]] ∨ x' l = Fin.tail y l) →
          x' ∈ {z' : Fin N → ℂ | (Fin.cons ζ z' : Fin (N + 1) → ℂ) ∈ U} := by
        intro x' hx'
        apply hcov
        intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · left; simpa using rectBdry_subset hζ
        · simpa [Fin.tail] using hx' j
      rw [iterRectV_cauchy_gen hU' hF' hcov' (fun l => hy l.succ)]
      simp only [Fin.tail]
      ring
    rw [rectInt_congr inner, rectInt_const_mul]
    have hU0 : IsOpen {ζ : ℂ | (Fin.cons ζ (Fin.tail y) : Fin (N + 1) → ℂ) ∈ U} :=
      hU.preimage (continuous_finCons'' continuous_id continuous_const)
    have hK0 : [[(z 0).re, (w 0).re]] ×ℂ [[(z 0).im, (w 0).im]] ⊆
        {ζ : ℂ | (Fin.cons ζ (Fin.tail y) : Fin (N + 1) → ℂ) ∈ U} := by
      intro ζ hζ
      apply hcov
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · left; simpa using hζ
      · right; simp [Fin.tail]
    have hf : DifferentiableOn ℂ (fun ζ => F (Fin.cons ζ (Fin.tail y)))
        {ζ : ℂ | (Fin.cons ζ (Fin.tail y) : Fin (N + 1) → ℂ) ∈ U} :=
      hF.comp (differentiable_consL _).differentiableOn fun _ hζ => hζ
    rw [Fin.prod_univ_succ, pow_succ]
    rcases hy 0 with hin | hout
    · obtain ⟨h1, h2, h3, h4⟩ := hin
      rw [rectInt_cauchy hU0 hK0 hf h1 h2 h3 h4, Fin.cons_self_tail, wind, if_pos ⟨h1, h2, h3, h4⟩]
      ring
    · have hnot : ¬ InOpenRect (z 0) (w 0) (y 0) := fun h => hout (inOpenRect_mem_rect h)
      have hne : ∀ ζ ∈ [[(z 0).re, (w 0).re]] ×ℂ [[(z 0).im, (w 0).im]], ζ - y 0 ≠ 0 :=
        fun ζ hζ h0 => hout (by rw [sub_eq_zero] at h0; rwa [← h0])
      have hd : DifferentiableOn ℂ (fun ζ => (ζ - y 0)⁻¹ * F (Fin.cons ζ (Fin.tail y)))
          ([[(z 0).re, (w 0).re]] ×ℂ [[(z 0).im, (w 0).im]]) :=
        ((differentiableOn_id.sub_const (y 0)).inv hne).mul (hf.mono hK0)
      have h0 : rectInt (fun ζ => (ζ - y 0)⁻¹ * F (Fin.cons ζ (Fin.tail y))) (z 0) (w 0) = 0 := by
        have := integral_boundary_rect_eq_zero_of_differentiableOn _ (z 0) (w 0) hd
        rw [smul_eq_mul, smul_eq_mul] at this
        exact this
      rw [h0, wind, if_neg hnot]
      ring

/-! ### Unions of disjoint rectangles -/

variable {N : ℕ} {m : Fin N → ℕ}

/-- The intervals of each coordinate are separated by gaps `> 2ρ`. -/
def Sep (lo hi : (l : Fin N) → Fin (m l) → ℝ) (ρ : ℝ) : Prop :=
  ∀ l (k k' : Fin (m l)), k ≠ k' → hi l k + 2 * ρ < lo l k' ∨ hi l k' + 2 * ρ < lo l k

lemma Sep.mono {lo hi : (l : Fin N) → Fin (m l) → ℝ} {ρ ρ' : ℝ} (h : Sep lo hi ρ) (hρ : ρ' ≤ ρ) :
    Sep lo hi ρ' := fun l k k' hk => (h l k k' hk).imp (fun h => by linarith) (fun h => by linarith)

/-- The lower-left corners of the rectangles of a choice `k`. -/
def mLo (lo : (l : Fin N) → Fin (m l) → ℝ) (ρ : ℝ) (k : (l : Fin N) → Fin (m l)) :
    Fin N → ℂ := fun l => cLo (lo l (k l)) ρ

/-- The upper-right corners of the rectangles of a choice `k`. -/
def mHi (hi : (l : Fin N) → Fin (m l) → ℝ) (ρ : ℝ) (k : (l : Fin N) → Fin (m l)) :
    Fin N → ℂ := fun l => cHi (hi l (k l)) ρ

/-- The integral over the product of the contours `Γ_l = Σ_k ∂Rect([lo l k, hi l k], ρ)`. -/
def mInt (lo hi : (l : Fin N) → Fin (m l) → ℝ) (ρ : ℝ) (G : (Fin N → ℂ) → ℂ) : ℂ :=
  ∑ k : (l : Fin N) → Fin (m l), iterRectV N (mLo lo ρ k) (mHi hi ρ k) G

/-- The union of all products of rectangles. -/
def mRect (lo hi : (l : Fin N) → Fin (m l) → ℝ) (ρ : ℝ) : Set (Fin N → ℂ) :=
  ⋃ k : (l : Fin N) → Fin (m l), polyRect (fun l => lo l (k l)) (fun l => hi l (k l)) ρ

/-- The union of all products of rectangle boundaries (the contour product). -/
def mBdry (lo hi : (l : Fin N) → Fin (m l) → ℝ) (ρ : ℝ) : Set (Fin N → ℂ) :=
  ⋃ k : (l : Fin N) → Fin (m l), bdryPiV (mLo lo ρ k) (mHi hi ρ k)

lemma mem_rect_corners {lo hi ρ : ℝ} (hρ : 0 ≤ ρ) (hlh : lo ≤ hi) {x : ℂ} :
    x ∈ [[(cLo lo ρ).re, (cHi hi ρ).re]] ×ℂ [[(cLo lo ρ).im, (cHi hi ρ).im]] ↔
      x.re ∈ Icc (lo - ρ) (hi + ρ) ∧ x.im ∈ Icc (-ρ) ρ := by
  simp only [mem_reProdIm, cLo, cHi]
  rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)]

/-- **FC.4′**: the boundary of any rectangle of coordinate `l` is at distance `≥ ρ` from every
interval of coordinate `l`. -/
lemma le_norm_sub_of_mem_mbdry {lo hi : (l : Fin N) → Fin (m l) → ℝ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hlh : ∀ l k, lo l k ≤ hi l k) (hsep : Sep lo hi ρ) {l : Fin N} {k k' : Fin (m l)} {ζ : ℂ}
    (hζ : ζ ∈ rectBdry (cLo (lo l k) ρ) (cHi (hi l k) ρ)) {x : ℝ}
    (hx : x ∈ Icc (lo l k') (hi l k')) : ρ ≤ ‖ζ - x‖ := by
  by_cases hk : k = k'
  · subst hk; exact le_norm_sub_of_mem_bdry hρ hζ hx
  have hre := ((mem_rect_corners hρ (hlh l k)).mp (rectBdry_subset hζ)).1
  refine le_trans ?_ (Complex.abs_re_le_norm _)
  rw [Complex.sub_re, Complex.ofReal_re]
  rcases hsep l k k' hk with h | h
  · rw [abs_of_neg (by linarith [hre.2, hx.1])]; linarith [hre.2, hx.1]
  · rw [abs_of_pos (by linarith [hre.1, hx.2])]; linarith [hre.1, hx.2]

/-- A point inside the open rectangle of one interval is outside the closed rectangles of the
other intervals of the same coordinate. -/
lemma not_mem_rect_of_sep {lo hi : (l : Fin N) → Fin (m l) → ℝ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hlh : ∀ l k, lo l k ≤ hi l k) (hsep : Sep lo hi ρ) {l : Fin N} {k k' : Fin (m l)}
    (hk : k ≠ k') {y : ℂ} (hy : InOpenRect (cLo (lo l k') ρ) (cHi (hi l k') ρ) y) :
    y ∉ [[(cLo (lo l k) ρ).re, (cHi (hi l k) ρ).re]] ×ℂ [[(cLo (lo l k) ρ).im, (cHi (hi l k) ρ).im]] := by
  intro hmem
  have hre := ((mem_rect_corners hρ (hlh l k)).mp hmem).1
  obtain ⟨h1, h2, -, -⟩ := hy
  simp only [cLo, cHi] at h1 h2
  rcases hsep l k k' hk with h | h
  · linarith [hre.2]
  · linarith [hre.1]

/-- **FC.6′** (Cauchy formula for the union of disjoint rectangles). -/
theorem mInt_cauchy {lo hi : (l : Fin N) → Fin (m l) → ℝ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hlh : ∀ l k, lo l k ≤ hi l k) (hsep : Sep lo hi ρ) {U : Set (Fin N → ℂ)} (hU : IsOpen U)
    (hRU : mRect lo hi ρ ⊆ U) {F : (Fin N → ℂ) → ℂ} (hF : DifferentiableOn ℂ F U)
    {y : Fin N → ℂ} (k0 : (l : Fin N) → Fin (m l))
    (hy : ∀ l, InOpenRect (cLo (lo l (k0 l)) ρ) (cHi (hi l (k0 l)) ρ) (y l)) :
    mInt lo hi ρ (fun x => F x * ∏ l, (x l - y l)⁻¹) = (2 * Real.pi * I) ^ N * F y := by
  unfold mInt
  rw [Finset.sum_eq_single k0]
  · have hsub : rectPiV (mLo lo ρ k0) (mHi hi ρ k0) ⊆ U := by
      intro x hx
      apply hRU
      refine mem_iUnion.mpr ⟨k0, ?_⟩
      rw [← rectPiV_corners hρ (fun l => hlh l (k0 l))]
      exact hx
    exact iterRectV_cauchy hU hsub hF hy
  · intro k _ hk
    obtain ⟨l0, hl0⟩ : ∃ l, k l ≠ k0 l := by
      by_contra h; push Not at h; exact hk (funext h)
    have hcov : ∀ x : Fin N → ℂ, (∀ l, x l ∈ [[(mLo lo ρ k l).re, (mHi hi ρ k l).re]] ×ℂ
        [[(mLo lo ρ k l).im, (mHi hi ρ k l).im]] ∨ x l = y l) → x ∈ U := by
      intro x hx
      apply hRU
      refine mem_iUnion.mpr ⟨fun l => if x l ∈ [[(mLo lo ρ k l).re, (mHi hi ρ k l).re]] ×ℂ
        [[(mLo lo ρ k l).im, (mHi hi ρ k l).im]] then k l else k0 l, fun l => ?_⟩
      by_cases h : x l ∈ [[(mLo lo ρ k l).re, (mHi hi ρ k l).re]] ×ℂ
          [[(mLo lo ρ k l).im, (mHi hi ρ k l).im]]
      · simp only [if_pos h]
        exact (mem_rect_corners hρ (hlh l (k l))).mp h
      · simp only [if_neg h]
        have hxy : x l = y l := (hx l).resolve_left h
        rw [hxy]
        exact (mem_rect_corners hρ (hlh l (k0 l))).mp (inOpenRect_mem_rect (hy l))
    have hio : ∀ l, InOpenRect (mLo lo ρ k l) (mHi hi ρ k l) (y l) ∨
        y l ∉ [[(mLo lo ρ k l).re, (mHi hi ρ k l).re]] ×ℂ
          [[(mLo lo ρ k l).im, (mHi hi ρ k l).im]] := by
      intro l
      by_cases h : k l = k0 l
      · left; simp only [mLo, mHi, h]; exact hy l
      · right; exact not_mem_rect_of_sep hρ hlh hsep h (hy l)
    rw [iterRectV_cauchy_gen hU hF hcov hio]
    have : ∏ l, wind (mLo lo ρ k l) (mHi hi ρ k l) (y l) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ l0) ?_
      rw [wind, if_neg]
      exact fun h => not_mem_rect_of_sep hρ hlh hsep hl0 (hy l0) (inOpenRect_mem_rect h)
    rw [this]; ring
  · intro h; exact absurd (Finset.mem_univ k0) h

/-! ### FC.7′: bound and linearity -/

lemma bdryPiV_subset_mBdry {lo hi : (l : Fin N) → Fin (m l) → ℝ} {ρ : ℝ}
    (k : (l : Fin N) → Fin (m l)) : bdryPiV (mLo lo ρ k) (mHi hi ρ k) ⊆ mBdry lo hi ρ :=
  subset_iUnion (fun k => bdryPiV (mLo lo ρ k) (mHi hi ρ k)) k

/-- **FC.7′(a)**: `‖mInt G‖ ≤ B ∏_l Σ_k (2 (hi l k − lo l k) + 8ρ)` if `‖G‖ ≤ B` on the contours. -/
lemma norm_mInt_le {lo hi : (l : Fin N) → Fin (m l) → ℝ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hlh : ∀ l k, lo l k ≤ hi l k) {G : (Fin N → ℂ) → ℂ} {B : ℝ}
    (hB : ∀ x ∈ mBdry lo hi ρ, ‖G x‖ ≤ B) :
    ‖mInt lo hi ρ G‖ ≤ B * ∏ l, ∑ k, (2 * (hi l k - lo l k) + 8 * ρ) := by
  unfold mInt
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ k : (l : Fin N) → Fin (m l), ‖iterRectV N (mLo lo ρ k) (mHi hi ρ k) G‖ ≤
      B * ∏ l, (2 * (hi l (k l) - lo l (k l)) + 8 * ρ) := by
    intro k
    have h := norm_iterRectV_le (z := mLo lo ρ k) (w := mHi hi ρ k) (G := G) (B := B)
      fun x hx => hB x (bdryPiV_subset_mBdry k hx)
    simp only [mLo, mHi, rectPerim_corners hρ (hlh _ _)] at h
    exact h
  refine (Finset.sum_le_sum fun k _ => hterm k).trans (le_of_eq ?_)
  rw [← Finset.mul_sum, Finset.prod_univ_sum (fun _ => Finset.univ)
    (fun l k => 2 * (hi l k - lo l k) + 8 * ρ), Fintype.piFinset_univ]

lemma mInt_const_mul {lo hi : (l : Fin N) → Fin (m l) → ℝ} {ρ : ℝ} (c : ℂ)
    (G : (Fin N → ℂ) → ℂ) : mInt lo hi ρ (fun x => c * G x) = c * mInt lo hi ρ G := by
  unfold mInt; simp_rw [iterRectV_const_mul, Finset.mul_sum]

lemma mInt_sub {lo hi : (l : Fin N) → Fin (m l) → ℝ} {ρ : ℝ} {G₁ G₂ : (Fin N → ℂ) → ℂ}
    (h₁ : ContinuousOn G₁ (mBdry lo hi ρ)) (h₂ : ContinuousOn G₂ (mBdry lo hi ρ)) :
    mInt lo hi ρ (fun x => G₁ x - G₂ x) = mInt lo hi ρ G₁ - mInt lo hi ρ G₂ := by
  unfold mInt
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ => iterRectV_sub (h₁.mono (bdryPiV_subset_mBdry k))
    (h₂.mono (bdryPiV_subset_mBdry k))

lemma mInt_sum {lo hi : (l : Fin N) → Fin (m l) → ℝ} {ρ : ℝ} {ι : Type*} (s : Finset ι)
    (G : ι → (Fin N → ℂ) → ℂ) (h : ∀ i ∈ s, ContinuousOn (G i) (mBdry lo hi ρ)) :
    mInt lo hi ρ (fun x => ∑ i ∈ s, G i x) = ∑ i ∈ s, mInt lo hi ρ (G i) := by
  unfold mInt
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ =>
    iterRectV_sum s G fun i hi => (h i hi).mono (bdryPiV_subset_mBdry k)

end CriticalCounting.Walks.Prop31.FC
