import CritFPTAS.SCPositiveBasic

/-!
# SC-POSITIVE node `[U-FORM]` (sorry-free)

Design report: `formalization/reports/SCPOSITIVE-design.md` §5, §12. Proves
`u_form_proof : PosUFormStmt d`. Source (positive.md §1): "Thus the exact edge coefficient on
`(f(x)−f(y))²` is `s_{xy}/(1−s_{xy}²) ≍ 1`. The remaining diagonal at `x` is
`m(x)+Σ_{y∼x}(1/(d+1)−s_{xy}/(1+s_{xy}))`. Each summand is comparable to `e(x)+e(y)+τ_x+τ_y`. For the
upper bound use `τ_y f(x)² ≤ 2τ_y f(y)²+2(f(x)−f(y))²`, and for an isolated vertex use `m=1`."

Proof: (1) `posM_quad`: `f^⊤Mf = Σ_xΣ_{y∼x} κ_{xy}(f_x−f_y)²/2 + Σ_x f_x²(m(x)+Σ_{y∼x}δ_{xy})`,
`κ = s/(1−s²)`, `δ = 1/(d+1) − s/(1+s)`; (2) `s_min ≤ s ≤ κ ≤ 1`, `s_min = d^{-1}(1+C_e)^{-1}e^{-1}`
(`e ≤ C_e` from `SCPos0.pos0_bundle`); (3) `c_δ t_{xy} ≤ δ_{xy} ≤ t_{xy}` with
`t_{xy} = e_x+e_y+τ_x+τ_y`, from `δ = (1/d−s)/((1+1/d)(1+s))`, `1/d−s = d^{-1}(1−AE)`,
`A = √(a_xa_y)`, `E = e^{−(τ_x+τ_y)/2}`; (4) the two comparisons (isolated vertices: `m = 1`).

Reused: `SCPos0.pos0_bundle`, `SCPos0.one_sub_posA`, `SCPos0.posA_pos`, `SCPos0.posA_le_one`,
`SCPos0.posE_nonneg`, `SCPos0.posE'_nonneg`, `SCGen.energyP0_eq`, `SCGen.sum_nbr_swap`,
`SimpleGraph.neighborFinset_eq_filter`, `SimpleGraph.card_neighborFinset_eq_degree`; Mathlib
`Real.add_one_le_exp`, `Real.sqrt_le_sqrt`, `Real.sqrt_le_one`, `Real.sq_sqrt`, `Real.sqrt_mul_self`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCPositive

open Finset Matrix

section uform

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)

/-- `κ_{xy} = s_{xy}/(1−s_{xy}²)`. -/
def kapU (τ : V → ℝ) (x y : V) : ℝ := posS G d τ x y / (1 - posS G d τ x y ^ 2)

/-- `δ_{xy} = 1/(d+1) − s_{xy}/(1+s_{xy})`. -/
def dltU (τ : V → ℝ) (x y : V) : ℝ := 1 / ((d : ℝ) + 1) - posS G d τ x y / (1 + posS G d τ x y)

lemma dot_mulVec_eq₃ (A : Matrix V V ℝ) (f g : V → ℝ) :
    dotProduct f (A *ᵥ g) = ∑ x, ∑ y, f x * A x y * g y := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

lemma posM_entry (τ : V → ℝ) (x y : V) : posM G d τ x y =
    (if x = y then 1 + ∑ z ∈ G.neighborFinset x, posS G d τ x z ^ 2 / (1 - posS G d τ x z ^ 2)
      else 0) + (if G.Adj x y then -kapU G d τ x y else 0) := by
  unfold posM kapU
  by_cases h : x = y
  · subst h; simp
  · simp [h]

lemma posS_le_half (hd : 2 ≤ d) {τ : V → ℝ} (hτ : ∀ x, 0 ≤ τ x) (x y : V) :
    posS G d τ x y ≤ 1 / 2 := by
  have h := posS_le G d hτ x y
  have : (d : ℝ)⁻¹ ≤ 1 / 2 := by
    rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast hd)
  linarith

/-- **The quadratic form of `posM`.** -/
lemma posM_quad (hd : 2 ≤ d) {τ : V → ℝ} (hτ : ∀ x, 0 ≤ τ x) (f : V → ℝ) :
    dotProduct f (posM G d τ *ᵥ f) =
      ∑ x, ∑ y ∈ G.neighborFinset x, kapU G d τ x y * (f x - f y) ^ 2 / 2 +
        ∑ x, f x ^ 2 * (SCGen.degDefect G d x + ∑ y ∈ G.neighborFinset x, dltU G d τ x y) := by
  have hs : ∀ x y, 0 ≤ posS G d τ x y ∧ posS G d τ x y ≤ 1 / 2 :=
    fun x y => ⟨posS_nonneg G d τ x y, posS_le_half G d hd hτ x y⟩
  have hk_symm : ∀ x y, kapU G d τ x y = kapU G d τ y x := by
    intro x y; unfold kapU; rw [posS_symm]
  have hrow : ∀ x, ∑ y, f x * posM G d τ x y * f y =
      (1 + ∑ z ∈ G.neighborFinset x, posS G d τ x z ^ 2 / (1 - posS G d τ x z ^ 2)) * f x ^ 2 -
        ∑ y ∈ G.neighborFinset x, kapU G d τ x y * f x * f y := by
    intro x
    have e : ∀ y, f x * posM G d τ x y * f y =
        f x * (if x = y then 1 + ∑ z ∈ G.neighborFinset x,
          posS G d τ x z ^ 2 / (1 - posS G d τ x z ^ 2) else 0) * f y +
        (if G.Adj x y then -(kapU G d τ x y * f x * f y) else 0) := by
      intro y; rw [posM_entry]; split_ifs <;> ring
    have hoff : ∑ y, (if G.Adj x y then -(kapU G d τ x y * f x * f y) else 0) =
        -∑ y ∈ G.neighborFinset x, kapU G d τ x y * f x * f y := by
      rw [← Finset.sum_neg_distrib, SimpleGraph.neighborFinset_eq_filter, Finset.sum_filter]
    rw [Finset.sum_congr rfl fun y _ => e y, Finset.sum_add_distrib,
      Finset.sum_eq_single x (fun y _ hy => by simp [Ne.symm hy]) (by simp), hoff, if_pos rfl]
    ring
  have hD : ∀ x, 1 + ∑ z ∈ G.neighborFinset x, posS G d τ x z ^ 2 / (1 - posS G d τ x z ^ 2) =
      ∑ y ∈ G.neighborFinset x, kapU G d τ x y +
        (SCGen.degDefect G d x + ∑ y ∈ G.neighborFinset x, dltU G d τ x y) := by
    intro x
    unfold SCGen.degDefect dltU kapU
    have hcard : ((G.neighborFinset x).card : ℝ) = G.degree x := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]
    have h1 : ∑ y ∈ G.neighborFinset x, (1 / ((d : ℝ) + 1) - posS G d τ x y / (1 + posS G d τ x y)) =
        (G.degree x : ℝ) / ((d : ℝ) + 1) -
          ∑ y ∈ G.neighborFinset x, posS G d τ x y / (1 + posS G d τ x y) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard]; ring
    rw [h1]
    have hper : ∀ y ∈ G.neighborFinset x, posS G d τ x y ^ 2 / (1 - posS G d τ x y ^ 2) =
        posS G d τ x y / (1 - posS G d τ x y ^ 2) - posS G d τ x y / (1 + posS G d τ x y) := by
      intro y _
      have hs1 := hs x y
      have h1' : 1 - posS G d τ x y ^ 2 ≠ 0 := by nlinarith
      have h2' : 1 + posS G d τ x y ≠ 0 := by linarith
      field_simp; ring
    rw [Finset.sum_congr rfl hper, Finset.sum_sub_distrib]; ring
  have hswap : ∑ x, ∑ y ∈ G.neighborFinset x, kapU G d τ x y * f y ^ 2 =
      ∑ x, ∑ y ∈ G.neighborFinset x, kapU G d τ x y * f x ^ 2 := by
    rw [SCGen.sum_nbr_swap G (fun x y => kapU G d τ x y * f y ^ 2)]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by rw [hk_symm]
  have hsplit : ∀ x, ∑ y ∈ G.neighborFinset x, kapU G d τ x y * (f x - f y) ^ 2 / 2 =
      (∑ y ∈ G.neighborFinset x, kapU G d τ x y * f x ^ 2) / 2 +
        (∑ y ∈ G.neighborFinset x, kapU G d τ x y * f y ^ 2) / 2 -
          ∑ y ∈ G.neighborFinset x, kapU G d τ x y * f x * f y := by
    intro x
    simp only [Finset.sum_div, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun y _ => by ring
  have hA : ∀ x, ∑ y ∈ G.neighborFinset x, kapU G d τ x y * f x ^ 2 =
      (∑ y ∈ G.neighborFinset x, kapU G d τ x y) * f x ^ 2 := fun x => by rw [Finset.sum_mul]
  have hL : ∀ x, ∑ y, f x * posM G d τ x y * f y =
      ((∑ y ∈ G.neighborFinset x, kapU G d τ x y * f x ^ 2) / 2 +
        (∑ y ∈ G.neighborFinset x, kapU G d τ x y * f y ^ 2) / 2 -
          ∑ y ∈ G.neighborFinset x, kapU G d τ x y * f x * f y) +
      f x ^ 2 * (SCGen.degDefect G d x + ∑ y ∈ G.neighborFinset x, dltU G d τ x y) +
      ((∑ y ∈ G.neighborFinset x, kapU G d τ x y * f x ^ 2) -
        ∑ y ∈ G.neighborFinset x, kapU G d τ x y * f y ^ 2) / 2 := by
    intro x; rw [hrow x, hD x, hA x]; ring
  rw [dot_mulVec_eq₃, Finset.sum_congr rfl fun x _ => hL x, Finset.sum_add_distrib,
    Finset.sum_add_distrib]
  have h0 : ∑ x, ((∑ y ∈ G.neighborFinset x, kapU G d τ x y * f x ^ 2) -
      ∑ y ∈ G.neighborFinset x, kapU G d τ x y * f y ^ 2) / 2 = 0 := by
    rw [← Finset.sum_div, Finset.sum_sub_distrib, hswap, sub_self, zero_div]
  rw [h0, add_zero, Finset.sum_congr rfl fun x _ => (hsplit x).symm]

end uform

section bounds

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)

lemma posA_ge {Ce : ℝ} (he : ∀ x, SCPos0.posE G d x ≤ Ce) (x : V) :
    (1 + Ce)⁻¹ ≤ SCPos0.posA G d x := by
  unfold SCPos0.posA
  exact inv_anti₀ (by linarith [SCPos0.posE_nonneg G d x]) (by linarith [he x])

lemma posE'_eq (x : V) : SCPos0.posE' G d x =
    SCPos0.posE G d x + ∑ y ∈ G.neighborFinset x, SCPos0.posE G d y := by
  unfold SCPos0.posE'; rw [SimpleGraph.neighborFinset_eq_filter]

lemma sum_sq_diff_eq (f : V → ℝ) :
    ∑ x, ∑ y ∈ G.neighborFinset x, (f x - f y) ^ 2 = 2 * ((d : ℝ) + 1) * SCGen.energyP0 G d f := by
  rw [SCGen.energyP0_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  have : (2 : ℝ) * ((d : ℝ) + 1) ≠ 0 := by positivity
  field_simp

lemma sum_nbr_deg (g : V → ℝ) :
    ∑ x, ∑ y ∈ G.neighborFinset x, g y = ∑ y, (G.degree y : ℝ) * g y := by
  rw [SCGen.sum_nbr_swap G (fun _ y => g y)]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul]

/-- `s_min ≤ s`. -/
lemma posS_ge {Ce : ℝ} (hCe : 0 ≤ Ce) (he : ∀ x, SCPos0.posE G d x ≤ Ce) {τ : V → ℝ}
    (hτ : ∀ x, 0 ≤ τ x ∧ τ x ≤ 1) (x y : V) :
    (d : ℝ)⁻¹ * (1 + Ce)⁻¹ * Real.exp (-1) ≤ posS G d τ x y := by
  unfold posS SCPos0.posR
  have ha := posA_ge G d he x
  have hb := posA_ge G d he y
  have hc0 : 0 ≤ (1 + Ce)⁻¹ := by positivity
  have hsq : (1 + Ce)⁻¹ ≤ Real.sqrt (SCPos0.posA G d x * SCPos0.posA G d y) := by
    rw [show (1 + Ce)⁻¹ = Real.sqrt ((1 + Ce)⁻¹ * (1 + Ce)⁻¹) from
      (Real.sqrt_mul_self hc0).symm]
    exact Real.sqrt_le_sqrt (mul_le_mul ha hb hc0 (SCPos0.posA_pos G d x).le)
  have hexp : Real.exp (-1) ≤ Real.exp (-(τ x + τ y) / 2) :=
    Real.exp_le_exp.2 (by linarith [(hτ x).2, (hτ y).2])
  have hd0 : (0 : ℝ) ≤ (d : ℝ)⁻¹ := by positivity
  calc (d : ℝ)⁻¹ * (1 + Ce)⁻¹ * Real.exp (-1)
      ≤ (d : ℝ)⁻¹ * Real.sqrt (SCPos0.posA G d x * SCPos0.posA G d y) * Real.exp (-1) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hd0) (Real.exp_pos _).le
    _ ≤ (d : ℝ)⁻¹ * Real.sqrt (SCPos0.posA G d x * SCPos0.posA G d y) *
          Real.exp (-(τ x + τ y) / 2) :=
        mul_le_mul_of_nonneg_left hexp (mul_nonneg hd0 (Real.sqrt_nonneg _))

lemma kapU_bounds (hd : 2 ≤ d) {τ : V → ℝ} (hτ : ∀ x, 0 ≤ τ x) (x y : V) :
    posS G d τ x y ≤ kapU G d τ x y ∧ kapU G d τ x y ≤ 1 := by
  have h0 := posS_nonneg G d τ x y
  have h1 := posS_le_half G d hd hτ x y
  unfold kapU
  have hpos : 0 < 1 - posS G d τ x y ^ 2 := by nlinarith
  constructor
  · rw [le_div_iff₀ hpos]; nlinarith
  · rw [div_le_one hpos]; nlinarith

/-- The scalar core of the `δ` bounds: `A = √(a_xa_y)`, `E = e^{−u}`, `u = (τ_x+τ_y)/2`. -/
lemma oneSubAE_bounds {ax ay A E u ex ey Ce : ℝ} (hax0 : 0 < ax) (hax1 : ax ≤ 1) (hay0 : 0 < ay)
    (hay1 : ay ≤ 1) (hA0 : 0 ≤ A) (hA1 : A ≤ 1) (hA2 : A ^ 2 = ax * ay) (hex : 1 - ax = ex * ax)
    (hey : 1 - ay = ey * ay) (hex0 : 0 ≤ ex) (hey0 : 0 ≤ ey) (hCe : 0 ≤ Ce)
    (haxC : (1 + Ce)⁻¹ ≤ ax) (hayC : (1 + Ce)⁻¹ ≤ ay) (hu0 : 0 ≤ u) (hE0 : 0 < E) (hE1 : E ≤ 1)
    (hEu : 1 - E ≤ u) (hEl : u / 3 ≤ 1 - E) :
    0 ≤ 1 - A * E ∧ 1 - A * E ≤ ex + ey + 2 * u ∧
      (12 * (1 + Ce))⁻¹ * (ex + ey + 2 * u) ≤ 1 - A * E := by
  have hAE : A * E ≤ 1 := mul_le_one₀ hA1 hE0.le hE1
  have hAEA : A * E ≤ A := mul_le_of_le_one_right hA0 hE1
  have hAEE : A * E ≤ E := mul_le_of_le_one_left hE0.le hA1
  have hup1 : 1 - A * E ≤ (1 - A) + (1 - E) := by
    nlinarith [mul_nonneg (sub_nonneg.2 hA1) (sub_nonneg.2 hE1)]
  have hAsq : A ^ 2 ≤ A := by nlinarith
  have hup3 : 1 - ax * ay ≤ (1 - ax) + (1 - ay) := by
    nlinarith [mul_nonneg (sub_nonneg.2 hax1) (sub_nonneg.2 hay1)]
  have hup4 : ex * ax ≤ ex := mul_le_of_le_one_right hex0 hax1
  have hup5 : ey * ay ≤ ey := mul_le_of_le_one_right hey0 hay1
  have hl2 : 1 - A ^ 2 ≤ 2 * (1 - A) := by nlinarith
  have hl3a : ax * ay ≤ ax := mul_le_of_le_one_right hax0.le hay1
  have hl3b : ax * ay ≤ ay := mul_le_of_le_one_left hay0.le hax1
  set c := (1 + Ce)⁻¹ with hc
  have hc0 : 0 < c := by positivity
  have hc1 : c ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hl4 : ex * c ≤ ex * ax := mul_le_mul_of_nonneg_left haxC hex0
  have hl5 : ey * c ≤ ey * ay := mul_le_mul_of_nonneg_left hayC hey0
  have hl6 : u * c ≤ u := mul_le_of_le_one_right hu0 hc1
  have e : (12 * (1 + Ce))⁻¹ = c / 12 := by rw [hc, mul_inv, div_eq_mul_inv]; ring
  refine ⟨by linarith, by linarith, ?_⟩
  rw [e]
  have : c / 12 * (ex + ey + 2 * u) = (ex * c + ey * c) / 12 + (u * c) / 6 := by ring
  rw [this]
  linarith

/-- `0 ≤ δ ≤ t` and `c_δ t ≤ δ`, `t = e_x+e_y+τ_x+τ_y`, `c_δ = (36 d (1+C_e))^{-1}`. -/
lemma dltU_bounds (hd : 2 ≤ d) {Ce : ℝ} (hCe : 0 ≤ Ce) (he : ∀ x, SCPos0.posE G d x ≤ Ce)
    {τ : V → ℝ} (hτ : ∀ x, 0 ≤ τ x ∧ τ x ≤ 1) (x y : V) :
    0 ≤ dltU G d τ x y ∧
    dltU G d τ x y ≤ SCPos0.posE G d x + SCPos0.posE G d y + τ x + τ y ∧
    (36 * (d : ℝ) * (1 + Ce))⁻¹ * (SCPos0.posE G d x + SCPos0.posE G d y + τ x + τ y) ≤
      dltU G d τ x y := by
  have hτ0 : ∀ z, 0 ≤ τ z := fun z => (hτ z).1
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hu0 : 0 ≤ (τ x + τ y) / 2 := by linarith [hτ0 x, hτ0 y]
  have hu1 : (τ x + τ y) / 2 ≤ 1 := by linarith [(hτ x).2, (hτ y).2]
  have hE0 : 0 < Real.exp (-((τ x + τ y) / 2)) := Real.exp_pos _
  have hE1 : Real.exp (-((τ x + τ y) / 2)) ≤ 1 := by rw [Real.exp_le_one_iff]; linarith
  have hEu : 1 - Real.exp (-((τ x + τ y) / 2)) ≤ (τ x + τ y) / 2 := by
    have := Real.add_one_le_exp (-((τ x + τ y) / 2)); linarith
  have hEl : (τ x + τ y) / 2 / 3 ≤ 1 - Real.exp (-((τ x + τ y) / 2)) := by
    have h1 : Real.exp (-((τ x + τ y) / 2)) * (1 + (τ x + τ y) / 2) ≤ 1 := by
      have h := Real.add_one_le_exp ((τ x + τ y) / 2)
      have hEe : Real.exp (-((τ x + τ y) / 2)) * Real.exp ((τ x + τ y) / 2) = 1 := by
        rw [← Real.exp_add]; simp
      nlinarith
    have h2 : Real.exp (-1) ≤ Real.exp (-((τ x + τ y) / 2)) := Real.exp_le_exp.2 (by linarith)
    have h3 : (1 : ℝ) / 3 ≤ Real.exp (-1) := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (by positivity) (Real.exp_one_lt_three).le
    nlinarith
  have hax1 := SCPos0.posA_le_one G d x
  have hay1 := SCPos0.posA_le_one G d y
  have hax0 := SCPos0.posA_pos G d x
  have hay0 := SCPos0.posA_pos G d y
  have hA2 : Real.sqrt (SCPos0.posA G d x * SCPos0.posA G d y) ^ 2 =
      SCPos0.posA G d x * SCPos0.posA G d y := Real.sq_sqrt (mul_nonneg hax0.le hay0.le)
  have hA1 : Real.sqrt (SCPos0.posA G d x * SCPos0.posA G d y) ≤ 1 :=
    Real.sqrt_le_one.2 (mul_le_one₀ hax1 hay0.le hay1)
  obtain ⟨hP0, hup, hlow⟩ := oneSubAE_bounds hax0 hax1 hay0 hay1 (Real.sqrt_nonneg _) hA1 hA2
    (SCPos0.one_sub_posA G d x) (SCPos0.one_sub_posA G d y) (SCPos0.posE_nonneg G d x)
    (SCPos0.posE_nonneg G d y) hCe (posA_ge G d he x) (posA_ge G d he y) hu0 hE0 hE1 hEu hEl
  have h2u : 2 * ((τ x + τ y) / 2) = τ x + τ y := by ring
  rw [h2u, ← add_assoc] at hup hlow
  have hs0 : 0 ≤ posS G d τ x y := posS_nonneg G d τ x y
  have hs1 : posS G d τ x y ≤ 1 / 2 := posS_le_half G d hd hτ0 x y
  have hsAE : (d : ℝ) * posS G d τ x y = Real.sqrt (SCPos0.posA G d x * SCPos0.posA G d y) *
      Real.exp (-((τ x + τ y) / 2)) := by
    unfold posS SCPos0.posR
    have hd0 : (d : ℝ) ≠ 0 := by positivity
    rw [show -(τ x + τ y) / 2 = -((τ x + τ y) / 2) by ring]
    field_simp
  have hδ : dltU G d τ x y = (1 - Real.sqrt (SCPos0.posA G d x * SCPos0.posA G d y) *
      Real.exp (-((τ x + τ y) / 2))) / (((d : ℝ) + 1) * (1 + posS G d τ x y)) := by
    unfold dltU
    rw [← hsAE]
    have h1 : (d : ℝ) + 1 ≠ 0 := by positivity
    have h2 : 1 + posS G d τ x y ≠ 0 := by linarith
    field_simp
    ring
  have hden1 : 1 ≤ ((d : ℝ) + 1) * (1 + posS G d τ x y) := by nlinarith
  have hden2 : ((d : ℝ) + 1) * (1 + posS G d τ x y) ≤ 3 * d := by nlinarith
  have hden0 : 0 < ((d : ℝ) + 1) * (1 + posS G d τ x y) := by linarith
  rw [hδ]
  refine ⟨div_nonneg hP0 hden0.le, (div_le_self hP0 hden1).trans hup, ?_⟩
  rw [le_div_iff₀ hden0]
  have ht0 : 0 ≤ SCPos0.posE G d x + SCPos0.posE G d y + τ x + τ y := by
    linarith [hτ0 x, hτ0 y, SCPos0.posE_nonneg G d x, SCPos0.posE_nonneg G d y]
  have hd0 : (0 : ℝ) < d := by linarith
  have e : (36 * (d : ℝ) * (1 + Ce))⁻¹ * (3 * d) = (12 * (1 + Ce))⁻¹ := by
    field_simp; ring
  have hk : 0 ≤ (36 * (d : ℝ) * (1 + Ce))⁻¹ * (SCPos0.posE G d x + SCPos0.posE G d y + τ x + τ y) :=
    mul_nonneg (by positivity) ht0
  calc (36 * (d : ℝ) * (1 + Ce))⁻¹ * (SCPos0.posE G d x + SCPos0.posE G d y + τ x + τ y) *
        (((d : ℝ) + 1) * (1 + posS G d τ x y))
      ≤ (36 * (d : ℝ) * (1 + Ce))⁻¹ * (SCPos0.posE G d x + SCPos0.posE G d y + τ x + τ y) *
          (3 * d) := mul_le_mul_of_nonneg_left hden2 hk
    _ = (12 * (1 + Ce))⁻¹ * (SCPos0.posE G d x + SCPos0.posE G d y + τ x + τ y) := by
        rw [← e]; ring
    _ ≤ _ := hlow

end bounds

set_option maxHeartbeats 800000 in
/-- **[U-FORM]** (positive.md §1, quoted in the module docstring). -/
theorem u_form_proof {d : ℕ} (hd : 2 ≤ d) : PosUFormStmt d := by
  obtain ⟨Ce, hCe, H0⟩ := SCPos0.pos0_bundle hd
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  obtain ⟨smin, hsmin⟩ : ∃ smin : ℝ, smin = (d : ℝ)⁻¹ * (1 + Ce)⁻¹ * Real.exp (-1) := ⟨_, rfl⟩
  have hsmin0 : 0 < smin := by rw [hsmin]; positivity
  obtain ⟨cδ, hcδ⟩ : ∃ cδ : ℝ, cδ = (36 * (d : ℝ) * (1 + Ce))⁻¹ := ⟨_, rfl⟩
  have hcδ0 : 0 < cδ := by rw [hcδ]; positivity
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = max cδ⁻¹ (2 + Ce) := ⟨_, rfl⟩
  have hKc : cδ⁻¹ ≤ K := hK ▸ le_max_left _ _
  have hK2 : 2 + Ce ≤ K := hK ▸ le_max_right _ _
  have hK1 : 1 ≤ K := le_trans (by linarith) hK2
  refine ⟨max (max smin⁻¹ K) (5 * ((d : ℝ) + 1)),
    le_trans hK1 (le_trans (le_max_right _ _) (le_max_left _ _)),
    fun V _ _ G _ hdeg τ hτ f => ?_⟩
  have he : ∀ x, SCPos0.posE G d x ≤ Ce := fun x => ((H0 V G hdeg).1 x).2
  have he0 : ∀ x, 0 ≤ SCPos0.posE G d x := fun x => SCPos0.posE_nonneg G d x
  have hτ0 : ∀ x, 0 ≤ τ x := fun x => (hτ x).1
  have hm0 : ∀ x, 0 ≤ SCGen.degDefect G d x := fun x => degDefect_nonneg G d hdeg x
  rw [posM_quad G d hd hτ0 f]
  have hκ := kapU_bounds G d hd hτ0
  have hδ := dltU_bounds G d hd hCe he hτ
  have hsge : ∀ x y, smin ≤ posS G d τ x y := fun x y => hsmin ▸ posS_ge G d hCe he hτ x y
  have hEsum := sum_sq_diff_eq G d f
  have hE0 := energyP0_nonneg G d f
  have hdeg' : ∀ x, (G.degree x : ℝ) ≤ d + 1 := fun x => by exact_mod_cast hdeg x
  -- the sum over neighbours of t_{xy}
  have ht : ∀ x, ∑ y ∈ G.neighborFinset x,
      (SCPos0.posE G d x + SCPos0.posE G d y + τ x + τ y) =
      (G.degree x : ℝ) * (SCPos0.posE G d x + τ x) + ∑ y ∈ G.neighborFinset x, SCPos0.posE G d y +
        ∑ y ∈ G.neighborFinset x, τ y := by
    intro x
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← nsmul_eq_mul, ← Finset.sum_const,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun y _ => by ring
  set EK := ∑ x, ∑ y ∈ G.neighborFinset x, kapU G d τ x y * (f x - f y) ^ 2 / 2 with hEK
  set DG := ∑ x, f x ^ 2 * (SCGen.degDefect G d x + ∑ y ∈ G.neighborFinset x, dltU G d τ x y)
    with hDG
  have hEK0 : 0 ≤ EK := Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
    div_nonneg (mul_nonneg ((posS_nonneg G d τ x y).trans (hκ x y).1) (sq_nonneg _)) (by norm_num)
  have hDG0 : 0 ≤ DG := Finset.sum_nonneg fun x _ => mul_nonneg (sq_nonneg _)
    (add_nonneg (hm0 x) (Finset.sum_nonneg fun y _ => (hδ x y).1))
  have hsq2 : ∑ x, ∑ y ∈ G.neighborFinset x, (f x - f y) ^ 2 / 2 =
      ((d : ℝ) + 1) * SCGen.energyP0 G d f := by
    simp only [← Finset.sum_div]; rw [hEsum]; ring
  have hQ : posQ G d τ f = SCGen.energyP0 G d f +
      ∑ x, (SCGen.degDefect G d x + SCPos0.posE' G d x + τ x) * f x ^ 2 := rfl
  constructor
  · -- posQ ≤ C (EK + DG)
    have hlowE : smin * SCGen.energyP0 G d f ≤ EK := by
      have h1 : smin * (((d : ℝ) + 1) * SCGen.energyP0 G d f) ≤ EK := by
        rw [← hsq2, Finset.mul_sum]
        refine Finset.sum_le_sum fun x _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun y _ => ?_
        have : smin ≤ kapU G d τ x y := (hsge x y).trans (hκ x y).1
        have h2 : 0 ≤ (f x - f y) ^ 2 / 2 := by positivity
        calc smin * ((f x - f y) ^ 2 / 2) ≤ kapU G d τ x y * ((f x - f y) ^ 2 / 2) :=
              mul_le_mul_of_nonneg_right this h2
          _ = kapU G d τ x y * (f x - f y) ^ 2 / 2 := by ring
      nlinarith [mul_nonneg hsmin0.le hE0]
    have hEle : SCGen.energyP0 G d f ≤ smin⁻¹ * EK := by
      rw [← div_eq_inv_mul, le_div_iff₀ hsmin0]; linarith
    have hvert : ∀ x, SCGen.degDefect G d x + SCPos0.posE' G d x + τ x ≤
        K * (SCGen.degDefect G d x + ∑ y ∈ G.neighborFinset x, dltU G d τ x y) := by
      intro x
      rw [posE'_eq]
      rcases (G.neighborFinset x).eq_empty_or_nonempty with hN | hN
      · have hdeg0 : G.degree x = 0 := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree, hN, Finset.card_empty]
        have hm1 : SCGen.degDefect G d x = 1 := by
          unfold SCGen.degDefect; rw [hdeg0]; simp
        rw [hN, Finset.sum_empty, Finset.sum_empty, hm1]
        linarith [he x, (hτ x).2]
      · have hcard : (1 : ℝ) ≤ G.degree x := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree]; exact_mod_cast hN.card_pos
        have hsumδ : cδ * (SCPos0.posE G d x + τ x + ∑ y ∈ G.neighborFinset x, SCPos0.posE G d y) ≤
            ∑ y ∈ G.neighborFinset x, dltU G d τ x y := by
          have h1 : cδ * ∑ y ∈ G.neighborFinset x,
              (SCPos0.posE G d x + SCPos0.posE G d y + τ x + τ y) ≤
              ∑ y ∈ G.neighborFinset x, dltU G d τ x y := by
            rw [Finset.mul_sum]
            exact Finset.sum_le_sum fun y _ => hcδ ▸ (hδ x y).2.2
          rw [ht x] at h1
          have hτs : 0 ≤ ∑ y ∈ G.neighborFinset x, τ y := Finset.sum_nonneg fun y _ => hτ0 y
          have hxe : SCPos0.posE G d x + τ x ≤ (G.degree x : ℝ) * (SCPos0.posE G d x + τ x) := by
            nlinarith [he0 x, hτ0 x]
          nlinarith [mul_le_mul_of_nonneg_left hxe hcδ0.le, mul_nonneg hcδ0.le hτs]
        have hδs : 0 ≤ ∑ y ∈ G.neighborFinset x, dltU G d τ x y :=
          Finset.sum_nonneg fun y _ => (hδ x y).1
        have h2 : SCPos0.posE G d x + τ x + ∑ y ∈ G.neighborFinset x, SCPos0.posE G d y ≤
            cδ⁻¹ * ∑ y ∈ G.neighborFinset x, dltU G d τ x y := by
          rw [← div_eq_inv_mul, le_div_iff₀ hcδ0]; linarith
        have h3 : cδ⁻¹ * ∑ y ∈ G.neighborFinset x, dltU G d τ x y ≤
            K * ∑ y ∈ G.neighborFinset x, dltU G d τ x y := mul_le_mul_of_nonneg_right hKc hδs
        nlinarith [mul_le_mul_of_nonneg_right hK1 (hm0 x)]
    have hdiag : ∑ x, (SCGen.degDefect G d x + SCPos0.posE' G d x + τ x) * f x ^ 2 ≤ K * DG := by
      rw [hDG, Finset.mul_sum]
      exact Finset.sum_le_sum fun x _ => by
        nlinarith [mul_le_mul_of_nonneg_right (hvert x) (sq_nonneg (f x))]
    rw [hQ]
    have hm1 : smin⁻¹ ≤ max (max smin⁻¹ K) (5 * ((d : ℝ) + 1)) :=
      le_trans (le_max_left _ _) (le_max_left _ _)
    have hm2 : K ≤ max (max smin⁻¹ K) (5 * ((d : ℝ) + 1)) :=
      le_trans (le_max_right _ _) (le_max_left _ _)
    calc SCGen.energyP0 G d f + ∑ x, (SCGen.degDefect G d x + SCPos0.posE' G d x + τ x) * f x ^ 2
        ≤ smin⁻¹ * EK + K * DG := add_le_add hEle hdiag
      _ ≤ max (max smin⁻¹ K) (5 * ((d : ℝ) + 1)) * EK +
            max (max smin⁻¹ K) (5 * ((d : ℝ) + 1)) * DG :=
          add_le_add (mul_le_mul_of_nonneg_right hm1 hEK0) (mul_le_mul_of_nonneg_right hm2 hDG0)
      _ = _ := by ring
  · -- EK + DG ≤ C posQ
    have hEKu : EK ≤ ((d : ℝ) + 1) * SCGen.energyP0 G d f := by
      rw [← hsq2]
      refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
      have h2 : 0 ≤ (f x - f y) ^ 2 := sq_nonneg _
      calc kapU G d τ x y * (f x - f y) ^ 2 / 2 ≤ 1 * (f x - f y) ^ 2 / 2 := by
            gcongr; exact (hκ x y).2
        _ = (f x - f y) ^ 2 / 2 := by ring
    have hτshift : ∑ x, f x ^ 2 * ∑ y ∈ G.neighborFinset x, τ y ≤
        2 * ((d : ℝ) + 1) * ∑ x, τ x * f x ^ 2 + 4 * ((d : ℝ) + 1) * SCGen.energyP0 G d f := by
      have h1 : ∀ x, ∀ y ∈ G.neighborFinset x, τ y * f x ^ 2 ≤
          2 * (τ y * f y ^ 2) + 2 * (f x - f y) ^ 2 := by
        intro x y _
        have hτy := hτ y
        nlinarith [sq_nonneg (f x - 2 * f y), sq_nonneg (f x - f y), mul_nonneg hτy.1 (sq_nonneg (f x - 2 * f y)),
          mul_nonneg (sub_nonneg.2 hτy.2) (sq_nonneg (f x - f y))]
      calc ∑ x, f x ^ 2 * ∑ y ∈ G.neighborFinset x, τ y
          = ∑ x, ∑ y ∈ G.neighborFinset x, τ y * f x ^ 2 := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by ring
        _ ≤ ∑ x, ∑ y ∈ G.neighborFinset x, (2 * (τ y * f y ^ 2) + 2 * (f x - f y) ^ 2) :=
            Finset.sum_le_sum fun x _ => Finset.sum_le_sum (h1 x)
        _ = 2 * ∑ y, (G.degree y : ℝ) * (τ y * f y ^ 2) +
              2 * (2 * ((d : ℝ) + 1) * SCGen.energyP0 G d f) := by
            rw [← hEsum, ← sum_nbr_deg G (fun y => τ y * f y ^ 2), Finset.mul_sum, Finset.mul_sum,
              ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        _ ≤ 2 * ((d : ℝ) + 1) * ∑ x, τ x * f x ^ 2 +
              4 * ((d : ℝ) + 1) * SCGen.energyP0 G d f := by
            have : ∑ y, (G.degree y : ℝ) * (τ y * f y ^ 2) ≤ ∑ y, ((d : ℝ) + 1) * (τ y * f y ^ 2) :=
              Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (hdeg' y)
                (mul_nonneg (hτ0 y) (sq_nonneg _))
            rw [← Finset.mul_sum] at this
            nlinarith
    have hDGu : DG ≤ ∑ x, SCGen.degDefect G d x * f x ^ 2 +
        ((d : ℝ) + 1) * ∑ x, (SCPos0.posE' G d x + τ x) * f x ^ 2 +
        (2 * ((d : ℝ) + 1) * ∑ x, τ x * f x ^ 2 + 4 * ((d : ℝ) + 1) * SCGen.energyP0 G d f) := by
      refine le_trans ?_ (add_le_add le_rfl hτshift)
      rw [hDG, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun x _ => ?_
      have hδx : ∑ y ∈ G.neighborFinset x, dltU G d τ x y ≤
          ∑ y ∈ G.neighborFinset x, (SCPos0.posE G d x + SCPos0.posE G d y + τ x + τ y) :=
        Finset.sum_le_sum fun y _ => (hδ x y).2.1
      rw [ht x] at hδx
      have hx1 : (G.degree x : ℝ) * (SCPos0.posE G d x + τ x) ≤
          ((d : ℝ) + 1) * (SCPos0.posE G d x + τ x) :=
        mul_le_mul_of_nonneg_right (hdeg' x) (by linarith [he0 x, hτ0 x])
      have hx2 : ∑ y ∈ G.neighborFinset x, SCPos0.posE G d y ≤
          ((d : ℝ) + 1) * ∑ y ∈ G.neighborFinset x, SCPos0.posE G d y := by
        have : 0 ≤ ∑ y ∈ G.neighborFinset x, SCPos0.posE G d y :=
          Finset.sum_nonneg fun y _ => he0 y
        nlinarith
      rw [posE'_eq]
      have hf2 := sq_nonneg (f x)
      nlinarith [mul_le_mul_of_nonneg_left hδx hf2, mul_le_mul_of_nonneg_left hx1 hf2,
        mul_le_mul_of_nonneg_left hx2 hf2]
    rw [hQ]
    have hsum1 : ∑ x, SCGen.degDefect G d x * f x ^ 2 + ((d : ℝ) + 1) * ∑ x, (SCPos0.posE' G d x + τ x) * f x ^ 2 +
        2 * ((d : ℝ) + 1) * ∑ x, τ x * f x ^ 2 ≤
        3 * ((d : ℝ) + 1) * ∑ x, (SCGen.degDefect G d x + SCPos0.posE' G d x + τ x) * f x ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun x _ => ?_
      have hf2 := sq_nonneg (f x)
      have hm := hm0 x
      have he' := SCPos0.posE'_nonneg G d x
      have hτx := hτ0 x
      have hd1 : (1 : ℝ) ≤ (d : ℝ) + 1 := by linarith
      have hdd : (0 : ℝ) ≤ (d : ℝ) + 1 := by linarith
      nlinarith [mul_nonneg (mul_nonneg hm hf2) (by linarith : (0 : ℝ) ≤ 3 * ((d : ℝ) + 1) - 1),
        mul_nonneg (mul_nonneg he' hf2) hdd, mul_nonneg (mul_nonneg hτx hf2) hdd]
    have hM : 5 * ((d : ℝ) + 1) ≤ max (max smin⁻¹ K) (5 * ((d : ℝ) + 1)) := le_max_right _ _
    have hP0 : 0 ≤ SCGen.energyP0 G d f +
        ∑ x, (SCGen.degDefect G d x + SCPos0.posE' G d x + τ x) * f x ^ 2 :=
      add_nonneg hE0 (Finset.sum_nonneg fun x _ => mul_nonneg
        (by linarith [hm0 x, SCPos0.posE'_nonneg G d x, hτ0 x]) (sq_nonneg _))
    have hS0 : 0 ≤ ∑ x, (SCGen.degDefect G d x + SCPos0.posE' G d x + τ x) * f x ^ 2 :=
      Finset.sum_nonneg fun x _ => mul_nonneg
        (by linarith [hm0 x, SCPos0.posE'_nonneg G d x, hτ0 x]) (sq_nonneg _)
    have hd1 : (0 : ℝ) ≤ (d : ℝ) + 1 := by linarith
    calc EK + DG ≤ ((d : ℝ) + 1) * SCGen.energyP0 G d f + (∑ x, SCGen.degDefect G d x * f x ^ 2 +
          ((d : ℝ) + 1) * ∑ x, (SCPos0.posE' G d x + τ x) * f x ^ 2 +
          (2 * ((d : ℝ) + 1) * ∑ x, τ x * f x ^ 2 + 4 * ((d : ℝ) + 1) * SCGen.energyP0 G d f)) :=
          add_le_add hEKu hDGu
      _ ≤ 5 * ((d : ℝ) + 1) * SCGen.energyP0 G d f + 3 * ((d : ℝ) + 1) *
          ∑ x, (SCGen.degDefect G d x + SCPos0.posE' G d x + τ x) * f x ^ 2 := by linarith
      _ ≤ 5 * ((d : ℝ) + 1) * (SCGen.energyP0 G d f +
          ∑ x, (SCGen.degDefect G d x + SCPos0.posE' G d x + τ x) * f x ^ 2) := by
          nlinarith [mul_nonneg hd1 hS0]
      _ ≤ _ := mul_le_mul_of_nonneg_right hM hP0

end CritFPTAS.SCPositive
