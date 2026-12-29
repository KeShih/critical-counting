import CritFPTAS.SCScoresDefs
import CritFPTAS.SCScoresSubDefs

/-!
# SC-SCORES node `s_compare` (proof; obligation `scclkhard`, round 1)

Proves the frozen statement `SCScores.SCompareStmt` (`SCScoresDefs.lean`, frozen sha256
`39cf4de5a63d4dfd6524e2d25e1cd8de0fdd055ebfe40c5ca64d0f5f3b4bb6ab`; node `s_compare` of
`SCScoresNodes.lean:38`) from the shared sub-node `MATaylorStmt` (`SCScoresSubDefs.lean`, frozen
sha256 `3d22a5d15823e17b8f0ab709e064d2bfaa3973789e0f306408aab90b7724ed90`). Imports only the two
sorry-free definition modules.

Source (scores.md, (Scompare)): "Linearizing at `h=0` and using `A±C` as quadratic coefficients gives
`c‖z(u)‖² ≤ S(u) ≤ C‖z(u)‖²`. Indeed the maximizers of the two linear-quadratic bounds use the positive
parts of the linear coefficients divided by `A±C`, which are at most one, and `u_i²+(1−u_i)² ≥ 1/2`.
Also `‖h^ρ‖ ≤ C‖z(u)‖`."

Constants: `cS = 1/(4(A+C₀))`, `CS = 4`.
* Upper bound (`s_compare_obj_le`): for `h` in the box, `obj_ρ(h) ≤ ‖z‖² − ‖h‖²/4`, from the Taylor
  bound `ρΔf ≤ ρ⟨z,v−u⟩ + (C₀/2)‖v−u‖²`, `‖v−u‖² ≤ ‖h‖²` and `ρz_id_i ≤ z_i² + d_i²/4`, `A ≥ 2C₀+1`.
  Hence each `sSup ≤ ‖z‖²` (`csSup_le`), `S ≤ 2‖z‖²`; and at a maximizer `0 = obj(0) ≤ obj(h^ρ)`, so
  `‖h^ρ‖² ≤ 4‖z‖²`.
* Lower bound (`s_compare_tp_val`): the test point `h_i = ((ρz_i)⁺(1−u_i), (ρz_i)⁻u_i)/(A+C₀)` lies in
  the box (`|z_i| ≤ C₀`) and `obj_ρ(h) ≥ Σ_i [(ρz_i)⁺²(1−u_i)² + (ρz_i)⁻²u_i²]/(2(A+C₀))`; the sum
  over `ρ = ±1` is `Σ_i ((1−u_i)²+u_i²) z_i²/(2(A+C₀)) ≥ ‖z‖²/(4(A+C₀))` (`le_csSup`).

`H_s_max` (in the assembly signature `s_compare`) is not used: the two `sSup`s are bounded directly by
`csSup_le` / `le_csSup`, and the `‖h^ρ‖` bound is stated for every maximizer.

Reused: `Finset.sum_le_sum`, `Finset.mul_sum`, `Finset.sum_div`, `Finset.sum_add_distrib`,
`Finset.sum_sub_distrib`, `Finset.sum_nonneg`, `csSup_le`, `le_csSup`, `Set.mem_image_of_mem`,
`Set.forall_mem_image`, `abs_le`, `abs_mul`, `le_abs_self`, `neg_le_abs`, `max_le`, `max_eq_left`,
`max_eq_right`, `div_le_one`, `add_div`, `div_le_div_of_nonneg_right`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace CritFPTAS.SCScores.N

open Finset

/-! ## Real-variable facts -/

/-- `((1−u)a − ub)² ≤ a² + b²` for `u ∈ [0,1]` (the coordinate bound `‖v−u‖ ≤ ‖h‖`). -/
theorem s_compare_sq_le (u a b : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    ((1 - u) * a - u * b) ^ 2 ≤ a ^ 2 + b ^ 2 := by
  nlinarith [mul_nonneg (mul_nonneg hu0 (sub_nonneg.2 hu1)) (sq_nonneg (a + b)),
    mul_nonneg hu0 (sq_nonneg a), mul_nonneg (sub_nonneg.2 hu1) (sq_nonneg b)]

/-- The objective's linear-quadratic lower bound at the test coordinate
`((y)⁺(1−u)/K, (y)⁻u/K)`, `y = ρz_i`: `y·d − (K/2)‖h_i‖² = [(y⁺)²(1−u)² + (y⁻)²u²]/(2K)`. -/
theorem s_compare_coord (K u y : ℝ) (hK : 0 < K) :
    y * ((1 - u) * (max y 0 * (1 - u) / K) - u * (max (-y) 0 * u / K)) -
        K / 2 * ((max y 0 * (1 - u) / K) ^ 2 + (max (-y) 0 * u / K) ^ 2) =
      (max y 0 ^ 2 * (1 - u) ^ 2 + max (-y) 0 ^ 2 * u ^ 2) / (2 * K) := by
  have hK' : K ≠ 0 := hK.ne'
  rcases le_total 0 y with hy | hy
  · rw [max_eq_left hy, max_eq_right (by linarith : -y ≤ 0)]
    field_simp
    ring
  · rw [max_eq_right hy, max_eq_left (by linarith : 0 ≤ -y)]
    field_simp
    ring

/-- The two signs together: `‖z‖²/(4K) ≤ Σ_ρ [((ρz)⁺)²(1−u)² + ((ρz)⁻)²u²]/(2K)`, using
`(1−u)² + u² ≥ 1/2`. -/
theorem s_compare_pair (K u z : ℝ) (hK : 0 < K) :
    1 / (4 * K) * z ^ 2 ≤
      (max (1 * z) 0 ^ 2 * (1 - u) ^ 2 + max (-(1 * z)) 0 ^ 2 * u ^ 2) / (2 * K) +
        (max (-1 * z) 0 ^ 2 * (1 - u) ^ 2 + max (-(-1 * z)) 0 ^ 2 * u ^ 2) / (2 * K) := by
  have hK' : K ≠ 0 := hK.ne'
  have key : 1 / (4 * K) * z ^ 2 = (z ^ 2 / 2) / (2 * K) := by
    field_simp
    ring
  rw [key, ← add_div]
  have h2K : 0 < 2 * K := by linarith
  apply div_le_div_of_nonneg_right _ h2K.le
  simp only [one_mul, neg_one_mul, neg_neg]
  have hq := mul_nonneg (sq_nonneg z) (sq_nonneg (u - 1 / 2))
  rcases le_total 0 z with hz | hz
  · rw [max_eq_left hz, max_eq_right (by linarith : -z ≤ 0)]
    nlinarith
  · rw [max_eq_right hz, max_eq_left (by linarith : 0 ≤ -z)]
    nlinarith

/-! ## The box, the Taylor bound along `h ↦ v(h)` -/

variable {ι : Type} [DecidableEq ι]

/-- `v(h) = vmap u h` stays in the cube for `h` in the box. -/
theorem s_compare_vmap_mem {X : Finset ι} {u : ι → ℝ} (hu : u ∈ cube X) {h : ι → ℝ × ℝ}
    (hh : h ∈ hbox X) : vmap u h ∈ cube X := by
  simp only [cube, Set.mem_ofPred_eq]
  intro i hi
  obtain ⟨a0, a1, b0, b1⟩ := (hh i).1 hi
  obtain ⟨u0, u1⟩ := hu i hi
  simp only [vmap]
  constructor
  · nlinarith [mul_nonneg u0 (sub_nonneg.2 b1), mul_nonneg (sub_nonneg.2 u1) a0]
  · nlinarith [mul_nonneg (sub_nonneg.2 u1) (sub_nonneg.2 a1), mul_nonneg u0 b0]

/-- `‖v(h) − u‖² ≤ ‖h‖²` (coordinates in `X`). -/
theorem s_compare_dist_le {X : Finset ι} {u : ι → ℝ} (hu : u ∈ cube X) (h : ι → ℝ × ℝ) :
    ∑ i ∈ X, (vmap u h i - u i) ^ 2 ≤ ∑ i ∈ X, ((h i).1 ^ 2 + (h i).2 ^ 2) := by
  refine Finset.sum_le_sum fun i hi => ?_
  obtain ⟨u0, u1⟩ := hu i hi
  have e : vmap u h i - u i = (1 - u i) * (h i).1 - u i * (h i).2 := by
    simp only [vmap]
    ring
  rw [e]
  exact s_compare_sq_le _ _ _ u0 u1

/-- The Taylor bound of `H_ma_taylor`, multiplied by `ρ = ±1`. -/
theorem s_compare_taylor_rho (H_ma_taylor : MATaylorStmt) {C₀ : ℝ} (hC0 : 0 ≤ C₀)
    {X : Finset ι} {c : Finset ι → ℝ} [Fintype ι] (hB : MABounds X c C₀) {u : ι → ℝ}
    (hu : u ∈ cube X) {h : ι → ℝ × ℝ} (hh : h ∈ hbox X) {ρ : ℝ} (hρ : ρ = 1 ∨ ρ = -1) :
    |ρ * (Real.log (maEval X c (vmap u h)) - Real.log (maEval X c u)) -
        ρ * ∑ i ∈ X, maZ X c u i * (vmap u h i - u i)| ≤
      C₀ / 2 * ∑ i ∈ X, (vmap u h i - u i) ^ 2 := by
  have hT := (H_ma_taylor C₀ hC0 X c hB u hu (vmap u h) (s_compare_vmap_mem hu hh)).1
  rw [← mul_sub, abs_mul]
  rcases hρ with rfl | rfl
  · simp only [abs_one, one_mul]
    exact hT
  · simp only [abs_neg, abs_one, one_mul]
    exact hT

/-! ## Upper bound of the objective -/

/-- **Upper bound**: for `h` in the box, `ρ(f(v)−f(u)) − (A/2)‖h‖² ≤ ‖z(u)‖² − ‖h‖²/4`. -/
theorem s_compare_obj_le (H_ma_taylor : MATaylorStmt) {C₀ A : ℝ} (hC0 : 0 ≤ C₀)
    (hA : 2 * C₀ + 1 ≤ A) {X : Finset ι} {c : Finset ι → ℝ} [Fintype ι] (hB : MABounds X c C₀)
    {u : ι → ℝ} (hu : u ∈ cube X) {h : ι → ℝ × ℝ} (hh : h ∈ hbox X) {ρ : ℝ}
    (hρ : ρ = 1 ∨ ρ = -1) :
    sObj X c A ρ u h ≤ maZsq X c u - 1 / 4 * ∑ i ∈ X, ((h i).1 ^ 2 + (h i).2 ^ 2) := by
  have hT := abs_le.1 (s_compare_taylor_rho H_ma_taylor hC0 hB hu hh hρ)
  have hD := s_compare_dist_le (X := X) hu h
  have hN : 0 ≤ ∑ i ∈ X, ((h i).1 ^ 2 + (h i).2 ^ 2) :=
    Finset.sum_nonneg fun i _ => by positivity
  have hL : ρ * ∑ i ∈ X, maZ X c u i * (vmap u h i - u i) ≤
      maZsq X c u + (∑ i ∈ X, (vmap u h i - u i) ^ 2) / 4 := by
    unfold maZsq
    rw [Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rcases hρ with rfl | rfl
    · nlinarith [sq_nonneg (maZ X c u i - (vmap u h i - u i) / 2)]
    · nlinarith [sq_nonneg (maZ X c u i + (vmap u h i - u i) / 2)]
  have h1 : C₀ * ∑ i ∈ X, (vmap u h i - u i) ^ 2 ≤ C₀ * ∑ i ∈ X, ((h i).1 ^ 2 + (h i).2 ^ 2) :=
    mul_le_mul_of_nonneg_left hD hC0
  have h2 : (2 * C₀ + 1) * ∑ i ∈ X, ((h i).1 ^ 2 + (h i).2 ^ 2) ≤
      A * ∑ i ∈ X, ((h i).1 ^ 2 + (h i).2 ^ 2) := mul_le_mul_of_nonneg_right hA hN
  have h3 : 0 ≤ C₀ * ∑ i ∈ X, ((h i).1 ^ 2 + (h i).2 ^ 2) := mul_nonneg hC0 hN
  unfold sObj
  linarith [hT.2]

/-! ## Lower bound of the objective -/

/-- **Linear-quadratic lower bound**: for `h` in the box,
`Σ_i [ρz_i(v_i−u_i) − ((A+C₀)/2)‖h_i‖²] ≤ ρ(f(v)−f(u)) − (A/2)‖h‖²`. -/
theorem s_compare_obj_ge (H_ma_taylor : MATaylorStmt) {C₀ A : ℝ} (hC0 : 0 ≤ C₀)
    {X : Finset ι} {c : Finset ι → ℝ} [Fintype ι] (hB : MABounds X c C₀) {u : ι → ℝ}
    (hu : u ∈ cube X) {h : ι → ℝ × ℝ} (hh : h ∈ hbox X) {ρ : ℝ} (hρ : ρ = 1 ∨ ρ = -1) :
    ∑ i ∈ X, (ρ * maZ X c u i * (vmap u h i - u i) -
        (A + C₀) / 2 * ((h i).1 ^ 2 + (h i).2 ^ 2)) ≤ sObj X c A ρ u h := by
  have hT := abs_le.1 (s_compare_taylor_rho H_ma_taylor hC0 hB hu hh hρ)
  have hD := s_compare_dist_le (X := X) hu h
  have h1 : C₀ * ∑ i ∈ X, (vmap u h i - u i) ^ 2 ≤ C₀ * ∑ i ∈ X, ((h i).1 ^ 2 + (h i).2 ^ 2) :=
    mul_le_mul_of_nonneg_left hD hC0
  have e : ∑ i ∈ X, (ρ * maZ X c u i * (vmap u h i - u i) -
        (A + C₀) / 2 * ((h i).1 ^ 2 + (h i).2 ^ 2)) =
      ρ * ∑ i ∈ X, maZ X c u i * (vmap u h i - u i) -
        (A + C₀) / 2 * ∑ i ∈ X, ((h i).1 ^ 2 + (h i).2 ^ 2) := by
    rw [Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e]
  unfold sObj
  linarith [hT.1]

/-- The test point `h_i = ((ρz_i)⁺(1−u_i), (ρz_i)⁻u_i)/K` on `X`, zero off `X`. -/
def s_compare_tp (X : Finset ι) (c : Finset ι → ℝ) (K ρ : ℝ) (u : ι → ℝ) : ι → ℝ × ℝ :=
  fun i => if i ∈ X then
    (max (ρ * maZ X c u i) 0 * (1 - u i) / K, max (-(ρ * maZ X c u i)) 0 * u i / K) else 0

/-- The test point lies in the box (`(ρz_i)^± ≤ |z_i| ≤ C₀ ≤ A + C₀`). -/
theorem s_compare_tp_mem {C₀ A : ℝ} (hC0 : 0 ≤ C₀) (hA : 2 * C₀ + 1 ≤ A) {X : Finset ι}
    {c : Finset ι → ℝ} (hB : MABounds X c C₀) {u : ι → ℝ} (hu : u ∈ cube X) {ρ : ℝ}
    (hρ : ρ = 1 ∨ ρ = -1) : s_compare_tp X c (A + C₀) ρ u ∈ hbox X := by
  have hK : 0 < A + C₀ := by linarith
  simp only [hbox, Set.mem_ofPred_eq]
  intro i
  refine ⟨fun hi => ?_, fun hi => by simp [s_compare_tp, hi]⟩
  obtain ⟨u0, u1⟩ := hu i hi
  have hz : |ρ * maZ X c u i| ≤ C₀ := by
    rw [abs_mul]
    rcases hρ with rfl | rfl
    · simp only [abs_one, one_mul]
      exact hB.2.1 u hu i hi
    · simp only [abs_neg, abs_one, one_mul]
      exact hB.2.1 u hu i hi
  have hp : max (ρ * maZ X c u i) 0 ≤ C₀ := max_le ((le_abs_self _).trans hz) hC0
  have hm : max (-(ρ * maZ X c u i)) 0 ≤ C₀ := max_le ((neg_le_abs _).trans hz) hC0
  have hp0 : 0 ≤ max (ρ * maZ X c u i) 0 := le_max_right _ _
  have hm0 : 0 ≤ max (-(ρ * maZ X c u i)) 0 := le_max_right _ _
  simp only [s_compare_tp, if_pos hi]
  refine ⟨div_nonneg (mul_nonneg hp0 (by linarith)) hK.le, ?_,
    div_nonneg (mul_nonneg hm0 u0) hK.le, ?_⟩
  · rw [div_le_one hK]
    nlinarith [mul_nonneg hp0 u0]
  · rw [div_le_one hK]
    nlinarith [mul_nonneg hm0 (sub_nonneg.2 u1)]

/-- **Value at the test point**:
`Σ_i [((ρz_i)⁺)²(1−u_i)² + ((ρz_i)⁻)²u_i²]/(2(A+C₀)) ≤ obj_ρ(h_test)`. -/
theorem s_compare_tp_val (H_ma_taylor : MATaylorStmt) {C₀ A : ℝ} (hC0 : 0 ≤ C₀)
    (hA : 2 * C₀ + 1 ≤ A) {X : Finset ι} {c : Finset ι → ℝ} [Fintype ι] (hB : MABounds X c C₀)
    {u : ι → ℝ} (hu : u ∈ cube X) {ρ : ℝ} (hρ : ρ = 1 ∨ ρ = -1) :
    ∑ i ∈ X, (max (ρ * maZ X c u i) 0 ^ 2 * (1 - u i) ^ 2 +
        max (-(ρ * maZ X c u i)) 0 ^ 2 * u i ^ 2) / (2 * (A + C₀)) ≤
      sObj X c A ρ u (s_compare_tp X c (A + C₀) ρ u) := by
  have hK : 0 < A + C₀ := by linarith
  refine le_trans (le_of_eq ?_)
    (s_compare_obj_ge H_ma_taylor hC0 hB hu (s_compare_tp_mem hC0 hA hB hu hρ) hρ)
  refine Finset.sum_congr rfl fun i hi => ?_
  have e : vmap u (s_compare_tp X c (A + C₀) ρ u) i - u i =
      (1 - u i) * (s_compare_tp X c (A + C₀) ρ u i).1 -
        u i * (s_compare_tp X c (A + C₀) ρ u i).2 := by
    simp only [vmap]
    ring
  rw [e]
  simp only [s_compare_tp, if_pos hi]
  exact (s_compare_coord _ _ _ hK).symm

/-! ## The node -/

/-- **s_compare** ((Scompare)), from `MATaylorStmt` only. scores.md: "Linearizing at `h=0` and using
`A±C` as quadratic coefficients gives `c‖z(u)‖² ≤ S(u) ≤ C‖z(u)‖²`. Indeed the maximizers of the two
linear-quadratic bounds use the positive parts of the linear coefficients divided by `A±C`, which are
at most one, and `u_i²+(1−u_i)² ≥ 1/2`. Also `‖h^ρ‖ ≤ C‖z(u)‖`." Constants `cS = 1/(4(A+C₀))`,
`CS = 4`. -/
theorem s_compare_proof (H_ma_taylor : _root_.CritFPTAS.SCScores.MATaylorStmt) : SCompareStmt := by
  intro C₀ A hC0 hA
  have hK : 0 < A + C₀ := by linarith
  refine ⟨1 / (4 * (A + C₀)), 4, by positivity, by norm_num, ?_⟩
  intro ι _ _ X c hB u hu
  have hZ0 : 0 ≤ maZsq X c u := Finset.sum_nonneg fun i _ => sq_nonneg _
  have h0mem : (0 : ι → ℝ × ℝ) ∈ hbox X := by
    simp only [hbox, Set.mem_ofPred_eq]
    intro i
    exact ⟨fun _ => by simp, fun _ => rfl⟩
  have hobj0 : ∀ ρ : ℝ, sObj X c A ρ u 0 = 0 := by
    intro ρ
    have hv : vmap u 0 = u := by
      funext i
      simp [vmap]
    simp [sObj, hv]
  have hle : ∀ ρ : ℝ, (ρ = 1 ∨ ρ = -1) → ∀ h ∈ hbox X, sObj X c A ρ u h ≤ maZsq X c u := by
    intro ρ hρ h hh
    have h1 := s_compare_obj_le H_ma_taylor hC0 hA hB hu hh hρ
    have hN : 0 ≤ ∑ i ∈ X, ((h i).1 ^ 2 + (h i).2 ^ 2) :=
      Finset.sum_nonneg fun i _ => by positivity
    linarith
  have hbdd : ∀ ρ : ℝ, (ρ = 1 ∨ ρ = -1) → BddAbove (sObj X c A ρ u '' hbox X) :=
    fun ρ hρ => ⟨maZsq X c u, Set.forall_mem_image.2 fun h hh => hle ρ hρ h hh⟩
  have hsup_le : ∀ ρ : ℝ, (ρ = 1 ∨ ρ = -1) → sSup (sObj X c A ρ u '' hbox X) ≤ maZsq X c u :=
    fun ρ hρ => csSup_le ⟨_, Set.mem_image_of_mem _ h0mem⟩
      (Set.forall_mem_image.2 fun h hh => hle ρ hρ h hh)
  have hle_sup : ∀ ρ : ℝ, (ρ = 1 ∨ ρ = -1) → ∀ h ∈ hbox X,
      sObj X c A ρ u h ≤ sSup (sObj X c A ρ u '' hbox X) :=
    fun ρ hρ h hh => le_csSup (hbdd ρ hρ) (Set.mem_image_of_mem _ hh)
  refine ⟨?_, ?_, ?_⟩
  · -- lower bound `cS‖z‖² ≤ S(u)`
    have hp := s_compare_tp_val H_ma_taylor hC0 hA hB hu (ρ := 1) (Or.inl rfl)
    have hm := s_compare_tp_val H_ma_taylor hC0 hA hB hu (ρ := -1) (Or.inr rfl)
    have sp := hle_sup 1 (Or.inl rfl) _ (s_compare_tp_mem hC0 hA hB hu (Or.inl rfl))
    have sm := hle_sup (-1) (Or.inr rfl) _ (s_compare_tp_mem hC0 hA hB hu (Or.inr rfl))
    have hsum : 1 / (4 * (A + C₀)) * maZsq X c u ≤
        ∑ i ∈ X, (max (1 * maZ X c u i) 0 ^ 2 * (1 - u i) ^ 2 +
          max (-(1 * maZ X c u i)) 0 ^ 2 * u i ^ 2) / (2 * (A + C₀)) +
        ∑ i ∈ X, (max (-1 * maZ X c u i) 0 ^ 2 * (1 - u i) ^ 2 +
          max (-(-1 * maZ X c u i)) 0 ^ 2 * u i ^ 2) / (2 * (A + C₀)) := by
      unfold maZsq
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ => s_compare_pair _ _ _ hK
    unfold sFun
    linarith
  · -- upper bound `S(u) ≤ CS‖z‖²`
    unfold sFun
    linarith [hsup_le 1 (Or.inl rfl), hsup_le (-1) (Or.inr rfl)]
  · -- `‖h^ρ‖² ≤ CS‖z‖²` at every maximizer
    intro ρ hρ h hmax
    have h1 := s_compare_obj_le H_ma_taylor hC0 hA hB hu hmax.1 hρ
    have h2 := hmax.2 0 h0mem
    rw [hobj0] at h2
    linarith

/-- **s_compare** in the assembly signature (`PlanSig.s_compare` of `plan/FinalDraft.lean`: frozen
binders, then `H_s_max`, `H_ma_taylor`). `H_s_max` is unused. -/
theorem s_compare (H_s_max : _root_.CritFPTAS.SCScores.SMaxStmt)
    (H_ma_taylor : _root_.CritFPTAS.SCScores.MATaylorStmt) : SCompareStmt :=
  s_compare_proof H_ma_taylor

end CritFPTAS.SCScores.N
