import CritFPTAS.CA1V2_P16_alt_agy_Matrix
import CritFPTAS.CA1V2_P12
import CritFPTAS.CA1V2_P8_Tree
import CritFPTAS.CA1V2_P8_Radius

/-!
# P16 (altAgy). Uniform `x.s`-independent row bounds

Bounds the collision-eliminated row factors (`unitOutput`, `unitBefore`,
`unitChange`, `D8.multiplier`, `D8.vacancy`) with constants depending only
on `d` (and `ε` for K5/tube), with zero dependence on `x.V`, `x.s`, `p`,
`η`, or `SCShort.Z5DiskStmt`.
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.altAgy
open Finset MeasureTheory AH ReadoutAsm CA2 SC.Phi SC.Words D8 P7 P8 SCShort SC.Proj
open private P8.descend P8.active_nil from CritFPTAS.CA1V2_P8_Tree
open private P8.sparse_energy P8.len_pos P8.depth_pos from CritFPTAS.CA1V2_P8

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

/-! ## Universal 1D bounds for the fixed smooth bump and promotion step

Revision 7: the constants are defined in D0 (`CA1V2_D0.lean`, section `SmoothConsts`), so
that `D0.tube` can read `outputConst`; they are re-exported here under their old names. -/

export D0 (bumpMax bumpDerivMax stepDerivMax smooth_consts_spec bumpMax_ge_one
  bumpDerivMax_ge_one stepDerivMax_ge_one outputConst outputConst_nonneg)

section SmoothConsts

private lemma hStep_smooth : ContDiff ℝ 2 SC.Phi.N2.hStep :=
  (SC.Phi.N2.K0_ok.2.2.2.2.2.2.1 2)

private lemma hStep_mem_Icc (s : ℝ) : 0 ≤ SC.Phi.N2.hStep s ∧ SC.Phi.N2.hStep s ≤ 1 :=
  SC.Phi.N2.K0_ok.2.2.2.2.2.2.2.1 s

private lemma thBump_smooth : ContDiff ℝ 2 (SC.Phi.N2.thBump.normed volume) :=
  SC.Phi.N2.thBump.contDiff_normed

private lemma minusBump_smooth : ContDiff ℝ 2 (D8.minusBump.normed volume) :=
  D8.minusBump.contDiff_normed

end SmoothConsts

/-! ## Elementary scalar bounds -/

section ScalarFactors
variable {d m : ℕ}

lemma multiplier_norm_le (hd : 2 ≤ d) (x : Instc d) (w : Word d x.t) (q : D4.Inc d) :
    ‖D8.multiplier x w q‖ ≤ (d : ℝ) := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  unfold D8.multiplier
  split
  · rw [← norm_neg, neg_sub, ← Complex.ofReal_natCast, ← Complex.ofReal_one,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    linarith
  · rw [norm_one]; linarith

lemma vacancy_norm_le (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)
    (η : Ω L p x) (j : ℕ) :
    ‖D8.vacancy L p x w η j‖ ≤ 1 := by
  unfold D8.vacancy
  rw [Complex.norm_real, Real.norm_eq_abs]
  unfold spinV
  split <;> norm_num

lemma phase_norm_eq (L : Plan d) (p : Par) (x : Instc d) (η : Ω L p x) (q : D8.Dart x) :
    ‖D8.phase L p x η q‖ = 2 := by
  unfold D8.phase Hid2.phases Hid2.phaseVal
  rw [norm_mul, Complex.norm_ofNat, Complex.norm_exp_I_mul_ofReal, mul_one]

lemma phase_sub_one_norm_le (L : Plan d) (p : Par) (x : Instc d) (η : Ω L p x) (q : D8.Dart x) :
    ‖D8.phase L p x η q - 1‖ ≤ 3 := by
  refine (norm_sub_le _ _).trans ?_
  rw [phase_norm_eq, norm_one]
  norm_num

lemma cube_mem_Icc (L : Plan d) (p : Par) (x : Instc d) (η : Ω L p x) (q : D8.Dart x) :
    D8.cube L p x η q ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

lemma incTags_card_le (x : Instc d) (y : x.V) :
    (SC.Cover.incTags x.P.GS y).card ≤ 2 * (d + 1) := by
  classical
  have hsub : SC.Cover.incTags x.P.GS y ⊆
      (x.P.GS.neighborFinset y).image (fun v => (y, v)) ∪
      (x.P.GS.neighborFinset y).image (fun v => (v, y)) := by
    intro e he
    obtain ⟨hadj, hy⟩ := (mem_filter.mp he).2
    rcases hy with rfl | rfl
    · exact mem_union_left _ (mem_image.mpr ⟨e.2, (x.P.GS.mem_neighborFinset _ _).mpr hadj, rfl⟩)
    · exact mem_union_right _
        (mem_image.mpr ⟨e.1, (x.P.GS.mem_neighborFinset _ _).mpr hadj.symm, rfl⟩)
  calc
    (SC.Cover.incTags x.P.GS y).card
      ≤ ((x.P.GS.neighborFinset y).image (fun v => (y, v)) ∪
          (x.P.GS.neighborFinset y).image (fun v => (v, y))).card := card_le_card hsub
    _ ≤ ((x.P.GS.neighborFinset y).image (fun v => (y, v))).card +
          ((x.P.GS.neighborFinset y).image (fun v => (v, y))).card := card_union_le _ _
    _ ≤ (x.P.GS.neighborFinset y).card + (x.P.GS.neighborFinset y).card :=
          add_le_add card_image_le card_image_le
    _ = x.P.GS.degree y + x.P.GS.degree y := by rw [SimpleGraph.card_neighborFinset_eq_degree]
    _ ≤ (d + 1) + (d + 1) := add_le_add (x.P.GS_degree_le y) (x.P.GS_degree_le y)
    _ = 2 * (d + 1) := by ring

end ScalarFactors

/-! ## Uniform cube field and derivative bounds (`unitOutput`) -/

section CubeUniform
variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)
local notation "K₀" => (D6.Grid L₀ p x)

private lemma grid_hProm_eq : (K₀).hProm = SC.Phi.N2.hStep := rfl

private lemma WqT_cont (y : x.V) (T : Finset x.V) (q : D8.Dart x) :
    Continuous (D8.WqT K₀ y T q) := by
  unfold D8.WqT
  split
  · rw [grid_hProm_eq]
    exact continuous_const.sub hStep_smooth.continuous
  · exact continuous_const

private lemma WqT_diff (y : x.V) (T : Finset x.V) (q : D8.Dart x) :
    Differentiable ℝ (D8.WqT K₀ y T q) := by
  unfold D8.WqT
  split
  · rw [grid_hProm_eq]
    exact differentiable_const _ |>.sub (hStep_smooth.differentiable (by norm_num))
  · exact differentiable_const _

private lemma WqT_mem_Icc (y : x.V) (T : Finset x.V) (q : D8.Dart x) (s : ℝ) :
    0 ≤ D8.WqT K₀ y T q s ∧ D8.WqT K₀ y T q s ≤ 1 := by
  unfold D8.WqT
  split
  · rw [grid_hProm_eq]
    obtain ⟨h0, h1⟩ := hStep_mem_Icc s
    exact ⟨by linarith, by linarith⟩
  · norm_num

private lemma WqT_deriv_abs_le (y : x.V) (T : Finset x.V) (q : D8.Dart x)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    |deriv (D8.WqT K₀ y T q) s| ≤ stepDerivMax := by
  unfold D8.WqT
  split
  · rw [grid_hProm_eq]
    have hd' : deriv (fun t => 1 - SC.Phi.N2.hStep t) s = -deriv SC.Phi.N2.hStep s := by
      have h1 := ((hasDerivAt_const s (1 : ℝ)).sub
        (hStep_smooth.differentiable (by norm_num) s).hasDerivAt).deriv
      simp only [zero_sub] at h1
      exact h1
    rw [hd', abs_neg]
    exact (smooth_consts_spec.2.2.2 s hs).2.2.2.2
  · rw [deriv_const, abs_zero]
    linarith [stepDerivMax_ge_one]

private lemma fqT_cont (y : x.V) (q : D8.Dart x) : Continuous (D8.fqT y q) := by
  unfold D8.fqT
  split
  · exact thBump_smooth.continuous
  · exact minusBump_smooth.continuous

private lemma fqT_diff (y : x.V) (q : D8.Dart x) : Differentiable ℝ (D8.fqT y q) := by
  unfold D8.fqT
  split
  · exact thBump_smooth.differentiable (by norm_num)
  · exact minusBump_smooth.differentiable (by norm_num)

private lemma fqT_abs_le (y : x.V) (q : D8.Dart x) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    |D8.fqT y q s| ≤ bumpMax := by
  unfold D8.fqT
  split
  · exact (smooth_consts_spec.2.2.2 s hs).1
  · exact (smooth_consts_spec.2.2.2 s hs).2.1

private lemma fqT_deriv_abs_le (y : x.V) (q : D8.Dart x) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    |deriv (D8.fqT y q) s| ≤ bumpDerivMax := by
  unfold D8.fqT
  split
  · exact (smooth_consts_spec.2.2.2 s hs).2.2.1
  · exact (smooth_consts_spec.2.2.2 s hs).2.2.2.1

private lemma integral_WqT_abs_le (y : x.V) (T : Finset x.V) (q : D8.Dart x) :
    |∫ s in (0 : ℝ)..1, D8.WqT K₀ y T q s| ≤ 1 := by
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (C := 1) (f := D8.WqT K₀ y T q) (fun s _ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (WqT_mem_Icc hd Q ε h p x y T q s).1]
      exact (WqT_mem_Icc hd Q ε h p x y T q s).2)
  simp [Real.norm_eq_abs] at hle ⊢
  exact hle

private lemma Lq_abs_le (y : x.V) (T : Finset x.V) (q : D8.Dart x)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    |SCCube.Lq (D8.WqT K₀ y T) (D8.fqT y) q s| ≤ bumpMax := by
  unfold SCCube.Lq
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (integral_WqT_abs_le hd Q ε h p x y T q) |>.trans
    (fqT_abs_le x y q hs)

private lemma Lq_deriv_abs_le (y : x.V) (T : Finset x.V) (q : D8.Dart x)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    |deriv (SCCube.Lq (D8.WqT K₀ y T) (D8.fqT y) q) s| ≤ bumpDerivMax := by
  unfold SCCube.Lq
  rw [deriv_const_mul _ (fqT_diff x y q s), abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (integral_WqT_abs_le hd Q ε h p x y T q) |>.trans
    (fqT_deriv_abs_le x y q hs)

private lemma Gq_abs_le (y : x.V) (T : Finset x.V) (q : D8.Dart x)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    |SCCube.Gq (D8.WqT K₀ y T) (D8.fqT y) q s| ≤ 1 + bumpMax := by
  unfold SCCube.Gq
  have hbound : ∀ t ∈ Set.uIoc (0 : ℝ) s,
      ‖D8.WqT K₀ y T q t - SCCube.Lq (D8.WqT K₀ y T) (D8.fqT y) q t‖ ≤ 1 + bumpMax := by
    intro t ht
    have ht' : t ∈ Set.Icc (0 : ℝ) 1 := by
      rw [Set.uIoc_of_le hs.1] at ht
      exact ⟨ht.1.le, ht.2.trans hs.2⟩
    rw [Real.norm_eq_abs]
    refine (abs_sub _ _).trans (add_le_add ?_ (Lq_abs_le hd Q ε h p x y T q ht'))
    rw [abs_of_nonneg (WqT_mem_Icc hd Q ε h p x y T q t).1]
    exact (WqT_mem_Icc hd Q ε h p x y T q t).2
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hs.1] at hle
  exact hle.trans (mul_le_of_le_one_right (by linarith [bumpMax_ge_one]) hs.2)

private lemma prod_Lq_abs_le (y : x.V) (T : Finset x.V) (S : Finset (D8.Dart x))
    {u : D8.Dart x → ℝ} (hu : ∀ q, u q ∈ Set.Icc (0 : ℝ) 1) :
    |∏ q ∈ S, SCCube.Lq (D8.WqT K₀ y T) (D8.fqT y) q (u q)| ≤ bumpMax ^ S.card := by
  rw [Finset.abs_prod, ← prod_const]
  exact prod_le_prod₀ (fun _ _ => abs_nonneg _)
    (fun q _ => Lq_abs_le hd Q ε h p x y T q (hu q))

private lemma prod_WqT_abs_le (y : x.V) (T : Finset x.V) (S : Finset (D8.Dart x))
    (u : D8.Dart x → ℝ) :
    |∏ q ∈ S, D8.WqT K₀ y T q (u q)| ≤ 1 := by
  rw [Finset.abs_prod]
  exact prod_le_one₀ (fun _ _ => abs_nonneg _) fun q _ => by
    rw [abs_of_nonneg (WqT_mem_Icc hd Q ε h p x y T q (u q)).1]
    exact (WqT_mem_Icc hd Q ε h p x y T q (u q)).2

private lemma k8Rt_norm_le (Qz : Finset (D8.Dart x)) (y : x.V) (T : Finset x.V)
    (c : ℂ) {u : D8.Dart x → ℝ} (hu : ∀ q, u q ∈ Set.Icc (0 : ℝ) 1) :
    ‖SCCube.k8Rt Qz (fun _ => c) (D8.WqT K₀ y T) (D8.fqT y) u‖ ≤
      ‖c‖ * bumpMax ^ Qz.card := by
  unfold SCCube.k8Rt
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (prod_Lq_abs_le hd Q ε h p x y T Qz hu) (norm_nonneg _)

private lemma k8Field_norm_le (Qz : Finset (D8.Dart x)) (y : x.V) (T : Finset x.V)
    (c : ℂ) (q : D8.Dart x) {u : D8.Dart x → ℝ} (hu : ∀ e, u e ∈ Set.Icc (0 : ℝ) 1) :
    ‖@SCCube.k8Field (D8.Dart x) _ D8.ordVV Qz (fun _ => c) (D8.WqT K₀ y T) (D8.fqT y) q u‖ ≤
      ‖c‖ * ((1 + bumpMax) * bumpMax ^ Qz.card) := by
  have hb1 : 1 ≤ bumpMax := bumpMax_ge_one
  unfold SCCube.k8Field
  split
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have hL := (prod_Lq_abs_le hd Q ε h p x y T (Qz.filter (fun p => D8.ordVV.lt p q)) hu).trans
      (pow_le_pow_right₀ hb1 (card_le_card (filter_subset _ _)))
    have hG := Gq_abs_le hd Q ε h p x y T q (hu q)
    have hW := prod_WqT_abs_le hd Q ε h p x y T (Qz.filter (fun p => D8.ordVV.lt q p)) u
    calc
      |∏ p ∈ Qz.filter (fun p => D8.ordVV.lt p q), _| * |SCCube.Gq _ _ q (u q)| *
          |∏ p ∈ Qz.filter (fun p => D8.ordVV.lt q p), _|
        ≤ (bumpMax ^ Qz.card * (1 + bumpMax)) * 1 :=
          mul_le_mul (mul_le_mul hL hG (abs_nonneg _) (by positivity)) hW (abs_nonneg _)
            (by positivity)
      _ = (1 + bumpMax) * bumpMax ^ Qz.card := by ring
  · rw [norm_zero]
    positivity

private lemma Bmat_norm_le (Qz : Finset (D8.Dart x)) (y : x.V) (T : Finset x.V)
    (c : ℂ) (q e : D8.Dart x) {u : D8.Dart x → ℝ} (hu : ∀ a, u a ∈ Set.Icc (0 : ℝ) 1) :
    ‖SCCube.Bmat (fun _ : Unit => @SCCube.k8Field (D8.Dart x) _ D8.ordVV Qz
        (fun _ => c) (D8.WqT K₀ y T) (D8.fqT y)) () q e u‖ ≤
      ‖c‖ * (max bumpDerivMax (max stepDerivMax 1) * (1 + bumpMax) * bumpMax ^ Qz.card) := by
  let _ : LinearOrder (D8.Dart x) := D8.ordVV
  let W := D8.WqT K₀ y T
  let f := D8.fqT y
  let M := max bumpDerivMax (max stepDerivMax 1)
  have hM1 : 1 ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  have hMd : bumpDerivMax ≤ M := le_max_left _ _
  have hMs : stepDerivMax ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have hb1 : 1 ≤ bumpMax := bumpMax_ge_one
  rw [SCCube.Bmat, norm_neg]
  by_cases hq : q ∈ Qz
  · by_cases he : e ∈ Qz
    · rcases lt_trichotomy e q with hlt | rfl | hgt
      · -- Case `e < q`: differentiate the single factor `Lq W f e` in the `< q` product.
        have heS : e ∈ Qz.filter (· < q) := mem_filter.mpr ⟨he, hlt⟩
        have hfn : (fun t : ℝ => SCCube.k8Field Qz (fun _ => c) W f q (Function.update u e t)) =
            fun t : ℝ => (c * (((∏ a ∈ (Qz.filter (· < q)).erase e, SCCube.Lq W f a (u a)) *
              SCCube.Gq W f q (u q) * ∏ a ∈ Qz.filter (q < ·), W a (u a) : ℝ) : ℂ)) *
              ((SCCube.Lq W f e t : ℝ) : ℂ) := by
          funext t
          unfold SCCube.k8Field
          rw [if_pos hq, ← Finset.mul_prod_erase _ _ heS, Function.update_self,
            Function.update_of_ne hlt.ne']
          have h1 : ∏ a ∈ (Qz.filter (· < q)).erase e, SCCube.Lq W f a (Function.update u e t a) =
              ∏ a ∈ (Qz.filter (· < q)).erase e, SCCube.Lq W f a (u a) :=
            prod_congr rfl fun a ha => by rw [Function.update_of_ne (ne_of_mem_erase ha)]
          have h2 : ∏ a ∈ Qz.filter (q < ·), W a (Function.update u e t a) =
              ∏ a ∈ Qz.filter (q < ·), W a (u a) :=
            prod_congr rfl fun a ha => by
              rw [Function.update_of_ne (lt_trans hlt (mem_filter.mp ha).2).ne']
          rw [h1, h2]
          push_cast
          ring
        have hLdiff : DifferentiableAt ℝ (SCCube.Lq W f e) (u e) :=
          (fqT_diff x y e (u e)).const_mul _
        have hderiv : SCCube.pderiv (SCCube.k8Field Qz (fun _ => c) W f q) e u =
            (c * (((∏ a ∈ (Qz.filter (· < q)).erase e, SCCube.Lq W f a (u a)) *
              SCCube.Gq W f q (u q) * ∏ a ∈ Qz.filter (q < ·), W a (u a) : ℝ) : ℂ)) *
              ((deriv (SCCube.Lq W f e) (u e) : ℝ) : ℂ) := by
          unfold SCCube.pderiv
          rw [hfn]
          exact ((hLdiff.hasDerivAt.ofReal_comp).const_mul _).deriv
        rw [hderiv, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul]
        have hL := (prod_Lq_abs_le hd Q ε h p x y T ((Qz.filter (· < q)).erase e) hu).trans
          (pow_le_pow_right₀ hb1 (card_le_card ((erase_subset _ _).trans (filter_subset _ _))))
        have hG := Gq_abs_le hd Q ε h p x y T q (hu q)
        have hW := prod_WqT_abs_le hd Q ε h p x y T (Qz.filter (q < ·)) u
        have hD := (Lq_deriv_abs_le hd Q ε h p x y T e (hu e)).trans hMd
        calc
          ‖c‖ * (|∏ a ∈ (Qz.filter (· < q)).erase e, _| * |SCCube.Gq W f q (u q)| *
              |∏ a ∈ Qz.filter (q < ·), _|) * |deriv (SCCube.Lq W f e) (u e)|
            ≤ ‖c‖ * ((bumpMax ^ Qz.card * (1 + bumpMax)) * 1) * M :=
              mul_le_mul (mul_le_mul_of_nonneg_left
                (mul_le_mul (mul_le_mul hL hG (abs_nonneg _) (by positivity)) hW
                  (abs_nonneg _) (by positivity)) (norm_nonneg _)) hD (abs_nonneg _)
                (by positivity)
          _ = ‖c‖ * (M * (1 + bumpMax) * bumpMax ^ Qz.card) := by ring
      · -- Case `e = q`: use `SCCube.pderiv_k8Field`.
        rw [SCCube.pderiv_k8Field Qz (fun _ => c) W f e hq (fun _ _ => rfl)
          (WqT_cont hd Q ε h p x y T e) (fqT_cont x y e) u,
          norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul]
        have hL := (prod_Lq_abs_le hd Q ε h p x y T (Qz.filter (· < e)) hu).trans
          (pow_le_pow_right₀ hb1 (card_le_card (filter_subset _ _)))
        have hWL : |W e (u e) - SCCube.Lq W f e (u e)| ≤ 1 + bumpMax := by
          refine (abs_sub _ _).trans (add_le_add ?_ (Lq_abs_le hd Q ε h p x y T e (hu e)))
          rw [abs_of_nonneg (WqT_mem_Icc hd Q ε h p x y T e (u e)).1]
          exact (WqT_mem_Icc hd Q ε h p x y T e (u e)).2
        have hW := prod_WqT_abs_le hd Q ε h p x y T (Qz.filter (e < ·)) u
        calc
          ‖c‖ * (|∏ a ∈ Qz.filter (· < e), _| * |W e (u e) - SCCube.Lq W f e (u e)| *
              |∏ a ∈ Qz.filter (e < ·), _|)
            ≤ ‖c‖ * ((bumpMax ^ Qz.card * (1 + bumpMax)) * 1) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul (mul_le_mul hL hWL (abs_nonneg _) (by positivity)) hW
                  (abs_nonneg _) (by positivity)) (norm_nonneg _)
          _ = ‖c‖ * (1 * (1 + bumpMax) * bumpMax ^ Qz.card) := by ring
          _ ≤ ‖c‖ * (M * (1 + bumpMax) * bumpMax ^ Qz.card) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hM1 (by positivity))
                  (by positivity)) (norm_nonneg _)
      · -- Case `q < e`: differentiate the single factor `W e` in the `q <` product.
        have heS : e ∈ Qz.filter (q < ·) := mem_filter.mpr ⟨he, hgt⟩
        have hfn : (fun t : ℝ => SCCube.k8Field Qz (fun _ => c) W f q (Function.update u e t)) =
            fun t : ℝ => (c * (((∏ a ∈ Qz.filter (· < q), SCCube.Lq W f a (u a)) *
              SCCube.Gq W f q (u q) * ∏ a ∈ (Qz.filter (q < ·)).erase e, W a (u a) : ℝ) : ℂ)) *
              ((W e t : ℝ) : ℂ) := by
          funext t
          unfold SCCube.k8Field
          rw [if_pos hq, ← Finset.mul_prod_erase _ _ heS, Function.update_self,
            Function.update_of_ne hgt.ne]
          have h1 : ∏ a ∈ Qz.filter (· < q), SCCube.Lq W f a (Function.update u e t a) =
              ∏ a ∈ Qz.filter (· < q), SCCube.Lq W f a (u a) :=
            prod_congr rfl fun a ha => by
              rw [Function.update_of_ne (lt_trans (mem_filter.mp ha).2 hgt).ne]
          have h2 : ∏ a ∈ (Qz.filter (q < ·)).erase e, W a (Function.update u e t a) =
              ∏ a ∈ (Qz.filter (q < ·)).erase e, W a (u a) :=
            prod_congr rfl fun a ha => by rw [Function.update_of_ne (ne_of_mem_erase ha)]
          rw [h1, h2]
          push_cast
          ring
        have hderiv : SCCube.pderiv (SCCube.k8Field Qz (fun _ => c) W f q) e u =
            (c * (((∏ a ∈ Qz.filter (· < q), SCCube.Lq W f a (u a)) *
              SCCube.Gq W f q (u q) * ∏ a ∈ (Qz.filter (q < ·)).erase e, W a (u a) : ℝ) : ℂ)) *
              ((deriv (W e) (u e) : ℝ) : ℂ) := by
          unfold SCCube.pderiv
          rw [hfn]
          exact (((WqT_diff hd Q ε h p x y T e (u e)).hasDerivAt.ofReal_comp).const_mul _).deriv
        rw [hderiv, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul]
        have hL := (prod_Lq_abs_le hd Q ε h p x y T (Qz.filter (· < q)) hu).trans
          (pow_le_pow_right₀ hb1 (card_le_card (filter_subset _ _)))
        have hG := Gq_abs_le hd Q ε h p x y T q (hu q)
        have hW := prod_WqT_abs_le hd Q ε h p x y T ((Qz.filter (q < ·)).erase e) u
        have hD := (WqT_deriv_abs_le hd Q ε h p x y T e (hu e)).trans hMs
        calc
          ‖c‖ * (|∏ a ∈ Qz.filter (· < q), _| * |SCCube.Gq W f q (u q)| *
              |∏ a ∈ (Qz.filter (q < ·)).erase e, _|) * |deriv (W e) (u e)|
            ≤ ‖c‖ * ((bumpMax ^ Qz.card * (1 + bumpMax)) * 1) * M :=
              mul_le_mul (mul_le_mul_of_nonneg_left
                (mul_le_mul (mul_le_mul hL hG (abs_nonneg _) (by positivity)) hW
                  (abs_nonneg _) (by positivity)) (norm_nonneg _)) hD (abs_nonneg _)
                (by positivity)
          _ = ‖c‖ * (M * (1 + bumpMax) * bumpMax ^ Qz.card) := by ring
    · -- Case `e ∉ Qz`: function is constant in `t`.
      have hconst : (fun t : ℝ => SCCube.k8Field Qz (fun _ => c) W f q (Function.update u e t)) =
          fun _ => SCCube.k8Field Qz (fun _ => c) W f q u := by
        funext t
        unfold SCCube.k8Field
        rw [if_pos hq, if_pos hq]
        have hne : q ≠ e := fun h' => he (h' ▸ hq)
        rw [Function.update_of_ne hne]
        have h1 : ∏ a ∈ Qz.filter (· < q), SCCube.Lq W f a (Function.update u e t a) =
            ∏ a ∈ Qz.filter (· < q), SCCube.Lq W f a (u a) :=
          prod_congr rfl fun a ha => by
            have hne_a : a ≠ e := fun h' => he (h' ▸ (mem_filter.mp ha).1)
            rw [Function.update_of_ne hne_a]
        have h2 : ∏ a ∈ Qz.filter (q < ·), W a (Function.update u e t a) =
            ∏ a ∈ Qz.filter (q < ·), W a (u a) :=
          prod_congr rfl fun a ha => by
            have hne_a : a ≠ e := fun h' => he (h' ▸ (mem_filter.mp ha).1)
            rw [Function.update_of_ne hne_a]
        rw [h1, h2]
      unfold SCCube.pderiv
      rw [hconst, deriv_const, norm_zero]
      positivity
  · -- Case `q ∉ Qz`: `k8Field = 0`.
    have hzero : (fun t : ℝ => SCCube.k8Field Qz (fun _ => c) W f q (Function.update u e t)) =
        fun _ => 0 := by
      funext t
      unfold SCCube.k8Field
      rw [if_neg hq]
    unfold SCCube.pderiv
    rw [hzero, deriv_const, norm_zero]
    positivity

/-- `x.s`-independent and `x.V`-independent bound on `unitOutput` (for every
channel `.phys`, `.aux`, `.mat`, `.fore`, `.stop`), using only `d`. -/
theorem unitOutput_norm_le (η : D6.Sample L₀ p x) (r : RowD) (D : D8.SlotD x.V d)
    (pins : D8.Mask d) (z : Pos (d - 1)) (pm : D8.Dart x → Bool)
    (R : (D8.Dart x → Bool) → ℂ) {M : ℝ} (hM : 0 ≤ M) (hR : ∀ s, ‖R s‖ ≤ M) :
    ‖unitOutput L₀ p x η r D pins z pm R‖ ≤ outputConst d * M := by
  let y := D8.zVD D z
  let T := (pins.filter fun γ => γ ≠ [] ∧ γ.dropLast = z).image (D8.zVD D)
  let Qz := SC.Cover.incTags x.P.GS y
  let y₀ := P7.Matrix.env L₀ p x η (P7.Matrix.initial L₀ p x)
  have hu : ∀ a, D8.cube L₀ p x y₀ a ∈ Set.Icc (0 : ℝ) 1 := cube_mem_Icc L₀ p x y₀
  have hcard : Qz.card ≤ 2 * (d + 1) := incTags_card_le x y
  have hb1 : 1 ≤ bumpMax := bumpMax_ge_one
  have hpow : bumpMax ^ Qz.card ≤ bumpMax ^ (2 * (d + 1)) := pow_le_pow_right₀ hb1 hcard
  let A := max bumpDerivMax (max stepDerivMax 1)
  have hA1 : 1 ≤ A := le_trans (le_max_right _ _) (le_max_right _ _)
  have hs1 : 1 ≤ stepDerivMax := stepDerivMax_ge_one
  have hC1 : bumpMax ^ Qz.card ≤ outputConst d := by
    unfold outputConst
    have : bumpMax ^ (2 * (d + 1)) ≤ 3 * A * (1 + bumpMax) * bumpMax ^ (2 * (d + 1)) := by
      have : 1 ≤ 3 * A * (1 + bumpMax) := by nlinarith
      nlinarith [pow_nonneg (show 0 ≤ bumpMax by linarith) (2 * (d + 1))]
    have h4 : 0 ≤ 4 * stepDerivMax * (1 + bumpMax) * bumpMax ^ (2 * (d + 1)) := by positivity
    linarith
  have hC2 : 3 * (A * (1 + bumpMax) * bumpMax ^ Qz.card) ≤ outputConst d := by
    unfold outputConst
    have h4 : 0 ≤ 4 * stepDerivMax * (1 + bumpMax) * bumpMax ^ (2 * (d + 1)) := by positivity
    have h3 : 3 * (A * (1 + bumpMax) * bumpMax ^ Qz.card) ≤
        3 * A * (1 + bumpMax) * bumpMax ^ (2 * (d + 1)) := by
      have : 0 ≤ 3 * A * (1 + bumpMax) := by positivity
      nlinarith
    linarith
  have hC3 : 2 * (stepDerivMax * (2 * ((1 + bumpMax) * bumpMax ^ Qz.card))) ≤ outputConst d := by
    unfold outputConst
    have h3 : 0 ≤ 3 * A * (1 + bumpMax) * bumpMax ^ (2 * (d + 1)) := by positivity
    have h4 : 4 * stepDerivMax * (1 + bumpMax) * bumpMax ^ Qz.card ≤
        4 * stepDerivMax * (1 + bumpMax) * bumpMax ^ (2 * (d + 1)) := by
      have : 0 ≤ 4 * stepDerivMax * (1 + bumpMax) := by positivity
      nlinarith
    linarith
  unfold unitOutput
  dsimp only
  cases r.ch with
  | phys =>
    refine (k8Rt_norm_le hd Q ε h p x Qz y T (R pm) hu).trans ?_
    calc
      ‖R pm‖ * bumpMax ^ Qz.card ≤ M * outputConst d :=
        mul_le_mul (hR pm) hC1 (by positivity) hM
      _ = outputConst d * M := mul_comm _ _
  | aux =>
    rw [norm_mul]
    have hB := Bmat_norm_le hd Q ε h p x Qz y T (R pm)
      (D4.undart x (r.phase.getD 0)) (D4.undart x (r.phase.getD 0)) hu
    have hph := phase_sub_one_norm_le L₀ p x y₀ (D4.undart x (r.phase.getD 0))
    refine (mul_le_mul hph hB (norm_nonneg _) (by norm_num)).trans ?_
    calc
      3 * (‖R pm‖ * (A * (1 + bumpMax) * bumpMax ^ Qz.card))
        = (3 * (A * (1 + bumpMax) * bumpMax ^ Qz.card)) * ‖R pm‖ := by ring
      _ ≤ outputConst d * M := mul_le_mul hC2 (hR pm) (norm_nonneg _) (outputConst_nonneg d)
  | mat =>
    rw [norm_mul, phase_norm_eq]
    split
    · have hB := Bmat_norm_le hd Q ε h p x Qz y T (R pm)
        (D4.undart x (r.matIO.getD (0, 0)).1) (D4.undart x (r.matIO.getD (0, 0)).2) hu
      refine (mul_le_mul_of_nonneg_left hB (by norm_num)).trans ?_
      have h23 : 2 * (A * (1 + bumpMax) * bumpMax ^ Qz.card) ≤
          3 * (A * (1 + bumpMax) * bumpMax ^ Qz.card) := by
        have : 0 ≤ A * (1 + bumpMax) * bumpMax ^ Qz.card := by positivity
        linarith
      calc
        2 * (‖R pm‖ * (A * (1 + bumpMax) * bumpMax ^ Qz.card))
          = (2 * (A * (1 + bumpMax) * bumpMax ^ Qz.card)) * ‖R pm‖ := by ring
        _ ≤ outputConst d * M :=
            mul_le_mul (h23.trans hC2) (hR pm) (norm_nonneg _) (outputConst_nonneg d)
    · split
      · rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
        have hd' : |deriv (K₀).hProm (D8.cube L₀ p x y₀ (D4.undart x (r.matIO.getD (0, 0)).2))| ≤
            stepDerivMax := by
          rw [grid_hProm_eq]
          exact (smooth_consts_spec.2.2.2 _ (hu _)).2.2.2.2
        have hF := k8Field_norm_le hd Q ε h p x Qz y T
          (R (Function.update pm (D4.undart x (r.matIO.getD (0, 0)).2) true) -
            R (Function.update pm (D4.undart x (r.matIO.getD (0, 0)).2) false))
          (D4.undart x (r.matIO.getD (0, 0)).1) hu
        have hdiff : ‖R (Function.update pm (D4.undart x (r.matIO.getD (0, 0)).2) true) -
            R (Function.update pm (D4.undart x (r.matIO.getD (0, 0)).2) false)‖ ≤ 2 * M := by
          refine (norm_sub_le _ _).trans ?_
          linarith [hR (Function.update pm (D4.undart x (r.matIO.getD (0, 0)).2) true),
            hR (Function.update pm (D4.undart x (r.matIO.getD (0, 0)).2) false)]
        have hF' : ‖@SCCube.k8Field (D8.Dart x) _ D8.ordVV Qz
            (fun _ => R (Function.update pm (D4.undart x (r.matIO.getD (0, 0)).2) true) -
              R (Function.update pm (D4.undart x (r.matIO.getD (0, 0)).2) false))
            (D8.WqT K₀ y T) (D8.fqT y) (D4.undart x (r.matIO.getD (0, 0)).1)
            (D8.cube L₀ p x y₀)‖ ≤ 2 * M * ((1 + bumpMax) * bumpMax ^ Qz.card) :=
          hF.trans (mul_le_mul_of_nonneg_right hdiff (by positivity))
        refine (mul_le_mul_of_nonneg_left
          (mul_le_mul hd' hF' (norm_nonneg _) (by positivity)) (by norm_num)).trans ?_
        calc
          2 * (stepDerivMax * (2 * M * ((1 + bumpMax) * bumpMax ^ Qz.card)))
            = (2 * (stepDerivMax * (2 * ((1 + bumpMax) * bumpMax ^ Qz.card)))) * M := by ring
          _ ≤ outputConst d * M := mul_le_mul_of_nonneg_right hC3 hM
      · rw [norm_zero, mul_zero]
        exact mul_nonneg (outputConst_nonneg d) hM
  | fore => rw [norm_zero]; exact mul_nonneg (outputConst_nonneg d) hM
  | stop => rw [norm_zero]; exact mul_nonneg (outputConst_nonneg d) hM

end CubeUniform

/-! ## Tube forecast bound via `P8.descend` (independent of `Z5DiskStmt`) -/

section TubeForecast
variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)

private lemma tv_mem01 (hd : 2 ≤ d) (T : Probe2Layout.PTree (d - 1)) (σ : Pos (d - 1) → Bool)
    (v : Pos (d - 1)) :
    0 ≤ tv T σ v ∧ tv T σ v ≤ 1 := by
  have hd' : 2 ≤ d - 1 + 1 := by omega
  have hs : ∀ r, 0 ≤ sp σ r ∧ sp σ r ≤ 1 := fun r => by
    unfold sp bv
    split <;> norm_num
  exact Bridge.occ_mem hd' T hs v

/-- Uniform absolute bound `‖z4DO_f ... v‖ ≤ 4` on `dom L₀` for every sparse
stop mask, proved directly from `P8.descend` and `P8.plan_budget` without
requiring `SCShort.Z5DiskStmt`. -/
theorem z4DO_f_norm_le_dom (a : D8.Request x) (U : D8.Mask d)
    (hs : P8.Sparse L₀ x a (D8.stopped L₀ x a U))
    (st σ : D8.Stops d) {v : ℂ} (hv : v ∈ dom L₀) :
    ‖SCShort.z4DO_f (L₀).block.Lblk (L₀).block.bblk (D8.T0D (D8.tree x a))
      (D8.stopped L₀ x a U) st σ v‖ ≤ 4 := by
  let L := (L₀).block.Lblk
  let b := (L₀).block.bblk
  let T := D8.T0D (D8.tree x a)
  let W : Pos (d - 1) → ℝ := fun z => if z ∈ U then 1 else 0
  let θ : Pos (d - 1) → ℝ := fun _ => 1
  let f := stoppedFn L b T W θ
  have hf : f = D8.stopped L₀ x a U := rfl
  rw [← hf]
  unfold SCShort.z4DO_f
  by_cases hreg : isRegOf L b T f [] = true
  · obtain ⟨B, hr, hc, ht⟩ := P8.plan_budget hd Q ε h
    obtain ⟨t, hclose⟩ := ht v hv
    have hn : OvOK L b T f none := by intro _ _ he; cases he
    have henergy := P8.sparse_energy x hd a U hs
    obtain ⟨y, hy⟩ := (P8.descend B (D8.decay L₀) hr (P8.len_pos hd Q ε h)
      (P8.depth_pos hd Q ε h) hc T W θ st σ none henergy hn hclose [] hreg
      (P8.active_nil (P8.len_pos hd Q ε h) T W θ none hn)).1
    have hE2 : energy (D8.decay L₀) (stopSet L b T W θ) [] ≤ 2 := henergy [] hreg
    have hE0 : 0 ≤ energy (D8.decay L₀) (stopSet L b T W θ) [] := energy_nn _ _ _
    have hsc : P8.scale B y ≤ 2 := by
      unfold P8.scale
      have hy0 := hy.real.1
      have hy1 := hy.real.2
      have hsq : Real.sqrt (y + B.s ^ 2) ≤ 2 := by
        rw [Real.sqrt_le_left (by norm_num)]
        nlinarith [B.hs, B.hs1]
      nlinarith [Real.sqrt_nonneg (y + B.s ^ 2)]
    have herr : ‖z4f L b T f st none σ v [] - (y : ℂ)‖ ≤ 3 := by
      refine hy.err.trans ?_
      rw [one_mul]
      have hsq2 : Real.sqrt (energy (D8.decay L₀) (stopSet L b T W θ) []) ≤ 3 / 2 := by
        rw [Real.sqrt_le_left (by norm_num)]
        linarith
      have h1 : B.s * Real.sqrt (energy (D8.decay L₀) (stopSet L b T W θ) []) ≤ 3 / 2 := by
        nlinarith [B.hs, B.hs1, Real.sqrt_nonneg (energy (D8.decay L₀) (stopSet L b T W θ) [])]
      nlinarith [P8.scale_nn B hy.real]
    have hdiff : ‖(y : ℂ) - (tf (promAt T st) σ none [] : ℂ)‖ ≤ 1 := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [hy.real.1, hy.orig.2], by linarith [hy.real.2, hy.orig.1]⟩
    calc
      ‖z4f L b T f st none σ v [] - (tf (promAt T st) σ none [] : ℂ)‖
        = ‖(z4f L b T f st none σ v [] - (y : ℂ)) +
            ((y : ℂ) - (tf (promAt T st) σ none [] : ℂ))‖ := by ring_nf
      _ ≤ ‖z4f L b T f st none σ v [] - (y : ℂ)‖ +
            ‖(y : ℂ) - (tf (promAt T st) σ none [] : ℂ)‖ := norm_add_le _ _
      _ ≤ 3 + 1 := add_le_add herr hdiff
      _ = 4 := by norm_num
  · have hval : z4f L b T f st none σ v [] = (tf (actT b T f st) σ none [] : ℂ) := by
      simp only [z4f, z4fAux, hreg, Bool.false_eq_true, if_false]
    rw [hval, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have h1 := tv_mem01 hd (actT b T f st) σ []
    have h2 := tv_mem01 hd (promAt T st) σ []
    simp only [tf] at *
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩

/-- Uniform bound on `unitChange` for every forecast (`.fore`) `.z4` row at a
sparse stop mask on `dom L₀`, with zero dependence on `x.s` or `Z5DiskStmt`. -/
theorem unitChange_fore_norm_le (η : D6.Sample L₀ p x) (a : D8.Request x)
    (hch : a.inc.1.ch = .fore) (U : D8.Mask d)
    (hs : P8.Sparse L₀ x a (D8.stopped L₀ x a U)) {v : ℂ} (hv : v ∈ dom L₀) :
    ‖unitChange L₀ p x η a U v‖ ≤ 4 := by
  unfold unitChange unitAtDepth
  simp only [hch]
  split
  · rw [sub_self, norm_zero]; norm_num
  · rw [mul_sub, sub_sub_cancel_left, norm_neg, norm_mul]
    have hvac := vacancy_norm_le L₀ p x a.path (P7.Matrix.env L₀ p x η (P7.Matrix.initial L₀ p x))
      a.inc.1.pos
    have hz := z4DO_f_norm_le_dom hd Q ε h x a U hs
      (D8.marks x (D8.tree x a)
        (D8.terminals x (D6.Grid L₀ p x) (D8.tree x a) (some (D8.stopped L₀ x a U, v)) ∪
          D8.terminals x (D6.Grid L₀ p x) (D8.tree x a) none)
        (D8.status L₀ p x a.path (P7.Matrix.env L₀ p x η (P7.Matrix.initial L₀ p x)) a.idx))
      (D8.sigTD (D8.tree x a) (D6.observed x L₀ p (P7.Matrix.env L₀ p x η
        (P7.Matrix.initial L₀ p x)).1).redraw) hv
    exact (mul_le_mul hvac hz (norm_nonneg _) zero_le_one).trans (by linarith)

/-- Exact bound on a `.stop` `.static` `unitBefore` via `P12.link_norm`. -/
theorem unitBefore_stop_static_norm_le (w : Word d x.t) (η : D6.Sample L₀ p x)
    (I : IRec2 d) (r : RowD) (i : D6.Index d x.t)
    (hch : r.ch = .stop) (ht : r.term = .static) :
    ‖unitBefore L₀ p x w η I r i‖ ≤
      |D0.proj5 hd ε| * ((d : ℝ) ^ D5.stopGap I.base r.pos)⁻¹ *
        Real.exp (ε / 128 * D5.stopGap I.base r.pos) := by
  unfold unitBefore
  simp only [hch, ht, SC.KID.RowSplitKind.termVal, unitAtDepth]
  exact P12.link_norm p x hd Q ε h _ _ _ _

end TubeForecast

end CritFPTAS.CA1V2J.P16.altAgy
end
