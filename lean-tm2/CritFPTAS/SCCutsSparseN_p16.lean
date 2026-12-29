import CritFPTAS.SCCutsSparseStmts
import CritFPTAS.SCAngC5T
import CritFPTAS.SCAngSSM
import CritFPTAS.SCRPN_rp_mvt
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# CUTS-SPARSE node [P16]: one-sided angular inequality (`proof/cuts.md:165–186`, `adversary.md:2510–2542`)

Proves `CritFPTAS.SCCutsSparse.N.p16_proof : P16Stmt d` (verbatim type of frozen `N.p16`).
Reuses `SCAng.crit_deficit`, `SCAng.rowMean_le_one_of_le`, `SCAng.modulus_le`, `SCAng.root_lip`,
`SCRP.tanh_sq_angA`, `SCRP.N.rp_mvt_hasDerivAt_angA`, `cs_gap`, `cs_compare`, `am_tanh_lip`,
`cs_tanh_sq_lip`, `cs_tanh_y0_sq`, `convexOn_exp`, `Real.rpow_arith_mean_le_arith_mean_rpow`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset

namespace CritFPTAS.SCCutsSparse.N

open CritFPTAS CritFPTAS.SCCutsSparse

/-! ### Section 1: Elementary scalar and convexity inequalities -/

private lemma p16_exp_ge_quad {t : ℝ} (ht : -(1 / 4 : ℝ) ≤ t) :
    1 + t + t ^ 2 / 3 ≤ Real.exp t := by
  set f : ℝ → ℝ := fun x => Real.exp x - (1 + x + x ^ 2 / 3)
  set g : ℝ → ℝ := fun x => Real.exp x - (1 + 2 / 3 * x)
  have hf : ∀ x, HasDerivAt f (g x) x := fun x => by
    have h1 : HasDerivAt (fun x : ℝ => 1 + x + x ^ 2 / 3) (1 + 2 / 3 * x) x := by
      have hsq : HasDerivAt (fun x : ℝ => x ^ 2 / 3) (2 * x / 3) x := by
        simpa using (hasDerivAt_pow 2 x).div_const (3 : ℝ)
      exact (((hasDerivAt_id x).const_add (1 : ℝ)).add hsq).congr_deriv (by ring)
    exact (Real.hasDerivAt_exp x).sub h1
  have hg : ∀ x, HasDerivAt g (Real.exp x - 2 / 3) x := fun x => by
    have h1 : HasDerivAt (fun x : ℝ => 1 + 2 / 3 * x) (2 / 3) x := by
      simpa using ((hasDerivAt_id x).const_mul (2 / 3 : ℝ)).const_add (1 : ℝ)
    exact (Real.hasDerivAt_exp x).sub h1
  have hfcont : Continuous f :=
    continuous_iff_continuousAt.2 fun x => (hf x).continuousAt
  have hgcont : Continuous g :=
    continuous_iff_continuousAt.2 fun x => (hg x).continuousAt
  have hg'pos : ∀ x, -(1 / 4 : ℝ) ≤ x → 0 ≤ Real.exp x - 2 / 3 := fun x hx => by
    have := Real.add_one_le_exp x
    linarith
  have hf0 : f 0 = 0 := by simp [f]
  have hg0 : g 0 = 0 := by simp [g]
  suffices h : 0 ≤ f t by simp only [f] at h; linarith
  rcases lt_trichotomy t 0 with hlt | rfl | hgt
  · obtain ⟨c, hc, hfc⟩ := exists_hasDerivAt_eq_slope f g hlt hfcont.continuousOn
      (fun x _ => hf x)
    obtain ⟨c', hc', hgc⟩ := exists_hasDerivAt_eq_slope g (fun x => Real.exp x - 2 / 3) hc.2
      hgcont.continuousOn (fun x _ => hg x)
    have hgc_nonpos : g c ≤ 0 := by
      rw [hg0, eq_div_iff (by linarith [hc.2] : (0 : ℝ) - c ≠ 0)] at hgc
      have h2 : 0 ≤ Real.exp c' - 2 / 3 := hg'pos c' (by linarith [hc.1, hc'.1])
      nlinarith [hc.2]
    rw [hf0, eq_div_iff (by linarith : (0 : ℝ) - t ≠ 0)] at hfc
    nlinarith
  · rw [hf0]
  · obtain ⟨c, hc, hfc⟩ := exists_hasDerivAt_eq_slope f g hgt hfcont.continuousOn
      (fun x _ => hf x)
    obtain ⟨c', hc', hgc⟩ := exists_hasDerivAt_eq_slope g (fun x => Real.exp x - 2 / 3) hc.1
      hgcont.continuousOn (fun x _ => hg x)
    have hgc_nonneg : 0 ≤ g c := by
      rw [hg0, sub_zero, sub_zero, eq_div_iff hc.1.ne'] at hgc
      have h2 : 0 ≤ Real.exp c' - 2 / 3 := hg'pos c' (by linarith [hc'.1])
      nlinarith [hc.1]
    rw [hf0, sub_zero, sub_zero, eq_div_iff hgt.ne'] at hfc
    nlinarith

private lemma p16_exp_half_le_one_add {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    Real.exp (u / 2) ≤ 1 + u := by
  have h1 : 1 - u / 2 ≤ Real.exp (-(u / 2)) := by
    have := Real.add_one_le_exp (-(u / 2)); linarith
  have hmul : 1 ≤ (1 - u / 2) * (1 + u) := by nlinarith
  have hexp : Real.exp (u / 2) * Real.exp (-(u / 2)) = 1 := by
    rw [← Real.exp_add]; simp
  have h2 : Real.exp (u / 2) * (1 - u / 2) ≤ 1 := by
    calc Real.exp (u / 2) * (1 - u / 2) ≤ Real.exp (u / 2) * Real.exp (-(u / 2)) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = 1 := hexp
  nlinarith

private lemma p16_rpow_mvt {p : ℝ} (hp : 1 ≤ p) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ∃ ξ : ℝ, min x y ≤ ξ ∧ ξ ≤ max x y ∧ y ^ p - x ^ p = p * ξ ^ (p - 1) * (y - x) := by
  have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => t ^ p) (p * t ^ (p - 1)) t := fun t => by
    simpa using Real.hasDerivAt_rpow_const (x := t) (p := p) (Or.inr hp)
  have hcont : Continuous (fun t : ℝ => t ^ p) :=
    continuous_iff_continuousAt.2 fun t => (hd t).continuousAt
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · obtain ⟨ξ, hξ, heq⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => t ^ p)
      (fun t => p * t ^ (p - 1)) hlt hcont.continuousOn (fun t _ => hd t)
    refine ⟨ξ, by rw [min_eq_left hlt.le]; exact hξ.1.le,
      by rw [max_eq_right hlt.le]; exact hξ.2.le, ?_⟩
    rw [eq_div_iff (sub_ne_zero.2 hlt.ne')] at heq
    exact heq.symm
  · exact ⟨x, by simp, by simp, by ring⟩
  · obtain ⟨ξ, hξ, heq⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => t ^ p)
      (fun t => p * t ^ (p - 1)) hgt hcont.continuousOn (fun t _ => hd t)
    refine ⟨ξ, by rw [min_eq_right hgt.le]; exact hξ.1.le,
      by rw [max_eq_left hgt.le]; exact hξ.2.le, ?_⟩
    rw [eq_div_iff (sub_ne_zero.2 hgt.ne')] at heq
    linarith

private lemma p16_rpow_lip {p M : ℝ} (hp : 1 ≤ p) {x y : ℝ} (hx0 : 0 ≤ x) (hxM : x ≤ M)
    (hy0 : 0 ≤ y) (hyM : y ≤ M) :
    |y ^ p - x ^ p| ≤ p * M ^ (p - 1) * |y - x| := by
  obtain ⟨ξ, hξlo, hξhi, heq⟩ := p16_rpow_mvt hp hx0 hy0
  have hξ0 : 0 ≤ ξ := le_trans (le_min hx0 hy0) hξlo
  have hξM : ξ ≤ M := le_trans hξhi (max_le hxM hyM)
  rw [heq, abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ p),
    abs_of_nonneg (Real.rpow_nonneg hξ0 _)]
  have hpow : ξ ^ (p - 1) ≤ M ^ (p - 1) := Real.rpow_le_rpow hξ0 hξM (by linarith)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by linarith)) (abs_nonneg _)

private lemma p16_rpow_neg_inv_lip {b : ℝ} (hb : 1 ≤ b) {u v : ℝ} (hu : 1 ≤ u) (hv : 1 ≤ v) :
    |u ^ (-(1 / b)) - v ^ (-(1 / b))| ≤ |u - v| := by
  have hbpos : 0 < b := by linarith
  have hstep : ∀ a c : ℝ, 1 ≤ a → a < c → |c ^ (-(1 / b)) - a ^ (-(1 / b))| ≤ c - a := by
    intro a c ha hac
    have hd : ∀ t ∈ Set.Icc a c, HasDerivAt (fun t : ℝ => t ^ (-(1 / b)))
        (-(1 / b) * t ^ (-(1 / b) - 1)) t := fun t ht => by
      have ht0 : t ≠ 0 := by linarith [ht.1]
      simpa using Real.hasDerivAt_rpow_const (x := t) (p := -(1 / b)) (Or.inl ht0)
    have hcont : ContinuousOn (fun t : ℝ => t ^ (-(1 / b))) (Set.Icc a c) :=
      fun t ht => (hd t ht).continuousAt.continuousWithinAt
    obtain ⟨ξ, hξ, heq⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => t ^ (-(1 / b)))
      (fun t => -(1 / b) * t ^ (-(1 / b) - 1)) hac hcont (fun t ht => hd t ⟨ht.1.le, ht.2.le⟩)
    have hξ1 : 1 ≤ ξ := le_trans ha hξ.1.le
    have hca : 0 < c - a := by linarith
    rw [eq_div_iff hca.ne'] at heq
    rw [← heq, abs_mul, abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 1 / b),
      abs_of_nonneg (Real.rpow_nonneg (by linarith) _), abs_of_pos hca]
    have h1 : (1 : ℝ) / b ≤ 1 := by rw [div_le_one hbpos]; exact hb
    have h1bpos : 0 < 1 / b := by positivity
    have h2 : ξ ^ (-(1 / b) - 1) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hξ1 (by linarith)
    have hprod : 1 / b * ξ ^ (-(1 / b) - 1) ≤ 1 := by
      nlinarith [Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ ξ) (-(1 / b) - 1)]
    nlinarith
  rcases lt_trichotomy u v with hlt | rfl | hgt
  · rw [abs_sub_comm, abs_sub_comm u v, abs_of_pos (by linarith : 0 < v - u)]
    exact hstep u v hu hlt
  · simp
  · rw [abs_of_pos (by linarith : 0 < u - v)]
    exact hstep v u hv hgt

private lemma p16_bernoulli_neg {b t : ℝ} (hb : 1 ≤ b) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    1 - t ≤ (1 - t / b) ^ b := by
  have hbpos : 0 < b := by linarith
  have htb0 : 0 ≤ t / b := div_nonneg ht0 hbpos.le
  have htb1 : t / b ≤ 1 := by rw [div_le_one hbpos]; linarith
  obtain ⟨ξ, hξlo, hξhi, heq⟩ := p16_rpow_mvt hb (x := 1 - t / b) (y := 1) (by linarith) zero_le_one
  have hξ0 : 0 ≤ ξ := le_trans (le_min (by linarith) zero_le_one) hξlo
  have hξ1 : ξ ≤ 1 := le_trans hξhi (max_le (by linarith) le_rfl)
  have hpow : ξ ^ (b - 1) ≤ 1 := Real.rpow_le_one hξ0 hξ1 (by linarith)
  rw [Real.one_rpow] at heq
  have hdiff : 1 - (1 - t / b) = t / b := by ring
  rw [hdiff] at heq
  have hprod : b * ξ ^ (b - 1) * (t / b) = ξ ^ (b - 1) * t := by field_simp
  rw [hprod] at heq
  nlinarith

private lemma p16_rpow_le_one_sub {b u t : ℝ} (hb : 1 ≤ b) (hu : 0 ≤ u) (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) (h : u ^ b ≤ 1 - t) : u ≤ 1 - t / b := by
  have hbpos : 0 < b := by linarith
  have htb : 0 ≤ 1 - t / b := by
    have : t / b ≤ 1 := by rw [div_le_one hbpos]; linarith
    linarith
  have h1 : u ^ b ≤ (1 - t / b) ^ b := le_trans h (p16_bernoulli_neg hb ht0 ht1)
  rwa [Real.rpow_le_rpow_iff hu htb hbpos] at h1

private lemma p16_quad_integral_lb (α β : ℝ) :
    (α ^ 2 + β ^ 2) / 16 ≤ α ^ 2 + α * β + β ^ 2 / 3 := by
  nlinarith [sq_nonneg (6 * α + 3 * β), sq_nonneg (3 * α + 2 * β)]

private lemma p16_one_sub_mul_le {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) : (1 - a) * (1 - b) ≤ 1 - (a + b) / 2 := by
  nlinarith

private lemma p16_l2_add {ι : Type*} [Fintype ι] (a b : ι → ℝ) :
    Real.sqrt (∑ i, (a i + b i) ^ 2) ≤
      Real.sqrt (∑ i, a i ^ 2) + Real.sqrt (∑ i, b i ^ 2) := by
  have hA : 0 ≤ ∑ i, a i ^ 2 := sum_nonneg fun i _ => sq_nonneg _
  have hB : 0 ≤ ∑ i, b i ^ 2 := sum_nonneg fun i _ => sq_nonneg _
  have hCS : (∑ i, a i * b i) ^ 2 ≤ (∑ i, a i ^ 2) * (∑ i, b i ^ 2) :=
    sum_mul_sq_le_sq_mul_sq _ _ _
  have hAB : ∑ i, a i * b i ≤ Real.sqrt (∑ i, a i ^ 2) * Real.sqrt (∑ i, b i ^ 2) := by
    rw [← Real.sqrt_mul hA]
    exact le_trans (le_abs_self _) (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hCS)
  have hexp : ∑ i, (a i + b i) ^ 2 =
      (∑ i, a i ^ 2) + 2 * (∑ i, a i * b i) + (∑ i, b i ^ 2) := by
    have : ∀ i, (a i + b i) ^ 2 = a i ^ 2 + 2 * (a i * b i) + b i ^ 2 := fun i => by ring
    simp only [this, sum_add_distrib, ← mul_sum]
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  rw [hexp, add_sq, Real.sq_sqrt hA, Real.sq_sqrt hB]
  linarith

private lemma p16_psiK_nonneg {K u : ℝ} (hK : 0 ≤ K) (hu : 0 ≤ u) : 0 ≤ psiK K u := by
  unfold psiK
  have : 1 ≤ Real.exp (K * u) := Real.one_le_exp (mul_nonneg hK hu)
  linarith

private lemma p16_psiK_mono {K u v : ℝ} (hK : 0 ≤ K) (huv : u ≤ v) :
    psiK K u ≤ psiK K v := by
  unfold psiK
  have := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left huv hK)
  linarith

private lemma p16_psiK_le_mul_exp {K u : ℝ} (hK : 0 ≤ K) (hu : 0 ≤ u) :
    psiK K u ≤ K * u * Real.exp (K * u) := by
  unfold psiK
  have h1 : 1 - K * u ≤ Real.exp (-(K * u)) := by
    have := Real.add_one_le_exp (-(K * u)); linarith
  have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (K * u)).le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2
  linarith

private lemma p16_jensen_psiK {d : ℕ} {K : ℝ} {α x : Fin d → ℝ}
    (hα0 : ∀ i, 0 ≤ α i) (hα1 : ∑ i, α i ≤ 1) :
    Real.exp (K * ∑ i, α i * x i) ≤ 1 + ∑ i, α i * psiK K (x i) := by
  let w : Option (Fin d) → ℝ := fun o => match o with | none => 1 - ∑ i, α i | some i => α i
  let z : Option (Fin d) → ℝ := fun o => match o with | none => 0 | some i => K * x i
  have hw0 : ∀ o ∈ (univ : Finset (Option (Fin d))), 0 ≤ w o := by
    intro o _; cases o with
    | none => simp only [w]; linarith
    | some i => exact hα0 i
  have hw1 : ∑ o : Option (Fin d), w o = 1 := by
    rw [Fintype.sum_option]; simp [w]
  have hJ := convexOn_exp.map_sum_le (t := univ) (w := w) (p := z) hw0 hw1 (fun _ _ => Set.mem_univ _)
  have hL : ∑ o : Option (Fin d), w o • z o = K * ∑ i, α i * x i := by
    rw [Fintype.sum_option]
    simp only [w, z, smul_eq_mul, mul_zero, zero_add, mul_sum]
    refine sum_congr rfl fun i _ => by ring
  have hR : ∑ o : Option (Fin d), w o • Real.exp (z o) = 1 + ∑ i, α i * psiK K (x i) := by
    rw [Fintype.sum_option]
    simp only [w, z, smul_eq_mul, Real.exp_zero, mul_one, psiK]
    have : ∑ i, α i * (Real.exp (K * x i) - 1) = (∑ i, α i * Real.exp (K * x i)) - ∑ i, α i := by
      rw [← sum_sub_distrib]; refine sum_congr rfl fun i _ => by ring
    linarith
  rwa [hL, hR] at hJ

/-! ### Section 2: Angle map helpers and powered deficit bound (Fact 1) -/

private def p16_a {d : ℕ} (lam : ℝ) (y : Fin d → ℝ) (i : Fin d) : ℝ :=
  Real.tanh (SCRP.angA lam y) * Real.tanh (y i)

private def p16_D (d : ℕ) (lam : ℝ) (y : Fin d → ℝ) : ℝ :=
  (∑ i, (y i - am_y0 d) ^ 2) + (1 - lam / lamc d)

private def p16_beta {d : ℕ} (y : Fin d → ℝ) (i : Fin d) : ℝ :=
  Real.tanh (y i) / ∑ j, Real.tanh (y j)

private def p16_B (d : ℕ) (b : ℝ) (y : Fin d → ℝ) : ℝ :=
  ((d : ℝ) ^ (b - 1) * ∑ i, p16_beta y i ^ b) ^ (-(1 / b))

private lemma p16_parOcc_eq_parentOcc {d : ℕ} (lam : ℝ) {p : Fin d → ℝ} (h1 : ∀ i, p i < 1) :
    SCRP.parOcc lam p = parentOcc lam p := by
  unfold SCRP.parOcc parentOcc
  have hpos : 0 < ∏ i, (1 - p i) := prod_pos fun i _ => by linarith [h1 i]
  rw [prod_inv_distrib]
  field_simp [hpos.ne']

private lemma p16_tanh_sq_le_pbar {d : ℕ} (hd : 2 ≤ d) {u : ℝ} (hu0 : 0 ≤ u) (huA : u ≤ am_A0 d) :
    Real.tanh u ^ 2 ≤ lamc d / (1 + lamc d) := by
  have hl := lamc_pos hd
  have hsinh : Real.sinh u ^ 2 ≤ lamc d := by
    have h1 : Real.sinh u ≤ Real.sqrt (lamc d) := by
      have := Real.sinh_le_sinh.2 huA
      rwa [am_A0, Real.sinh_arsinh] at this
    calc Real.sinh u ^ 2 ≤ Real.sqrt (lamc d) ^ 2 :=
          pow_le_pow_left₀ (Real.sinh_nonneg_iff.2 hu0) h1 2
      _ = lamc d := Real.sq_sqrt hl.le
  rw [Real.tanh_eq_sinh_div_cosh, div_pow, Real.cosh_sq',
    div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

private lemma p16_y0_pos {d : ℕ} (hd : 2 ≤ d) : 0 < am_y0 d := by
  unfold am_y0
  rw [Real.arsinh_pos_iff]
  exact Real.sqrt_pos.2 (mul_pos (lamc_pos hd) (pow_pos (qd_pos hd) d))

private lemma p16_y0_lt_A0 {d : ℕ} (hd : 2 ≤ d) : am_y0 d < am_A0 d := by
  have hq0 := qd_pos hd
  have hq1 := qd_lt_one hd
  have hl := lamc_pos hd
  have hqd : qd d ^ d < 1 := pow_lt_one₀ hq0.le hq1 (by omega)
  unfold am_y0 am_A0
  rw [Real.arsinh_lt_arsinh]
  apply Real.sqrt_lt_sqrt (by positivity)
  nlinarith

private lemma p16_angA_nonneg {d : ℕ} {lam : ℝ} (y : Fin d → ℝ) : 0 ≤ SCRP.angA lam y := by
  unfold SCRP.angA
  rw [Real.arsinh_nonneg_iff]
  exact mul_nonneg (Real.sqrt_nonneg _) (prod_nonneg fun i _ => (inv_pos.2 (Real.cosh_pos _)).le)

private lemma p16_angA_antitone {d : ℕ} {lam : ℝ} {u v : Fin d → ℝ}
    (hu0 : ∀ i, 0 ≤ u i) (huv : ∀ i, u i ≤ v i) :
    SCRP.angA lam v ≤ SCRP.angA lam u := by
  unfold SCRP.angA
  rw [Real.arsinh_le_arsinh]
  refine mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun i _ => (inv_pos.2 (Real.cosh_pos _)).le)
    fun i _ => ?_) (Real.sqrt_nonneg _)
  rw [inv_le_inv₀ (Real.cosh_pos _) (Real.cosh_pos _), Real.cosh_le_cosh,
    abs_of_nonneg (hu0 i), abs_of_nonneg (le_trans (hu0 i) (huv i))]
  exact huv i

private lemma p16_a_nonneg {d : ℕ} (lam : ℝ) {y : Fin d → ℝ} (hy0 : ∀ i, 0 ≤ y i) (i : Fin d) :
    0 ≤ p16_a lam y i :=
  mul_nonneg (cs_tanh_nonneg (p16_angA_nonneg y)) (cs_tanh_nonneg (hy0 i))

private lemma p16_a_le_one {d : ℕ} (lam : ℝ) (y : Fin d → ℝ) (i : Fin d) :
    |p16_a lam y i| ≤ 1 := by
  unfold p16_a
  rw [abs_mul]
  have h1 := (Real.abs_tanh_lt_one (SCRP.angA lam y)).le
  have h2 := (Real.abs_tanh_lt_one (y i)).le
  nlinarith [abs_nonneg (Real.tanh (SCRP.angA lam y)), abs_nonneg (Real.tanh (y i))]

private lemma p16_hasDerivAt_angA_seg {d : ℕ} (lam : ℝ) (y δ : Fin d → ℝ) (t : ℝ) :
    HasDerivAt (fun r => SCRP.angA lam (fun i => y i + r * δ i))
      (-(∑ i, p16_a lam (fun j => y j + t * δ j) i * δ i)) t := by
  have hf : ∀ i, HasDerivAt (fun r => y i + r * δ i) (δ i) t := fun i => by
    simpa using ((hasDerivAt_id t).mul_const (δ i)).const_add (y i)
  have h := SCRP.N.rp_mvt_hasDerivAt_angA lam hf
  refine h.congr_deriv ?_
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  unfold p16_a; ring

private lemma p16_a_lip {d : ℕ} {lam : ℝ} (hl0 : 0 ≤ lam) (u v : Fin d → ℝ) (i : Fin d) :
    |p16_a lam u i - p16_a lam v i| ≤ |u i - v i| + ∑ j, |u j - v j| := by
  unfold p16_a
  have hsplit : Real.tanh (SCRP.angA lam u) * Real.tanh (u i) -
      Real.tanh (SCRP.angA lam v) * Real.tanh (v i) =
      Real.tanh (SCRP.angA lam u) * (Real.tanh (u i) - Real.tanh (v i)) +
      (Real.tanh (SCRP.angA lam u) - Real.tanh (SCRP.angA lam v)) * Real.tanh (v i) := by ring
  rw [hsplit]
  have h1 : |Real.tanh (SCRP.angA lam u)| ≤ 1 := (Real.abs_tanh_lt_one _).le
  have h2 : |Real.tanh (v i)| ≤ 1 := (Real.abs_tanh_lt_one _).le
  have h3 := am_tanh_lip (u i) (v i)
  have h4 := am_tanh_lip (SCRP.angA lam u) (SCRP.angA lam v)
  have h5 : |SCRP.angA lam u - SCRP.angA lam v| ≤ ∑ j, |u j - v j| := by
    rw [SCRP.angA_eq_angF, SCRP.angA_eq_angF]
    exact SCAng.root_lip hl0 u v
  calc |Real.tanh (SCRP.angA lam u) * (Real.tanh (u i) - Real.tanh (v i)) +
        (Real.tanh (SCRP.angA lam u) - Real.tanh (SCRP.angA lam v)) * Real.tanh (v i)|
      ≤ |Real.tanh (SCRP.angA lam u) * (Real.tanh (u i) - Real.tanh (v i))| +
        |(Real.tanh (SCRP.angA lam u) - Real.tanh (SCRP.angA lam v)) * Real.tanh (v i)| :=
        abs_add_le _ _
    _ = |Real.tanh (SCRP.angA lam u)| * |Real.tanh (u i) - Real.tanh (v i)| +
        |Real.tanh (SCRP.angA lam u) - Real.tanh (SCRP.angA lam v)| * |Real.tanh (v i)| := by
        rw [abs_mul, abs_mul]
    _ ≤ 1 * |u i - v i| + (∑ j, |u j - v j|) * 1 := by
        gcongr
        exact le_trans h4 h5
    _ = |u i - v i| + ∑ j, |u j - v j| := by ring

private lemma p16_parentOcc_ratio {d : ℕ} (hd : 2 ≤ d) {lam : ℝ} (hl0 : 0 ≤ lam)
    (hl : lam ≤ lamc d) {p : Fin d → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i < 1) :
    parentOcc lam p ≤
      (1 - (1 + lamc d)⁻¹ * (1 - lam / lamc d)) * parentOcc (lamc d) p := by
  have hlc := lamc_pos hd
  set U := ∏ i, (1 - p i)⁻¹ with hUdef
  have hU1 : 1 ≤ U := SCAng.prod_inv_ge_one hp0 hp1
  have hUl : 0 < U + lam := by linarith
  have hUlc : 0 < U + lamc d := by linarith
  have h1lc : 0 < 1 + lamc d := by linarith
  have hL : 0 ≤ 1 - lam / lamc d := by
    rw [sub_nonneg, div_le_one hlc]; exact hl
  have hratio : (1 + lamc d)⁻¹ ≤ U / (U + lam) := by
    rw [inv_eq_one_div, div_le_div_iff₀ h1lc hUl]
    nlinarith
  have hid : parentOcc lam p = (1 - U / (U + lam) * (1 - lam / lamc d)) * parentOcc (lamc d) p := by
    unfold parentOcc
    rw [← hUdef]
    field_simp [hUl.ne', hUlc.ne', hlc.ne']
    ring
  rw [hid]
  exact mul_le_mul_of_nonneg_right (by nlinarith) (SCAng.parentOcc_nonneg hlc.le hp1)

/-- **Fact 1**: Powered gradient deficit for `b = 2 + 2s₁ ∈ (2, 4]` and `D = ‖y - y_*‖² + (1 - λ/λ_c)`. -/
private lemma p16_powered_deficit {d : ℕ} (hd : 2 ≤ d) :
    ∃ b c₀ : ℝ, 2 < b ∧ b ≤ 4 ∧ 0 < c₀ ∧
      ∀ lam : ℝ, 0 ≤ lam → lam ≤ lamc d → ∀ y : Fin d → ℝ, (∀ i, 0 ≤ y i ∧ y i ≤ am_A0 d) →
        (d : ℝ) ^ (b - 1) * ∑ i, p16_a lam y i ^ b ≤ 1 - c₀ * p16_D d lam y := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < d := by linarith
  have hlc := lamc_pos hd
  set pbar := lamc d / (1 + lamc d) with hpbar
  have hpb0 : 0 ≤ pbar := by positivity
  have hpb1 : pbar < 1 := by rw [hpbar, div_lt_one (by linarith)]; linarith
  obtain ⟨s₁, c_def, hs₁0, hs₁1, hc_def, hdef⟩ := SCAng.crit_deficit hd hpb0 hpb1
  set b := 2 + 2 * s₁ with hbdef
  set η₀ := (1 + lamc d)⁻¹ with hηdef
  set c_gap := ((d : ℝ) * (1 + lamc d) ^ 2)⁻¹ with hcgdef
  set c₀ := min η₀ (c_def * c_gap) / 2 with hc0def
  have hη0 : 0 < η₀ := by positivity
  have hη1 : η₀ ≤ 1 := by rw [hηdef, inv_le_one_iff₀]; right; linarith
  have hc0pos : 0 < c₀ := by positivity
  refine ⟨b, c₀, by linarith, by linarith, hc0pos, ?_⟩
  intro lam hl0 hl y hy
  set p : Fin d → ℝ := fun i => Real.tanh (y i) ^ 2 with hpdef
  have hp0 : ∀ i, 0 ≤ p i := fun i => sq_nonneg _
  have hpb : ∀ i, p i ≤ pbar := fun i => p16_tanh_sq_le_pbar hd (hy i).1 (hy i).2
  have hp1 : ∀ i, p i < 1 := fun i => lt_of_le_of_lt (hpb i) hpb1
  have hPeq : Real.tanh (SCRP.angA lam y) ^ 2 = parentOcc lam p := by
    rw [SCRP.tanh_sq_angA hl0 y, p16_parOcc_eq_parentOcc lam hp1]
  have hterm : ∀ i, (d : ℝ) ^ (b - 1) * p16_a lam y i ^ b =
      (d : ℝ)⁻¹ * ((d : ℝ) ^ 2 * parentOcc lam p * p i) ^ (1 + s₁) := by
    intro i
    have ha0 := p16_a_nonneg lam (fun j => (hy j).1) i
    have ha2 : p16_a lam y i ^ 2 = parentOcc lam p * p i := by
      unfold p16_a; rw [mul_pow, hPeq, hpdef]
    have hpow : p16_a lam y i ^ b = (parentOcc lam p * p i) ^ (1 + s₁) := by
      rw [SCAng.rpow_eq_sq_rpow ha0 b, ha2, show b / 2 = 1 + s₁ by rw [hbdef]; ring]
    have hP0 := SCAng.parentOcc_nonneg hl0 hp1
    have hmul : ((d : ℝ) ^ 2 * parentOcc lam p * p i) ^ (1 + s₁) =
        (d : ℝ) ^ b * (parentOcc lam p * p i) ^ (1 + s₁) := by
      rw [mul_assoc, Real.mul_rpow (by positivity) (mul_nonneg hP0 (hp0 i))]
      congr 1
      rw [← Real.rpow_natCast (d : ℝ) 2, ← Real.rpow_mul hdpos.le]
      congr 1; push_cast; rw [hbdef]; ring
    rw [hpow, hmul, ← mul_assoc]
    congr 1
    rw [show (d : ℝ)⁻¹ * (d : ℝ) ^ b = (d : ℝ) ^ (-1 : ℝ) * (d : ℝ) ^ b by
      rw [Real.rpow_neg_one]]
    rw [← Real.rpow_add hdpos]; congr 1; ring
  have hL0 : 0 ≤ 1 - lam / lamc d := by rw [sub_nonneg, div_le_one hlc]; exact hl
  have hL1 : 1 - lam / lamc d ≤ 1 := by
    have : 0 ≤ lam / lamc d := div_nonneg hl0 hlc.le
    linarith
  set r := 1 - η₀ * (1 - lam / lamc d) with hrdef
  have hr0 : 0 ≤ r := by nlinarith
  have hr1 : r ≤ 1 := by nlinarith
  have hratio := p16_parentOcc_ratio hd hl0 hl hp0 hp1
  have hcrit := hdef s₁ hs₁0.le le_rfl p hp0 hpb
  have hPc0 := SCAng.parentOcc_nonneg hlc.le hp1
  have hterm_le : ∀ i, ((d : ℝ) ^ 2 * parentOcc lam p * p i) ^ (1 + s₁) ≤
      r * ((d : ℝ) ^ 2 * parentOcc (lamc d) p * p i) ^ (1 + s₁) := by
    intro i
    have h1 : (d : ℝ) ^ 2 * parentOcc lam p * p i ≤
        r * ((d : ℝ) ^ 2 * parentOcc (lamc d) p * p i) := by
      have : (d : ℝ) ^ 2 * (r * parentOcc (lamc d) p) * p i =
          r * ((d : ℝ) ^ 2 * parentOcc (lamc d) p * p i) := by ring
      rw [← this]
      have hpi := hp0 i
      have hd2 : (0 : ℝ) ≤ (d : ℝ) ^ 2 := by positivity
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hratio hd2) hpi
    calc ((d : ℝ) ^ 2 * parentOcc lam p * p i) ^ (1 + s₁)
        ≤ (r * ((d : ℝ) ^ 2 * parentOcc (lamc d) p * p i)) ^ (1 + s₁) :=
          Real.rpow_le_rpow (by have := SCAng.parentOcc_nonneg hl0 hp1; have := hp0 i; positivity)
            h1 (by linarith)
      _ = r ^ (1 + s₁) * ((d : ℝ) ^ 2 * parentOcc (lamc d) p * p i) ^ (1 + s₁) :=
          Real.mul_rpow hr0 (by have := hp0 i; positivity)
      _ ≤ r * ((d : ℝ) ^ 2 * parentOcc (lamc d) p * p i) ^ (1 + s₁) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (by have := hp0 i; positivity) _)
          have := Real.rpow_le_rpow_of_exponent_ge' hr0 hr1 zero_le_one (by linarith : (1 : ℝ) ≤ 1 + s₁)
          simpa using this
  have hcrit_nonneg : 0 ≤ (d : ℝ)⁻¹ * ∑ i, ((d : ℝ) ^ 2 * parentOcc (lamc d) p * p i) ^ (1 + s₁) :=
    mul_nonneg (by positivity) (sum_nonneg fun i _ => Real.rpow_nonneg (by have := hp0 i; positivity) _)
  have hcdefQ_le : c_def * SCAng.occDef p ≤ 1 := by linarith
  have hcdefQ_nonneg : 0 ≤ c_def * SCAng.occDef p :=
    mul_nonneg hc_def.le (sum_nonneg fun i _ => sq_nonneg _)
  have hgap_sum : c_gap * ∑ i, (y i - am_y0 d) ^ 2 ≤ SCAng.occDef p := by
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    have hg := cs_gap hd (hy i).1 (hy i).2
    simpa [hpdef, hcgdef, div_eq_inv_mul] using hg
  calc (d : ℝ) ^ (b - 1) * ∑ i, p16_a lam y i ^ b
      = ∑ i, (d : ℝ) ^ (b - 1) * p16_a lam y i ^ b := mul_sum _ _ _
    _ = (d : ℝ)⁻¹ * ∑ i, ((d : ℝ) ^ 2 * parentOcc lam p * p i) ^ (1 + s₁) := by
        rw [mul_sum]; exact sum_congr rfl fun i _ => hterm i
    _ ≤ (d : ℝ)⁻¹ * ∑ i, r * ((d : ℝ) ^ 2 * parentOcc (lamc d) p * p i) ^ (1 + s₁) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => hterm_le i) (by positivity)
    _ = r * ((d : ℝ)⁻¹ * ∑ i, ((d : ℝ) ^ 2 * parentOcc (lamc d) p * p i) ^ (1 + s₁)) := by
        rw [← mul_sum]; ring
    _ ≤ r * (1 - c_def * SCAng.occDef p) := mul_le_mul_of_nonneg_left hcrit hr0
    _ ≤ 1 - (η₀ * (1 - lam / lamc d) + c_def * SCAng.occDef p) / 2 :=
        p16_one_sub_mul_le (mul_nonneg hη0.le hL0) (by nlinarith) hcdefQ_nonneg hcdefQ_le
    _ ≤ 1 - c₀ * p16_D d lam y := by
        unfold p16_D
        have h1 : c₀ ≤ η₀ / 2 := by rw [hc0def]; linarith [min_le_left η₀ (c_def * c_gap)]
        have h2 : c₀ ≤ c_def * c_gap / 2 := by rw [hc0def]; linarith [min_le_right η₀ (c_def * c_gap)]
        have hy2 : 0 ≤ ∑ i, (y i - am_y0 d) ^ 2 := sum_nonneg fun i _ => sq_nonneg _
        have h3 : c_def * c_gap * ∑ i, (y i - am_y0 d) ^ 2 ≤ c_def * SCAng.occDef p := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hgap_sum hc_def.le
        nlinarith

/-! ### Section 3: Perturbation bounds for `β` and `B` near `y_*` (Estimates C and D) -/

private lemma p16_tanh_y0 {d : ℕ} (hd : 2 ≤ d) :
    Real.tanh (am_y0 d) = 1 / Real.sqrt d := by
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have ht0 := cs_tanh_nonneg (am_y0_nonneg d)
  have hsq := cs_tanh_y0_sq hd
  rw [← Real.sqrt_sq ht0, hsq, Real.sqrt_div zero_le_one, Real.sqrt_one]

private lemma p16_beta_bounds {d : ℕ} (hd : 2 ≤ d) {b : ℝ} (hb : 1 ≤ b) {u : Fin d → ℝ}
    (hu : ∀ i, |u i - am_y0 d| ≤ 1 / (4 * Real.sqrt d)) :
    (∀ i, 3 / (4 * Real.sqrt d) ≤ Real.tanh (u i) ∧ Real.tanh (u i) ≤ 5 / (4 * Real.sqrt d)) ∧
    (3 / 4 * Real.sqrt d ≤ ∑ j, Real.tanh (u j)) ∧
    (∀ i, 1 / (2 * (d : ℝ)) ≤ p16_beta u i ∧ p16_beta u i ≤ 2 / (d : ℝ)) ∧
    (∑ i, p16_beta u i = 1) ∧
    (1 ≤ (d : ℝ) ^ (b - 1) * ∑ i, p16_beta u i ^ b) ∧
    (1 / 2 ≤ p16_B d b u ∧ p16_B d b u ≤ 1) := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < d := by linarith
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.2 hdpos
  have hdiv_sd : (d : ℝ) / Real.sqrt d = Real.sqrt d := by
    rw [div_eq_iff hsd.ne', Real.mul_self_sqrt hdpos.le]
  have ht0 := p16_tanh_y0 hd
  have htanh : ∀ i, 3 / (4 * Real.sqrt d) ≤ Real.tanh (u i) ∧
      Real.tanh (u i) ≤ 5 / (4 * Real.sqrt d) := by
    intro i
    have hlip := le_trans (am_tanh_lip (u i) (am_y0 d)) (hu i)
    rw [ht0, abs_le] at hlip
    have h34 : 3 / (4 * Real.sqrt d) = 1 / Real.sqrt d - 1 / (4 * Real.sqrt d) := by field_simp; ring
    have h54 : 5 / (4 * Real.sqrt d) = 1 / Real.sqrt d + 1 / (4 * Real.sqrt d) := by field_simp; ring
    exact ⟨by linarith [hlip.1], by linarith [hlip.2]⟩
  have hsum_lo : 3 / 4 * Real.sqrt d ≤ ∑ j, Real.tanh (u j) := by
    have h := sum_le_sum fun j (_ : j ∈ univ) => (htanh j).1
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    have e : (d : ℝ) * (3 / (4 * Real.sqrt d)) = 3 / 4 * Real.sqrt d := by
      calc (d : ℝ) * (3 / (4 * Real.sqrt d)) = 3 / 4 * ((d : ℝ) / Real.sqrt d) := by ring
        _ = 3 / 4 * Real.sqrt d := by rw [hdiv_sd]
    linarith
  have hsum_hi : ∑ j, Real.tanh (u j) ≤ 5 / 4 * Real.sqrt d := by
    have h := sum_le_sum fun j (_ : j ∈ univ) => (htanh j).2
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    have e : (d : ℝ) * (5 / (4 * Real.sqrt d)) = 5 / 4 * Real.sqrt d := by
      calc (d : ℝ) * (5 / (4 * Real.sqrt d)) = 5 / 4 * ((d : ℝ) / Real.sqrt d) := by ring
        _ = 5 / 4 * Real.sqrt d := by rw [hdiv_sd]
    linarith
  have hSpos : 0 < ∑ j, Real.tanh (u j) := lt_of_lt_of_le (by positivity) hsum_lo
  have hbeta : ∀ i, 1 / (2 * (d : ℝ)) ≤ p16_beta u i ∧ p16_beta u i ≤ 2 / (d : ℝ) := by
    intro i
    unfold p16_beta
    constructor
    · rw [div_le_div_iff₀ (by positivity) hSpos]
      have h1 := (htanh i).1
      have h2 : (2 * (d : ℝ)) * (3 / (4 * Real.sqrt d)) = 3 / 2 * Real.sqrt d := by
        calc (2 * (d : ℝ)) * (3 / (4 * Real.sqrt d)) = 3 / 2 * ((d : ℝ) / Real.sqrt d) := by ring
          _ = 3 / 2 * Real.sqrt d := by rw [hdiv_sd]
      have h3 : 5 / 4 * Real.sqrt d ≤ (2 * (d : ℝ)) * Real.tanh (u i) := by
        calc 5 / 4 * Real.sqrt d ≤ 3 / 2 * Real.sqrt d := by linarith
          _ = (2 * (d : ℝ)) * (3 / (4 * Real.sqrt d)) := h2.symm
          _ ≤ (2 * (d : ℝ)) * Real.tanh (u i) := mul_le_mul_of_nonneg_left h1 (by positivity)
      linarith
    · rw [div_le_div_iff₀ hSpos hdpos]
      have h1 := (htanh i).2
      have h2 : (d : ℝ) * (5 / (4 * Real.sqrt d)) = 5 / 4 * Real.sqrt d := by
        calc (d : ℝ) * (5 / (4 * Real.sqrt d)) = 5 / 4 * ((d : ℝ) / Real.sqrt d) := by ring
          _ = 5 / 4 * Real.sqrt d := by rw [hdiv_sd]
      have h3 : Real.tanh (u i) * (d : ℝ) ≤ 5 / 4 * Real.sqrt d := by
        calc Real.tanh (u i) * (d : ℝ) ≤ 5 / (4 * Real.sqrt d) * (d : ℝ) :=
              mul_le_mul_of_nonneg_right h1 hdpos.le
          _ = 5 / 4 * Real.sqrt d := by rw [mul_comm]; exact h2
      linarith
  have hsum_beta : ∑ i, p16_beta u i = 1 := by
    unfold p16_beta; rw [← sum_div, div_self hSpos.ne']
  have hW_ge : 1 ≤ (d : ℝ) ^ (b - 1) * ∑ i, p16_beta u i ^ b := by
    have hrm := SCAng.rowMean_le_rpow (by omega : 1 ≤ d) (x := fun i => (d : ℝ) * p16_beta u i)
      (fun i => mul_nonneg hdpos.le (le_trans (by positivity) (hbeta i).1)) zero_lt_one hb
    have h1 : SCAng.rowMean 1 (fun i => (d : ℝ) * p16_beta u i) = 1 := by
      unfold SCAng.rowMean; simp only [Real.rpow_one, ← mul_sum, hsum_beta, mul_one]
      exact inv_mul_cancel₀ hdpos.ne'
    have h2 : SCAng.rowMean b (fun i => (d : ℝ) * p16_beta u i) =
        (d : ℝ) ^ (b - 1) * ∑ i, p16_beta u i ^ b := by
      unfold SCAng.rowMean
      have e : ∀ i, ((d : ℝ) * p16_beta u i) ^ b = (d : ℝ) ^ b * p16_beta u i ^ b := fun i =>
        Real.mul_rpow hdpos.le (le_trans (by positivity) (hbeta i).1)
      simp only [e, ← mul_sum, ← mul_assoc]
      congr 1
      rw [← Real.rpow_neg_one, ← Real.rpow_add hdpos]; congr 1; ring
    rw [h1, h2] at hrm
    have hW0 : 0 ≤ (d : ℝ) ^ (b - 1) * ∑ i, p16_beta u i ^ b :=
      mul_nonneg (Real.rpow_nonneg hdpos.le _) (sum_nonneg fun i _ =>
        Real.rpow_nonneg (le_trans (by positivity) (hbeta i).1) _)
    by_contra hlt; push Not at hlt
    have : ((d : ℝ) ^ (b - 1) * ∑ i, p16_beta u i ^ b) ^ (1 / b) < 1 :=
      Real.rpow_lt_one hW0 hlt (by positivity)
    linarith
  have hW_le : (d : ℝ) ^ (b - 1) * ∑ i, p16_beta u i ^ b ≤ (2 : ℝ) ^ b := by
    have h1 : ∑ i, p16_beta u i ^ b ≤ ∑ _i : Fin d, (2 / (d : ℝ)) ^ b :=
      sum_le_sum fun i _ => Real.rpow_le_rpow (le_trans (by positivity) (hbeta i).1)
        (hbeta i).2 (by linarith)
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Real.div_rpow (by norm_num) hdpos.le] at h1
    calc (d : ℝ) ^ (b - 1) * ∑ i, p16_beta u i ^ b
        ≤ (d : ℝ) ^ (b - 1) * ((d : ℝ) * ((2 : ℝ) ^ b / (d : ℝ) ^ b)) :=
          mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hdpos.le _)
      _ = (2 : ℝ) ^ b := by
          have hd_eq : (d : ℝ) ^ (b - 1) * (d : ℝ) = (d : ℝ) ^ b := by
            conv_lhs => rhs; rw [← Real.rpow_one (d : ℝ)]
            rw [← Real.rpow_add hdpos]; congr 1; ring
          have hdb : (d : ℝ) ^ b ≠ 0 := (Real.rpow_pos_of_pos hdpos b).ne'
          calc (d : ℝ) ^ (b - 1) * ((d : ℝ) * ((2 : ℝ) ^ b / (d : ℝ) ^ b))
              = ((d : ℝ) ^ (b - 1) * (d : ℝ)) * ((2 : ℝ) ^ b / (d : ℝ) ^ b) := by ring
            _ = (d : ℝ) ^ b * ((2 : ℝ) ^ b / (d : ℝ) ^ b) := by rw [hd_eq]
            _ = (2 : ℝ) ^ b := mul_div_cancel₀ _ hdb
  have hB_bounds : 1 / 2 ≤ p16_B d b u ∧ p16_B d b u ≤ 1 := by
    unfold p16_B
    have hbpos : 0 < b := by linarith
    have hneg : -(1 / b) ≤ 0 := neg_nonpos.2 (by positivity)
    constructor
    · have h1 := Real.rpow_le_rpow_of_nonpos
        (by linarith : (0 : ℝ) < (d : ℝ) ^ (b - 1) * ∑ i, p16_beta u i ^ b) hW_le hneg
      have h2 : ((2 : ℝ) ^ b) ^ (-(1 / b)) = 1 / 2 := by
        rw [← Real.rpow_mul (by norm_num), show b * -(1 / b) = -1 by field_simp,
          Real.rpow_neg_one, one_div]
      linarith
    · exact Real.rpow_le_one_of_one_le_of_nonpos hW_ge hneg
  exact ⟨htanh, hsum_lo, hbeta, hsum_beta, hW_ge, hB_bounds⟩

private lemma p16_beta_lip {d : ℕ} (hd : 2 ≤ d) {u v : Fin d → ℝ}
    (hu : 3 / 4 * Real.sqrt d ≤ ∑ j, Real.tanh (u j))
    (hv : 3 / 4 * Real.sqrt d ≤ ∑ j, Real.tanh (v j)) :
    Real.sqrt (∑ i, (p16_beta u i - p16_beta v i) ^ 2) ≤
      (4 / (3 * Real.sqrt d) + 16 / 9) * Real.sqrt (∑ i, (u i - v i) ^ 2) := by
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.2 hdpos
  have hsd2 : Real.sqrt d ^ 2 = (d : ℝ) := Real.sq_sqrt hdpos.le
  set T0 := 3 / 4 * Real.sqrt d with hT0def
  have hT0 : 0 < T0 := by positivity
  set Tu := ∑ j, Real.tanh (u j) with hTudef
  set Tv := ∑ j, Real.tanh (v j) with hTvdef
  have hTu : 0 < Tu := lt_of_lt_of_le hT0 hu
  have hTv : 0 < Tv := lt_of_lt_of_le hT0 hv
  have hTdiff : |Tv - Tu| ≤ ∑ j, |u j - v j| := by
    have : Tv - Tu = ∑ j, (Real.tanh (v j) - Real.tanh (u j)) := (sum_sub_distrib _ _).symm
    rw [this]
    exact le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum fun j _ => by
      rw [abs_sub_comm (u j)]; exact am_tanh_lip (v j) (u j))
  have hpt : ∀ i, |p16_beta u i - p16_beta v i| ≤
      |u i - v i| / T0 + (∑ j, |u j - v j|) / T0 ^ 2 := by
    intro i
    have hsplit : p16_beta u i - p16_beta v i =
        (Real.tanh (u i) - Real.tanh (v i)) / Tu + Real.tanh (v i) * ((Tv - Tu) / (Tu * Tv)) := by
      unfold p16_beta; rw [← hTudef, ← hTvdef]; field_simp [hTu.ne', hTv.ne']; ring
    rw [hsplit]
    have h1 : |(Real.tanh (u i) - Real.tanh (v i)) / Tu| ≤ |u i - v i| / T0 := by
      rw [abs_div, abs_of_pos hTu]
      exact div_le_div₀ (abs_nonneg _) (am_tanh_lip (u i) (v i)) hT0 hu
    have h2 : |Real.tanh (v i) * ((Tv - Tu) / (Tu * Tv))| ≤ (∑ j, |u j - v j|) / T0 ^ 2 := by
      rw [abs_mul, abs_div, abs_of_pos (mul_pos hTu hTv)]
      have htv1 : |Real.tanh (v i)| ≤ 1 := (Real.abs_tanh_lt_one _).le
      have hden : T0 ^ 2 ≤ Tu * Tv := by rw [sq]; exact mul_le_mul hu hv hT0.le hTu.le
      calc |Real.tanh (v i)| * (|Tv - Tu| / (Tu * Tv))
          ≤ 1 * (|Tv - Tu| / (Tu * Tv)) := mul_le_mul_of_nonneg_right htv1 (by positivity)
        _ = |Tv - Tu| / (Tu * Tv) := one_mul _
        _ ≤ (∑ j, |u j - v j|) / T0 ^ 2 :=
            div_le_div₀ (sum_nonneg fun j _ => abs_nonneg _) hTdiff (sq_pos_of_pos hT0) hden
    exact le_trans (abs_add_le _ _) (add_le_add h1 h2)
  have hL1 : ∑ j, |u j - v j| ≤ Real.sqrt d * Real.sqrt (∑ j, (u j - v j) ^ 2) := by
    have hcs := sq_sum_le_card_mul_sum_sq (s := univ) (f := fun j => |u j - v j|)
    simp only [card_univ, Fintype.card_fin, sq_abs] at hcs
    rw [← Real.sqrt_mul hdpos.le]
    exact le_trans (le_abs_self _) (by
      rw [abs_of_nonneg (sum_nonneg fun j _ => abs_nonneg _),
        ← Real.sqrt_sq (sum_nonneg fun j _ => abs_nonneg _)]
      exact Real.sqrt_le_sqrt hcs)
  set a : Fin d → ℝ := fun i => |u i - v i| / T0
  set c : Fin d → ℝ := fun _ => (∑ j, |u j - v j|) / T0 ^ 2
  have hsq : ∑ i, (p16_beta u i - p16_beta v i) ^ 2 ≤ ∑ i, (a i + c i) ^ 2 :=
    sum_le_sum fun i _ => by
      rw [← sq_abs (p16_beta u i - p16_beta v i)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hpt i) 2
  have ha_norm : Real.sqrt (∑ i, a i ^ 2) = Real.sqrt (∑ i, (u i - v i) ^ 2) / T0 := by
    have : ∑ i, a i ^ 2 = (∑ i, (u i - v i) ^ 2) / T0 ^ 2 := by
      simp only [a, div_pow, sq_abs, ← sum_div]
    rw [this, Real.sqrt_div (sum_nonneg fun i _ => sq_nonneg _), Real.sqrt_sq hT0.le]
  have hc_norm : Real.sqrt (∑ i, c i ^ 2) = Real.sqrt d * ((∑ j, |u j - v j|) / T0 ^ 2) := by
    have hc0 : 0 ≤ (∑ j, |u j - v j|) / T0 ^ 2 :=
      div_nonneg (sum_nonneg fun j _ => abs_nonneg _) (sq_nonneg _)
    simp only [c, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [Real.sqrt_mul hdpos.le, Real.sqrt_sq hc0]
  have hT0eq1 : 1 / T0 = 4 / (3 * Real.sqrt d) := by rw [hT0def]; field_simp
  have hT0eq2 : (d : ℝ) / T0 ^ 2 = 16 / 9 := by rw [hT0def, mul_pow, hsd2]; field_simp; ring
  calc Real.sqrt (∑ i, (p16_beta u i - p16_beta v i) ^ 2)
      ≤ Real.sqrt (∑ i, (a i + c i) ^ 2) := Real.sqrt_le_sqrt hsq
    _ ≤ Real.sqrt (∑ i, a i ^ 2) + Real.sqrt (∑ i, c i ^ 2) := p16_l2_add a c
    _ = Real.sqrt (∑ i, (u i - v i) ^ 2) / T0 + Real.sqrt d * ((∑ j, |u j - v j|) / T0 ^ 2) := by
        rw [ha_norm, hc_norm]
    _ ≤ Real.sqrt (∑ i, (u i - v i) ^ 2) / T0 +
        Real.sqrt d * (Real.sqrt d * Real.sqrt (∑ i, (u i - v i) ^ 2) / T0 ^ 2) := by
        gcongr
    _ = (1 / T0 + (d : ℝ) / T0 ^ 2) * Real.sqrt (∑ i, (u i - v i) ^ 2) := by
        have : Real.sqrt d * (Real.sqrt d * Real.sqrt (∑ i, (u i - v i) ^ 2) / T0 ^ 2) =
            (Real.sqrt d ^ 2 / T0 ^ 2) * Real.sqrt (∑ i, (u i - v i) ^ 2) := by ring
        rw [this, hsd2]; ring
    _ = (4 / (3 * Real.sqrt d) + 16 / 9) * Real.sqrt (∑ i, (u i - v i) ^ 2) := by
        rw [hT0eq1, hT0eq2]

private lemma p16_tanh_cross_diff (u v h : ℝ) :
    |Real.tanh (u + h) * Real.tanh v - Real.tanh u * Real.tanh (v + h)| ≤ 3 * |h| * |u - v| := by
  set φ : ℝ → ℝ := fun r =>
    Real.tanh (u + r * h) * Real.tanh v - Real.tanh u * Real.tanh (v + r * h)
  set φ' : ℝ → ℝ := fun r =>
    (1 / Real.cosh (u + r * h) ^ 2 * h) * Real.tanh v -
      Real.tanh u * (1 / Real.cosh (v + r * h) ^ 2 * h)
  have hφ : ∀ r, HasDerivAt φ (φ' r) r := fun r => by
    have hu : HasDerivAt (fun r => u + r * h) h r := by
      simpa using ((hasDerivAt_id r).mul_const h).const_add u
    have hv : HasDerivAt (fun r => v + r * h) h r := by
      simpa using ((hasDerivAt_id r).mul_const h).const_add v
    have h1 := ((am_hasDerivAt_tanh (u + r * h)).comp r hu).mul_const (Real.tanh v)
    have h2 := ((am_hasDerivAt_tanh (v + r * h)).comp r hv).const_mul (Real.tanh u)
    exact h1.sub h2
  have hG : ∀ r, HasDerivAt (fun r => r * (3 * |h| * |u - v|)) (3 * |h| * |u - v|) r := fun r => by
    simpa using (hasDerivAt_id r).mul_const (3 * |h| * |u - v|)
  have hsech : ∀ x, 1 / Real.cosh x ^ 2 = 1 - Real.tanh x ^ 2 := fun x => by
    have hc := (Real.cosh_pos x).ne'
    rw [Real.tanh_eq_sinh_div_cosh, div_pow, Real.sinh_sq]; field_simp; ring
  have hcmp := cs_compare hφ hG (fun r _ _ => by
    have hre : φ' r = h * (((Real.tanh (v + r * h) ^ 2 - Real.tanh (u + r * h) ^ 2) * Real.tanh v) +
        (1 / Real.cosh (v + r * h) ^ 2) * (Real.tanh v - Real.tanh u)) := by
      simp only [φ', hsech]; ring
    rw [hre, abs_mul]
    have hb1 : |Real.tanh (v + r * h) ^ 2 - Real.tanh (u + r * h) ^ 2| ≤ 2 * |u - v| := by
      have h1 := cs_tanh_sq_lip (v + r * h) (u + r * h)
      rw [show v + r * h - (u + r * h) = v - u by ring, abs_sub_comm v u] at h1
      exact h1
    have hb2 : |Real.tanh v| ≤ 1 := (Real.abs_tanh_lt_one v).le
    have hb3 : |1 / Real.cosh (v + r * h) ^ 2| ≤ 1 := by
      rw [abs_of_pos (by have := Real.cosh_pos (v + r * h); positivity),
        div_le_one (by have := Real.cosh_pos (v + r * h); positivity)]
      nlinarith [Real.one_le_cosh (v + r * h)]
    have hb4 : |Real.tanh v - Real.tanh u| ≤ |u - v| := by
      rw [abs_sub_comm]; exact am_tanh_lip u v
    have hbr : |(Real.tanh (v + r * h) ^ 2 - Real.tanh (u + r * h) ^ 2) * Real.tanh v +
        (1 / Real.cosh (v + r * h) ^ 2) * (Real.tanh v - Real.tanh u)| ≤ 3 * |u - v| := by
      calc _ ≤ |(Real.tanh (v + r * h) ^ 2 - Real.tanh (u + r * h) ^ 2) * Real.tanh v| +
               |(1 / Real.cosh (v + r * h) ^ 2) * (Real.tanh v - Real.tanh u)| := abs_add_le _ _
        _ = |Real.tanh (v + r * h) ^ 2 - Real.tanh (u + r * h) ^ 2| * |Real.tanh v| +
            |1 / Real.cosh (v + r * h) ^ 2| * |Real.tanh v - Real.tanh u| := by rw [abs_mul, abs_mul]
        _ ≤ (2 * |u - v|) * 1 + 1 * |u - v| := by gcongr
        _ = 3 * |u - v| := by ring
    calc |h| * _ ≤ |h| * (3 * |u - v|) := mul_le_mul_of_nonneg_left hbr (abs_nonneg _)
      _ = 3 * |h| * |u - v| := by ring)
  have h1 : φ 1 = Real.tanh (u + h) * Real.tanh v - Real.tanh u * Real.tanh (v + h) := by
    simp [φ]
  have h0 : φ 0 = 0 := by simp [φ]
  simpa [h1, h0] using hcmp

private lemma p16_beta_shift {d : ℕ} (hd : 2 ≤ d) {y : Fin d → ℝ} {h : ℝ}
    (hy : 3 / 4 * Real.sqrt d ≤ ∑ j, Real.tanh (y j))
    (hyh : 3 / 4 * Real.sqrt d ≤ ∑ j, Real.tanh (y j + h)) :
    Real.sqrt (∑ i, (p16_beta (fun j => y j + h) i - p16_beta y i) ^ 2) ≤
      32 / 3 * |h| * Real.sqrt (∑ i, (y i - am_y0 d) ^ 2) := by
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.2 hdpos
  have hsd2 : Real.sqrt d ^ 2 = (d : ℝ) := Real.sq_sqrt hdpos.le
  set T0 := 3 / 4 * Real.sqrt d with hT0def
  have hT0 : 0 < T0 := by positivity
  set Ty := ∑ j, Real.tanh (y j) with hTydef
  set Tyh := ∑ j, Real.tanh (y j + h) with hTyhdef
  have hTy : 0 < Ty := lt_of_lt_of_le hT0 hy
  have hTyh : 0 < Tyh := lt_of_lt_of_le hT0 hyh
  have hpt : ∀ i, |p16_beta (fun j => y j + h) i - p16_beta y i| ≤
      3 * |h| / T0 ^ 2 * ((d : ℝ) * |y i - am_y0 d| + ∑ j, |y j - am_y0 d|) := by
    intro i
    have heq : p16_beta (fun j => y j + h) i - p16_beta y i =
        (∑ j, (Real.tanh (y i + h) * Real.tanh (y j) - Real.tanh (y i) * Real.tanh (y j + h))) /
          (Tyh * Ty) := by
      unfold p16_beta
      rw [sum_sub_distrib, ← mul_sum, ← mul_sum, ← hTydef, ← hTyhdef]
      field_simp [hTy.ne', hTyh.ne']
    rw [heq, abs_div, abs_of_pos (mul_pos hTyh hTy)]
    have hnum : |∑ j, (Real.tanh (y i + h) * Real.tanh (y j) -
        Real.tanh (y i) * Real.tanh (y j + h))| ≤
        3 * |h| * ((d : ℝ) * |y i - am_y0 d| + ∑ j, |y j - am_y0 d|) := by
      calc _ ≤ ∑ j, |Real.tanh (y i + h) * Real.tanh (y j) -
              Real.tanh (y i) * Real.tanh (y j + h)| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ j, 3 * |h| * |y i - y j| := sum_le_sum fun j _ => p16_tanh_cross_diff (y i) (y j) h
        _ = 3 * |h| * ∑ j, |y i - y j| := (mul_sum _ _ _).symm
        _ ≤ 3 * |h| * ∑ j, (|y i - am_y0 d| + |y j - am_y0 d|) := by
            refine mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => ?_) (by positivity)
            have : y i - y j = (y i - am_y0 d) - (y j - am_y0 d) := by ring
            rw [this]; exact abs_sub _ _
        _ = 3 * |h| * ((d : ℝ) * |y i - am_y0 d| + ∑ j, |y j - am_y0 d|) := by
            rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hden : T0 ^ 2 ≤ Tyh * Ty := by rw [sq]; exact mul_le_mul hyh hy hT0.le hTyh.le
    rw [div_mul_eq_mul_div]
    exact div_le_div₀ (by positivity) hnum (sq_pos_of_pos hT0) hden
  set S2 := ∑ i, (y i - am_y0 d) ^ 2
  have hS2 : 0 ≤ S2 := sum_nonneg fun i _ => sq_nonneg _
  have hL1sq : (∑ j, |y j - am_y0 d|) ^ 2 ≤ (d : ℝ) * S2 := by
    simpa [S2, card_univ, sq_abs] using
      sq_sum_le_card_mul_sum_sq (s := univ) (f := fun j => |y j - am_y0 d|)
  have hsumsq : ∑ i, (p16_beta (fun j => y j + h) i - p16_beta y i) ^ 2 ≤
      (32 / 3 * |h|) ^ 2 * S2 := by
    have h1 : ∑ i, (p16_beta (fun j => y j + h) i - p16_beta y i) ^ 2 ≤
        (3 * |h| / T0 ^ 2) ^ 2 *
          ∑ i, (2 * ((d : ℝ) * |y i - am_y0 d|) ^ 2 + 2 * (∑ j, |y j - am_y0 d|) ^ 2) := by
      rw [mul_sum]
      refine sum_le_sum fun i _ => ?_
      rw [← sq_abs (p16_beta (fun j => y j + h) i - p16_beta y i)]
      calc _ ≤ (3 * |h| / T0 ^ 2 * ((d : ℝ) * |y i - am_y0 d| + ∑ j, |y j - am_y0 d|)) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) (hpt i) 2
        _ = (3 * |h| / T0 ^ 2) ^ 2 * ((d : ℝ) * |y i - am_y0 d| + ∑ j, |y j - am_y0 d|) ^ 2 := by ring
        _ ≤ (3 * |h| / T0 ^ 2) ^ 2 *
            (2 * ((d : ℝ) * |y i - am_y0 d|) ^ 2 + 2 * (∑ j, |y j - am_y0 d|) ^ 2) := by
            refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
            nlinarith [sq_nonneg ((d : ℝ) * |y i - am_y0 d| - ∑ j, |y j - am_y0 d|)]
    have h2 : ∑ i, (2 * ((d : ℝ) * |y i - am_y0 d|) ^ 2 + 2 * (∑ j, |y j - am_y0 d|) ^ 2) ≤
        4 * (d : ℝ) ^ 2 * S2 := by
      rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      have ha : ∑ i, ((d : ℝ) * |y i - am_y0 d|) ^ 2 = (d : ℝ) ^ 2 * S2 := by
        simp only [mul_pow, sq_abs, ← mul_sum, S2]
      rw [ha]
      nlinarith
    have h3 : (3 * |h| / T0 ^ 2) ^ 2 * (4 * (d : ℝ) ^ 2 * S2) = (32 / 3 * |h|) ^ 2 * S2 := by
      have hTd : (d : ℝ) / T0 ^ 2 = 16 / 9 := by rw [hT0def, mul_pow, hsd2]; field_simp; ring
      have : (3 * |h| / T0 ^ 2) ^ 2 * (4 * (d : ℝ) ^ 2) = (6 * |h| * ((d : ℝ) / T0 ^ 2)) ^ 2 := by ring
      rw [← mul_assoc, this, hTd]; ring
    calc _ ≤ (3 * |h| / T0 ^ 2) ^ 2 * (4 * (d : ℝ) ^ 2 * S2) :=
          le_trans h1 (mul_le_mul_of_nonneg_left h2 (sq_nonneg _))
      _ = (32 / 3 * |h|) ^ 2 * S2 := h3
  calc Real.sqrt (∑ i, (p16_beta (fun j => y j + h) i - p16_beta y i) ^ 2)
      ≤ Real.sqrt ((32 / 3 * |h|) ^ 2 * S2) := Real.sqrt_le_sqrt hsumsq
    _ = 32 / 3 * |h| * Real.sqrt S2 := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]

private lemma p16_sum_rpow_prob_diff {d : ℕ} (hd : 2 ≤ d) {b : ℝ} (hb : 2 < b)
    {p q : Fin d → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hpM : ∀ i, p i ≤ 2 / (d : ℝ)) (hpsum : ∑ i, p i = 1)
    (hq0 : ∀ i, 0 ≤ q i) (hqM : ∀ i, q i ≤ 2 / (d : ℝ)) (hqsum : ∑ i, q i = 1) :
    (d : ℝ) ^ (b - 1) * |∑ i, (q i ^ b - p i ^ b)| ≤
      (d : ℝ) * b * (b - 1) * (2 : ℝ) ^ (b - 2) *
        (Real.sqrt (∑ i, (p i - 1 / (d : ℝ)) ^ 2) * Real.sqrt (∑ i, (q i - p i) ^ 2) +
          ∑ i, (q i - p i) ^ 2) := by
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hb1 : 0 < b - 1 := by linarith
  have hb0 : 0 < b := by linarith
  have h1d0 : (0 : ℝ) ≤ 1 / (d : ℝ) := by positivity
  have h1dM : 1 / (d : ℝ) ≤ 2 / (d : ℝ) := div_le_div_of_nonneg_right (by norm_num) hdpos.le
  have hex : ∀ i, ∃ ξ : ℝ, min (p i) (q i) ≤ ξ ∧ ξ ≤ max (p i) (q i) ∧
      q i ^ b - p i ^ b = b * ξ ^ (b - 1) * (q i - p i) :=
    fun i => p16_rpow_mvt (by linarith) (hp0 i) (hq0 i)
  choose ξ hξlo hξhi hξeq using hex
  have hsum_zero : ∑ i, b * (1 / (d : ℝ)) ^ (b - 1) * (q i - p i) = 0 := by
    rw [← mul_sum, sum_sub_distrib, hqsum, hpsum, sub_self, mul_zero]
  have hrew : ∑ i, (q i ^ b - p i ^ b) =
      b * ∑ i, (ξ i ^ (b - 1) - (1 / (d : ℝ)) ^ (b - 1)) * (q i - p i) := by
    rw [← sub_zero (∑ i, (q i ^ b - p i ^ b)), ← hsum_zero, ← sum_sub_distrib, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [hξeq i]; ring
  have hξ_bound : ∀ i, |ξ i ^ (b - 1) - (1 / (d : ℝ)) ^ (b - 1)| ≤
      (b - 1) * (2 / (d : ℝ)) ^ (b - 2) * (|p i - 1 / (d : ℝ)| + |q i - p i|) := by
    intro i
    have hξ0 : 0 ≤ ξ i := le_trans (le_min (hp0 i) (hq0 i)) (hξlo i)
    have hξM : ξ i ≤ 2 / (d : ℝ) := le_trans (hξhi i) (max_le (hpM i) (hqM i))
    have hlip := p16_rpow_lip (p := b - 1) (M := 2 / (d : ℝ)) (by linarith) h1d0 h1dM hξ0 hξM
    rw [show b - 1 - 1 = b - 2 by ring] at hlip
    refine le_trans hlip (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have hdist : |ξ i - 1 / (d : ℝ)| ≤ max |p i - 1 / (d : ℝ)| |q i - 1 / (d : ℝ)| := by
      rw [abs_le]
      have h1 : min (p i) (q i) - 1 / (d : ℝ) ≤ ξ i - 1 / (d : ℝ) := by linarith [hξlo i]
      have h2 : ξ i - 1 / (d : ℝ) ≤ max (p i) (q i) - 1 / (d : ℝ) := by linarith [hξhi i]
      constructor
      · rcases min_cases (p i) (q i) with ⟨hm, _⟩ | ⟨hm, _⟩
        · rw [hm] at h1; linarith [neg_abs_le (p i - 1 / (d : ℝ)), le_max_left |p i - 1 / (d : ℝ)| |q i - 1 / (d : ℝ)|]
        · rw [hm] at h1; linarith [neg_abs_le (q i - 1 / (d : ℝ)), le_max_right |p i - 1 / (d : ℝ)| |q i - 1 / (d : ℝ)|]
      · rcases max_cases (p i) (q i) with ⟨hm, _⟩ | ⟨hm, _⟩
        · rw [hm] at h2; linarith [le_abs_self (p i - 1 / (d : ℝ)), le_max_left |p i - 1 / (d : ℝ)| |q i - 1 / (d : ℝ)|]
        · rw [hm] at h2; linarith [le_abs_self (q i - 1 / (d : ℝ)), le_max_right |p i - 1 / (d : ℝ)| |q i - 1 / (d : ℝ)|]
    refine le_trans hdist (max_le (by linarith [abs_nonneg (q i - p i)]) ?_)
    have : q i - 1 / (d : ℝ) = (q i - p i) + (p i - 1 / (d : ℝ)) := by ring
    rw [this]; linarith [abs_add_le (q i - p i) (p i - 1 / (d : ℝ))]
  have hCS : ∑ i, |p i - 1 / (d : ℝ)| * |q i - p i| ≤
      Real.sqrt (∑ i, (p i - 1 / (d : ℝ)) ^ 2) * Real.sqrt (∑ i, (q i - p i) ^ 2) := by
    have h1 := sum_mul_sq_le_sq_mul_sq univ (fun i => |p i - 1 / (d : ℝ)|) (fun i => |q i - p i|)
    simp only [sq_abs] at h1
    rw [← Real.sqrt_mul (sum_nonneg fun i _ => sq_nonneg _),
      ← Real.sqrt_sq (sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))]
    exact Real.sqrt_le_sqrt h1
  have hsum_le : |∑ i, (q i ^ b - p i ^ b)| ≤
      b * (b - 1) * (2 / (d : ℝ)) ^ (b - 2) *
        (Real.sqrt (∑ i, (p i - 1 / (d : ℝ)) ^ 2) * Real.sqrt (∑ i, (q i - p i) ^ 2) +
          ∑ i, (q i - p i) ^ 2) := by
    rw [hrew, abs_mul, abs_of_pos hb0]
    calc b * |∑ i, (ξ i ^ (b - 1) - (1 / (d : ℝ)) ^ (b - 1)) * (q i - p i)|
        ≤ b * ∑ i, |(ξ i ^ (b - 1) - (1 / (d : ℝ)) ^ (b - 1)) * (q i - p i)| :=
          mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) hb0.le
      _ ≤ b * ∑ i, ((b - 1) * (2 / (d : ℝ)) ^ (b - 2) *
            (|p i - 1 / (d : ℝ)| + |q i - p i|)) * |q i - p i| := by
          refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ?_) hb0.le
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (hξ_bound i) (abs_nonneg _)
      _ = b * (b - 1) * (2 / (d : ℝ)) ^ (b - 2) *
            (∑ i, |p i - 1 / (d : ℝ)| * |q i - p i| + ∑ i, (q i - p i) ^ 2) := by
          rw [← sum_add_distrib, mul_sum, mul_sum]
          refine sum_congr rfl fun i _ => ?_
          rw [← sq_abs (q i - p i)]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add hCS le_rfl) (by positivity)
  have hfac : (d : ℝ) ^ (b - 1) * (b * (b - 1) * (2 / (d : ℝ)) ^ (b - 2)) =
      (d : ℝ) * b * (b - 1) * (2 : ℝ) ^ (b - 2) := by
    rw [Real.div_rpow (by norm_num) hdpos.le]
    have hdb : (d : ℝ) ^ (b - 1) / (d : ℝ) ^ (b - 2) = (d : ℝ) := by
      rw [← Real.rpow_sub hdpos, show b - 1 - (b - 2) = 1 by ring, Real.rpow_one]
    have : (d : ℝ) ^ (b - 1) * (b * (b - 1) * ((2 : ℝ) ^ (b - 2) / (d : ℝ) ^ (b - 2))) =
        ((d : ℝ) ^ (b - 1) / (d : ℝ) ^ (b - 2)) * b * (b - 1) * (2 : ℝ) ^ (b - 2) := by ring
    rw [this, hdb]
  calc (d : ℝ) ^ (b - 1) * |∑ i, (q i ^ b - p i ^ b)|
      ≤ (d : ℝ) ^ (b - 1) * (b * (b - 1) * (2 / (d : ℝ)) ^ (b - 2) * _) :=
        mul_le_mul_of_nonneg_left hsum_le (Real.rpow_nonneg hdpos.le _)
    _ = (d : ℝ) * b * (b - 1) * (2 : ℝ) ^ (b - 2) * _ := by rw [← mul_assoc, hfac]

/-! ### Section 4: Log-MGF lower bound (Estimate E) and small-`D` displacement bound -/

private lemma p16_mgf_lb {d : ℕ} {B C₃ K₁ K m : ℝ} {β x : Fin d → ℝ}
    (hB0 : 1 / 2 ≤ B) (hB1 : B ≤ 1) (hβ0 : ∀ i, 0 ≤ β i) (hβ1 : ∑ i, β i = 1)
    (hx0 : ∀ i, 0 ≤ x i) (hxm : ∀ i, x i ≤ m) (hK₁ : 0 < K₁) (hK₁C : 12 * C₃ ≤ K₁)
    (hK₁m : K₁ * m ≤ 1 / 4) (hKK₁ : K₁ ≤ K) :
    let M := ∑ i, β i * x i
    let V := ∑ i, β i * (x i - M) ^ 2
    Real.exp (K * (B * M + C₃ * V)) ≤ 1 + ∑ i, (B * β i) * psiK K (x i) := by
  intro M V
  have hK : 0 < K := lt_of_lt_of_le hK₁ hKK₁
  have hM0 : 0 ≤ M := sum_nonneg fun i _ => mul_nonneg (hβ0 i) (hx0 i)
  have hm0 : 0 ≤ m := by
    by_cases hne : Nonempty (Fin d)
    · obtain ⟨i⟩ := hne; exact le_trans (hx0 i) (hxm i)
    · have : IsEmpty (Fin d) := not_nonempty_iff.1 hne
      have : ∑ i : Fin d, β i = 0 := by simp
      linarith
  have hMm : M ≤ m := calc
    M = ∑ i, β i * x i := rfl
    _ ≤ ∑ i, β i * m := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hxm i) (hβ0 i)
    _ = (∑ i, β i) * m := (sum_mul _ _ _).symm
    _ = m := by rw [hβ1, one_mul]
  have hV0 : 0 ≤ V := sum_nonneg fun i _ => mul_nonneg (hβ0 i) (sq_nonneg _)
  set μ := B * M with hμdef
  have hμ0 : 0 ≤ μ := by linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ B) hM0]
  have hμm : μ ≤ m := by nlinarith
  let w : Option (Fin d) → ℝ := fun o => match o with | none => 1 - B | some i => B * β i
  let X : Option (Fin d) → ℝ := fun o => match o with | none => 0 | some i => x i
  have hw0 : ∀ o ∈ (univ : Finset (Option (Fin d))), 0 ≤ w o := by
    intro o _; cases o with
    | none => simp only [w]; linarith
    | some i => exact mul_nonneg (by linarith) (hβ0 i)
  have hw1 : ∑ o : Option (Fin d), w o = 1 := by
    rw [Fintype.sum_option]; simp only [w, ← mul_sum, hβ1, mul_one]; ring
  have hmean : ∑ o : Option (Fin d), w o * (X o - μ) = 0 := by
    rw [Fintype.sum_option]
    simp only [w, X, zero_sub, mul_neg]
    have h1 : ∑ i, B * β i * (x i - μ) = B * M - B * μ := by
      have : ∀ i, B * β i * (x i - μ) = B * (β i * x i) - (B * μ) * β i := fun i => by ring
      simp only [this, sum_sub_distrib, ← mul_sum, hβ1, mul_one]; rfl
    rw [h1, hμdef]; ring
  set v := ∑ o : Option (Fin d), w o * (X o - μ) ^ 2 with hvdef
  have hv_ge : B * V ≤ v := by
    rw [hvdef, Fintype.sum_option]
    simp only [w, X, zero_sub, neg_sq]
    have hzero : ∑ i, β i * (x i - M) = 0 := by
      have : ∀ i, β i * (x i - M) = β i * x i - β i * M := fun i => by ring
      simp only [this, sum_sub_distrib, ← sum_mul, hβ1, one_mul]; exact sub_self M
    have hsplit : ∑ i, B * β i * (x i - μ) ^ 2 = B * V + B * (M - μ) ^ 2 := by
      have : ∀ i, B * β i * (x i - μ) ^ 2 =
          B * (β i * (x i - M) ^ 2) + 2 * B * (M - μ) * (β i * (x i - M)) +
          B * (M - μ) ^ 2 * β i := fun i => by ring
      simp only [this, sum_add_distrib, ← mul_sum, hzero, hβ1, mul_zero, add_zero, mul_one]
      rfl
    rw [hsplit]
    nlinarith [sq_nonneg μ, sq_nonneg (M - μ)]
  have hXbound : ∀ o : Option (Fin d), |X o - μ| ≤ m := by
    intro o; cases o with
    | none => simp only [X, zero_sub, abs_neg, abs_of_nonneg hμ0]; exact hμm
    | some i =>
      simp only [X]; rw [abs_le]
      constructor <;> linarith [hx0 i, hxm i]
  have hv_le : v ≤ m ^ 2 := by
    calc v = ∑ o, w o * (X o - μ) ^ 2 := rfl
      _ ≤ ∑ o, w o * m ^ 2 := sum_le_sum fun o _ =>
          mul_le_mul_of_nonneg_left
            (by rw [← sq_abs (X o - μ)]; exact pow_le_pow_left₀ (abs_nonneg _) (hXbound o) 2)
            (hw0 o (mem_univ o))
      _ = (∑ o, w o) * m ^ 2 := (sum_mul _ _ _).symm
      _ = m ^ 2 := by rw [hw1, one_mul]
  have hstep1 : 1 + K₁ ^ 2 * v / 3 ≤ ∑ o : Option (Fin d), w o * Real.exp (K₁ * (X o - μ)) := by
    have hpt : ∀ o : Option (Fin d),
        1 + K₁ * (X o - μ) + (K₁ * (X o - μ)) ^ 2 / 3 ≤ Real.exp (K₁ * (X o - μ)) := by
      intro o
      refine p16_exp_ge_quad ?_
      have h1 := (abs_le.1 (hXbound o)).1
      nlinarith
    have hsum := sum_le_sum fun o (_ : o ∈ univ) =>
      mul_le_mul_of_nonneg_left (hpt o) (hw0 o (mem_univ o))
    have hL : ∑ o : Option (Fin d), w o * (1 + K₁ * (X o - μ) + (K₁ * (X o - μ)) ^ 2 / 3) =
        1 + K₁ ^ 2 * v / 3 := by
      have : ∀ o, w o * (1 + K₁ * (X o - μ) + (K₁ * (X o - μ)) ^ 2 / 3) =
          w o + K₁ * (w o * (X o - μ)) + (K₁ ^ 2 / 3) * (w o * (X o - μ) ^ 2) := fun o => by ring
      simp only [this, sum_add_distrib, ← mul_sum, hw1, hmean, ← hvdef]
      ring
    linarith
  have hu0 : 0 ≤ K₁ ^ 2 * v / 3 := by
    have : 0 ≤ v := le_trans (mul_nonneg (by linarith) hV0) hv_ge
    positivity
  have hu1 : K₁ ^ 2 * v / 3 ≤ 1 := by
    have h1 : (K₁ * m) ^ 2 ≤ (1 / 4) ^ 2 := pow_le_pow_left₀ (mul_nonneg hK₁.le hm0) hK₁m 2
    have h2 : K₁ ^ 2 * v ≤ (K₁ * m) ^ 2 := by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_left hv_le (sq_nonneg K₁)
    linarith
  have hK1_exp : Real.exp (K₁ * (B * M + C₃ * V)) ≤
      ∑ o : Option (Fin d), w o * Real.exp (K₁ * X o) := by
    have h1 : Real.exp (K₁ ^ 2 * v / 6) ≤ 1 + K₁ ^ 2 * v / 3 := by
      have := p16_exp_half_le_one_add hu0 hu1
      rwa [show K₁ ^ 2 * v / 3 / 2 = K₁ ^ 2 * v / 6 by ring] at this
    have h2 : Real.exp (K₁ ^ 2 * v / 6) ≤
        Real.exp (-(K₁ * μ)) * ∑ o : Option (Fin d), w o * Real.exp (K₁ * X o) := by
      refine le_trans h1 (le_trans hstep1 (le_of_eq ?_))
      rw [mul_sum]
      refine sum_congr rfl fun o _ => ?_
      rw [show K₁ * (X o - μ) = -(K₁ * μ) + K₁ * X o by ring, Real.exp_add]; ring
    have h3 : Real.exp (K₁ * μ + K₁ ^ 2 * v / 6) ≤
        ∑ o : Option (Fin d), w o * Real.exp (K₁ * X o) := by
      rw [Real.exp_add]
      calc Real.exp (K₁ * μ) * Real.exp (K₁ ^ 2 * v / 6)
          ≤ Real.exp (K₁ * μ) *
              (Real.exp (-(K₁ * μ)) * ∑ o, w o * Real.exp (K₁ * X o)) :=
            mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
        _ = ∑ o, w o * Real.exp (K₁ * X o) := by
            rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    have h4 : K₁ * (B * M + C₃ * V) ≤ K₁ * μ + K₁ ^ 2 * v / 6 := by
      rw [hμdef]
      have hV2 : V / 2 ≤ v := by nlinarith only [hB0, hV0, hv_ge]
      have h12 : 12 * C₃ * V ≤ K₁ * V := mul_le_mul_of_nonneg_right hK₁C hV0
      have hKV : K₁ * (12 * C₃ * V) ≤ K₁ * (K₁ * V) := mul_le_mul_of_nonneg_left h12 hK₁.le
      have hKv : K₁ ^ 2 * (V / 2) ≤ K₁ ^ 2 * v := mul_le_mul_of_nonneg_left hV2 (sq_nonneg K₁)
      linarith only [hKV, hKv, show K₁ * (12 * C₃ * V) = 12 * (K₁ * (C₃ * V)) by ring,
        show K₁ * (K₁ * V) = 2 * (K₁ ^ 2 * (V / 2)) by ring,
        show K₁ * (B * M + C₃ * V) = K₁ * (B * M) + K₁ * (C₃ * V) by ring]
    exact le_trans (Real.exp_le_exp.2 h4) h3
  have hp : 1 ≤ K / K₁ := by rw [le_div_iff₀ hK₁, one_mul]; exact hKK₁
  have hpm := Real.rpow_arith_mean_le_arith_mean_rpow univ w (fun o => Real.exp (K₁ * X o))
    hw0 hw1 (fun o _ => (Real.exp_pos _).le) hp
  have hL : (Real.exp (K₁ * (B * M + C₃ * V))) ^ (K / K₁) = Real.exp (K * (B * M + C₃ * V)) := by
    rw [← Real.exp_mul]; congr 1; field_simp
  have hR : ∑ o : Option (Fin d), w o * (Real.exp (K₁ * X o)) ^ (K / K₁) =
      1 + ∑ i, (B * β i) * psiK K (x i) := by
    have he : ∀ o : Option (Fin d), (Real.exp (K₁ * X o)) ^ (K / K₁) = Real.exp (K * X o) := by
      intro o; rw [← Real.exp_mul]; congr 1; field_simp
    simp only [he, Fintype.sum_option, w, X, mul_zero, Real.exp_zero, mul_one, psiK]
    have hsub : ∑ i, B * β i * (Real.exp (K * x i) - 1) =
        (∑ i, B * β i * Real.exp (K * x i)) - B := by
      have : ∀ i, B * β i * (Real.exp (K * x i) - 1) =
          B * β i * Real.exp (K * x i) - B * β i := fun i => by ring
      simp only [this, sum_sub_distrib, ← mul_sum, hβ1, mul_one]
    linarith
  calc Real.exp (K * (B * M + C₃ * V))
      = (Real.exp (K₁ * (B * M + C₃ * V))) ^ (K / K₁) := hL.symm
    _ ≤ (∑ o : Option (Fin d), w o * Real.exp (K₁ * X o)) ^ (K / K₁) :=
        Real.rpow_le_rpow (Real.exp_pos _).le hK1_exp (by positivity)
    _ ≤ ∑ o : Option (Fin d), w o * (Real.exp (K₁ * X o)) ^ (K / K₁) := hpm
    _ = 1 + ∑ i, (B * β i) * psiK K (x i) := hR

/-- Pointwise derivative bound along `y_t = y + t(s x)` in the small-`D` regime. -/
private lemma p16_small_D_seg_point {d : ℕ} (hd : 2 ≤ d) {b c₀ γ₀ lam s m : ℝ}
    (hb2 : 2 < b) (hc₀ : 0 < c₀) (hγ0 : 0 < γ₀) (hγ_sd : γ₀ ≤ 1 / (8 * Real.sqrt d))
    (hl0 : 0 ≤ lam) (hl : lam ≤ lamc d) (hs2 : s ^ 2 = 1) (hm0 : 0 ≤ m) (hm_γ : m ≤ γ₀) (hm_one : m ≤ 1)
    (hdef : ∀ u : Fin d → ℝ, (∀ i, 0 ≤ u i ∧ u i ≤ am_A0 d) →
      (d : ℝ) ^ (b - 1) * ∑ i, p16_a lam u i ^ b ≤ 1 - c₀ * p16_D d lam u)
    {y x : Fin d → ℝ} (hy : ∀ i, 0 ≤ y i ∧ y i ≤ am_A0 d)
    (hy_near : ∀ i, |y i - am_y0 d| ≤ γ₀)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ m) (hys : ∀ i, 0 ≤ y i + s * x i ∧ y i + s * x i ≤ am_A0 d)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    let D := p16_D d lam y
    let M := ∑ i, p16_beta y i * x i
    let V := ∑ i, p16_beta y i * (x i - M) ^ 2
    let Lβ := 4 / (3 * Real.sqrt d) + 16 / 9
    let Cβ := max (Lβ * Real.sqrt (2 * d)) (32 / 3)
    let CB := (d : ℝ) * b * (b - 1) * (2 : ℝ) ^ (b - 2) * (Lβ * Cβ + 2 * Cβ ^ 2)
    |-(∑ i, p16_a lam (fun j => y j + t * (s * x j)) i * (s * x i))| ≤
      p16_B d b y * M + CB * M * (Real.sqrt (D * V) + V + m * D) +
        Cβ * (Real.sqrt V + m * Real.sqrt D) * (Real.sqrt (2 * d) * Real.sqrt V) -
          (c₀ / (2 * b)) * M * p16_D d lam (fun j => y j + t * (s * x j)) := by
  intro D M V Lβ Cβ CB
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < d := by linarith
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.2 hdpos
  have h84 : 2 * γ₀ ≤ 1 / (4 * Real.sqrt d) := by
    have h1 : 2 * (1 / (8 * Real.sqrt d)) = 1 / (4 * Real.sqrt d) := by field_simp; ring
    linarith only [hγ_sd, h1]
  have hsabs : |s| = 1 := by rw [← Real.sqrt_sq_eq_abs, hs2, Real.sqrt_one]
  have hD0 : 0 ≤ D := by
    change 0 ≤ (∑ i, (y i - am_y0 d) ^ 2) + (1 - lam / lamc d)
    have h1 : 0 ≤ 1 - lam / lamc d := by rw [sub_nonneg, div_le_one (lamc_pos hd)]; exact hl
    exact add_nonneg (sum_nonneg fun i _ => sq_nonneg _) h1
  have hsum_y_le_D : ∑ i, (y i - am_y0 d) ^ 2 ≤ D := by
    change ∑ i, (y i - am_y0 d) ^ 2 ≤ (∑ i, (y i - am_y0 d) ^ 2) + (1 - lam / lamc d)
    have : 0 ≤ 1 - lam / lamc d := by rw [sub_nonneg, div_le_one (lamc_pos hd)]; exact hl
    linarith only [this]
  have hy_nbhd : ∀ i, |y i - am_y0 d| ≤ 1 / (4 * Real.sqrt d) := fun i => by
    linarith only [hy_near i, hγ0, h84]
  obtain ⟨_, hyT, hyβ, hyβsum, hyW, hyB⟩ := p16_beta_bounds hd (by linarith : 1 ≤ b) hy_nbhd
  have hM0 : 0 ≤ M := sum_nonneg fun i _ => mul_nonneg (le_trans (by positivity) (hyβ i).1) (hx i).1
  have hV0 : 0 ≤ V := sum_nonneg fun i _ => mul_nonneg (le_trans (by positivity) (hyβ i).1) (sq_nonneg _)
  have hMm : M ≤ m := by
    calc M ≤ ∑ i, p16_beta y i * m :=
          sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hx i).2 (le_trans (by positivity) (hyβ i).1)
      _ = (∑ i, p16_beta y i) * m := (sum_mul _ _ _).symm
      _ = m := by rw [hyβsum, one_mul]
  have hxM_l2 : Real.sqrt (∑ i, (x i - M) ^ 2) ≤ Real.sqrt (2 * d) * Real.sqrt V := by
    have h1 : ∑ i, (x i - M) ^ 2 ≤ 2 * (d : ℝ) * V := by
      change ∑ i, (x i - M) ^ 2 ≤ 2 * (d : ℝ) * ∑ i, p16_beta y i * (x i - M) ^ 2
      rw [mul_sum]
      refine sum_le_sum fun i _ => ?_
      have hb1 : 1 ≤ 2 * (d : ℝ) * p16_beta y i := by
        have h := mul_le_mul_of_nonneg_left (hyβ i).1 (by positivity : (0 : ℝ) ≤ 2 * d)
        have e : 2 * (d : ℝ) * (1 / (2 * (d : ℝ))) = 1 := by field_simp
        linarith only [h, e]
      have hsq : 0 ≤ (x i - M) ^ 2 := sq_nonneg _
      have := mul_le_mul_of_nonneg_right hb1 hsq
      linarith only [this, show 2 * (d : ℝ) * p16_beta y i * (x i - M) ^ 2 =
        2 * (d : ℝ) * (p16_beta y i * (x i - M) ^ 2) by ring]
    rw [← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt h1
  have hLβpos : 0 < Lβ := by positivity
  have hCβpos : 0 < Cβ := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have hKBpos : 0 < (d : ℝ) * b * (b - 1) * (2 : ℝ) ^ (b - 2) := by
    have : 0 < b - 1 := by linarith
    positivity
  have hβ_unif : Real.sqrt (∑ i, (p16_beta y i - 1 / (d : ℝ)) ^ 2) ≤ Lβ * Real.sqrt D := by
    have hy0_nbhd : ∀ i : Fin d, |am_y0 d - am_y0 d| ≤ 1 / (4 * Real.sqrt d) := fun _ => by
      simp only [sub_self, abs_zero]; positivity
    obtain ⟨_, hy0T, -, -, -, -⟩ := p16_beta_bounds hd (by linarith : 1 ≤ b) hy0_nbhd
    have hβ_const : ∀ i : Fin d, p16_beta (fun _ => am_y0 d) i = 1 / (d : ℝ) := fun i => by
      unfold p16_beta
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, p16_tanh_y0 hd]
      have hne : (1 / Real.sqrt d : ℝ) ≠ 0 := by positivity
      field_simp
    have hlip := p16_beta_lip hd hyT hy0T
    simp only [hβ_const] at hlip
    exact le_trans hlip (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsum_y_le_D) hLβpos.le)
  set yt : Fin d → ℝ := fun j => y j + t * (s * x j) with hytdef
  have hyt_box : ∀ i, 0 ≤ yt i ∧ yt i ≤ am_A0 d := fun i => by
    have heq : yt i = (1 - t) * y i + t * (y i + s * x i) := by simp only [hytdef]; ring
    rw [heq]
    exact ⟨by nlinarith only [ht0, ht1, (hy i).1, (hys i).1],
      by nlinarith only [ht0, ht1, (hy i).2, (hys i).2]⟩
  have hyt_nbhd : ∀ i, |yt i - am_y0 d| ≤ 1 / (4 * Real.sqrt d) := fun i => by
    have h1 : yt i - am_y0 d = (y i - am_y0 d) + t * (s * x i) := by simp only [hytdef]; ring
    rw [h1]
    have h2 : |t * (s * x i)| ≤ γ₀ := by
      rw [abs_mul, abs_mul, abs_of_nonneg ht0, hsabs, abs_of_nonneg (hx i).1, one_mul]
      nlinarith only [ht0, ht1, (hx i).1, (hx i).2, hm_γ]
    calc |(y i - am_y0 d) + t * (s * x i)| ≤ |y i - am_y0 d| + |t * (s * x i)| := abs_add_le _ _
      _ ≤ γ₀ + γ₀ := add_le_add (hy_near i) h2
      _ ≤ 1 / (4 * Real.sqrt d) := by linarith only [h84]
  obtain ⟨_, hytT, hytβ, hytβsum, hytW, hytB⟩ := p16_beta_bounds hd (by linarith : 1 ≤ b) hyt_nbhd
  set z : Fin d → ℝ := fun j => y j + t * s * M with hzdef
  have hz_nbhd : ∀ i, |z i - am_y0 d| ≤ 1 / (4 * Real.sqrt d) := fun i => by
    have h1 : z i - am_y0 d = (y i - am_y0 d) + t * s * M := by simp only [hzdef]; ring
    rw [h1]
    have h2 : |t * s * M| ≤ γ₀ := by
      rw [abs_mul, abs_mul, abs_of_nonneg ht0, hsabs, abs_of_nonneg hM0, mul_one]
      nlinarith only [ht0, ht1, hM0, hMm, hm_γ]
    calc |(y i - am_y0 d) + t * s * M| ≤ |y i - am_y0 d| + |t * s * M| := abs_add_le _ _
      _ ≤ γ₀ + γ₀ := add_le_add (hy_near i) h2
      _ ≤ 1 / (4 * Real.sqrt d) := by linarith only [h84]
  obtain ⟨_, hzT, -, -, -, -⟩ := p16_beta_bounds hd (by linarith : 1 ≤ b) hz_nbhd
  -- Estimate C
  have hEstC : Real.sqrt (∑ i, (p16_beta yt i - p16_beta y i) ^ 2) ≤
      Cβ * (Real.sqrt V + m * Real.sqrt D) := by
    have htri : Real.sqrt (∑ i, (p16_beta yt i - p16_beta y i) ^ 2) ≤
        Real.sqrt (∑ i, (p16_beta yt i - p16_beta z i) ^ 2) +
          Real.sqrt (∑ i, (p16_beta z i - p16_beta y i) ^ 2) := by
      have heq : ∑ i, (p16_beta yt i - p16_beta y i) ^ 2 =
          ∑ i, ((p16_beta yt i - p16_beta z i) + (p16_beta z i - p16_beta y i)) ^ 2 :=
        sum_congr rfl fun i _ => by ring
      rw [heq]; exact p16_l2_add _ _
    have hp1 : Real.sqrt (∑ i, (p16_beta yt i - p16_beta z i) ^ 2) ≤
        Lβ * Real.sqrt (2 * d) * Real.sqrt V := by
      have hlip := p16_beta_lip hd hytT hzT
      have hdiff : ∑ i, (yt i - z i) ^ 2 ≤ ∑ i, (x i - M) ^ 2 := by
        refine sum_le_sum fun i _ => ?_
        have e : (yt i - z i) ^ 2 = t ^ 2 * s ^ 2 * (x i - M) ^ 2 := by
          simp only [hytdef, hzdef]; ring
        have ht2 : t ^ 2 ≤ 1 := by nlinarith only [ht0, ht1]
        rw [e, hs2, mul_one]
        nlinarith only [ht2, sq_nonneg (x i - M)]
      calc Real.sqrt (∑ i, (p16_beta yt i - p16_beta z i) ^ 2)
          ≤ Lβ * Real.sqrt (∑ i, (yt i - z i) ^ 2) := hlip
        _ ≤ Lβ * Real.sqrt (∑ i, (x i - M) ^ 2) :=
            mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hdiff) hLβpos.le
        _ ≤ Lβ * (Real.sqrt (2 * d) * Real.sqrt V) :=
            mul_le_mul_of_nonneg_left hxM_l2 hLβpos.le
        _ = Lβ * Real.sqrt (2 * d) * Real.sqrt V := by ring
    have hp2 : Real.sqrt (∑ i, (p16_beta z i - p16_beta y i) ^ 2) ≤
        32 / 3 * m * Real.sqrt D := by
      have hsh := p16_beta_shift hd (h := t * s * M) hyT hzT
      have habs : |t * s * M| ≤ m := by
        rw [abs_mul, abs_mul, abs_of_nonneg ht0, hsabs, abs_of_nonneg hM0, mul_one]
        nlinarith only [ht0, ht1, hM0, hMm]
      calc Real.sqrt (∑ i, (p16_beta z i - p16_beta y i) ^ 2)
          ≤ 32 / 3 * |t * s * M| * Real.sqrt (∑ i, (y i - am_y0 d) ^ 2) := hsh
        _ ≤ 32 / 3 * m * Real.sqrt D :=
            mul_le_mul (mul_le_mul_of_nonneg_left habs (by positivity))
              (Real.sqrt_le_sqrt hsum_y_le_D) (Real.sqrt_nonneg _) (by positivity)
    have h1 := mul_le_mul_of_nonneg_right (le_max_left (Lβ * Real.sqrt (2 * d)) (32 / 3))
      (Real.sqrt_nonneg V)
    have h2 := mul_le_mul_of_nonneg_right (le_max_right (Lβ * Real.sqrt (2 * d)) (32 / 3))
      (mul_nonneg hm0 (Real.sqrt_nonneg D))
    linarith only [htri, hp1, hp2, h1, h2,
      show Cβ * (Real.sqrt V + m * Real.sqrt D) = Cβ * Real.sqrt V + Cβ * (m * Real.sqrt D) by ring]
  -- Estimate D
  have hEstD : |p16_B d b yt - p16_B d b y| ≤ CB * (Real.sqrt (D * V) + V + m * D) := by
    have hB_lip : |p16_B d b yt - p16_B d b y| ≤
        (d : ℝ) ^ (b - 1) * |∑ i, (p16_beta yt i ^ b - p16_beta y i ^ b)| := by
      unfold p16_B
      have h1 := p16_rpow_neg_inv_lip (by linarith : 1 ≤ b) hytW hyW
      have h2 : (d : ℝ) ^ (b - 1) * ∑ i, p16_beta yt i ^ b -
          (d : ℝ) ^ (b - 1) * ∑ i, p16_beta y i ^ b =
          (d : ℝ) ^ (b - 1) * ∑ i, (p16_beta yt i ^ b - p16_beta y i ^ b) := by
        rw [← mul_sub, sum_sub_distrib]
      rw [h2, abs_mul, abs_of_nonneg (Real.rpow_nonneg hdpos.le _)] at h1
      exact h1
    have hpow_diff := p16_sum_rpow_prob_diff hd hb2
      (fun i => le_trans (by positivity) (hyβ i).1) (fun i => (hyβ i).2) hyβsum
      (fun i => le_trans (by positivity) (hytβ i).1) (fun i => (hytβ i).2) hytβsum
    set Δβ := Real.sqrt (∑ i, (p16_beta yt i - p16_beta y i) ^ 2)
    have hΔβ0 : 0 ≤ Δβ := Real.sqrt_nonneg _
    have hΔβsq : ∑ i, (p16_beta yt i - p16_beta y i) ^ 2 = Δβ ^ 2 :=
      (Real.sq_sqrt (sum_nonneg fun i _ => sq_nonneg _)).symm
    have hterm1 : Real.sqrt (∑ i, (p16_beta y i - 1 / (d : ℝ)) ^ 2) * Δβ ≤
        Lβ * Cβ * (Real.sqrt (D * V) + m * D) := by
      calc _ ≤ (Lβ * Real.sqrt D) * (Cβ * (Real.sqrt V + m * Real.sqrt D)) :=
            mul_le_mul hβ_unif hEstC hΔβ0 (by positivity)
        _ = Lβ * Cβ * (Real.sqrt D * Real.sqrt V + m * (Real.sqrt D ^ 2)) := by ring
        _ = Lβ * Cβ * (Real.sqrt (D * V) + m * D) := by
            rw [← Real.sqrt_mul hD0, Real.sq_sqrt hD0]
    have hterm2 : Δβ ^ 2 ≤ 2 * Cβ ^ 2 * (V + m * D) := by
      have h1 : Δβ ^ 2 ≤ (Cβ * (Real.sqrt V + m * Real.sqrt D)) ^ 2 :=
        pow_le_pow_left₀ hΔβ0 hEstC 2
      have h2 : (Real.sqrt V + m * Real.sqrt D) ^ 2 ≤ 2 * V + 2 * (m ^ 2 * D) := by
        have h := sq_nonneg (Real.sqrt V - m * Real.sqrt D)
        have hid : (Real.sqrt V + m * Real.sqrt D) ^ 2 + (Real.sqrt V - m * Real.sqrt D) ^ 2 =
            2 * Real.sqrt V ^ 2 + 2 * (m * Real.sqrt D) ^ 2 := by ring
        have h3 : (Real.sqrt V + m * Real.sqrt D) ^ 2 ≤
            2 * Real.sqrt V ^ 2 + 2 * (m * Real.sqrt D) ^ 2 := by linarith only [h, hid]
        rw [Real.sq_sqrt hV0, mul_pow, Real.sq_sqrt hD0] at h3
        exact h3
      have h3 : m ^ 2 * D ≤ m * D :=
        mul_le_mul_of_nonneg_right (by nlinarith only [hm0, hm_one]) hD0
      have h4 : (Cβ * (Real.sqrt V + m * Real.sqrt D)) ^ 2 =
          Cβ ^ 2 * (Real.sqrt V + m * Real.sqrt D) ^ 2 := by ring
      calc Δβ ^ 2 ≤ Cβ ^ 2 * (Real.sqrt V + m * Real.sqrt D) ^ 2 := by linarith only [h1, h4]
        _ ≤ Cβ ^ 2 * (2 * V + 2 * (m * D)) := mul_le_mul_of_nonneg_left (by linarith only [h2, h3]) (sq_nonneg Cβ)
        _ = 2 * Cβ ^ 2 * (V + m * D) := by ring
    have hsum_bd : Real.sqrt (∑ i, (p16_beta y i - 1 / (d : ℝ)) ^ 2) * Δβ + Δβ ^ 2 ≤
        (Lβ * Cβ + 2 * Cβ ^ 2) * (Real.sqrt (D * V) + V + m * D) := by
      have hRV0 : 0 ≤ Real.sqrt (D * V) := Real.sqrt_nonneg _
      have hmD0 : 0 ≤ m * D := mul_nonneg hm0 hD0
      have hLC : 0 ≤ Lβ * Cβ := mul_nonneg hLβpos.le hCβpos.le
      have hC2 : 0 ≤ 2 * Cβ ^ 2 := by positivity
      nlinarith only [hterm1, hterm2, hRV0, hV0, hmD0, hLC, hC2]
    calc |p16_B d b yt - p16_B d b y|
        ≤ (d : ℝ) * b * (b - 1) * (2 : ℝ) ^ (b - 2) *
            (Real.sqrt (∑ i, (p16_beta y i - 1 / (d : ℝ)) ^ 2) * Δβ + Δβ ^ 2) := by
          rw [hΔβsq] at hpow_diff; exact le_trans hB_lip hpow_diff
      _ ≤ CB * (Real.sqrt (D * V) + V + m * D) :=
          (mul_le_mul_of_nonneg_left hsum_bd hKBpos.le).trans_eq (by dsimp only [CB]; ring)
  -- Fact 1 at yt
  set St := ∑ i, p16_a lam yt i with hStdef
  have hSt0 : 0 ≤ St := sum_nonneg fun i _ => p16_a_nonneg lam (fun j => (hyt_box j).1) i
  have hTpos : 0 < ∑ j, Real.tanh (yt j) := lt_of_lt_of_le (by positivity) hytT
  have hSt_eq : ∀ i, p16_a lam yt i = St * p16_beta yt i := fun i => by
    have hsum : St = Real.tanh (SCRP.angA lam yt) * ∑ j, Real.tanh (yt j) := by
      rw [hStdef, mul_sum]; rfl
    rw [hsum]; unfold p16_a p16_beta; field_simp [hTpos.ne']
  have hDt0 : 0 ≤ p16_D d lam yt := by
    unfold p16_D
    have h1 : 0 ≤ 1 - lam / lamc d := by rw [sub_nonneg, div_le_one (lamc_pos hd)]; exact hl
    exact add_nonneg (sum_nonneg fun i _ => sq_nonneg _) h1
  have hpow_yt := hdef yt hyt_box
  have hBt_pos : 0 < p16_B d b yt := by linarith only [hytB.1]
  have hSt_div : (St / p16_B d b yt) ^ b ≤ 1 - c₀ * p16_D d lam yt := by
    have heq : (St / p16_B d b yt) ^ b = (d : ℝ) ^ (b - 1) * ∑ i, p16_a lam yt i ^ b := by
      have h1 : ∑ i, p16_a lam yt i ^ b = St ^ b * ∑ i, p16_beta yt i ^ b := by
        rw [mul_sum]
        refine sum_congr rfl fun i _ => ?_
        rw [hSt_eq i, Real.mul_rpow hSt0 (le_trans (by positivity) (hytβ i).1)]
      have hWpos : 0 < (d : ℝ) ^ (b - 1) * ∑ i, p16_beta yt i ^ b := by linarith only [hytW]
      have hBp : (p16_B d b yt) ^ b = ((d : ℝ) ^ (b - 1) * ∑ i, p16_beta yt i ^ b)⁻¹ := by
        unfold p16_B
        rw [← Real.rpow_mul hWpos.le, show -(1 / b) * b = -1 by field_simp, Real.rpow_neg_one]
      rw [Real.div_rpow hSt0 hBt_pos.le, hBp, div_inv_eq_mul, h1]
      ring
    rwa [heq]
  have hcDt_le : c₀ * p16_D d lam yt ≤ 1 := by
    have : 0 ≤ (St / p16_B d b yt) ^ b := Real.rpow_nonneg (div_nonneg hSt0 hBt_pos.le) _
    linarith only [this, hSt_div]
  have hSt_le_B : St ≤ p16_B d b yt - (c₀ / (2 * b)) * p16_D d lam yt := by
    have h1 := p16_rpow_le_one_sub (by linarith only [hb2] : 1 ≤ b) (div_nonneg hSt0 hBt_pos.le)
      (mul_nonneg hc₀.le hDt0) hcDt_le hSt_div
    rw [div_le_iff₀ hBt_pos] at h1
    have h2 : (c₀ / (2 * b)) * p16_D d lam yt ≤ p16_B d b yt * (c₀ * p16_D d lam yt / b) := by
      have hcbD : 0 ≤ c₀ / b * p16_D d lam yt := mul_nonneg (div_nonneg hc₀.le (by linarith only [hb2])) hDt0
      have h := mul_le_mul_of_nonneg_right hytB.1 hcbD
      linarith only [h, show (1 / 2 : ℝ) * (c₀ / b * p16_D d lam yt) = c₀ / (2 * b) * p16_D d lam yt by ring,
        show p16_B d b yt * (c₀ / b * p16_D d lam yt) = p16_B d b yt * (c₀ * p16_D d lam yt / b) by ring]
    linarith only [h1, h2, show (1 - c₀ * p16_D d lam yt / b) * p16_B d b yt =
      p16_B d b yt - p16_B d b yt * (c₀ * p16_D d lam yt / b) by ring]
  have hSt_le_one : St ≤ 1 := by
    have : 0 ≤ c₀ / (2 * b) * p16_D d lam yt := mul_nonneg (by positivity) hDt0
    linarith only [hSt_le_B, hytB.2, this]
  -- Combine derivative magnitude at t
  have hderiv_abs : |-(∑ i, p16_a lam yt i * (s * x i))| = ∑ i, p16_a lam yt i * x i := by
    have h1 : ∑ i, p16_a lam yt i * (s * x i) = s * ∑ i, p16_a lam yt i * x i := by
      rw [mul_sum]; refine sum_congr rfl fun i _ => by ring
    rw [abs_neg, h1, abs_mul, hsabs, one_mul,
      abs_of_nonneg (sum_nonneg fun i _ => mul_nonneg (p16_a_nonneg lam (fun j => (hyt_box j).1) i) (hx i).1)]
  have hsum_split : ∑ i, p16_a lam yt i * x i =
      St * M + St * ∑ i, (p16_beta yt i - p16_beta y i) * (x i - M) := by
    have h1 : ∑ i, p16_a lam yt i * x i = St * ∑ i, p16_beta yt i * x i := by
      rw [mul_sum]; refine sum_congr rfl fun i _ => by rw [hSt_eq i]; ring
    have h2 : ∑ i, p16_beta yt i * x i = M + ∑ i, (p16_beta yt i - p16_beta y i) * (x i - M) := by
      have hzero : ∑ i, (p16_beta yt i - p16_beta y i) * M = 0 := by
        rw [← sum_mul, sum_sub_distrib, hytβsum, hyβsum, sub_self, zero_mul]
      have : ∑ i, (p16_beta yt i - p16_beta y i) * (x i - M) =
          (∑ i, p16_beta yt i * x i) - M - ∑ i, (p16_beta yt i - p16_beta y i) * M := by
        change _ = (∑ i, p16_beta yt i * x i) - (∑ i, p16_beta y i * x i) - _
        rw [← sum_sub_distrib, ← sum_sub_distrib]
        refine sum_congr rfl fun i _ => by ring
      linarith only [this, hzero]
    rw [h1, h2]; ring
  have hrem : St * ∑ i, (p16_beta yt i - p16_beta y i) * (x i - M) ≤
      Cβ * (Real.sqrt V + m * Real.sqrt D) * (Real.sqrt (2 * d) * Real.sqrt V) := by
    have hCS : |∑ i, (p16_beta yt i - p16_beta y i) * (x i - M)| ≤
        Real.sqrt (∑ i, (p16_beta yt i - p16_beta y i) ^ 2) * Real.sqrt (∑ i, (x i - M) ^ 2) := by
      have h1 := sum_mul_sq_le_sq_mul_sq univ (fun i => p16_beta yt i - p16_beta y i) (fun i => x i - M)
      rw [← Real.sqrt_mul (sum_nonneg fun i _ => sq_nonneg _), ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt h1
    calc St * ∑ i, (p16_beta yt i - p16_beta y i) * (x i - M)
        ≤ St * |∑ i, (p16_beta yt i - p16_beta y i) * (x i - M)| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) hSt0
      _ ≤ 1 * |∑ i, (p16_beta yt i - p16_beta y i) * (x i - M)| :=
          mul_le_mul_of_nonneg_right hSt_le_one (abs_nonneg _)
      _ ≤ Real.sqrt (∑ i, (p16_beta yt i - p16_beta y i) ^ 2) * Real.sqrt (∑ i, (x i - M) ^ 2) := by
          rwa [one_mul]
      _ ≤ (Cβ * (Real.sqrt V + m * Real.sqrt D)) * (Real.sqrt (2 * d) * Real.sqrt V) :=
          mul_le_mul hEstC hxM_l2 (Real.sqrt_nonneg _) (by positivity)
  have hmain : St * M ≤ p16_B d b y * M - (c₀ / (2 * b)) * M * p16_D d lam yt +
      CB * M * (Real.sqrt (D * V) + V + m * D) := by
    have h1 := mul_le_mul_of_nonneg_right hSt_le_B hM0
    have h2 : p16_B d b yt ≤ p16_B d b y + CB * (Real.sqrt (D * V) + V + m * D) := by
      linarith only [(abs_le.1 hEstD).2]
    have h3 := mul_le_mul_of_nonneg_right h2 hM0
    linarith only [h1, h3,
      show (p16_B d b yt - c₀ / (2 * b) * p16_D d lam yt) * M =
        p16_B d b yt * M - c₀ / (2 * b) * M * p16_D d lam yt by ring,
      show (p16_B d b y + CB * (Real.sqrt (D * V) + V + m * D)) * M =
        p16_B d b y * M + CB * M * (Real.sqrt (D * V) + V + m * D) by ring]
  rw [hderiv_abs, hsum_split]
  linarith only [hmain, hrem]

/-- **Small-`D`, small-`m` displacement bound**: given `b > 2`, `c₀ > 0` from Fact 1,
there are `c₃, C₃, m₁ > 0` such that when `D(λ, y) < δ₀` and `m = max x_i ≤ m₁`,
`|F_λ(y + s x) - F_λ(y)| ≤ B(y) M - c₃ m³ + C₃ V_*`. -/
private lemma p16_small_D_disp {d : ℕ} (hd : 2 ≤ d) {b c₀ : ℝ} (hb2 : 2 < b) (hc₀ : 0 < c₀)
    (hdef : ∀ lam : ℝ, 0 ≤ lam → lam ≤ lamc d → ∀ u : Fin d → ℝ, (∀ i, 0 ≤ u i ∧ u i ≤ am_A0 d) →
      (d : ℝ) ^ (b - 1) * ∑ i, p16_a lam u i ^ b ≤ 1 - c₀ * p16_D d lam u)
    {γ₀ δ₀ : ℝ} (hγ0 : 0 < γ₀) (hγ_sd : γ₀ ≤ 1 / (8 * Real.sqrt d))
    (hδ_le : δ₀ ≤ γ₀ ^ 2) :
    ∃ c₃ C₃ m₁ : ℝ, 0 < c₃ ∧ 0 < C₃ ∧ 0 < m₁ ∧ m₁ ≤ γ₀ ∧
      ∀ lam : ℝ, 0 ≤ lam → lam ≤ lamc d → ∀ y : Fin d → ℝ, (∀ i, 0 ≤ y i ∧ y i ≤ am_A0 d) →
        p16_D d lam y < δ₀ → ∀ (s : ℝ), s ^ 2 = 1 → ∀ (x : Fin d → ℝ) (m : ℝ),
          (∀ i, 0 ≤ x i ∧ x i ≤ m) → (∃ k, x k = m) →
            (∀ i, 0 ≤ y i + s * x i ∧ y i + s * x i ≤ am_A0 d) → m ≤ m₁ →
              |SCRP.angA lam (fun i => y i + s * x i) - SCRP.angA lam y| ≤
                p16_B d b y * (∑ i, p16_beta y i * x i) - c₃ * m ^ 3 +
                  C₃ * (∑ i, p16_beta y i * (x i - ∑ j, p16_beta y j * x j) ^ 2) := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < d := by linarith
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.2 hdpos
  let c₁ := c₀ / (2 * b)
  let c₂ := c₁ / 16
  let Lβ := 4 / (3 * Real.sqrt d) + 16 / 9
  let Cβ := max (Lβ * Real.sqrt (2 * d)) (32 / 3)
  let CB := (d : ℝ) * b * (b - 1) * (2 : ℝ) ^ (b - 2) * (Lβ * Cβ + 2 * Cβ ^ 2)
  have hc1pos : 0 < c₁ := by positivity
  have hc2pos : 0 < c₂ := by positivity
  have hLβpos : 0 < Lβ := by positivity
  have hCβpos : 0 < Cβ := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have hCBpos : 0 < CB := by
    have : 0 < b - 1 := by linarith
    positivity
  let c₃ := c₂ / (2 * d)
  let C₃ := CB ^ 2 / c₂ + CB + Cβ * Real.sqrt (2 * d) + 4 * (d : ℝ) ^ 2 * Cβ ^ 2 / c₂
  let m₁ := min (min γ₀ 1) (c₂ / (4 * CB))
  refine ⟨c₃, C₃, m₁, by positivity, by positivity, by positivity,
    le_trans (min_le_left _ _) (min_le_left _ _), ?_⟩
  intro lam hl0 hl y hy hDlt s hs2 x m hx ⟨k_max, hk_max⟩ hys hm1
  have hm_γ : m ≤ γ₀ := le_trans hm1 (le_trans (min_le_left _ _) (min_le_left _ _))
  have hm_one : m ≤ 1 := le_trans hm1 (le_trans (min_le_left _ _) (min_le_right _ _))
  have hm_CB : CB * m ≤ c₂ / 4 := by
    have h1 : m ≤ c₂ / (4 * CB) := le_trans hm1 (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1; linarith only [h1]
  have hm0 : 0 ≤ m := by rw [← hk_max]; exact (hx k_max).1
  set D := p16_D d lam y with hDdef
  have hD0 : 0 ≤ D := by
    rw [hDdef]; unfold p16_D
    have h1 : 0 ≤ 1 - lam / lamc d := by rw [sub_nonneg, div_le_one (lamc_pos hd)]; exact hl
    exact add_nonneg (sum_nonneg fun i _ => sq_nonneg _) h1
  have hsum_y_le_D : ∑ i, (y i - am_y0 d) ^ 2 ≤ D := by
    rw [hDdef]; unfold p16_D
    have : 0 ≤ 1 - lam / lamc d := by rw [sub_nonneg, div_le_one (lamc_pos hd)]; exact hl
    linarith only [this]
  have hy_near : ∀ i, |y i - am_y0 d| ≤ γ₀ := fun i => by
    have h1 : (y i - am_y0 d) ^ 2 ≤ D :=
      le_trans (single_le_sum (f := fun j => (y j - am_y0 d) ^ 2) (fun j _ => sq_nonneg _) (mem_univ i))
        hsum_y_le_D
    have h2 : (y i - am_y0 d) ^ 2 ≤ γ₀ ^ 2 := le_trans h1 (le_trans hDlt.le hδ_le)
    rw [← sq_abs] at h2
    exact le_of_sq_le_sq h2 hγ0.le
  have hy_nbhd : ∀ i, |y i - am_y0 d| ≤ 1 / (4 * Real.sqrt d) := fun i => by
    have h84 : 1 / (8 * Real.sqrt d) ≤ 1 / (4 * Real.sqrt d) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith only [hsd]
    exact le_trans (hy_near i) (le_trans hγ_sd h84)
  obtain ⟨_, _, hyβ, hyβsum, _, _⟩ := p16_beta_bounds hd (by linarith : 1 ≤ b) hy_nbhd
  set M := ∑ i, p16_beta y i * x i with hMdef
  set V := ∑ i, p16_beta y i * (x i - M) ^ 2 with hVdef
  have hM0 : 0 ≤ M := sum_nonneg fun i _ => mul_nonneg (le_trans (by positivity) (hyβ i).1) (hx i).1
  have hV0 : 0 ≤ V := sum_nonneg fun i _ => mul_nonneg (le_trans (by positivity) (hyβ i).1) (sq_nonneg _)
  have hMm : M ≤ m := by
    calc M ≤ ∑ i, p16_beta y i * m :=
          sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hx i).2 (le_trans (by positivity) (hyβ i).1)
      _ = (∑ i, p16_beta y i) * m := (sum_mul _ _ _).symm
      _ = m := by rw [hyβsum, one_mul]
  have hM_ge : m / (2 * (d : ℝ)) ≤ M := by
    have h1 := single_le_sum (f := fun i => p16_beta y i * x i)
      (fun i _ => mul_nonneg (le_trans (by positivity) (hyβ i).1) (hx i).1) (mem_univ k_max)
    rw [hk_max] at h1
    have h2 := mul_le_mul_of_nonneg_right (hyβ k_max).1 hm0
    linarith only [h1, h2, show 1 / (2 * (d : ℝ)) * m = m / (2 * (d : ℝ)) by ring]
  -- Apply cs_compare with explicit cubic polynomial G
  set Rconst := p16_B d b y * M + CB * M * (Real.sqrt (D * V) + V + m * D) +
    Cβ * (Real.sqrt V + m * Real.sqrt D) * (Real.sqrt (2 * d) * Real.sqrt V) with hRdef
  set G : ℝ → ℝ := fun t =>
    Rconst * t - c₁ * M * ((1 - lam / lamc d) * t +
      ∑ i, ((y i - am_y0 d) ^ 2 * t + (y i - am_y0 d) * (s * x i) * t ^ 2 +
        (s * x i) ^ 2 / 3 * t ^ 3))
  have hG : ∀ t, HasDerivAt G (Rconst - c₁ * M * p16_D d lam (fun j => y j + t * (s * x j))) t := by
    intro t
    have h1 : HasDerivAt (fun r => Rconst * r) Rconst t := by
      simpa using (hasDerivAt_id t).const_mul Rconst
    have h2 : HasDerivAt (fun r => (1 - lam / lamc d) * r) (1 - lam / lamc d) t := by
      simpa using (hasDerivAt_id t).const_mul (1 - lam / lamc d)
    have h3 : HasDerivAt (fun r => ∑ i, ((y i - am_y0 d) ^ 2 * r +
        (y i - am_y0 d) * (s * x i) * r ^ 2 + (s * x i) ^ 2 / 3 * r ^ 3))
        (∑ i, (y i + t * (s * x i) - am_y0 d) ^ 2) t := by
      apply HasDerivAt.fun_sum
      intro i _
      have e1 : HasDerivAt (fun r : ℝ => (y i - am_y0 d) ^ 2 * r) ((y i - am_y0 d) ^ 2) t := by
        simpa using (hasDerivAt_id t).const_mul ((y i - am_y0 d) ^ 2)
      have e2 : HasDerivAt (fun r : ℝ => (y i - am_y0 d) * (s * x i) * r ^ 2)
          ((y i - am_y0 d) * (s * x i) * (2 * t)) t := by
        simpa using (hasDerivAt_pow 2 t).const_mul ((y i - am_y0 d) * (s * x i))
      have e3 : HasDerivAt (fun r : ℝ => (s * x i) ^ 2 / 3 * r ^ 3)
          ((s * x i) ^ 2 / 3 * (3 * t ^ 2)) t := by
        simpa using (hasDerivAt_pow 3 t).const_mul ((s * x i) ^ 2 / 3)
      exact ((e1.add e2).add e3).congr_deriv (by ring)
    have h4 := h1.sub ((h2.add h3).const_mul (c₁ * M))
    exact h4.congr_deriv (by unfold p16_D; ring)
  have hseg : ∀ t, 0 ≤ t → t ≤ 1 →
      |-(∑ i, p16_a lam (fun j => y j + t * (s * x j)) i * (s * x i))| ≤
        Rconst - c₁ * M * p16_D d lam (fun j => y j + t * (s * x j)) := fun t ht0 ht1 =>
    p16_small_D_seg_point hd hb2 hc₀ hγ0 hγ_sd hl0 hl hs2 hm0 hm_γ hm_one (hdef lam hl0 hl)
      hy hy_near hx hys ht0 ht1
  have hcmp := cs_compare (p16_hasDerivAt_angA_seg lam y (fun i => s * x i)) hG hseg
  have hφ1 : (fun i => y i + 1 * (s * x i)) = fun i => y i + s * x i := by funext i; ring
  have hφ0 : (fun i => y i + 0 * (s * x i)) = y := by funext i; ring
  have hG0 : G 0 = 0 := by simp [G]
  rw [hφ1, hφ0, hG0, sub_zero] at hcmp
  -- Integral lower bound
  have hint_lb : (D + m ^ 2) / 16 ≤ (1 - lam / lamc d) +
      ∑ i, ((y i - am_y0 d) ^ 2 + (y i - am_y0 d) * (s * x i) + (s * x i) ^ 2 / 3) := by
    have hsum_lb : (∑ i, ((y i - am_y0 d) ^ 2 + x i ^ 2)) / 16 ≤
        ∑ i, ((y i - am_y0 d) ^ 2 + (y i - am_y0 d) * (s * x i) + (s * x i) ^ 2 / 3) := by
      rw [sum_div]
      refine sum_le_sum fun i _ => ?_
      have hq := p16_quad_integral_lb (y i - am_y0 d) (s * x i)
      have hsq : (s * x i) ^ 2 = x i ^ 2 := by rw [mul_pow, hs2, one_mul]
      linarith only [hq, hsq]
    have hm2 : m ^ 2 ≤ ∑ i, x i ^ 2 := by
      rw [← hk_max]
      exact single_le_sum (f := fun i => x i ^ 2) (fun i _ => sq_nonneg _) (mem_univ k_max)
    have hL0 : 0 ≤ 1 - lam / lamc d := by rw [sub_nonneg, div_le_one (lamc_pos hd)]; exact hl
    rw [sum_add_distrib] at hsum_lb
    rw [hDdef]; unfold p16_D
    linarith only [hsum_lb, hm2, hL0]
  have hG1 : G 1 ≤ Rconst - c₂ * M * (D + m ^ 2) := by
    have h1 : G 1 = Rconst - c₁ * M * ((1 - lam / lamc d) +
        ∑ i, ((y i - am_y0 d) ^ 2 + (y i - am_y0 d) * (s * x i) + (s * x i) ^ 2 / 3)) := by
      simp [G]
    rw [h1]
    have h2 := mul_le_mul_of_nonneg_left hint_lb (mul_nonneg hc1pos.le hM0)
    have h3 : c₁ * M * ((D + m ^ 2) / 16) = c₂ * M * (D + m ^ 2) := by dsimp only [c₂]; ring
    linarith only [h2, h3]
  -- Young's inequality absorption
  have hM_le_one : M ≤ 1 := le_trans hMm hm_one
  have hy1 : CB * M * Real.sqrt (D * V) ≤ c₂ / 4 * (M * D) + CB ^ 2 / c₂ * V := by
    have hsq := sq_nonneg (Real.sqrt (c₂ / 4 * (M * D)) - CB / Real.sqrt c₂ * Real.sqrt (M * V))
    have ha : 0 ≤ c₂ / 4 * (M * D) := by positivity
    have hb : 0 ≤ M * V := mul_nonneg hM0 hV0
    have hsc : Real.sqrt c₂ ≠ 0 := (Real.sqrt_pos.2 hc2pos).ne'
    have hprod : Real.sqrt (c₂ / 4 * (M * D)) * (CB / Real.sqrt c₂ * Real.sqrt (M * V)) =
        CB * M * Real.sqrt (D * V) / 2 := by
      have hsqrt_c : Real.sqrt (c₂ / 4) = Real.sqrt c₂ / 2 := by
        rw [Real.sqrt_div hc2pos.le, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [Real.sqrt_mul (by positivity), hsqrt_c, Real.sqrt_mul hM0, Real.sqrt_mul hM0]
      have hsm2 : Real.sqrt M * Real.sqrt M = M := Real.mul_self_sqrt hM0
      have hdv : Real.sqrt D * Real.sqrt V = Real.sqrt (D * V) := (Real.sqrt_mul hD0 V).symm
      calc Real.sqrt c₂ / 2 * (Real.sqrt M * Real.sqrt D) * (CB / Real.sqrt c₂ * (Real.sqrt M * Real.sqrt V))
          = (Real.sqrt c₂ / Real.sqrt c₂) *
              (CB * (Real.sqrt M * Real.sqrt M) * (Real.sqrt D * Real.sqrt V) / 2) := by ring
        _ = 1 * (CB * M * Real.sqrt (D * V) / 2) := by rw [div_self hsc, hsm2, hdv]
        _ = CB * M * Real.sqrt (D * V) / 2 := one_mul _
    have hsq1 : Real.sqrt (c₂ / 4 * (M * D)) ^ 2 = c₂ / 4 * (M * D) := Real.sq_sqrt ha
    have hsq2 : (CB / Real.sqrt c₂ * Real.sqrt (M * V)) ^ 2 = CB ^ 2 / c₂ * (M * V) := by
      rw [mul_pow, div_pow, Real.sq_sqrt hc2pos.le, Real.sq_sqrt hb]
    have h1 : CB * M * Real.sqrt (D * V) ≤ c₂ / 4 * (M * D) + CB ^ 2 / c₂ * (M * V) := by
      nlinarith only [hsq, hprod, hsq1, hsq2]
    have h2 : CB ^ 2 / c₂ * (M * V) ≤ CB ^ 2 / c₂ * V :=
      mul_le_mul_of_nonneg_left (by nlinarith only [hM_le_one, hV0]) (by positivity)
    linarith only [h1, h2]
  have hy2 : CB * M * V ≤ CB * V := by
    have : M * V ≤ V := by nlinarith only [hM_le_one, hV0]
    have := mul_le_mul_of_nonneg_left this hCBpos.le
    linarith only [this, show CB * (M * V) = CB * M * V by ring]
  have hy3 : CB * M * (m * D) ≤ c₂ / 4 * (M * D) := by
    have := mul_le_mul_of_nonneg_right hm_CB (mul_nonneg hM0 hD0)
    linarith only [this, show CB * m * (M * D) = CB * M * (m * D) by ring]
  have hy4 : Cβ * Real.sqrt V * (Real.sqrt (2 * d) * Real.sqrt V) = Cβ * Real.sqrt (2 * d) * V := by
    calc _ = Cβ * Real.sqrt (2 * d) * (Real.sqrt V * Real.sqrt V) := by ring
      _ = Cβ * Real.sqrt (2 * d) * V := by rw [Real.mul_self_sqrt hV0]
  have hy5 : Cβ * (m * Real.sqrt D) * (Real.sqrt (2 * d) * Real.sqrt V) ≤
      c₂ / 4 * (M * D) + 4 * (d : ℝ) ^ 2 * Cβ ^ 2 / c₂ * V := by
    have hm2_le : m ^ 2 ≤ 2 * (d : ℝ) * M := by
      have h1 : m ≤ 2 * (d : ℝ) * M := by
        have h := mul_le_mul_of_nonneg_left hM_ge (by positivity : (0 : ℝ) ≤ 2 * d)
        have e : 2 * (d : ℝ) * (m / (2 * (d : ℝ))) = m := by field_simp
        linarith only [h, e]
      nlinarith only [hm0, hm_one, h1]
    have hm_sqrt : m * Real.sqrt (2 * d) * Real.sqrt D ≤ 2 * (d : ℝ) * Real.sqrt (M * D) := by
      rw [← Real.sqrt_sq hm0, ← Real.sqrt_mul (sq_nonneg m), ← Real.sqrt_mul (by positivity)]
      have hsq2d : (2 * (d : ℝ)) * Real.sqrt (M * D) = Real.sqrt ((2 * (d : ℝ)) ^ 2 * (M * D)) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
      rw [hsq2d]
      apply Real.sqrt_le_sqrt
      have h1 := mul_le_mul_of_nonneg_right hm2_le (by positivity : (0 : ℝ) ≤ 2 * (d : ℝ) * D)
      linarith only [h1,
        show m ^ 2 * (2 * (d : ℝ) * D) = m ^ 2 * (2 * (d : ℝ)) * D by ring,
        show 2 * (d : ℝ) * M * (2 * (d : ℝ) * D) = (2 * (d : ℝ)) ^ 2 * (M * D) by ring]
    have hstep : Cβ * (m * Real.sqrt D) * (Real.sqrt (2 * d) * Real.sqrt V) ≤
        2 * (d : ℝ) * Cβ * (Real.sqrt (M * D) * Real.sqrt V) := by
      have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm_sqrt hCβpos.le) (Real.sqrt_nonneg V)
      linarith only [h1,
        show Cβ * (m * Real.sqrt (2 * d) * Real.sqrt D) * Real.sqrt V =
          Cβ * (m * Real.sqrt D) * (Real.sqrt (2 * d) * Real.sqrt V) by ring,
        show Cβ * (2 * (d : ℝ) * Real.sqrt (M * D)) * Real.sqrt V =
          2 * (d : ℝ) * Cβ * (Real.sqrt (M * D) * Real.sqrt V) by ring]
    have hsq := sq_nonneg (Real.sqrt (c₂ / 4) * Real.sqrt (M * D) -
      2 * (d : ℝ) * Cβ / Real.sqrt c₂ * Real.sqrt V)
    have hsc : Real.sqrt c₂ ≠ 0 := (Real.sqrt_pos.2 hc2pos).ne'
    have hprod : Real.sqrt (c₂ / 4) * Real.sqrt (M * D) * (2 * (d : ℝ) * Cβ / Real.sqrt c₂ * Real.sqrt V) =
        (d : ℝ) * Cβ * (Real.sqrt (M * D) * Real.sqrt V) := by
      rw [Real.sqrt_div hc2pos.le]
      have h4 : Real.sqrt 4 = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [h4]; field_simp [hsc]
    have hsq1 : (Real.sqrt (c₂ / 4) * Real.sqrt (M * D)) ^ 2 = c₂ / 4 * (M * D) := by
      rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (mul_nonneg hM0 hD0)]
    have hsq2 : (2 * (d : ℝ) * Cβ / Real.sqrt c₂ * Real.sqrt V) ^ 2 =
        4 * (d : ℝ) ^ 2 * Cβ ^ 2 / c₂ * V := by
      rw [mul_pow, div_pow, Real.sq_sqrt hc2pos.le, Real.sq_sqrt hV0]; ring
    nlinarith only [hstep, hsq, hprod, hsq1, hsq2]
  have hcub : c₃ * m ^ 3 ≤ c₂ * M * m ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hM_ge (by positivity : (0 : ℝ) ≤ c₂ * m ^ 2)
    have e1 : c₂ * m ^ 2 * (m / (2 * (d : ℝ))) = c₃ * m ^ 3 := by dsimp only [c₃]; ring
    have e2 : c₂ * m ^ 2 * M = c₂ * M * m ^ 2 := by ring
    linarith only [h1, e1, e2]
  have hMD0 : 0 ≤ M * D := mul_nonneg hM0 hD0
  have hR_exp : Rconst = p16_B d b y * M + CB * M * Real.sqrt (D * V) + CB * M * V +
      CB * M * (m * D) + Cβ * Real.sqrt V * (Real.sqrt (2 * d) * Real.sqrt V) +
      Cβ * (m * Real.sqrt D) * (Real.sqrt (2 * d) * Real.sqrt V) := by
    rw [hRdef]; ring
  have hC3_exp : C₃ * V = CB ^ 2 / c₂ * V + CB * V + Cβ * Real.sqrt (2 * d) * V +
      4 * (d : ℝ) ^ 2 * Cβ ^ 2 / c₂ * V := by dsimp only [C₃]; ring
  have hcmD : c₂ * M * (D + m ^ 2) = c₂ * (M * D) + c₂ * M * m ^ 2 := by ring
  have hc2MD0 : 0 ≤ c₂ * (M * D) := mul_nonneg hc2pos.le hMD0
  linarith only [hcmp, hG1, hR_exp, hC3_exp, hcmD, hy1, hy2, hy3, hy4, hy5, hcub, hc2MD0]

/-! ### Section 5: Monotone one-sided reduction and modular case lemmas -/

private lemma p16_one_sided_reduction {d : ℕ} {lam : ℝ} {y y' : Fin d → ℝ}
    (hy : ∀ i, 0 ≤ y i ∧ y i ≤ am_A0 d) (hy' : ∀ i, 0 ≤ y' i ∧ y' i ≤ am_A0 d) :
    ∃ (s : ℝ) (x : Fin d → ℝ), s ^ 2 = 1 ∧ (∀ i, 0 ≤ x i ∧ x i ≤ |y i - y' i|) ∧
      (∀ i, 0 ≤ y i + s * x i ∧ y i + s * x i ≤ am_A0 d) ∧
      |SCRP.angA lam y - SCRP.angA lam y'| ≤
        |SCRP.angA lam (fun i => y i + s * x i) - SCRP.angA lam y| := by
  by_cases hge : SCRP.angA lam y ≤ SCRP.angA lam y'
  · refine ⟨-1, fun i => max (y i - y' i) 0, by norm_num, fun i => ?_, fun i => ?_, ?_⟩
    · refine ⟨le_max_right _ _, max_le (le_abs_self _) (abs_nonneg _)⟩
    · have e : y i + -1 * max (y i - y' i) 0 = min (y i) (y' i) := by
        rcases le_total (y i) (y' i) with h | h
        · rw [min_eq_left h, max_eq_right (by linarith)]; ring
        · rw [min_eq_right h, max_eq_left (by linarith)]; ring
      rw [e]
      exact ⟨le_min (hy i).1 (hy' i).1, le_trans (min_le_left _ _) (hy i).2⟩
    · have hmin : ∀ i, y i + -1 * max (y i - y' i) 0 ≤ y' i := fun i => by
        linarith [le_max_left (y i - y' i) 0]
      have h0 : ∀ i, 0 ≤ y i + -1 * max (y i - y' i) 0 := fun i => by
        rcases le_total (y i) (y' i) with h | h
        · rw [max_eq_right (by linarith)]; linarith [(hy i).1]
        · rw [max_eq_left (by linarith)]; linarith [(hy' i).1]
      have hant := p16_angA_antitone (lam := lam) h0 hmin
      rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]
      linarith
  · push Not at hge
    refine ⟨1, fun i => max (y' i - y i) 0, by norm_num, fun i => ?_, fun i => ?_, ?_⟩
    · refine ⟨le_max_right _ _, max_le (by rw [abs_sub_comm]; exact le_abs_self _) (abs_nonneg _)⟩
    · have e : y i + 1 * max (y' i - y i) 0 = max (y i) (y' i) := by
        rcases le_total (y i) (y' i) with h | h
        · rw [max_eq_right h, max_eq_left (by linarith)]; ring
        · rw [max_eq_left h, max_eq_right (by linarith)]; ring
      rw [e]
      exact ⟨le_trans (hy i).1 (le_max_left _ _), max_le (hy i).2 (hy' i).2⟩
    · have hmax : ∀ i, y' i ≤ y i + 1 * max (y' i - y i) 0 := fun i => by
        linarith [le_max_left (y' i - y i) 0]
      have hant := p16_angA_antitone (lam := lam) (fun i => (hy' i).1) hmax
      rw [abs_of_pos (by linarith), abs_of_nonpos (by linarith)]
      linarith

/-- Large-`m` case: works for any weights `α` uniformly bounded below by `αmin`. -/
private lemma p16_large_m_case {d : ℕ} (hd : 2 ≤ d)
    {c_mod m₀ αmin K c lam s m : ℝ} (hc_mod : 0 < c_mod) (hm₀0 : 0 < m₀)
    (hαmin0 : 0 < αmin) (hαmin1 : αmin ≤ 1) (hK0 : 0 < K) (hc0 : 0 < c)
    (hc4_le : c_mod * m₀ ^ 2 ≤ 1 / 3)
    (hK_large : 2 ≤ αmin * Real.exp (K * (c_mod * m₀ ^ 2) * m₀))
    (hc_large : c * Real.exp (3 * K * am_A0 d) ≤ 1)
    (hmod : ∀ u v : Fin d → ℝ, (∀ i, 0 ≤ u i) → (∀ i, u i ≤ am_A0 d) →
      (∀ i, 0 ≤ v i) → (∀ i, v i ≤ am_A0 d) → ∀ r ≤ am_A0 d, (∀ i, |u i - v i| ≤ r) →
        |SCRP.angA lam u - SCRP.angA lam v| ≤ r * (1 - c_mod * r ^ 2))
    {y x α : Fin d → ℝ} (hy : ∀ i, 0 ≤ y i ∧ y i ≤ am_A0 d)
    (hαmin : ∀ i, αmin ≤ α i) (hs2 : s ^ 2 = 1) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ m)
    (hk_max : ∃ k, x k = m) (hys : ∀ i, 0 ≤ y i + s * x i ∧ y i + s * x i ≤ am_A0 d)
    (hm_ge : m₀ ≤ m) :
    psiK K |SCRP.angA lam (fun i => y i + s * x i) - SCRP.angA lam y| +
        c * psiK K |SCRP.angA lam (fun i => y i + s * x i) - SCRP.angA lam y| ^ 3 ≤
      ∑ i, α i * psiK K (x i) := by
  obtain ⟨k_max, hk_max⟩ := hk_max
  have hsabs : |s| = 1 := by rw [← Real.sqrt_sq_eq_abs, hs2, Real.sqrt_one]
  have hm0 : 0 ≤ m := le_trans hm₀0.le hm_ge
  have hm_le_A0 : m ≤ am_A0 d := by
    have h1 : |y k_max + s * x k_max - y k_max| = m := by
      have e : y k_max + s * x k_max - y k_max = s * x k_max := by ring
      rw [e, abs_mul, hsabs, one_mul, hk_max, abs_of_nonneg hm0]
    rw [← h1, abs_le]
    constructor <;> linarith only [(hy k_max).1, (hy k_max).2, (hys k_max).1, (hys k_max).2]
  set c₄ := c_mod * m₀ ^ 2
  set a := |SCRP.angA lam (fun i => y i + s * x i) - SCRP.angA lam y|
  have ha0 : 0 ≤ a := abs_nonneg _
  have hmod' := hmod (fun i => y i + s * x i) y
    (fun i => (hys i).1) (fun i => (hys i).2) (fun i => (hy i).1) (fun i => (hy i).2)
    m hm_le_A0 (fun i => by
      have e : y i + s * x i - y i = s * x i := by ring
      rw [e, abs_mul, hsabs, one_mul, abs_of_nonneg (hx i).1]; exact (hx i).2)
  have ha_le : a ≤ (1 - c₄) * m := by
    have h1 : m₀ ^ 2 ≤ m ^ 2 := pow_le_pow_left₀ hm₀0.le hm_ge 2
    have h2 : c₄ ≤ c_mod * m ^ 2 := mul_le_mul_of_nonneg_left h1 hc_mod.le
    nlinarith only [hmod', h2, hm0]
  have ha_le_A0 : a ≤ am_A0 d := by
    have hc40 : 0 ≤ c₄ := mul_nonneg hc_mod.le (sq_nonneg m₀)
    nlinarith only [ha_le, hm_le_A0, hm0, hc40]
  have hrhs_ge : αmin * psiK K m ≤ ∑ i, α i * psiK K (x i) := by
    have h1 := single_le_sum (f := fun i => α i * psiK K (x i))
      (fun i _ => mul_nonneg (le_trans hαmin0.le (hαmin i)) (p16_psiK_nonneg hK0.le (hx i).1))
      (mem_univ k_max)
    rw [hk_max] at h1
    exact le_trans (mul_le_mul_of_nonneg_right (hαmin k_max) (p16_psiK_nonneg hK0.le hm0)) h1
  have hgap : 1 ≤ αmin * psiK K m - psiK K a := by
    have hpa : psiK K a ≤ Real.exp (K * (1 - c₄) * m) - 1 := by
      unfold psiK
      have h1 : K * a ≤ K * (1 - c₄) * m := by
        have := mul_le_mul_of_nonneg_left ha_le hK0.le
        linarith only [this, show K * ((1 - c₄) * m) = K * (1 - c₄) * m by ring]
      linarith only [Real.exp_le_exp.2 h1]
    have hexp_ge : 2 ≤ αmin * Real.exp (K * c₄ * m) := by
      have h1 : Real.exp (K * c₄ * m₀) ≤ Real.exp (K * c₄ * m) :=
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hm_ge (by positivity))
      exact le_trans hK_large (mul_le_mul_of_nonneg_left h1 hαmin0.le)
    have hmul : 2 * Real.exp (K * (1 - c₄) * m) ≤ αmin * Real.exp (K * m) := by
      have hsplit : Real.exp (K * m) = Real.exp (K * c₄ * m) * Real.exp (K * (1 - c₄) * m) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hsplit, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hexp_ge (Real.exp_pos _).le
    have hge1 : 1 ≤ Real.exp (K * (1 - c₄) * m) :=
      Real.one_le_exp (mul_nonneg (mul_nonneg hK0.le (by linarith only [hc4_le])) hm0)
    unfold psiK at hpa ⊢
    linarith only [hpa, hmul, hge1, hαmin1]
  have hpsi3 : c * psiK K a ^ 3 ≤ 1 := by
    have h1 : psiK K a ≤ Real.exp (K * am_A0 d) := by
      unfold psiK
      have := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ha_le_A0 hK0.le)
      linarith only [this]
    have h2 : psiK K a ^ 3 ≤ Real.exp (3 * K * am_A0 d) := by
      have hE3eq : Real.exp (K * am_A0 d) ^ 3 = Real.exp (3 * K * am_A0 d) := by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      rw [← hE3eq]
      exact pow_le_pow_left₀ (p16_psiK_nonneg hK0.le ha0) h1 3
    calc c * psiK K a ^ 3 ≤ c * Real.exp (3 * K * am_A0 d) := mul_le_mul_of_nonneg_left h2 hc0.le
      _ ≤ 1 := hc_large
  linarith only [hrhs_ge, hgap, hpsi3]

/-- Large-`D`, small-`m` case: `α_i = a_i(λ, y) + ε` majorizes integrated derivatives by `ε/2`. -/
private lemma p16_large_D_small_m {d : ℕ} {ε K c lam s m : ℝ}
    (hε0 : 0 < ε) (hK0 : 0 < K) (hc0 : 0 < c) (hl0 : 0 ≤ lam) (hs2 : s ^ 2 = 1)
    (hm_eps : ((d : ℝ) + 1) * m ≤ ε / 2) (hm_A0 : m ≤ am_A0 d)
    (hc_bd : c * (K ^ 3 * Real.exp (3 * K * am_A0 d) * am_A0 d ^ 2) ≤ K * (ε / 2))
    {y x : Fin d → ℝ} (hy : ∀ i, 0 ≤ y i ∧ y i ≤ am_A0 d)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ m) (hk_max : ∃ k, x k = m)
    (hys : ∀ i, 0 ≤ y i + s * x i ∧ y i + s * x i ≤ am_A0 d)
    (hα1 : ∑ i, (p16_a lam y i + ε) ≤ 1) :
    psiK K |SCRP.angA lam (fun i => y i + s * x i) - SCRP.angA lam y| +
        c * psiK K |SCRP.angA lam (fun i => y i + s * x i) - SCRP.angA lam y| ^ 3 ≤
      ∑ i, (p16_a lam y i + ε) * psiK K (x i) := by
  obtain ⟨k_max, hk_max⟩ := hk_max
  set α : Fin d → ℝ := fun i => p16_a lam y i + ε
  have hα0 : ∀ i, 0 ≤ α i := fun i => add_nonneg (p16_a_nonneg lam (fun j => (hy j).1) i) hε0.le
  have hm0 : 0 ≤ m := by rw [← hk_max]; exact (hx k_max).1
  have hsabs : |s| = 1 := by rw [← Real.sqrt_sq_eq_abs, hs2, Real.sqrt_one]
  have hG : ∀ t, HasDerivAt (fun r => r * ∑ i, (α i - ε / 2) * x i)
      (∑ i, (α i - ε / 2) * x i) t := fun t => by
    simpa using (hasDerivAt_id t).mul_const (∑ i, (α i - ε / 2) * x i)
  have hbd : ∀ t, 0 ≤ t → t ≤ 1 →
      |-(∑ i, p16_a lam (fun j => y j + t * (s * x j)) i * (s * x i))| ≤
        ∑ i, (α i - ε / 2) * x i := by
    intro t ht0 ht1
    set yt : Fin d → ℝ := fun j => y j + t * (s * x j)
    have hyt0 : ∀ i, 0 ≤ yt i := fun i => by
      have : yt i = (1 - t) * y i + t * (y i + s * x i) := by simp only [yt]; ring
      rw [this]; nlinarith only [ht0, ht1, (hy i).1, (hys i).1]
    have h1 : |-(∑ i, p16_a lam yt i * (s * x i))| = ∑ i, p16_a lam yt i * x i := by
      have e : ∑ i, p16_a lam yt i * (s * x i) = s * ∑ i, p16_a lam yt i * x i := by
        rw [mul_sum]; refine sum_congr rfl fun i _ => by ring
      rw [abs_neg, e, abs_mul, hsabs, one_mul,
        abs_of_nonneg (sum_nonneg fun i _ => mul_nonneg (p16_a_nonneg lam hyt0 i) (hx i).1)]
    rw [h1]
    refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (hx i).1
    have hlip := p16_a_lip hl0 yt y i
    have hdiff : ∀ j, |yt j - y j| ≤ m := fun j => by
      have : yt j - y j = t * (s * x j) := by simp only [yt]; ring
      rw [this, abs_mul, abs_mul, abs_of_nonneg ht0, hsabs, one_mul, abs_of_nonneg (hx j).1]
      nlinarith only [ht0, ht1, (hx j).1, (hx j).2]
    have hsum_d : |yt i - y i| + ∑ j, |yt j - y j| ≤ ((d : ℝ) + 1) * m := by
      have h2 : ∑ j, |yt j - y j| ≤ ∑ _j : Fin d, m := sum_le_sum fun j _ => hdiff j
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
      linarith only [h2, hdiff i]
    have h3 : p16_a lam yt i - p16_a lam y i ≤ ε / 2 :=
      le_trans (le_abs_self _) (le_trans hlip (le_trans hsum_d hm_eps))
    show p16_a lam yt i ≤ p16_a lam y i + ε - ε / 2
    linarith only [h3]
  have hcmp := cs_compare (p16_hasDerivAt_angA_seg lam y (fun i => s * x i)) hG hbd
  have hφ1 : (fun i => y i + 1 * (s * x i)) = fun i => y i + s * x i := by funext i; ring
  have hφ0 : (fun i => y i + 0 * (s * x i)) = y := by funext i; ring
  rw [hφ1, hφ0, one_mul, zero_mul, sub_zero] at hcmp
  set a := |SCRP.angA lam (fun i => y i + s * x i) - SCRP.angA lam y|
  have ha0 : 0 ≤ a := abs_nonneg _
  have ha_le : a ≤ ∑ i, α i * x i - ε / 2 * m := by
    have hsum_x : m ≤ ∑ i, x i := by
      rw [← hk_max]; exact single_le_sum (fun i _ => (hx i).1) (mem_univ k_max)
    have hrew : ∑ i, (α i - ε / 2) * x i = (∑ i, α i * x i) - ε / 2 * ∑ i, x i := by
      rw [mul_sum, ← sum_sub_distrib]; refine sum_congr rfl fun i _ => by ring
    rw [hrew] at hcmp
    nlinarith only [hcmp, hsum_x, hε0]
  have hslack : K * (ε / 2 * m) ≤ (∑ i, α i * psiK K (x i)) - psiK K a := by
    have hJ := p16_jensen_psiK (K := K) hα0 hα1 (x := x)
    have h1 : Real.exp (K * a) * Real.exp (K * (ε / 2 * m)) ≤ Real.exp (K * ∑ i, α i * x i) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by nlinarith only [ha_le, hK0])
    have hexp1 : 1 + K * (ε / 2 * m) ≤ Real.exp (K * (ε / 2 * m)) := by
      linarith only [Real.add_one_le_exp (K * (ε / 2 * m))]
    have h2 : Real.exp (K * a) * (1 + K * (ε / 2 * m)) ≤ Real.exp (K * ∑ i, α i * x i) :=
      le_trans (mul_le_mul_of_nonneg_left hexp1 (Real.exp_pos _).le) h1
    have h3 : 1 ≤ Real.exp (K * a) := Real.one_le_exp (mul_nonneg hK0.le ha0)
    have h4 : 0 ≤ K * (ε / 2 * m) := by positivity
    unfold psiK at hJ ⊢
    nlinarith only [hJ, h2, h3, h4]
  have ha_le_m : a ≤ m := by
    have hsum_x : ∑ i, α i * x i ≤ m := by
      calc ∑ i, α i * x i ≤ ∑ i, α i * m := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hx i).2 (hα0 i)
        _ = (∑ i, α i) * m := (sum_mul _ _ _).symm
        _ ≤ 1 * m := mul_le_mul_of_nonneg_right hα1 hm0
        _ = m := one_mul m
    nlinarith only [ha_le, hsum_x, hε0, hm0]
  have hpsi3 : psiK K a ^ 3 ≤ K ^ 3 * Real.exp (3 * K * am_A0 d) * am_A0 d ^ 2 * m := by
    have hp1 : psiK K a ≤ K * m * Real.exp (K * am_A0 d) :=
      calc psiK K a ≤ K * a * Real.exp (K * a) := p16_psiK_le_mul_exp hK0.le ha0
        _ ≤ K * m * Real.exp (K * am_A0 d) :=
            mul_le_mul (mul_le_mul_of_nonneg_left ha_le_m hK0.le)
              (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (le_trans ha_le_m hm_A0) hK0.le))
              (Real.exp_pos _).le (mul_nonneg hK0.le hm0)
    have hcub := pow_le_pow_left₀ (p16_psiK_nonneg hK0.le ha0) hp1 3
    have hE3eq : Real.exp (K * am_A0 d) ^ 3 = Real.exp (3 * K * am_A0 d) := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have hm3 : m ^ 3 ≤ am_A0 d ^ 2 * m := by
      have : m ^ 2 ≤ am_A0 d ^ 2 := pow_le_pow_left₀ hm0 hm_A0 2
      nlinarith only [this, hm0]
    calc psiK K a ^ 3 ≤ (K * m * Real.exp (K * am_A0 d)) ^ 3 := hcub
      _ = K ^ 3 * Real.exp (3 * K * am_A0 d) * m ^ 3 := by rw [mul_pow, mul_pow, hE3eq]; ring
      _ ≤ K ^ 3 * Real.exp (3 * K * am_A0 d) * (am_A0 d ^ 2 * m) :=
          mul_le_mul_of_nonneg_left hm3 (by positivity)
      _ = K ^ 3 * Real.exp (3 * K * am_A0 d) * am_A0 d ^ 2 * m := by ring
  have hcub_le : c * psiK K a ^ 3 ≤ K * (ε / 2 * m) := by
    calc c * psiK K a ^ 3 ≤ c * (K ^ 3 * Real.exp (3 * K * am_A0 d) * am_A0 d ^ 2 * m) :=
          mul_le_mul_of_nonneg_left hpsi3 hc0.le
      _ = c * (K ^ 3 * Real.exp (3 * K * am_A0 d) * am_A0 d ^ 2) * m := by ring
      _ ≤ K * (ε / 2) * m := mul_le_mul_of_nonneg_right hc_bd hm0
      _ = K * (ε / 2 * m) := by ring
  linarith only [hslack, hcub_le]

/-- Small-`D`, small-`m` case: combines displacement bound and log-MGF lower bound. -/
private lemma p16_small_D_small_m {d : ℕ} {b c₃ C₃ K₁ K c lam s m : ℝ}
    (hc₃ : 0 < c₃) (hK₁0 : 0 < K₁) (hK₁C : 12 * C₃ ≤ K₁) (hKK₁ : K₁ ≤ K) (hc0 : 0 < c)
    (hK₁m : K₁ * m ≤ 1 / 4) (hm_A0 : m ≤ am_A0 d)
    (hc_bd : c * (K ^ 3 * Real.exp (3 * K * am_A0 d)) ≤ K * c₃)
    {y x : Fin d → ℝ}
    (hB0 : 1 / 2 ≤ p16_B d b y) (hB1 : p16_B d b y ≤ 1)
    (hβ0 : ∀ i, 0 ≤ p16_beta y i) (hβ1 : ∑ i, p16_beta y i = 1)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ m) (hm0 : 0 ≤ m)
    (hdisp : |SCRP.angA lam (fun i => y i + s * x i) - SCRP.angA lam y| ≤
      p16_B d b y * (∑ i, p16_beta y i * x i) - c₃ * m ^ 3 +
        C₃ * (∑ i, p16_beta y i * (x i - ∑ j, p16_beta y j * x j) ^ 2))
    (ha_le_m : |SCRP.angA lam (fun i => y i + s * x i) - SCRP.angA lam y| ≤ m) :
    psiK K |SCRP.angA lam (fun i => y i + s * x i) - SCRP.angA lam y| +
        c * psiK K |SCRP.angA lam (fun i => y i + s * x i) - SCRP.angA lam y| ^ 3 ≤
      ∑ i, (p16_B d b y * p16_beta y i) * psiK K (x i) := by
  have hK0 : 0 < K := lt_of_lt_of_le hK₁0 hKK₁
  have hmgf := p16_mgf_lb hB0 hB1 hβ0 hβ1 (fun i => (hx i).1) (fun i => (hx i).2)
    hK₁0 hK₁C hK₁m hKK₁
  set a := |SCRP.angA lam (fun i => y i + s * x i) - SCRP.angA lam y|
  have ha0 : 0 ≤ a := abs_nonneg _
  have hslack : K * (c₃ * m ^ 3) ≤ (∑ i, (p16_B d b y * p16_beta y i) * psiK K (x i)) - psiK K a := by
    have h1 : Real.exp (K * (a + c₃ * m ^ 3)) ≤
        1 + ∑ i, (p16_B d b y * p16_beta y i) * psiK K (x i) :=
      le_trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith only [hdisp]) hK0.le)) hmgf
    rw [mul_add, Real.exp_add] at h1
    have hexp1 : 1 + K * (c₃ * m ^ 3) ≤ Real.exp (K * (c₃ * m ^ 3)) := by
      linarith only [Real.add_one_le_exp (K * (c₃ * m ^ 3))]
    have h2 : Real.exp (K * a) * (1 + K * (c₃ * m ^ 3)) ≤
        1 + ∑ i, (p16_B d b y * p16_beta y i) * psiK K (x i) :=
      le_trans (mul_le_mul_of_nonneg_left hexp1 (Real.exp_pos _).le) h1
    have h3 : 1 ≤ Real.exp (K * a) := Real.one_le_exp (mul_nonneg hK0.le ha0)
    have h4 : 0 ≤ K * (c₃ * m ^ 3) := mul_nonneg hK0.le (mul_nonneg hc₃.le (pow_nonneg hm0 3))
    unfold psiK at h2 ⊢
    nlinarith only [h2, h3, h4]
  have hpsi3 : psiK K a ^ 3 ≤ K ^ 3 * Real.exp (3 * K * am_A0 d) * m ^ 3 := by
    have hp1 : psiK K a ≤ K * m * Real.exp (K * am_A0 d) :=
      calc psiK K a ≤ K * a * Real.exp (K * a) := p16_psiK_le_mul_exp hK0.le ha0
        _ ≤ K * m * Real.exp (K * am_A0 d) :=
            mul_le_mul (mul_le_mul_of_nonneg_left ha_le_m hK0.le)
              (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (le_trans ha_le_m hm_A0) hK0.le))
              (Real.exp_pos _).le (mul_nonneg hK0.le hm0)
    have hcub := pow_le_pow_left₀ (p16_psiK_nonneg hK0.le ha0) hp1 3
    have hE3eq : Real.exp (K * am_A0 d) ^ 3 = Real.exp (3 * K * am_A0 d) := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    calc psiK K a ^ 3 ≤ (K * m * Real.exp (K * am_A0 d)) ^ 3 := hcub
      _ = K ^ 3 * Real.exp (3 * K * am_A0 d) * m ^ 3 := by rw [mul_pow, mul_pow, hE3eq]; ring
  have hcub_le : c * psiK K a ^ 3 ≤ K * (c₃ * m ^ 3) := by
    calc c * psiK K a ^ 3 ≤ c * (K ^ 3 * Real.exp (3 * K * am_A0 d) * m ^ 3) :=
          mul_le_mul_of_nonneg_left hpsi3 hc0.le
      _ = c * (K ^ 3 * Real.exp (3 * K * am_A0 d)) * m ^ 3 := by ring
      _ ≤ (K * c₃) * m ^ 3 := mul_le_mul_of_nonneg_right hc_bd (pow_nonneg hm0 3)
      _ = K * (c₃ * m ^ 3) := by ring
  linarith only [hslack, hcub_le]

/-! ### Section 6: Main theorem `p16_proof` -/

/-- **[P16]** (`proof/cuts.md:165–186`, `adversary.md:2510–2542`): one-sided angular inequality. -/
theorem p16_proof {d : ℕ} (hd : 2 ≤ d) : P16Stmt d := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < d := by linarith
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.2 hdpos
  have hA0 : 0 < am_A0 d := cs_A0_pos hd
  have hy0pos : 0 < am_y0 d := p16_y0_pos hd
  have hy0lt : am_y0 d < am_A0 d := p16_y0_lt_A0 hd
  -- Step 1: Powered deficit (Fact 1) and modulus
  obtain ⟨b, c₀, hb2, hb4, hc₀, hdef⟩ := p16_powered_deficit hd
  obtain ⟨c_mod, hc_mod, hc_modA, hmod⟩ := SCAng.modulus_le hd
  -- Step 2: Opaque parameter choices (no nested `let` blow-up)
  obtain ⟨γ₀, hγ0, hγ_sd⟩ : ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / (8 * Real.sqrt d) :=
    ⟨1 / (8 * Real.sqrt d), by positivity, le_rfl⟩
  obtain ⟨δ₀, hδ0, hδ_le⟩ : ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ γ₀ ^ 2 :=
    ⟨min (1 / 2) (γ₀ ^ 2), lt_min (by norm_num) (sq_pos_of_pos hγ0), min_le_right _ _⟩
  obtain ⟨ε, hε0, hε1, hε_bd⟩ :
      ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ (d : ℝ) ^ b * b * (2 : ℝ) ^ (b - 1) * ε ≤ c₀ * δ₀ := by
    refine ⟨min 1 (c₀ * δ₀ / ((d : ℝ) ^ b * b * (2 : ℝ) ^ (b - 1))),
      lt_min one_pos (by positivity), min_le_left _ _, ?_⟩
    have h1 := min_le_right (1 : ℝ) (c₀ * δ₀ / ((d : ℝ) ^ b * b * (2 : ℝ) ^ (b - 1)))
    rwa [le_div_iff₀ (by positivity), mul_comm] at h1
  obtain ⟨αmin, hαmin0, hαmin1, hαmin_ε, hαmin_d⟩ :
      ∃ αmin : ℝ, 0 < αmin ∧ αmin ≤ 1 ∧ αmin ≤ ε ∧ αmin ≤ 1 / (4 * (d : ℝ)) :=
    ⟨min ε (1 / (4 * (d : ℝ))), lt_min hε0 (by positivity),
      le_trans (min_le_right _ _) (by rw [div_le_one (by positivity)]; linarith),
      min_le_left _ _, min_le_right _ _⟩
  obtain ⟨c₃, C₃, m₁, hc₃, hC₃, hm₁, hm₁γ, hsmallD⟩ :=
    p16_small_D_disp hd hb2 hc₀ hdef hγ0 hγ_sd hδ_le
  obtain ⟨K₁, hK₁0, hK₁C⟩ : ∃ K₁ : ℝ, 0 < K₁ ∧ 12 * C₃ ≤ K₁ :=
    ⟨max 1 (12 * C₃), lt_of_lt_of_le one_pos (le_max_left _ _), le_max_right _ _⟩
  obtain ⟨m₀, hm₀0, hm₀_m1, hm₀_K1, hm₀_ε, hm₀_A0⟩ :
      ∃ m₀ : ℝ, 0 < m₀ ∧ m₀ ≤ m₁ ∧ K₁ * m₀ ≤ 1 / 4 ∧ ((d : ℝ) + 1) * m₀ ≤ ε / 2 ∧ m₀ ≤ am_A0 d := by
    refine ⟨min (min m₁ (1 / (4 * K₁))) (min (ε / (2 * ((d : ℝ) + 1))) (am_A0 d)),
      lt_min (lt_min hm₁ (by positivity)) (lt_min (by positivity) hA0),
      le_trans (min_le_left _ _) (min_le_left _ _), ?_, ?_,
      le_trans (min_le_right _ _) (min_le_right _ _)⟩
    · have h1 : min (min m₁ (1 / (4 * K₁))) (min (ε / (2 * ((d : ℝ) + 1))) (am_A0 d)) ≤ 1 / (4 * K₁) :=
        le_trans (min_le_left _ _) (min_le_right _ _)
      rw [le_div_iff₀ (by positivity)] at h1; linarith only [h1]
    · have h1 : min (min m₁ (1 / (4 * K₁))) (min (ε / (2 * ((d : ℝ) + 1))) (am_A0 d)) ≤
          ε / (2 * ((d : ℝ) + 1)) := le_trans (min_le_right _ _) (min_le_left _ _)
      rw [le_div_iff₀ (by positivity)] at h1; linarith only [h1]
  have hc4_le : c_mod * m₀ ^ 2 ≤ 1 / 3 := by
    have h1 : m₀ ^ 2 ≤ am_A0 d ^ 2 := pow_le_pow_left₀ hm₀0.le hm₀_A0 2
    have h2 : c_mod * m₀ ^ 2 ≤ c_mod * am_A0 d ^ 2 := mul_le_mul_of_nonneg_left h1 hc_mod.le
    linarith only [h2, hc_modA]
  obtain ⟨K, hK0, hKK₁, hK_large⟩ :
      ∃ K : ℝ, 0 < K ∧ K₁ ≤ K ∧ 2 ≤ αmin * Real.exp (K * (c_mod * m₀ ^ 2) * m₀) := by
    refine ⟨max K₁ (2 / (αmin * (c_mod * m₀ ^ 2) * m₀)),
      lt_of_lt_of_le hK₁0 (le_max_left _ _), le_max_left _ _, ?_⟩
    set r := max K₁ (2 / (αmin * (c_mod * m₀ ^ 2) * m₀))
    have h1 : 2 / (αmin * (c_mod * m₀ ^ 2) * m₀) ≤ r := le_max_right _ _
    have hpos : 0 < αmin * (c_mod * m₀ ^ 2) * m₀ := by positivity
    have h2 : 2 / αmin ≤ r * (c_mod * m₀ ^ 2) * m₀ := by
      rw [div_le_iff₀ hpos] at h1
      rw [div_le_iff₀ hαmin0]; linarith only [h1]
    have h3 : 2 / αmin ≤ Real.exp (r * (c_mod * m₀ ^ 2) * m₀) :=
      le_trans h2 (by linarith only [Real.add_one_le_exp (r * (c_mod * m₀ ^ 2) * m₀)])
    rwa [div_le_iff₀ hαmin0, mul_comm] at h3
  set E3 := Real.exp (3 * K * am_A0 d)
  have hE3 : 0 < E3 := Real.exp_pos _
  obtain ⟨c, hc0, hc_large, hc_Dlarge, hc_Dsmall⟩ :
      ∃ c : ℝ, 0 < c ∧ c * E3 ≤ 1 ∧
        c * (K ^ 3 * E3 * am_A0 d ^ 2) ≤ K * (ε / 2) ∧
        c * (K ^ 3 * E3) ≤ K * c₃ := by
    refine ⟨min (1 / E3) (min (ε / (2 * K ^ 2 * E3 * (am_A0 d ^ 2 + 1))) (c₃ / (K ^ 2 * E3))),
      lt_min (by positivity) (lt_min (by positivity) (by positivity)), ?_, ?_, ?_⟩
    · have h1 := min_le_left (1 / E3) (min (ε / (2 * K ^ 2 * E3 * (am_A0 d ^ 2 + 1))) (c₃ / (K ^ 2 * E3)))
      rwa [le_div_iff₀ hE3] at h1
    · have h1 : min (1 / E3) (min (ε / (2 * K ^ 2 * E3 * (am_A0 d ^ 2 + 1))) (c₃ / (K ^ 2 * E3))) ≤
          ε / (2 * K ^ 2 * E3 * (am_A0 d ^ 2 + 1)) := le_trans (min_le_right _ _) (min_le_left _ _)
      rw [le_div_iff₀ (by positivity)] at h1
      set c' := min (1 / E3) (min (ε / (2 * K ^ 2 * E3 * (am_A0 d ^ 2 + 1))) (c₃ / (K ^ 2 * E3)))
      have hc'0 : 0 ≤ c' := by positivity
      have h2 : c' * (K ^ 2 * E3 * am_A0 d ^ 2) ≤ ε / 2 := by
        have : 0 ≤ c' * (2 * K ^ 2 * E3) := by positivity
        linarith only [h1, this,
          show c' * (2 * K ^ 2 * E3 * (am_A0 d ^ 2 + 1)) =
            2 * (c' * (K ^ 2 * E3 * am_A0 d ^ 2)) + c' * (2 * K ^ 2 * E3) by ring]
      have h3 := mul_le_mul_of_nonneg_left h2 hK0.le
      linarith only [h3,
        show K * (c' * (K ^ 2 * E3 * am_A0 d ^ 2)) = c' * (K ^ 3 * E3 * am_A0 d ^ 2) by ring]
    · have h1 : min (1 / E3) (min (ε / (2 * K ^ 2 * E3 * (am_A0 d ^ 2 + 1))) (c₃ / (K ^ 2 * E3))) ≤
          c₃ / (K ^ 2 * E3) := le_trans (min_le_right _ _) (min_le_right _ _)
      rw [le_div_iff₀ (by positivity)] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 hK0.le
      linarith only [h2,
        show K * (min (1 / E3) (min (ε / (2 * K ^ 2 * E3 * (am_A0 d ^ 2 + 1))) (c₃ / (K ^ 2 * E3))) * (K ^ 2 * E3)) =
          min (1 / E3) (min (ε / (2 * K ^ 2 * E3 * (am_A0 d ^ 2 + 1))) (c₃ / (K ^ 2 * E3))) * (K ^ 3 * E3) by ring]
  refine ⟨b, c, K, hb2, hc0, hK0, ?_⟩
  intro lam hl0 hl y hy
  have hmod_lam : ∀ u v : Fin d → ℝ, (∀ i, 0 ≤ u i) → (∀ i, u i ≤ am_A0 d) →
      (∀ i, 0 ≤ v i) → (∀ i, v i ≤ am_A0 d) → ∀ r ≤ am_A0 d, (∀ i, |u i - v i| ≤ r) →
        |SCRP.angA lam u - SCRP.angA lam v| ≤ r * (1 - c_mod * r ^ 2) := fun u v hu0 huA hv0 hvA r hr huv => by
    rw [SCRP.angA_eq_angF, SCRP.angA_eq_angF]
    exact hmod lam hl0 hl u v hu0 huA hv0 hvA r hr huv
  have hsum_le_one : ∀ α : Fin d → ℝ, (∀ i, 0 ≤ α i) → (d : ℝ) ^ (b - 1) * ∑ i, α i ^ b ≤ 1 →
      ∑ i, α i ≤ 1 := by
    intro α hα0 hαb
    have hrm : SCAng.rowMean b (fun i => (d : ℝ) * α i) ≤ 1 := by
      unfold SCAng.rowMean
      have e : ∀ i, ((d : ℝ) * α i) ^ b = (d : ℝ) ^ b * α i ^ b := fun i =>
        Real.mul_rpow hdpos.le (hα0 i)
      simp only [e, ← mul_sum, ← mul_assoc]
      have hd_eq : (d : ℝ)⁻¹ * (d : ℝ) ^ b = (d : ℝ) ^ (b - 1) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hdpos]; congr 1; ring
      rwa [hd_eq]
    have h1 := SCAng.rowMean_le_one_of_le (by omega : 1 ≤ d)
      (fun i => mul_nonneg hdpos.le (hα0 i)) zero_lt_one (by linarith only [hb2]) hrm
    unfold SCAng.rowMean at h1
    simp only [Real.rpow_one, ← mul_sum, ← mul_assoc, inv_mul_cancel₀ hdpos.ne', one_mul] at h1
    exact h1
  -- Case split on D(λ, y) ≥ δ₀ vs D(λ, y) < δ₀
  by_cases hD : δ₀ ≤ p16_D d lam y
  · -- Large D regime: α_i = a_i(λ, y) + ε
    let α : Fin d → ℝ := fun i => p16_a lam y i + ε
    have hα0 : ∀ i, 0 ≤ α i := fun i => add_nonneg (p16_a_nonneg lam (fun j => (hy j).1) i) hε0.le
    have hαmin : ∀ i, αmin ≤ α i := fun i =>
      le_trans hαmin_ε (le_add_of_nonneg_left (p16_a_nonneg lam (fun j => (hy j).1) i))
    have hαb : (d : ℝ) ^ (b - 1) * ∑ i, α i ^ b ≤ 1 := by
      have hlip : ∀ i, α i ^ b - p16_a lam y i ^ b ≤ b * (2 : ℝ) ^ (b - 1) * ε := by
        intro i
        have ha0 := p16_a_nonneg lam (fun j => (hy j).1) i
        have ha1 : p16_a lam y i ≤ 1 := le_trans (le_abs_self _) (p16_a_le_one lam y i)
        have h1 := p16_rpow_lip (p := b) (M := 2) (by linarith only [hb2]) ha0
          (by linarith only [ha1]) (hα0 i) (by show p16_a lam y i + ε ≤ 2; linarith only [ha1, hε1])
        have hd_eq : α i - p16_a lam y i = ε := by dsimp only [α]; ring
        rw [hd_eq, abs_of_pos hε0] at h1
        exact le_trans (le_abs_self _) h1
      have hsum_lip : ∑ i, α i ^ b ≤ ∑ i, p16_a lam y i ^ b + (d : ℝ) * (b * (2 : ℝ) ^ (b - 1) * ε) := by
        have h1 : ∑ i, (α i ^ b - p16_a lam y i ^ b) ≤ ∑ _i : Fin d, b * (2 : ℝ) ^ (b - 1) * ε :=
          sum_le_sum fun i _ => hlip i
        rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
        linarith only [h1]
      have hpow := hdef lam hl0 hl y hy
      have hd_eq : (d : ℝ) ^ (b - 1) * (d : ℝ) = (d : ℝ) ^ b := by
        conv_lhs => rhs; rw [← Real.rpow_one (d : ℝ)]
        rw [← Real.rpow_add hdpos]; congr 1; ring
      calc (d : ℝ) ^ (b - 1) * ∑ i, α i ^ b
          ≤ (d : ℝ) ^ (b - 1) * (∑ i, p16_a lam y i ^ b + (d : ℝ) * (b * (2 : ℝ) ^ (b - 1) * ε)) :=
            mul_le_mul_of_nonneg_left hsum_lip (Real.rpow_nonneg hdpos.le _)
        _ = (d : ℝ) ^ (b - 1) * ∑ i, p16_a lam y i ^ b +
              ((d : ℝ) ^ (b - 1) * (d : ℝ)) * b * (2 : ℝ) ^ (b - 1) * ε := by ring
        _ = (d : ℝ) ^ (b - 1) * ∑ i, p16_a lam y i ^ b +
              (d : ℝ) ^ b * b * (2 : ℝ) ^ (b - 1) * ε := by rw [hd_eq]
        _ ≤ (1 - c₀ * p16_D d lam y) + c₀ * δ₀ := add_le_add hpow hε_bd
        _ ≤ 1 := by nlinarith only [hD, hc₀]
    have hα1 : ∑ i, α i ≤ 1 := hsum_le_one α hα0 hαb
    refine ⟨α, hα0, hαb, fun y' hy' => ?_⟩
    obtain ⟨s, x, hs2, hx_le, hys, hred⟩ := p16_one_sided_reduction (lam := lam) hy hy'
    have hne : (univ : Finset (Fin d)).Nonempty := ⟨⟨0, by omega⟩, mem_univ _⟩
    obtain ⟨k_max, -, hk_max⟩ := exists_max_image univ x hne
    set m := x k_max
    have hx : ∀ i, 0 ≤ x i ∧ x i ≤ m := fun i => ⟨(hx_le i).1, hk_max i (mem_univ i)⟩
    have hmono_lhs : psiK K |SCRP.angA lam y - SCRP.angA lam y'| +
        c * psiK K |SCRP.angA lam y - SCRP.angA lam y'| ^ 3 ≤
        psiK K |SCRP.angA lam (fun i => y i + s * x i) - SCRP.angA lam y| +
        c * psiK K |SCRP.angA lam (fun i => y i + s * x i) - SCRP.angA lam y| ^ 3 := by
      have hp1 := p16_psiK_mono hK0.le hred
      have hp0 := p16_psiK_nonneg hK0.le (abs_nonneg (SCRP.angA lam y - SCRP.angA lam y'))
      have hp3 := pow_le_pow_left₀ hp0 hp1 3
      linarith only [hp1, mul_le_mul_of_nonneg_left hp3 hc0.le]
    have hmono_rhs : ∑ i, α i * psiK K (x i) ≤ ∑ i, α i * psiK K |y i - y' i| :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (p16_psiK_mono hK0.le (hx_le i).2) (hα0 i)
    refine le_trans hmono_lhs (le_trans ?_ hmono_rhs)
    by_cases hm_ge : m₀ ≤ m
    · exact p16_large_m_case hd hc_mod hm₀0 hαmin0 hαmin1 hK0 hc0 hc4_le hK_large hc_large
        hmod_lam hy hαmin hs2 hx ⟨k_max, rfl⟩ hys hm_ge
    · push Not at hm_ge
      have hm_eps : ((d : ℝ) + 1) * m ≤ ε / 2 :=
        le_trans (mul_le_mul_of_nonneg_left hm_ge.le (by positivity)) hm₀_ε
      exact p16_large_D_small_m hε0 hK0 hc0 hl0 hs2 hm_eps (le_trans hm_ge.le hm₀_A0)
        hc_Dlarge hy hx ⟨k_max, rfl⟩ hys hα1
  · -- Small D regime: α_i = B(y) β_i(y)
    push Not at hD
    have hsum_y_le_D : ∑ i, (y i - am_y0 d) ^ 2 ≤ p16_D d lam y := by
      unfold p16_D
      have : 0 ≤ 1 - lam / lamc d := by rw [sub_nonneg, div_le_one (lamc_pos hd)]; exact hl
      linarith only [this]
    have hy_nbhd : ∀ i, |y i - am_y0 d| ≤ 1 / (4 * Real.sqrt d) := fun i => by
      have h1 : (y i - am_y0 d) ^ 2 ≤ p16_D d lam y :=
        le_trans (single_le_sum (f := fun j => (y j - am_y0 d) ^ 2) (fun j _ => sq_nonneg _) (mem_univ i))
          hsum_y_le_D
      have h2 : (y i - am_y0 d) ^ 2 ≤ γ₀ ^ 2 := le_trans h1 (le_trans hD.le hδ_le)
      rw [← sq_abs] at h2
      have h84 : 1 / (8 * Real.sqrt d) ≤ 1 / (4 * Real.sqrt d) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith only [hsd]
      exact le_trans (le_of_sq_le_sq h2 hγ0.le) (le_trans hγ_sd h84)
    obtain ⟨_, _, hyβ, hyβsum, hyW, hyB⟩ := p16_beta_bounds hd (by linarith only [hb2] : 1 ≤ b) hy_nbhd
    let α : Fin d → ℝ := fun i => p16_B d b y * p16_beta y i
    have hα0 : ∀ i, 0 ≤ α i := fun i =>
      mul_nonneg (by linarith only [hyB.1]) (le_trans (by positivity) (hyβ i).1)
    have hαmin : ∀ i, αmin ≤ α i := fun i => by
      refine le_trans hαmin_d ?_
      calc 1 / (4 * (d : ℝ)) = (1 / 2) * (1 / (2 * (d : ℝ))) := by ring
        _ ≤ p16_B d b y * p16_beta y i := mul_le_mul hyB.1 (hyβ i).1 (by positivity) (by linarith only [hyB.1])
    have hαb : (d : ℝ) ^ (b - 1) * ∑ i, α i ^ b ≤ 1 := by
      have hWpos : 0 < (d : ℝ) ^ (b - 1) * ∑ i, p16_beta y i ^ b := by linarith only [hyW]
      have h1 : ∑ i, α i ^ b = p16_B d b y ^ b * ∑ i, p16_beta y i ^ b := by
        rw [mul_sum]
        refine sum_congr rfl fun i _ =>
          Real.mul_rpow (by linarith only [hyB.1]) (le_trans (by positivity) (hyβ i).1)
      have hBp : p16_B d b y ^ b = ((d : ℝ) ^ (b - 1) * ∑ i, p16_beta y i ^ b)⁻¹ := by
        unfold p16_B
        rw [← Real.rpow_mul hWpos.le, show -(1 / b) * b = -1 by field_simp, Real.rpow_neg_one]
      rw [h1, ← mul_assoc, mul_comm ((d : ℝ) ^ (b - 1)), mul_assoc, hBp, inv_mul_cancel₀ hWpos.ne']
    refine ⟨α, hα0, hαb, fun y' hy' => ?_⟩
    obtain ⟨s, x, hs2, hx_le, hys, hred⟩ := p16_one_sided_reduction (lam := lam) hy hy'
    have hne : (univ : Finset (Fin d)).Nonempty := ⟨⟨0, by omega⟩, mem_univ _⟩
    obtain ⟨k_max, -, hk_max⟩ := exists_max_image univ x hne
    set m := x k_max
    have hx : ∀ i, 0 ≤ x i ∧ x i ≤ m := fun i => ⟨(hx_le i).1, hk_max i (mem_univ i)⟩
    have hm0 : 0 ≤ m := (hx k_max).1
    have hmono_lhs : psiK K |SCRP.angA lam y - SCRP.angA lam y'| +
        c * psiK K |SCRP.angA lam y - SCRP.angA lam y'| ^ 3 ≤
        psiK K |SCRP.angA lam (fun i => y i + s * x i) - SCRP.angA lam y| +
        c * psiK K |SCRP.angA lam (fun i => y i + s * x i) - SCRP.angA lam y| ^ 3 := by
      have hp1 := p16_psiK_mono hK0.le hred
      have hp0 := p16_psiK_nonneg hK0.le (abs_nonneg (SCRP.angA lam y - SCRP.angA lam y'))
      have hp3 := pow_le_pow_left₀ hp0 hp1 3
      linarith only [hp1, mul_le_mul_of_nonneg_left hp3 hc0.le]
    have hmono_rhs : ∑ i, α i * psiK K (x i) ≤ ∑ i, α i * psiK K |y i - y' i| :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (p16_psiK_mono hK0.le (hx_le i).2) (hα0 i)
    refine le_trans hmono_lhs (le_trans ?_ hmono_rhs)
    by_cases hm_ge : m₀ ≤ m
    · exact p16_large_m_case hd hc_mod hm₀0 hαmin0 hαmin1 hK0 hc0 hc4_le hK_large hc_large
        hmod_lam hy hαmin hs2 hx ⟨k_max, rfl⟩ hys hm_ge
    · push Not at hm_ge
      have hm_A0 : m ≤ am_A0 d := le_trans hm_ge.le hm₀_A0
      have hK₁m : K₁ * m ≤ 1 / 4 := le_trans (mul_le_mul_of_nonneg_left hm_ge.le hK₁0.le) hm₀_K1
      have hdisp := hsmallD lam hl0 hl y hy hD s hs2 x m hx ⟨k_max, rfl⟩ hys (le_trans hm_ge.le hm₀_m1)
      have ha_le_m : |SCRP.angA lam (fun i => y i + s * x i) - SCRP.angA lam y| ≤ m := by
        have hsabs : |s| = 1 := by rw [← Real.sqrt_sq_eq_abs, hs2, Real.sqrt_one]
        have h1 := hmod_lam (fun i => y i + s * x i) y
          (fun i => (hys i).1) (fun i => (hys i).2) (fun i => (hy i).1) (fun i => (hy i).2)
          m hm_A0 (fun i => by
            have e : y i + s * x i - y i = s * x i := by ring
            rw [e, abs_mul, hsabs, one_mul, abs_of_nonneg (hx i).1]; exact (hx i).2)
        have h2 : 0 ≤ c_mod * m ^ 2 := by positivity
        nlinarith only [h1, h2, hm0]
      exact p16_small_D_small_m hc₃ hK₁0 hK₁C hKK₁ hc0 hK₁m hm_A0 hc_Dsmall
        hyB.1 hyB.2 (fun i => le_trans (by positivity) (hyβ i).1) hyβsum hx hm0 hdisp ha_le_m

end CritFPTAS.SCCutsSparse.N
