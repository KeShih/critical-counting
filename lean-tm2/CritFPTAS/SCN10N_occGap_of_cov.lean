import CritFPTAS.SCN10Defs

/-!
# SCN10 node proof: `occGap_of_cov`

Proves the frozen node `SCN10Nodes.occGap_of_cov` (`proof/levels.md:133`,
`SCN10Nodes.lean:708-709`).
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CritFPTAS.SCN10

open Finset CritFPTAS.SCClock

section Helpers

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

private lemma hcE_sum_aux {α : Type*} (b : V → ℝ) (T : Finset V) (S : Finset α)
    (F : α → Finset V → ℝ) :
    hcE G b T (fun J => ∑ a ∈ S, F a J) = ∑ a ∈ S, hcE G b T (F a) := by
  unfold hcE
  rw [← sum_div]
  congr 1
  simp_rw [mul_sum]
  exact sum_comm

private lemma hcE_congr_fn_aux (b : V → ℝ) (T : Finset V) {f f' : Finset V → ℝ}
    (hf : ∀ J ∈ indepSets G T, f J = f' J) :
    hcE G b T f = hcE G b T f' := by
  unfold hcE
  congr 1
  exact sum_congr rfl fun J hJ => by rw [hf J hJ]

private lemma sub_le_mul_log_sub_aux {x m : ℝ} (hx : 0 ≤ x) (hm : 0 < m) :
    x - m ≤ x * Real.log x - x * Real.log m := by
  rcases hx.eq_or_lt with rfl | h
  · simp; linarith
  · have h1 : Real.log (m / x) ≤ m / x - 1 := Real.log_le_sub_one_of_pos (div_pos hm h)
    rw [Real.log_div hm.ne' h.ne'] at h1
    have h2 : x * (Real.log m - Real.log x) ≤ x * (m / x - 1) := mul_le_mul_of_nonneg_left h1 hx
    have h3 : x * (m / x - 1) = m - x := by field_simp
    linarith

/-- `SCN10Nodes.lean:506`: entropy `hcEnt` of a nonnegative function is nonnegative. -/
private theorem hcEnt_nonneg_aux {b : V → ℝ} (hb : ∀ v, 0 ≤ b v) (T : Finset V)
    (g : Finset V → ℝ) (hg : ∀ J ∈ indepSets G T, 0 ≤ g J) : 0 ≤ hcEnt G b T g := by
  set m := hcE G b T g with hm_def
  have hZ : 0 < Zw G b T := Zw_pos hb T
  have hm0 : 0 ≤ m := hcE_nonneg hb hg
  rcases hm0.eq_or_lt with h0 | hm
  · have hm_zero : m = 0 := h0.symm
    have hsum0 : ∑ J ∈ indepSets G T, (∏ v ∈ J, b v) * g J = 0 := by
      have : (∑ J ∈ indepSets G T, (∏ v ∈ J, b v) * g J) / Zw G b T = 0 := hm_zero
      exact (div_eq_zero_iff.mp this).resolve_right hZ.ne'
    have hterm0 : ∀ J ∈ indepSets G T, (∏ v ∈ J, b v) * g J = 0 :=
      (sum_eq_zero_iff_of_nonneg fun J hJ =>
        mul_nonneg (prod_nonneg fun v _ => hb v) (hg J hJ)).mp hsum0
    have hent0 : hcEnt G b T g = 0 := by
      unfold hcEnt
      rw [← hm_def, hm_zero, zero_mul, sub_zero]
      unfold hcE
      rw [div_eq_zero_iff]
      left
      refine sum_eq_zero fun J hJ => ?_
      rw [← mul_assoc, hterm0 J hJ, zero_mul]
    rw [hent0]
  · have hmono : hcE G b T (fun J => g J - m) ≤
        hcE G b T (fun J => g J * Real.log (g J) - g J * Real.log m) :=
      hcE_mono hb fun J hJ => sub_le_mul_log_sub_aux (hg J hJ) hm
    have hlhs : hcE G b T (fun J => g J - m) = 0 := by
      unfold hcE
      have hsub : ∑ J ∈ indepSets G T, (∏ v ∈ J, b v) * (g J - m) =
          (∑ J ∈ indepSets G T, (∏ v ∈ J, b v) * g J) - Zw G b T * m := by
        unfold Zw
        rw [sum_mul, ← sum_sub_distrib]
        exact sum_congr rfl fun J _ => by ring
      rw [hsub, sub_div, mul_div_cancel_left₀ _ hZ.ne']
      exact sub_self m
    have hrhs : hcE G b T (fun J => g J * Real.log (g J) - g J * Real.log m) = hcEnt G b T g := by
      unfold hcEnt hcE
      have hsub :
          ∑ J ∈ indepSets G T, (∏ v ∈ J, b v) * (g J * Real.log (g J) - g J * Real.log m) =
            (∑ J ∈ indepSets G T, (∏ v ∈ J, b v) * (g J * Real.log (g J))) -
              (∑ J ∈ indepSets G T, (∏ v ∈ J, b v) * g J) * Real.log m := by
        rw [sum_mul, ← sum_sub_distrib]
        exact sum_congr rfl fun J _ => by ring
      rw [hsub, sub_div, mul_div_right_comm]
      rfl
    linarith

/-- `SCN10Nodes.lean:634`: Schur bound for a symmetric kernel with bounded absolute row sums. -/
private theorem quad_le_rowsum_aux (T : Finset V) (c : V → V → ℝ) (hsym : ∀ x y, c x y = c y x)
    {R : ℝ} (hR : ∀ x ∈ T, ∑ y ∈ T, |c x y| ≤ R) (h : V → ℝ) :
    ∑ x ∈ T, ∑ y ∈ T, h x * h y * c x y ≤ R * ∑ x ∈ T, h x ^ 2 := by
  have hpt : ∀ x y, h x * h y * c x y ≤ (h x ^ 2 + h y ^ 2) / 2 * |c x y| := by
    intro x y
    have h1 : h x * h y * c x y ≤ |h x * h y| * |c x y| := by
      rw [← abs_mul]; exact le_abs_self _
    have h2 : |h x * h y| ≤ (h x ^ 2 + h y ^ 2) / 2 := by
      rw [abs_mul]
      nlinarith [sq_nonneg (|h x| - |h y|), sq_abs (h x), sq_abs (h y)]
    exact le_trans h1 (mul_le_mul_of_nonneg_right h2 (abs_nonneg _))
  have hsplit : ∑ x ∈ T, ∑ y ∈ T, (h x ^ 2 + h y ^ 2) / 2 * |c x y| =
      (∑ x ∈ T, h x ^ 2 * ∑ y ∈ T, |c x y| + ∑ y ∈ T, h y ^ 2 * ∑ x ∈ T, |c x y|) / 2 := by
    have e1 : ∑ x ∈ T, ∑ y ∈ T, (h x ^ 2 + h y ^ 2) / 2 * |c x y| =
        (∑ x ∈ T, ∑ y ∈ T, h x ^ 2 * |c x y| + ∑ x ∈ T, ∑ y ∈ T, h y ^ 2 * |c x y|) / 2 := by
      rw [← sum_add_distrib, sum_div]
      refine sum_congr rfl fun x _ => ?_
      rw [← sum_add_distrib, sum_div]
      exact sum_congr rfl fun y _ => by ring
    have e2 : ∑ x ∈ T, ∑ y ∈ T, h x ^ 2 * |c x y| = ∑ x ∈ T, h x ^ 2 * ∑ y ∈ T, |c x y| := by
      simp only [mul_sum]
    have e3 : ∑ x ∈ T, ∑ y ∈ T, h y ^ 2 * |c x y| = ∑ y ∈ T, h y ^ 2 * ∑ x ∈ T, |c x y| := by
      rw [sum_comm]; simp only [mul_sum]
    rw [e1, e2, e3]
  have hA : ∑ x ∈ T, h x ^ 2 * ∑ y ∈ T, |c x y| ≤ ∑ x ∈ T, h x ^ 2 * R :=
    sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (hR x hx) (sq_nonneg _)
  have hB : ∑ y ∈ T, h y ^ 2 * ∑ x ∈ T, |c x y| ≤ ∑ y ∈ T, h y ^ 2 * R := by
    refine sum_le_sum fun y hy => mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    simpa [hsym _ y] using hR y hy
  calc ∑ x ∈ T, ∑ y ∈ T, h x * h y * c x y
      ≤ ∑ x ∈ T, ∑ y ∈ T, (h x ^ 2 + h y ^ 2) / 2 * |c x y| :=
        sum_le_sum fun x _ => sum_le_sum fun y _ => hpt x y
    _ = _ := hsplit
    _ ≤ (∑ x ∈ T, h x ^ 2 * R + ∑ y ∈ T, h y ^ 2 * R) / 2 := by linarith
    _ = R * ∑ x ∈ T, h x ^ 2 := by rw [← sum_mul]; ring

/-- `SCN10Nodes.lean:680`: variance of `⟨h, σ⟩` equals the covariance quadratic form. -/
private theorem hcVar_lin_aux {b : V → ℝ} (_hb : ∀ v, 0 ≤ b v) (T : Finset V) (h : V → ℝ) :
    hcVar G b T (linStat h) = ∑ x ∈ T, ∑ y ∈ T, h x * h y * hcCov G b T (occ x) (occ y) := by
  have hlin : ∀ J ∈ indepSets G T, linStat h J = ∑ z ∈ T, h z * occ z J := by
    intro J hJ
    have hJT : J ⊆ T := (mem_indepSets.mp hJ).1
    unfold linStat occ
    calc ∑ z ∈ J, h z
        = ∑ z ∈ J, h z * (if z ∈ J then (1 : ℝ) else 0) :=
          sum_congr rfl fun z hz => by simp [hz]
      _ = ∑ z ∈ T, h z * (if z ∈ J then (1 : ℝ) else 0) :=
          sum_subset hJT fun z _ hz => by simp [hz]
  have hmean : hcE G b T (linStat h) = ∑ x ∈ T, h x * hcE G b T (occ x) := by
    rw [hcE_congr_fn_aux b T hlin, hcE_sum_aux]
    exact sum_congr rfl fun x _ => hcE_const_mul b T (h x) (occ x)
  have hsq : hcE G b T (fun J => linStat h J ^ 2) =
      ∑ x ∈ T, ∑ y ∈ T, h x * h y * hcE G b T (fun J => occ x J * occ y J) := by
    have hpt : ∀ J ∈ indepSets G T,
        linStat h J ^ 2 = ∑ x ∈ T, ∑ y ∈ T, h x * h y * (occ x J * occ y J) := by
      intro J hJ
      rw [sq, hlin J hJ, sum_mul_sum]
      exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
    rw [hcE_congr_fn_aux b T hpt, hcE_sum_aux]
    refine sum_congr rfl fun x _ => ?_
    rw [hcE_sum_aux]
    exact sum_congr rfl fun y _ => hcE_const_mul b T (h x * h y) (fun J => occ x J * occ y J)
  have hmean_sq : hcE G b T (linStat h) ^ 2 =
      ∑ x ∈ T, ∑ y ∈ T, h x * h y * (hcE G b T (occ x) * hcE G b T (occ y)) := by
    rw [hmean, sq, sum_mul_sum]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
  unfold hcVar hcCov
  rw [hsq, hmean_sq, ← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun y _ => by ring

/-- `SCN10Nodes.lean:687`: uniform variance bound along the tilted segment bounds the log-MGF. -/
private theorem logmgf_le_aux {b : V → ℝ} (hb : ∀ v, 0 ≤ b v) (T : Finset V) (h : V → ℝ) {M : ℝ}
    (hvar : ∀ θ ∈ Set.Icc (0 : ℝ) 1, hcVar G (tiltAct b h θ) T (linStat h) ≤ M) :
    Real.log (hcE G b T (fun J => Real.exp (linStat h J))) ≤ hcE G b T (linStat h) + M / 2 := by
  let X : Finset V → ℝ := linStat h
  let Z : ℝ → ℝ := fun θ => ∑ J ∈ indepSets G T, (∏ v ∈ J, b v) * Real.exp (θ * X J)
  let Z₁ : ℝ → ℝ := fun θ => ∑ J ∈ indepSets G T, (∏ v ∈ J, b v) * (X J * Real.exp (θ * X J))
  let Z₂ : ℝ → ℝ := fun θ => ∑ J ∈ indepSets G T, (∏ v ∈ J, b v) * (X J ^ 2 * Real.exp (θ * X J))
  have hwt : ∀ θ (J : Finset V),
      (∏ v ∈ J, b v) * Real.exp (θ * X J) = ∏ v ∈ J, tiltAct b h θ v := by
    intro θ J
    dsimp only [X]
    unfold linStat tiltAct
    rw [mul_sum, Real.exp_sum, ← prod_mul_distrib]
  have htb : ∀ θ v, 0 ≤ tiltAct b h θ v := fun θ v => mul_nonneg (hb v) (Real.exp_pos _).le
  have hZ_eq : ∀ θ, Z θ = Zw G (tiltAct b h θ) T := fun θ =>
    sum_congr rfl fun J _ => hwt θ J
  have hZpos : ∀ θ, 0 < Z θ := fun θ => hZ_eq θ ▸ Zw_pos (htb θ) T
  have hZ0 : Z 0 = Zw G b T := by simp [Z, Zw]
  have hZ1 : Z 1 / Z 0 = hcE G b T (fun J => Real.exp (linStat h J)) := by
    rw [hZ0]; simp [Z, X, hcE]
  have hZ₁_div : ∀ θ, Z₁ θ / Z θ = hcE G (tiltAct b h θ) T X := by
    intro θ
    rw [hZ_eq θ]
    unfold hcE
    congr 1
    refine sum_congr rfl fun J _ => ?_
    rw [← hwt θ J]; ring
  have hZ₂_div : ∀ θ, Z₂ θ / Z θ = hcE G (tiltAct b h θ) T (fun J => X J ^ 2) := by
    intro θ
    rw [hZ_eq θ]
    unfold hcE
    congr 1
    refine sum_congr rfl fun J _ => ?_
    rw [← hwt θ J]; ring
  have hμ0 : Z₁ 0 / Z 0 = hcE G b T (linStat h) := by rw [hZ0]; simp [Z₁, X, hcE]
  have hZd : ∀ θ, HasDerivAt Z (Z₁ θ) θ := by
    intro θ
    refine HasDerivAt.fun_sum fun J _ => ?_
    have h1 : HasDerivAt (fun u => u * X J) (X J) θ := by
      simpa using (hasDerivAt_id θ).mul_const (X J)
    exact (h1.exp.const_mul (∏ v ∈ J, b v)).congr_deriv (by ring)
  have hZ₁d : ∀ θ, HasDerivAt Z₁ (Z₂ θ) θ := by
    intro θ
    refine HasDerivAt.fun_sum fun J _ => ?_
    have h1 : HasDerivAt (fun u => u * X J) (X J) θ := by
      simpa using (hasDerivAt_id θ).mul_const (X J)
    exact ((h1.exp.const_mul (X J)).const_mul (∏ v ∈ J, b v)).congr_deriv (by ring)
  let μ : ℝ → ℝ := fun θ => Z₁ θ / Z θ
  have hμd : ∀ θ, HasDerivAt μ (hcVar G (tiltAct b h θ) T X) θ := by
    intro θ
    refine ((hZ₁d θ).div (hZd θ) (hZpos θ).ne').congr_deriv ?_
    have hZne : Z θ ≠ 0 := (hZpos θ).ne'
    unfold hcVar
    rw [← hZ₂_div θ, ← hZ₁_div θ]
    field_simp
  let ψ : ℝ → ℝ := fun θ => μ θ - μ 0 - M * θ
  have hψd : ∀ θ, HasDerivAt ψ (hcVar G (tiltAct b h θ) T X - M) θ := by
    intro θ
    have h1 : HasDerivAt (fun u => μ u - μ 0) (hcVar G (tiltAct b h θ) T X) θ :=
      (hμd θ).sub_const (μ 0)
    have h2 : HasDerivAt (fun u => M * u) M θ := by
      simpa using (hasDerivAt_id θ).const_mul M
    exact h1.sub h2
  have hψ_anti : AntitoneOn ψ (Set.Icc (0 : ℝ) 1) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc (0 : ℝ) 1)
      (fun θ _ => (hψd θ).continuousAt.continuousWithinAt)
      (fun θ _ => (hψd θ).hasDerivWithinAt)
      (fun θ hθ => sub_nonpos.mpr (hvar θ (interior_subset hθ)))
  have hψ_nonpos : ∀ θ ∈ Set.Icc (0 : ℝ) 1, ψ θ ≤ 0 := by
    intro θ hθ
    have h0 : ψ 0 = 0 := by simp [ψ]
    rw [← h0]
    exact hψ_anti ⟨le_rfl, zero_le_one⟩ hθ hθ.1
  let φ : ℝ → ℝ := fun θ => Real.log (Z θ) - Real.log (Z 0) - μ 0 * θ - M / 2 * θ ^ 2
  have hφd : ∀ θ, HasDerivAt φ (ψ θ) θ := by
    intro θ
    have h1 : HasDerivAt (fun u => Real.log (Z u) - Real.log (Z 0)) (μ θ) θ :=
      ((hZd θ).log (hZpos θ).ne').sub_const (Real.log (Z 0))
    have h2 : HasDerivAt (fun u => μ 0 * u) (μ 0) θ := by
      simpa using (hasDerivAt_id θ).const_mul (μ 0)
    have h3 : HasDerivAt (fun u => M / 2 * u ^ 2) (M * θ) θ := by
      have hsq : HasDerivAt (fun u : ℝ => u ^ 2) (2 * θ) θ := by
        simpa using hasDerivAt_pow 2 θ
      exact (hsq.const_mul (M / 2)).congr_deriv (by ring)
    exact (h1.sub h2).sub h3
  have hφ_anti : AntitoneOn φ (Set.Icc (0 : ℝ) 1) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc (0 : ℝ) 1)
      (fun θ _ => (hφd θ).continuousAt.continuousWithinAt)
      (fun θ _ => (hφd θ).hasDerivWithinAt)
      (fun θ hθ => hψ_nonpos θ (interior_subset hθ))
  have hφ1 : φ 1 ≤ φ 0 := hφ_anti ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  have hφ0 : φ 0 = 0 := by simp [φ]
  rw [hφ0] at hφ1
  have hlog : Real.log (hcE G b T (fun J => Real.exp (linStat h J))) =
      Real.log (Z 1) - Real.log (Z 0) := by
    rw [← hZ1, Real.log_div (hZpos 1).ne' (hZpos 0).ne']
  rw [hlog, ← hμ0]
  have hφ1' : Real.log (Z 1) - Real.log (Z 0) - μ 0 - M / 2 ≤ 0 := by simpa [φ] using hφ1
  linarith

/-- `SCN10Nodes.lean:695`: hard-core entropy duality `E_ν F ≤ Ent_π g / π(g) + log E_π e^F`. -/
private theorem dv_hc_aux {b : V → ℝ} (hb : ∀ v, 0 ≤ b v) (T : Finset V) (g : Finset V → ℝ)
    (hg : ∀ J, 0 ≤ g J) (hm : 0 < hcE G b T g) (F : Finset V → ℝ) :
    hcE G b T (fun J => g J * F J) / hcE G b T g ≤
      hcEnt G b T g / hcE G b T g + Real.log (hcE G b T (fun J => Real.exp (F J))) := by
  set Z := Zw G b T with hZ_def
  have hZ : 0 < Z := Zw_pos hb T
  set m := hcE G b T g with hm_def
  let μ : ↥(indepSets G T) → ℝ := fun J => (∏ v ∈ J.1, b v) / Z
  let ν : ↥(indepSets G T) → ℝ := fun J => μ J * g J.1 / m
  have hμ : ∀ J : ↥(indepSets G T), 0 ≤ μ J := fun J =>
    div_nonneg (prod_nonneg fun v _ => hb v) hZ.le
  have hν : ∀ J : ↥(indepSets G T), 0 ≤ ν J := fun J =>
    div_nonneg (mul_nonneg (hμ J) (hg J.1)) hm.le
  have hsum_μ : ∀ f : Finset V → ℝ, ∑ J : ↥(indepSets G T), μ J * f J.1 = hcE G b T f := by
    intro f
    dsimp only [μ]
    rw [Finset.sum_coe_sort (indepSets G T) (fun J => ((∏ v ∈ J, b v) / Z) * f J)]
    unfold hcE
    rw [sum_div]
    refine sum_congr rfl fun J _ => ?_
    rw [hZ_def]; ring
  have hν1 : ∑ J : ↥(indepSets G T), ν J = 1 := by
    calc ∑ J : ↥(indepSets G T), ν J
        = (∑ J : ↥(indepSets G T), μ J * g J.1) / m := by dsimp only [ν]; rw [← sum_div]
      _ = m / m := by rw [hsum_μ g]
      _ = 1 := div_self hm.ne'
  have hac : ∀ J : ↥(indepSets G T), μ J = 0 → ν J = 0 := fun J h => by simp [ν, h]
  have hdv := SCProb.dv_gibbs ν μ (fun J => F J.1) hν hν1 hμ hac
  have hlhs : ∑ J : ↥(indepSets G T), ν J * F J.1 = hcE G b T (fun J => g J * F J) / m := by
    have hrew : ∀ J : ↥(indepSets G T), ν J * F J.1 = (μ J * (g J.1 * F J.1)) / m := by
      intro J; dsimp only [ν]; ring
    simp_rw [hrew]
    rw [← sum_div, hsum_μ (fun J => g J * F J)]
  have hkl : SCProb.kl ν μ = hcEnt G b T g / m := by
    unfold SCProb.kl
    have hterm : ∀ J : ↥(indepSets G T),
        ν J * Real.log (ν J / μ J) =
          (μ J * (g J.1 * Real.log (g J.1)) - μ J * g J.1 * Real.log m) / m := by
      intro J
      rcases (hμ J).eq_or_lt with h0 | hμpos
      · have hμ0 : μ J = 0 := h0.symm
        simp [ν, hμ0]
      · rcases (hg J.1).eq_or_lt with hg0 | hgpos
        · have hg0' : g J.1 = 0 := hg0.symm
          simp [ν, hg0']
        · have hdiv : ν J / μ J = g J.1 / m := by
            dsimp only [ν]
            field_simp [hμpos.ne', hm.ne']
          rw [hdiv, Real.log_div hgpos.ne' hm.ne']
          dsimp only [ν]
          ring
    simp_rw [hterm]
    rw [← sum_div, sum_sub_distrib, ← sum_mul, hsum_μ (fun J => g J * Real.log (g J)), hsum_μ g]
    unfold hcEnt
    rfl
  rw [hlhs, hkl, hsum_μ (fun J => Real.exp (F J))] at hdv
  exact hdv

end Helpers

/-- `proof/levels.md:133`: covariance row-sum bound implies the occupancy-gap entropy bound. -/
theorem occGap_of_cov_proof {d : ℕ} (hd : 2 ≤ d) {C : ℝ} (hC : 0 < C) (hrow : CovRowBound.{uV} d C)
    {T₀ : ℝ} (hT₀ : 0 < T₀) : OccGapBound.{uV} d T₀ (4 + 2 * C * (T₀ + 1)) := by
  intro V _ _ G _ hdeg T s hs hsT g hg
  set b : V → ℝ := fun _ => lamc d * Real.exp (-s) with hb_def
  have hlc : 0 < lamc d := lamc_pos hd
  have hb : ∀ v, 0 ≤ b v := fun _ => mul_nonneg hlc.le (Real.exp_pos _).le
  set m : ℝ := hcE G b T g with hm_def
  have hm0 : 0 ≤ m := hcE_nonneg hb fun J _ => hg J
  have hent0 : 0 ≤ hcEnt G b T g := hcEnt_nonneg_aux hb T g fun J _ => hg J
  rcases hm0.eq_or_lt with h0 | hm
  · rw [← h0, zero_mul]
    have hconst : 0 ≤ (4 + 2 * C * (T₀ + 1)) / s := by positivity
    exact mul_nonneg hconst hent0
  · set p : V → ℝ := fun z => hcOcc G b T z with hp_def
    set q : V → ℝ := fun z => tiltOcc G b T g z with hq_def
    set D : ℝ := occGap G b T g with hD_def
    have hD0 : 0 ≤ D := sum_nonneg fun z _ => sq_nonneg _
    have hocc_bounds : ∀ (z : V) (J : Finset V), 0 ≤ occ z J ∧ occ z J ≤ 1 := fun z J => by
      unfold occ; split_ifs <;> norm_num
    have hp_bounds : ∀ z, 0 ≤ p z ∧ p z ≤ 1 := fun z => by
      refine ⟨hcE_nonneg hb fun J _ => (hocc_bounds z J).1, ?_⟩
      have h1 := hcE_mono (G := G) hb (T := T) (f := occ z) (f' := fun _ => 1)
        (fun J _ => (hocc_bounds z J).2)
      rwa [hcE_const hb] at h1
    have hq_bounds : ∀ z, 0 ≤ q z ∧ q z ≤ 1 := fun z => by
      have hnum0 : 0 ≤ hcE G b T (fun J => g J * occ z J) :=
        hcE_nonneg hb fun J _ => mul_nonneg (hg J) (hocc_bounds z J).1
      have hnum1 : hcE G b T (fun J => g J * occ z J) ≤ m := by
        refine hcE_mono hb fun J _ => ?_
        calc g J * occ z J ≤ g J * 1 := mul_le_mul_of_nonneg_left (hocc_bounds z J).2 (hg J)
          _ = g J := mul_one _
      exact ⟨div_nonneg hnum0 hm.le, (div_le_one hm).mpr hnum1⟩
    have hqp_le : ∀ z, q z - p z ≤ 1 := fun z => by
      linarith [(hq_bounds z).2, (hp_bounds z).1]
    set α : ℝ := min (1 / 2) (1 / (C * (T₀ + 1))) with hα_def
    have hCT : 0 < C * (T₀ + 1) := mul_pos hC (by linarith)
    have hα0 : 0 < α := lt_min (by norm_num) (div_pos one_pos hCT)
    have hα_half : α ≤ 1 / 2 := min_le_left _ _
    have hα_CT : α ≤ 1 / (C * (T₀ + 1)) := min_le_right _ _
    set h : V → ℝ := fun z => α * s * (q z - p z) with hh_def
    have hvar : ∀ θ ∈ Set.Icc (0 : ℝ) 1,
        hcVar G (tiltAct b h θ) T (linStat h) ≤ α * s * D := by
      intro θ hθ
      set bθ : V → ℝ := tiltAct b h θ with hbθ_def
      have hbθ : ∀ v, 0 ≤ bθ v ∧ bθ v ≤ lamc d * Real.exp (-(s / 2)) := by
        intro v
        refine ⟨mul_nonneg (hb v) (Real.exp_pos _).le, ?_⟩
        have hexp_le : -s + θ * h v ≤ -(s / 2) := by
          have h1 : θ * h v = (θ * α * s) * (q v - p v) := by rw [hh_def]; ring
          have h2 : 0 ≤ θ * α * s := mul_nonneg (mul_nonneg hθ.1 hα0.le) hs.le
          have h3 : (θ * α * s) * (q v - p v) ≤ θ * α * s := by
            calc (θ * α * s) * (q v - p v) ≤ (θ * α * s) * 1 :=
                  mul_le_mul_of_nonneg_left (hqp_le v) h2
              _ = θ * α * s := mul_one _
          have h4 : θ * α * s ≤ 1 * (1 / 2) * s := by
            have hθα : θ * α ≤ 1 * (1 / 2) :=
              mul_le_mul hθ.2 hα_half hα0.le zero_le_one
            exact mul_le_mul_of_nonneg_right hθα hs.le
          linarith
        calc bθ v = lamc d * Real.exp (-s) * Real.exp (θ * h v) := rfl
          _ = lamc d * Real.exp (-s + θ * h v) := by rw [mul_assoc, ← Real.exp_add]
          _ ≤ lamc d * Real.exp (-(s / 2)) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) hlc.le
      have hsym : ∀ x y, hcCov G bθ T (occ x) (occ y) = hcCov G bθ T (occ y) (occ x) := by
        intro x y
        unfold hcCov
        have hmul : (fun J => occ x J * occ y J) = (fun J => occ y J * occ x J) := by
          funext J; ring
        rw [hmul, mul_comm (hcE G bθ T (occ x))]
      have hR : ∀ x ∈ T, ∑ y ∈ T, |hcCov G bθ T (occ x) (occ y)| ≤ C * (1 + 1 / s) :=
        hrow G hdeg T s hs bθ hbθ
      have hqform := quad_le_rowsum_aux T (fun x y => hcCov G bθ T (occ x) (occ y)) hsym hR h
      rw [← hcVar_lin_aux (fun v => (hbθ v).1) T h] at hqform
      have hnorm : ∑ x ∈ T, h x ^ 2 = α ^ 2 * s ^ 2 * D := by
        rw [hD_def]
        unfold occGap
        rw [mul_sum]
        refine sum_congr rfl fun x _ => ?_
        rw [hh_def, hp_def, hq_def]
        ring
      rw [hnorm] at hqform
      have hCα : C * (1 + 1 / s) * (α * s) ≤ 1 := by
        have h1 : C * (1 + 1 / s) * (α * s) = (C * (s + 1)) * α := by
          field_simp [hs.ne']
        rw [h1]
        have h2 : C * (s + 1) ≤ C * (T₀ + 1) := mul_le_mul_of_nonneg_left (by linarith) hC.le
        calc C * (s + 1) * α ≤ C * (T₀ + 1) * α := mul_le_mul_of_nonneg_right h2 hα0.le
          _ ≤ C * (T₀ + 1) * (1 / (C * (T₀ + 1))) := mul_le_mul_of_nonneg_left hα_CT hCT.le
          _ = 1 := by field_simp [hCT.ne']
      calc hcVar G bθ T (linStat h)
          ≤ C * (1 + 1 / s) * (α ^ 2 * s ^ 2 * D) := hqform
        _ = (C * (1 + 1 / s) * (α * s)) * (α * s * D) := by ring
        _ ≤ 1 * (α * s * D) :=
            mul_le_mul_of_nonneg_right hCα (mul_nonneg (mul_nonneg hα0.le hs.le) hD0)
        _ = α * s * D := one_mul _
    have hlog := logmgf_le_aux hb T h hvar
    have hdv := dv_hc_aux hb T g hg hm (linStat h)
    have hlin : ∀ J ∈ indepSets G T, linStat h J = ∑ z ∈ T, h z * occ z J := by
      intro J hJ
      have hJT : J ⊆ T := (mem_indepSets.mp hJ).1
      unfold linStat occ
      calc ∑ z ∈ J, h z
          = ∑ z ∈ J, h z * (if z ∈ J then (1 : ℝ) else 0) :=
            sum_congr rfl fun z hz => by simp [hz]
        _ = ∑ z ∈ T, h z * (if z ∈ J then (1 : ℝ) else 0) :=
            sum_subset hJT fun z _ hz => by simp [hz]
    have hEp : hcE G b T (linStat h) = ∑ z ∈ T, h z * p z := by
      rw [hcE_congr_fn_aux b T hlin, hcE_sum_aux]
      exact sum_congr rfl fun z _ => hcE_const_mul b T (h z) (occ z)
    have hEq : hcE G b T (fun J => g J * linStat h J) / m = ∑ z ∈ T, h z * q z := by
      have hpt : ∀ J ∈ indepSets G T, g J * linStat h J = ∑ z ∈ T, h z * (g J * occ z J) := by
        intro J hJ
        rw [hlin J hJ, mul_sum]
        exact sum_congr rfl fun z _ => by ring
      rw [hcE_congr_fn_aux b T hpt, hcE_sum_aux, sum_div]
      refine sum_congr rfl fun z _ => ?_
      rw [hcE_const_mul, mul_div_assoc]
      rfl
    have hdiff :
        hcE G b T (fun J => g J * linStat h J) / m - hcE G b T (linStat h) = α * s * D := by
      rw [hEq, hEp, ← sum_sub_distrib, hD_def]
      unfold occGap
      rw [mul_sum]
      refine sum_congr rfl fun z _ => ?_
      rw [hh_def, hp_def, hq_def]
      ring
    have hhalf : α * s * D / 2 ≤ hcEnt G b T g / m := by linarith
    have h2α : 2 / α ≤ 4 + 2 * C * (T₀ + 1) := by
      rcases min_cases (1 / 2 : ℝ) (1 / (C * (T₀ + 1))) with ⟨hmin, _⟩ | ⟨hmin, _⟩
      · have hval : 2 / α = 4 := by rw [hα_def, hmin]; norm_num
        linarith
      · have hval : 2 / α = 2 * C * (T₀ + 1) := by
          rw [hα_def, hmin]
          field_simp [hCT.ne']
        linarith
    have hms : 0 < α * s := mul_pos hα0 hs
    have hkey : m * D ≤ (2 / α) / s * hcEnt G b T g := by
      have h1 : α * s * (m * D) ≤ 2 * hcEnt G b T g := by
        have hmul := mul_le_mul_of_nonneg_left hhalf (mul_nonneg two_pos.le hm.le)
        have hl : 2 * m * (α * s * D / 2) = α * s * (m * D) := by ring
        have hr : 2 * m * (hcEnt G b T g / m) = 2 * hcEnt G b T g := by field_simp [hm.ne']
        linarith
      have h2 : m * D ≤ (2 * hcEnt G b T g) / (α * s) := (le_div_iff₀' hms).mpr h1
      have h3 : (2 * hcEnt G b T g) / (α * s) = (2 / α) / s * hcEnt G b T g := by
        field_simp [hα0.ne', hs.ne']
      linarith
    exact le_trans hkey (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h2α hs.le) hent0)

end CritFPTAS.SCN10
