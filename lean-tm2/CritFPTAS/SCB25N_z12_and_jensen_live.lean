import CritFPTAS.SCB25Defs

/-!
# SC-B25 node `z12_and_jensen_live` (`proof/combination.md:113`)
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCB25

open Finset Real MeasureTheory
open CritFPTAS.SCProb (pathSum)

/-- Elementary `L²` Jensen for probability Bochner integrals via AM-GM `2 r ‖f‖ ≤ r² + ‖f‖²`. -/
private theorem norm_integral_sq_le_integral_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {f : Ω → ℂ} {g : Ω → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) (hfg : ∀ ω, ‖f ω‖ ^ 2 ≤ g ω) :
    ‖∫ ω, f ω ∂μ‖ ^ 2 ≤ ∫ ω, g ω ∂μ := by
  have hfn : Integrable (fun ω => ‖f ω‖) μ := hf.norm
  have h1 : ‖∫ ω, f ω ∂μ‖ ≤ ∫ ω, ‖f ω‖ ∂μ := norm_integral_le_integral_norm f
  set r := ∫ ω, ‖f ω‖ ∂μ with hrdef
  have hr0 : 0 ≤ r := integral_nonneg fun ω => norm_nonneg _
  have hpt : ∀ ω, 2 * r * ‖f ω‖ ≤ r ^ 2 + g ω := fun ω => by
    have := hfg ω
    nlinarith [sq_nonneg (r - ‖f ω‖)]
  have hintL : Integrable (fun ω => 2 * r * ‖f ω‖) μ := hfn.const_mul (2 * r)
  have hintR : Integrable (fun ω => r ^ 2 + g ω) μ := (integrable_const (r ^ 2)).add hg
  have hmono := integral_mono hintL hintR hpt
  rw [integral_const_mul, integral_add (integrable_const (r ^ 2)) hg, integral_const] at hmono
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul] at hmono
  have hsq : r ^ 2 ≤ ∫ ω, g ω ∂μ := by linarith
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans hsq

/-- Finite Jensen for weighted complex sums (`∑ p = 1`, `p ≥ 0`). -/
private theorem norm_sum_w_sq_le {ι : Type*} [Fintype ι] (p : ι → ℝ) (z : ι → ℂ)
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) :
    ‖∑ i, (p i : ℂ) * z i‖ ^ 2 ≤ ∑ i, p i * ‖z i‖ ^ 2 := by
  have h1 : ‖∑ i, (p i : ℂ) * z i‖ ≤ ∑ i, p i * ‖z i‖ := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hp0 i)]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
    (fun i => Real.sqrt (p i)) (fun i => Real.sqrt (p i) * ‖z i‖)
  have eL : ∑ i, Real.sqrt (p i) * (Real.sqrt (p i) * ‖z i‖) = ∑ i, p i * ‖z i‖ :=
    sum_congr rfl fun i _ => by rw [← mul_assoc, Real.mul_self_sqrt (hp0 i)]
  have eR1 : ∑ i, Real.sqrt (p i) ^ 2 = 1 := by
    rw [sum_congr rfl fun i _ => Real.sq_sqrt (hp0 i), hp1]
  have eR2 : ∑ i, (Real.sqrt (p i) * ‖z i‖) ^ 2 = ∑ i, p i * ‖z i‖ ^ 2 :=
    sum_congr rfl fun i _ => by rw [mul_pow, Real.sq_sqrt (hp0 i)]
  rw [eL, eR1, one_mul, eR2] at hcs
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans hcs

/-- Proof of node `z12_and_jensen_live` (`proof/combination.md:113`). -/
theorem z12_and_jensen_live_proof {V : Type} [Fintype V] [DecidableEq V] {d m : ℕ}
    (hd : 2 ≤ d) (P : DirectedProblem V d) (Qd : AH.Quadrature d m)
    (Dp : V → ℝ) (hDp : ∀ v, 0 ≤ Dp v ∧ Dp v ≤ 1)
    (rb bexp n t : ℕ) (T : ℝ)
    (Φ : PhiB25Data P Qd Dp rb bexp n t T)
    (u : Fin 3 → ℂ) (z v : ℂ)
    {Ccond C26 χ'' : ℝ} (hCcond : 0 ≤ Ccond) (hC26 : 1 ≤ C26)
    (hCond : ∀ w η₀ a, (P.bareRun w).isSome = true → AH.maskBare P n T w ≠ 0 →
      ∑ ρ : Fin t → Fin m, AH.postW Qd w ρ * ‖Φ.Zdirect w ρ η₀ a u z v‖ ^ 2 ≤
        Ccond ^ 2 * Real.exp (2 * pathSum (ReL rawSlot (fun _ => True)
          (Φ.lpred η₀ a u z v)) (wordToList w) + 2 * χ'' * Φ.score w η₀ a))
    (hB29 : ∫ η₀, (∑ a, Φ.a20Law a *
      AH.bareE P Qd n T t (fun w _ =>
        Real.exp (2 * pathSum (ReL rawSlot (fun _ => True)
          (Φ.lpred η₀ a u z v)) (wordToList w) + 2 * χ'' * Φ.score w η₀ a))) ∂Φ.μ0 ≤
      Real.sqrt (C26 * (2 * (n : ℝ) + 2) ^ C26 * Real.exp (C26 * T))) :
    let CB := max (4 / 3 * Ccond * C26) (max 1 C26)
    ∑ w : Word d t, AH.liveMass (P.toTree hd) w *
        ‖∑ ρ : Fin t → Fin m, (AH.postW Qd w ρ : ℂ) * Φ.Phi w ρ u z v‖ ^ 2 ≤
      (CB * (2 * (n : ℝ) + 2) ^ CB * Real.exp (CB * T)) ^ 2 := by
  classical
  dsimp only
  set CB := max (4 / 3 * Ccond * C26) (max 1 C26)
  by_cases hT : T < 0
  · have hzero : ∀ w : Word d t,
        AH.liveMass (P.toTree hd) w *
          ‖∑ ρ : Fin t → Fin m, (AH.postW Qd w ρ : ℂ) * Φ.Phi w ρ u z v‖ ^ 2 = 0 := by
      intro w
      unfold AH.liveMass
      by_cases hw : (P.toTree hd).live w
      · have hlive : P.live w := hw
        have hm0 : AH.maskV P n T t w = 0 := by
          rw [maskV_eq_maskBare_of_live P n T w hlive, maskBare_eq_zero_of_neg P n hT w]
        have hphi0 : ∀ ρ, Φ.Phi w ρ u z v = 0 := fun ρ => by
          rw [Φ.phi_eq, hm0]; simp
        simp [hphi0]
      · simp [hw]
    rw [sum_eq_zero fun w _ => hzero w]
    exact sq_nonneg _
  · push Not at hT
    have hmass0 : 0 ≤ mass d t := by unfold mass; positivity
    -- Step 1: pointwise live bound + Jensen over `ρ` and `(μ0, a20Law)`
    have hterm : ∀ w : Word d t,
        AH.liveMass (P.toTree hd) w *
          ‖∑ ρ : Fin t → Fin m, (AH.postW Qd w ρ : ℂ) * Φ.Phi w ρ u z v‖ ^ 2 ≤
        (4 / 3 : ℝ) ^ 2 * (if (P.bareRun w).isSome then
          mass d t * AH.maskBare P n T w *
            ∑ ρ : Fin t → Fin m, AH.postW Qd w ρ *
              ∫ η₀, ∑ a, Φ.a20Law a * ‖Φ.Zdirect w ρ η₀ a u z v‖ ^ 2 ∂Φ.μ0 else 0) := by
      intro w
      unfold AH.liveMass
      by_cases hw : (P.toTree hd).live w
      · have hlive : P.live w := hw
        obtain ⟨st, hst⟩ := Option.isSome_iff_exists.1 hlive
        obtain ⟨bs, hbs, -⟩ := P.live_bare w st hst
        have hbare : (P.bareRun w).isSome = true := by simp [hbs]
        rw [if_pos hw, if_pos hbare]
        have hext_eq : ∀ ρ, (AH.postW Qd w ρ : ℂ) * Φ.Phi w ρ u z v =
            ((AH.maskV P n T t w * AH.cstar d * P.dampU Dp rb bexp t w : ℝ) : ℂ) *
              ((AH.postW Qd w ρ : ℂ) * ∫ η₀, ∑ a, (Φ.a20Law a : ℂ) * Φ.Zdirect w ρ η₀ a u z v ∂Φ.μ0) :=
          fun ρ => by rw [Φ.phi_eq]; ring
        simp_rw [hext_eq, ← Finset.mul_sum, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
        have hmaskeq := maskV_eq_maskBare_of_live P n T w hlive
        obtain ⟨hU0, hU1⟩ := dampU_nonneg_le_one P Dp hDp rb bexp w hlive
        have hm01 : AH.maskBare P n T w = 0 ∨ AH.maskBare P n T w = 1 := by
          unfold AH.maskBare; split_ifs <;> simp
        have hmask_sq : AH.maskBare P n T w ^ 2 = AH.maskBare P n T w := by
          rcases hm01 with h | h <;> rw [h] <;> norm_num
        have hm_nn : 0 ≤ AH.maskBare P n T w := by rcases hm01 with h | h <;> linarith
        have hext_bd : |AH.maskV P n T t w * AH.cstar d * P.dampU Dp rb bexp t w| ^ 2 ≤
            (4 / 3 : ℝ) ^ 2 * AH.maskBare P n T w := by
          rw [hmaskeq, abs_of_nonneg (mul_nonneg (mul_nonneg hm_nn (cstar_nonneg hd)) hU0),
            mul_pow, mul_pow, hmask_sq]
          have hc : AH.cstar d ^ 2 ≤ (4 / 3 : ℝ) ^ 2 :=
            pow_le_pow_left₀ (cstar_nonneg hd) (cstar_le_four_thirds hd) 2
          have hu2 : P.dampU Dp rb bexp t w ^ 2 ≤ 1 := by nlinarith
          have hcu : AH.cstar d ^ 2 * P.dampU Dp rb bexp t w ^ 2 ≤ (4 / 3 : ℝ) ^ 2 := by
            calc AH.cstar d ^ 2 * P.dampU Dp rb bexp t w ^ 2 ≤ (4 / 3 : ℝ) ^ 2 * 1 :=
                  mul_le_mul hc hu2 (sq_nonneg _) (by positivity)
              _ = (4 / 3 : ℝ) ^ 2 := mul_one _
          nlinarith
        have hjens : ‖∑ ρ : Fin t → Fin m, (AH.postW Qd w ρ : ℂ) *
              ∫ η₀, ∑ a, (Φ.a20Law a : ℂ) * Φ.Zdirect w ρ η₀ a u z v ∂Φ.μ0‖ ^ 2 ≤
            ∑ ρ : Fin t → Fin m, AH.postW Qd w ρ *
              ∫ η₀, ∑ a, Φ.a20Law a * ‖Φ.Zdirect w ρ η₀ a u z v‖ ^ 2 ∂Φ.μ0 := by
          refine (norm_sum_w_sq_le (AH.postW Qd w) _ (fun ρ => AH.postW_nonneg Qd w ρ)
            (AH.postW_sum Qd hd w)).trans (sum_le_sum fun ρ _ => ?_)
          refine mul_le_mul_of_nonneg_left ?_ (AH.postW_nonneg Qd w ρ)
          exact norm_integral_sq_le_integral_bound Φ.μ0 (Φ.Zdirect_int w ρ u z v).1
            (Φ.Zdirect_int w ρ u z v).2 fun η₀ =>
            norm_sum_w_sq_le Φ.a20Law (fun a => Φ.Zdirect w ρ η₀ a u z v) Φ.a20_nonneg Φ.a20_sum
        calc mass d t * (|AH.maskV P n T t w * AH.cstar d * P.dampU Dp rb bexp t w| ^ 2 *
              ‖∑ ρ, (AH.postW Qd w ρ : ℂ) *
                ∫ η₀, ∑ a, (Φ.a20Law a : ℂ) * Φ.Zdirect w ρ η₀ a u z v ∂Φ.μ0‖ ^ 2)
            ≤ mass d t * (((4 / 3 : ℝ) ^ 2 * AH.maskBare P n T w) *
                ∑ ρ, AH.postW Qd w ρ *
                  ∫ η₀, ∑ a, Φ.a20Law a * ‖Φ.Zdirect w ρ η₀ a u z v‖ ^ 2 ∂Φ.μ0) := by
              refine mul_le_mul_of_nonneg_left
                (mul_le_mul hext_bd hjens (sq_nonneg _) (mul_nonneg (sq_nonneg _) hm_nn)) hmass0
          _ = (4 / 3 : ℝ) ^ 2 * (mass d t * AH.maskBare P n T w *
                ∑ ρ, AH.postW Qd w ρ *
                  ∫ η₀, ∑ a, Φ.a20Law a * ‖Φ.Zdirect w ρ η₀ a u z v‖ ^ 2 ∂Φ.μ0) := by ring
      · rw [if_neg hw, zero_mul]
        refine mul_nonneg (sq_nonneg _) ?_
        split_ifs
        · refine mul_nonneg (mul_nonneg hmass0 ?_)
            (sum_nonneg fun ρ _ => mul_nonneg (AH.postW_nonneg Qd w ρ)
              (integral_nonneg fun η₀ => sum_nonneg fun a _ =>
                mul_nonneg (Φ.a20_nonneg a) (sq_nonneg _)))
          unfold AH.maskBare; split_ifs <;> norm_num
        · exact le_rfl
    -- Step 2: swap finite sums with `∫ ∂μ0` and apply `hCond` + `hB29`
    have hsum_eq : ∀ η₀,
        ∑ w : Word d t, (if (P.bareRun w).isSome then
          mass d t * AH.maskBare P n T w *
            ∑ ρ : Fin t → Fin m, AH.postW Qd w ρ *
              ∑ a, Φ.a20Law a * ‖Φ.Zdirect w ρ η₀ a u z v‖ ^ 2 else 0) =
        ∑ a, Φ.a20Law a *
          AH.bareE P Qd n T t (fun w ρ => ‖Φ.Zdirect w ρ η₀ a u z v‖ ^ 2) := by
      intro η₀
      unfold AH.bareE
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine sum_congr rfl fun w _ => ?_
      by_cases hbare : (P.bareRun w).isSome
      · simp only [hbare, if_true]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine sum_congr rfl fun a _ => ?_
        refine sum_congr rfl fun ρ _ => by ring
      · simp [hbare]
    have hswap : ∑ w : Word d t, (if (P.bareRun w).isSome then
          mass d t * AH.maskBare P n T w *
            ∑ ρ : Fin t → Fin m, AH.postW Qd w ρ *
              ∫ η₀, ∑ a, Φ.a20Law a * ‖Φ.Zdirect w ρ η₀ a u z v‖ ^ 2 ∂Φ.μ0 else 0) =
        ∫ η₀, ∑ a, Φ.a20Law a *
          AH.bareE P Qd n T t (fun w ρ => ‖Φ.Zdirect w ρ η₀ a u z v‖ ^ 2) ∂Φ.μ0 := by
      have hterm_int : ∀ w : Word d t,
          (if (P.bareRun w).isSome then
            mass d t * AH.maskBare P n T w *
              ∑ ρ : Fin t → Fin m, AH.postW Qd w ρ *
                ∫ η₀, ∑ a, Φ.a20Law a * ‖Φ.Zdirect w ρ η₀ a u z v‖ ^ 2 ∂Φ.μ0 else 0) =
          ∫ η₀, (if (P.bareRun w).isSome then
            mass d t * AH.maskBare P n T w *
              ∑ ρ : Fin t → Fin m, AH.postW Qd w ρ *
                ∑ a, Φ.a20Law a * ‖Φ.Zdirect w ρ η₀ a u z v‖ ^ 2 else 0) ∂Φ.μ0 := by
        intro w
        by_cases hbare : (P.bareRun w).isSome
        · simp only [hbare, if_true]
          have h1 : ∀ ρ : Fin t → Fin m,
              AH.postW Qd w ρ * ∫ η₀, ∑ a, Φ.a20Law a * ‖Φ.Zdirect w ρ η₀ a u z v‖ ^ 2 ∂Φ.μ0 =
              ∫ η₀, AH.postW Qd w ρ * ∑ a, Φ.a20Law a * ‖Φ.Zdirect w ρ η₀ a u z v‖ ^ 2 ∂Φ.μ0 :=
            fun ρ => (integral_const_mul _ _).symm
          simp_rw [h1]
          rw [← integral_finsetSum _ fun ρ _ => (Φ.Zdirect_int w ρ u z v).2.const_mul _,
            ← integral_const_mul]
        · simp [hbare]
      simp_rw [hterm_int]
      rw [← integral_finsetSum _ fun w _ => by
        by_cases hbare : (P.bareRun w).isSome
        · simp only [hbare, if_true]
          exact (integrable_finsetSum _ fun ρ _ =>
            (Φ.Zdirect_int w ρ u z v).2.const_mul _).const_mul _
        · simp only [hbare]; exact integrable_zero _ _ _]
      exact integral_congr_ae (Filter.Eventually.of_forall hsum_eq)
    have hpt_cond : ∀ η₀, ∑ a, Φ.a20Law a *
          AH.bareE P Qd n T t (fun w ρ => ‖Φ.Zdirect w ρ η₀ a u z v‖ ^ 2) ≤
        Ccond ^ 2 * ∑ a, Φ.a20Law a *
          AH.bareE P Qd n T t (fun w _ =>
            Real.exp (2 * pathSum (ReL rawSlot (fun _ => True)
              (Φ.lpred η₀ a u z v)) (wordToList w) + 2 * χ'' * Φ.score w η₀ a)) := by
      intro η₀
      rw [Finset.mul_sum]
      refine sum_le_sum fun a _ => ?_
      rw [← mul_assoc, mul_comm (Ccond ^ 2), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (Φ.a20_nonneg a)
      unfold AH.bareE
      rw [Finset.mul_sum]
      refine sum_le_sum fun w _ => ?_
      by_cases hbare : (P.bareRun w).isSome
      · simp only [hbare, if_true]
        by_cases hmask : AH.maskBare P n T w = 0
        · simp [hmask]
        · have hm_nn : 0 ≤ AH.maskBare P n T w := by
            unfold AH.maskBare; split_ifs <;> norm_num
          have hpost : ∑ ρ : Fin t → Fin m, AH.postW Qd w ρ *
                Real.exp (2 * pathSum (ReL rawSlot (fun _ => True)
                  (Φ.lpred η₀ a u z v)) (wordToList w) + 2 * χ'' * Φ.score w η₀ a) =
              Real.exp (2 * pathSum (ReL rawSlot (fun _ => True)
                (Φ.lpred η₀ a u z v)) (wordToList w) + 2 * χ'' * Φ.score w η₀ a) := by
            rw [← Finset.sum_mul, AH.postW_sum Qd hd w, one_mul]
          rw [hpost]
          have hc := hCond w η₀ a hbare hmask
          calc mass d t * AH.maskBare P n T w *
                ∑ ρ, AH.postW Qd w ρ * ‖Φ.Zdirect w ρ η₀ a u z v‖ ^ 2
              ≤ mass d t * AH.maskBare P n T w *
                  (Ccond ^ 2 * Real.exp (2 * pathSum (ReL rawSlot (fun _ => True)
                    (Φ.lpred η₀ a u z v)) (wordToList w) + 2 * χ'' * Φ.score w η₀ a)) :=
                mul_le_mul_of_nonneg_left hc (mul_nonneg hmass0 hm_nn)
            _ = Ccond ^ 2 * (mass d t * AH.maskBare P n T w *
                  Real.exp (2 * pathSum (ReL rawSlot (fun _ => True)
                    (Φ.lpred η₀ a u z v)) (wordToList w) + 2 * χ'' * Φ.score w η₀ a)) := by ring
      · simp [hbare]
    have hintL : Integrable (fun η₀ => ∑ a, Φ.a20Law a *
        AH.bareE P Qd n T t (fun w ρ => ‖Φ.Zdirect w ρ η₀ a u z v‖ ^ 2)) Φ.μ0 := by
      have heq : (fun η₀ => ∑ a, Φ.a20Law a *
            AH.bareE P Qd n T t (fun w ρ => ‖Φ.Zdirect w ρ η₀ a u z v‖ ^ 2)) =
          (fun η₀ => ∑ w : Word d t, if (P.bareRun w).isSome then
            mass d t * AH.maskBare P n T w *
              ∑ ρ : Fin t → Fin m, AH.postW Qd w ρ *
                ∑ a, Φ.a20Law a * ‖Φ.Zdirect w ρ η₀ a u z v‖ ^ 2 else 0) :=
        funext fun η₀ => (hsum_eq η₀).symm
      rw [heq]
      refine integrable_finsetSum _ fun w _ => ?_
      by_cases hbare : (P.bareRun w).isSome
      · simp only [hbare, if_true]
        exact (integrable_finsetSum _ fun ρ _ =>
          (Φ.Zdirect_int w ρ u z v).2.const_mul _).const_mul _
      · simp only [hbare]; exact integrable_zero _ _ _
    have hintR : Integrable (fun η₀ => Ccond ^ 2 * ∑ a, Φ.a20Law a *
        AH.bareE P Qd n T t (fun w _ =>
          Real.exp (2 * pathSum (ReL rawSlot (fun _ => True)
            (Φ.lpred η₀ a u z v)) (wordToList w) + 2 * χ'' * Φ.score w η₀ a))) Φ.μ0 :=
      (Φ.b29_int u z v χ'').const_mul _
    have hstep2 : ∑ w : Word d t, AH.liveMass (P.toTree hd) w *
          ‖∑ ρ : Fin t → Fin m, (AH.postW Qd w ρ : ℂ) * Φ.Phi w ρ u z v‖ ^ 2 ≤
        (4 / 3 : ℝ) ^ 2 * Ccond ^ 2 *
          Real.sqrt (C26 * (2 * (n : ℝ) + 2) ^ C26 * Real.exp (C26 * T)) := by
      calc ∑ w : Word d t, AH.liveMass (P.toTree hd) w *
            ‖∑ ρ, (AH.postW Qd w ρ : ℂ) * Φ.Phi w ρ u z v‖ ^ 2
          ≤ ∑ w : Word d t, (4 / 3 : ℝ) ^ 2 * (if (P.bareRun w).isSome then
              mass d t * AH.maskBare P n T w *
                ∑ ρ, AH.postW Qd w ρ *
                  ∫ η₀, ∑ a, Φ.a20Law a * ‖Φ.Zdirect w ρ η₀ a u z v‖ ^ 2 ∂Φ.μ0 else 0) :=
            sum_le_sum fun w _ => hterm w
        _ = (4 / 3 : ℝ) ^ 2 * ∫ η₀, ∑ a, Φ.a20Law a *
              AH.bareE P Qd n T t (fun w ρ => ‖Φ.Zdirect w ρ η₀ a u z v‖ ^ 2) ∂Φ.μ0 := by
            rw [← Finset.mul_sum, hswap]
        _ ≤ (4 / 3 : ℝ) ^ 2 * (Ccond ^ 2 * ∫ η₀, ∑ a, Φ.a20Law a *
              AH.bareE P Qd n T t (fun w _ =>
                Real.exp (2 * pathSum (ReL rawSlot (fun _ => True)
                  (Φ.lpred η₀ a u z v)) (wordToList w) + 2 * χ'' * Φ.score w η₀ a)) ∂Φ.μ0) := by
            refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
            rw [← integral_const_mul]
            exact integral_mono hintL hintR hpt_cond
        _ ≤ (4 / 3 : ℝ) ^ 2 * (Ccond ^ 2 *
              Real.sqrt (C26 * (2 * (n : ℝ) + 2) ^ C26 * Real.exp (C26 * T))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hB29 (sq_nonneg _)) (sq_nonneg _)
        _ = (4 / 3 : ℝ) ^ 2 * Ccond ^ 2 *
              Real.sqrt (C26 * (2 * (n : ℝ) + 2) ^ C26 * Real.exp (C26 * T)) := by ring
    -- Step 3: absorb into `(CB * (2n + 2)^CB * exp(CB * T))²`
    have h2n1 : (1 : ℝ) ≤ 2 * (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hpow1 : (1 : ℝ) ≤ (2 * (n : ℝ) + 2) ^ C26 := Real.one_le_rpow h2n1 (by linarith)
    have hexp1 : (1 : ℝ) ≤ Real.exp (C26 * T) := Real.one_le_exp (mul_nonneg (by linarith) hT)
    set X := C26 * (2 * (n : ℝ) + 2) ^ C26 * Real.exp (C26 * T)
    have hX1 : 1 ≤ X := by
      have h1 : 1 ≤ C26 * (2 * (n : ℝ) + 2) ^ C26 := by nlinarith
      nlinarith
    have hsqrtX : Real.sqrt X ≤ X := by
      have h0 : 0 ≤ X := by linarith
      rw [Real.sqrt_le_left h0]
      nlinarith
    have hCB_ge : 4 / 3 * Ccond * C26 ≤ CB := le_max_left _ _
    have hCB_C26 : C26 ≤ CB := le_trans (le_max_right 1 C26) (le_max_right _ _)
    have hcoeff : (4 / 3 : ℝ) ^ 2 * Ccond ^ 2 * C26 ≤ CB ^ 2 := by
      have h1 : (4 / 3 : ℝ) ^ 2 * Ccond ^ 2 * C26 ≤ (4 / 3 * Ccond * C26) ^ 2 := by
        have : C26 ≤ C26 ^ 2 := by nlinarith
        have e : (4 / 3 * Ccond * C26) ^ 2 = (4 / 3 : ℝ) ^ 2 * Ccond ^ 2 * C26 ^ 2 := by ring
        rw [e]
        exact mul_le_mul_of_nonneg_left this (by positivity)
      exact h1.trans (pow_le_pow_left₀ (by positivity) hCB_ge 2)
    have hpowCB : (2 * (n : ℝ) + 2) ^ C26 ≤ ((2 * (n : ℝ) + 2) ^ CB) ^ 2 := by
      rw [← Real.rpow_natCast ((2 * (n : ℝ) + 2) ^ CB) 2,
        ← Real.rpow_mul (by linarith : (0 : ℝ) ≤ 2 * (n : ℝ) + 2)]
      exact Real.rpow_le_rpow_of_exponent_le h2n1 (by push_cast; linarith)
    have hexpCB : Real.exp (C26 * T) ≤ Real.exp (CB * T) ^ 2 := by
      rw [← Real.exp_nat_mul]
      exact Real.exp_le_exp.mpr (by push_cast; nlinarith)
    refine hstep2.trans ?_
    calc (4 / 3 : ℝ) ^ 2 * Ccond ^ 2 * Real.sqrt X
        ≤ (4 / 3 : ℝ) ^ 2 * Ccond ^ 2 * X :=
          mul_le_mul_of_nonneg_left hsqrtX (by positivity)
      _ = ((4 / 3 : ℝ) ^ 2 * Ccond ^ 2 * C26) * (2 * (n : ℝ) + 2) ^ C26 * Real.exp (C26 * T) := by
          simp only [X]; ring
      _ ≤ CB ^ 2 * ((2 * (n : ℝ) + 2) ^ CB) ^ 2 * Real.exp (CB * T) ^ 2 := by
          refine mul_le_mul
            (mul_le_mul hcoeff hpowCB (by linarith) (sq_nonneg CB))
            hexpCB (Real.exp_pos _).le (mul_nonneg (sq_nonneg CB) (sq_nonneg _))
      _ = (CB * (2 * (n : ℝ) + 2) ^ CB * Real.exp (CB * T)) ^ 2 := by ring

end CritFPTAS.SCB25
