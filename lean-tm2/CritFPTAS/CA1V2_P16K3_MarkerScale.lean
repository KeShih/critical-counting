import CritFPTAS.CA1V2_P16K3_Units

/-! One logarithmic charge at each issuing site. Both shifted high-level
sums and the terminal low levels use the same charge. No multiplicity
or depth parameter enters the choice of the rate. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.MarkerScale
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi Predict P16 P16K altAgy altAgy.W2 ConcreteD
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 4096

section Fibres
variable {ι β : Type} [Fintype ι] [Fintype β] [DecidableEq β]
  (issue : ι → β) (c : ι → ℝ) (a : ℝ)

def price (j : β) : ℝ :=
  Real.log (1 + a ^ 2 * ∑ i ∈ univ.filter (fun i => issue i = j), c i) / 2

omit [Fintype β] in
theorem price_nn (hc : ∀ i, 0 ≤ c i) (j : β) : 0 ≤ price issue c a j :=
  div_nonneg (Real.log_nonneg (le_add_of_nonneg_right
    (mul_nonneg (sq_nonneg _) (sum_nonneg fun i _ => hc i)))) (by norm_num)

theorem sum_price (hc : ∀ i, 0 ≤ c i) :
    ∑ j, price issue c a j ≤ a ^ 2 * (∑ i, c i) / 2 := by
  have hp (j : β) : price issue c a j ≤
      a ^ 2 * (∑ i ∈ univ.filter (fun i => issue i = j), c i) / 2 := by
    unfold price
    apply div_le_div_of_nonneg_right _ (by norm_num)
    have hn := mul_nonneg (sq_nonneg a)
      (sum_nonneg (s := univ.filter (fun i => issue i = j)) fun i _ => hc i)
    exact (Real.log_le_sub_one_of_pos (add_pos_of_pos_of_nonneg one_pos hn)).trans_eq (by ring)
  refine (sum_le_sum (s := univ) fun j _ => hp j).trans_eq ?_
  rw [← sum_div, ← mul_sum, sum_fiberwise_of_maps_to (s := univ) (t := univ)
    (g := issue) (fun _ _ => mem_univ _)]

omit [Fintype β] in
theorem charge_le (hc : ∀ i, 0 ≤ c i) (i : ι) :
    a * Real.sqrt (c i) ≤ Real.exp (price issue c a (issue i)) := by
    have h2 : c i ≤ ∑ k ∈ univ.filter (fun k => issue k = issue i), c k :=
      single_le_sum (fun k _ => hc k) (by simp)
    have h3 := mul_nonneg (sq_nonneg a) ((hc i).trans h2)
    apply le_of_sq_le_sq _ (Real.exp_pos _).le
    rw [mul_pow, Real.sq_sqrt (hc i), sq (Real.exp _), ← Real.exp_add, price,
      add_halves, Real.exp_log (add_pos_of_pos_of_nonneg one_pos h3)]
    exact (mul_le_mul_of_nonneg_left h2 (sq_nonneg _)).trans (le_add_of_nonneg_left one_pos.le)


omit [Fintype β] in
theorem absorb (hc : ∀ i, 0 ≤ c i) (i : ι) (s : Finset β) (hi : issue i ∈ s) :
    Real.exp (-(∑ j ∈ s, price issue c a j)) * (a * Real.sqrt (c i)) ≤ 1 := by
  have hs := single_le_sum (s := s) (f := price issue c a)
    (fun j _ => price_nn issue c a hc j) hi
  have h1 := charge_le issue c a hc i
  exact (mul_le_mul_of_nonneg_left (h1.trans (Real.exp_le_exp.mpr hs))
    (Real.exp_pos _).le).trans_eq (by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero])

theorem sum_at_scale (hc : ∀ i, 0 ≤ c i) {K χ E : ℝ}
    (hK : 0 < K) (hχ : 0 < χ) (ht : ∑ i, c i ≤ K * E) :
    ∑ j, price issue c (Real.sqrt (χ / (32 * K))) j ≤ χ * E / 64 := by
  refine (sum_price issue c _ hc).trans ?_
  rw [Real.sq_sqrt (by positivity)]
  refine (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ χ / (32 * K)))
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  field_simp
  ring

end Fibres

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t) (η : D6.Sample (plan hd Q ε h) p x)
  (a : D7.Cover (plan hd Q ε h) p x)
local notation "L₀" => (plan hd Q ε h)
local notation "τ₀" => (D0.tolerance hd ε h)
local notation "s₀" => (D6.Draw.status (D6.observed x L₀ p η))
local notation "M₀" => (x.t + 2 * Fintype.card x.V + 4)
local notation "X₁" => (shSys hd Q ε h x 0 x.t w s₀)
local notation "X₂" => (shSys hd Q ε h x (PhiConst2.Dc (D0.layout hd ε)) M₀ w s₀)
local notation "ι₀" => (StopsSrc.ι (auxSrc hd Q ε h x w s₀))
local notation "E₁" => (scoreEOf hd Q ε h p x (units hd Q ε h p x) w η a)
local notation "δ₁" => (shifted_mark hd)
local notation "c₁" => (C_stopHi hd ε h δ₁)
local notation "c₂" => (C_termHi hd ε h δ₁)
local notation "c₃" => (C_dloLow hd ε h)
local notation "N₁" => (Nst_sh hd ε)
local notation "κ₁" => (κ₁_sh hd)
local notation "q₁" => (Prod.fst η, Prod.fst (Prod.snd η))

def energy (i : ι₀) : ℝ :=
  Real.exp (-(D0.small hd ε * (i.1.len : ℝ))) *
    ((X₁).hiSq 0 (M_sh hd) N₁ κ₁ i q₁ +
     (X₂).hiSq 3 (M_sh hd) N₁ κ₁ i q₁ +
     (X₂).dlo 3 (D0.stopSlope hd) N₁ (D0.beta hd ε) i ^ 2)

theorem energy_nn (i : ι₀) : 0 ≤ energy hd Q ε h p x w η i :=
  mul_nonneg (Real.exp_pos _).le (add_nonneg
    (add_nonneg ((X₁).hiSq_nonneg 0 (M_sh hd) N₁ κ₁ i q₁)
      ((X₂).hiSq_nonneg 3 (M_sh hd) N₁ κ₁ i q₁)) (sq_nonneg _))

def coef : ℝ := 2 * (c₁ + c₂ + |c₃|)

theorem coef_pos : 0 < coef hd ε h := by
  unfold coef
  exact mul_pos (by norm_num) (add_pos_of_pos_of_nonneg
    (add_pos (C_stopHi_pos hd ε h δ₁) (C_termHi_pos hd ε h δ₁)) (abs_nonneg _))

theorem energy_sum (ht : 1 ≤ x.t) (hw : (x.P.bareRun w).isSome) :
    ∑ i, energy hd Q ε h p x w η i ≤ coef hd ε h * E₁ := by
  have hs := stop_hiSq_sum_le_scoreEFull hd Q ε h p x δ₁ w η a
  have ht' := term_hiSq_sum_le_scoreEFull hd Q ε h p x δ₁ w η a
  have hl := aux_dlo_sq_sum_le_scoreE hd Q ε h p x ht w hw η a M₀
  have hf := full_le_units hd Q ε h p x w η a
  have hu := static_le_units hd Q ε h p x w η a
  have he : 0 ≤ scoreE hd Q ε h p x w η a :=
    zero_le_one.trans (scoreB26_ge_one _ _ _ _ (fun b _ _ c => euStatic_nonneg hd Q ε h p x b c _)
      (obstacle_ge hd ε) w η a)
  have hl' := (mul_le_mul_of_nonneg_right (le_abs_self c₃) he).trans
    (mul_le_mul_of_nonneg_left hu (abs_nonneg _))
  unfold energy
  simp only [mul_add, sum_add_distrib]
  refine (add_le_add (add_le_add (hs.trans
    (mul_le_mul_of_nonneg_left hf (C_stopHi_pos hd ε h δ₁).le))
    (ht'.trans (mul_le_mul_of_nonneg_left hf (C_termHi_pos hd ε h δ₁).le)))
    (hl.trans hl')).trans_eq ?_
  unfold coef
  ring

def rate : ℝ := Real.sqrt ((τ₀).χ / (32 * coef hd ε h))

theorem rate_pos : 0 < rate hd ε h :=
  Real.sqrt_pos.mpr (div_pos (D0.tolerance_pos hd ε h).1
    (mul_pos (by norm_num) (coef_pos hd ε h)))

variable {β : Type} [Fintype β] [DecidableEq β]
  (issue : StopsSrc.ι (auxSrc hd Q ε h x w
    (D6.Draw.status (D6.observed x (plan hd Q ε h) p η))) → β)
local notation "A₁" => (rate hd ε h)
local notation "fy₁" => (StopsSrc.fι (auxSrc hd Q ε h x w s₀))
local notation "H₁" => (@price ι₀ β fy₁ inferInstance issue (energy hd Q ε h p x w η) A₁)

theorem price_budget (ht : 1 ≤ x.t) (hw : (x.P.bareRun w).isSome) :
    ∑ j, H₁ j ≤ (τ₀).χ * E₁ / 64 := by
  unfold rate
  have Htot := energy_sum hd Q ε h p x w η a ht hw
  have HE := energy_nn hd Q ε h p x w η
  have htau := (D0.tolerance_pos hd ε h).1
  with_reducible
    exact @sum_at_scale ι₀ β fy₁ inferInstance inferInstance issue (energy hd Q ε h p x w η) HE
      (coef hd ε h) (τ₀).χ E₁ (coef_pos hd ε h) htau Htot
omit [Fintype β] in
theorem at_issue (i : ι₀) :
    A₁ * Real.sqrt (energy hd Q ε h p x w η i) ≤ Real.exp (H₁ (issue i)) := by
  have HE := energy_nn hd Q ε h p x w η
  with_reducible exact @charge_le ι₀ β fy₁ inferInstance issue (energy hd Q ε h p x w η) A₁ HE i


omit [Fintype β] in
theorem covered (i : ι₀) (s : Finset β) (hi : issue i ∈ s) :
    Real.exp (-(∑ j ∈ s, H₁ j)) * (A₁ * Real.sqrt (energy hd Q ε h p x w η i)) ≤ 1 := by
  have HE := energy_nn hd Q ε h p x w η
  with_reducible exact @absorb ι₀ β fy₁ inferInstance issue (energy hd Q ε h p x w η) A₁ HE i s hi

end CritFPTAS.CA1V2J.P16.P16K3.MarkerScale
