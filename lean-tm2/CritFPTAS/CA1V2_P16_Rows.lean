import CritFPTAS.CA1V2_P16_Baseline
import CritFPTAS.SCClkSibBasic

/-!
# P16. A joint spin score from the two D6 comparison tables

Use the N17 bound before integration over statuses. Scale its exponent
to the U7 path price by convexity, and average the two marginal scores.
The two spins can be dependent. The zero-length comparison rows also
pay the directional baseline at every admitted prefix.
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.Predict.Rows
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi ConcreteD
set_option maxHeartbeats 1100000
set_option maxRecDepth 4096

lemma shrink {ι : Type} [Fintype ι] (μ : ι → ℝ) (hμ : SCStops.IsProb μ)
    (f : ι → ℝ) {B r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hf : ∑ i, μ i * Real.exp (f i) ≤ Real.exp B) :
    ∑ i, μ i * Real.exp (r * f i) ≤ Real.exp (r * B) := by
  have hc (i : ι) : Real.exp (r * f i + (1 - r) * B) ≤
      r * Real.exp (f i) + (1-r) * Real.exp B :=
    convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) hr (sub_nonneg.mpr hr') (by ring)
  apply le_of_mul_le_mul_right _ (Real.exp_pos ((1 - r) * B))
  rw [← Real.exp_add,show r * B + (1 - r) * B = B by ring,Finset.sum_mul]
  calc
    _ ≤ ∑ i, μ i * (r * Real.exp (f i) + (1-r) * Real.exp B) := by
      refine sum_le_sum fun i _ => ?_
      rw [mul_assoc,← Real.exp_add]
      exact mul_le_mul_of_nonneg_left (hc i) (hμ.1 i)
    _ = r * (∑ i, μ i * Real.exp (f i)) + (1-r) * Real.exp B := by
      simp only [mul_add,sum_add_distrib,← Finset.sum_mul,hμ.2,one_mul]
      rw [Finset.mul_sum]
      exact congrArg (· + (1-r) * Real.exp B) (sum_congr rfl fun _ _ => mul_left_comm _ _ _)
    _ ≤ r * Real.exp B + (1-r) * Real.exp B :=
      add_le_add (mul_le_mul_of_nonneg_left hf hr) le_rfl
    _ = _ := by ring

lemma two_marginals {ι : Type} [Fintype ι] (μ : ι → ℝ) (ν : ι × ι → ℝ)
    (hn : SCStops.IsProb ν) (h₁ : ∀ i, ∑ j, ν (i,j) = μ i)
    (h₂ : ∀ j, ∑ i, ν (i,j) = μ j) (f : ι → ℝ) :
    ∑ s, ν s * Real.exp ((f s.1 + f s.2) / 2) ≤ ∑ i, μ i * Real.exp (f i) := by
  have hm₁ : ∑ s, ν s * Real.exp (f s.1) = ∑ i, μ i * Real.exp (f i) := by
    simp only [Fintype.sum_prod_type,← Finset.sum_mul,h₁]
  have hm₂ : ∑ s, ν s * Real.exp (f s.2) = ∑ i, μ i * Real.exp (f i) := by
    rw [Fintype.sum_prod_type,sum_comm]
    simp only [← Finset.sum_mul,h₂]
  refine (sum_le_sum (s := univ) fun s _ => mul_le_mul_of_nonneg_left
    (SCClkSib.exp_half_add_le (f s.1) (f s.2)) (hn.1 s)).trans ?_
  simp only [← mul_div_assoc,mul_add,← Finset.sum_div,sum_add_distrib,hm₁,hm₂]
  exact le_of_eq (by ring)

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)
local notation "K₀" => (D6.Grid L₀ p x)
local notation "X₀" => (D6.hidden x L₀ p)
local notation "H₀" => (D6.Sample L₀ p x)
local notation "A₀" => (D7.Cover L₀ p x)
local notation "Y₀" => (Score.View hd Q ε h p x)
local notation "S₀" => (D0.static17 hd ε)
local notation "U₀" => (D0.u7 hd ε h)
local notation "κ₀" => (Exists.choose (Exists.choose_spec S₀))
local notation "c₀" => (Exists.choose (Exists.choose_spec (Exists.choose_spec S₀)))
local notation "C₀" => (Exists.choose (Exists.choose_spec (Exists.choose_spec (Exists.choose_spec S₀))))
local notation "cU" => (Exists.choose U₀)
local notation "CU" => (Exists.choose (Exists.choose_spec U₀))
local notation "D₀" => (D6.comparison L₀ p x)
local notation "b₀" => (D0.small hd ε)

theorem n17 (ht : 1 ≤ x.t) : P15.Moment hd Q ε h p x := by
  apply P15.moment_of_rows hd Q ε h p x (fun w s => D6.auxiliary x w L₀ s)
  · exact fun w hw s => P15.certified_rows hd x ht w hw L₀ s _
  · intro w hw s
    exact (P15.level_bounds hd ε x w hw _ (P15.certified_rows hd x ht w hw L₀ s _)
      (P15.record hd x ht w hw L₀ s)).1
  · exact fun w _ s => D6.ell_on_S x w L₀ _ s
  · exact fun _ _ _ _ _ _ => le_rfl

def ratio := min 1 (CU / (1 + C₀ b₀))
local notation "r₀" => (ratio hd ε h)

theorem ratio_ok : 0 < r₀ ∧ r₀ ≤ 1 ∧ r₀ * C₀ b₀ ≤ CU := by
  have hC := (S₀).choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2.1 b₀ (D0.small_pos hd h)
  have hu := (U₀).choose_spec.choose_spec.choose_spec.choose_spec.2.1
  have hr : 0 < r₀ := lt_min zero_lt_one (div_pos hu (by positivity))
  refine ⟨hr,min_le_left _ _,?_⟩
  exact le_trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hr.le)
    ((le_div_iff₀ (show 0 < 1 + C₀ b₀ by positivity)).mp (min_le_right _ _))

def scale := r₀ * c₀ b₀ / (2 * cU)
local notation "a₀" => (scale hd ε h)

lemma scale_pos : 0 < a₀ :=
  div_pos (mul_pos (ratio_ok hd ε h).1
    ((S₀).choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.1 b₀ (D0.small_pos hd h)))
      (mul_pos (by norm_num) (U₀).choose_spec.choose_spec.choose_spec.choose_spec.1)

def row (w : Word d x.t) (q : Y₀) (σ : Finset x.V) : ℝ :=
  (D6.staticWith x L₀ (fun e : Y₀ => D6.statusOf x X₀ e.1.1)).score κ₀ b₀ w σ q

local notation "W₀" => (row hd Q ε h p x)

def both : Units hd Q ε h p x := fun w _ q => a₀ * (W₀ w q q.2.1 + W₀ w q q.2.2)
local notation "f₀" => (both hd Q ε h p x)

theorem row_nonneg (w : Word d x.t) (q : Y₀) (σ : Finset x.V) : 0 ≤ W₀ w q σ := by
  simp only [row,RD13L.FcData.score,D6.staticWith,RD13L.rowBr,range_zero,sum_empty,add_zero]
  exact sum_nonneg fun _ _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)

theorem nonneg : Nonneg hd Q ε h p x f₀ :=
  fun w _ q => mul_nonneg (scale_pos hd ε h).le
    (add_nonneg (row_nonneg hd Q ε h p x w q _) (row_nonneg hd Q ε h p x w q _))


private lemma combine (C r c s t : ℝ) (hC : 0 < C) :
    C * (r * c / (2*C) * (s+t)) = r * ((c*s + c*t) / 2) := by
  field_simp

theorem paid (ht : 1 ≤ x.t) : Paid hd Q ε h p x f₀ := by
  intro w hw τ a
  let μ := SCB26.jointLaw2 K₀ (D7.PS x) (X₀).toV2 τ
  let F := fun σ => c₀ b₀ * (D₀).score κ₀ b₀ w σ τ
  let Z := Probe2A5.zWord x.P (D0.path hd ε) w + Probe2A5.biasBare x.P w
  have hz : 0 ≤ Z := add_nonneg (Score.z_nonneg hd ε x w) (Probe2A5.biasBare_nonneg _ _)
  obtain ⟨hμ,hs,hf⟩ := SCB26.N.jointLaw2_facts hd x.V K₀ (D7.PS x) (X₀).toV2 τ
  obtain ⟨hr,hr',hrC⟩ := ratio_ok hd ε h
  have hM : ∑ s, μ s * Real.exp ((F s.1 + F s.2) / 2) ≤ Real.exp (C₀ b₀ * Z) :=
    (two_marginals _ μ hμ hf hs F).trans (by
      rw [D7.spinLaw_PS]
      exact n17 hd Q ε h p x ht b₀ (D0.small_pos hd h) w hw τ)
  have hS := shrink μ hμ (fun s => (F s.1 + F s.2) / 2) hr.le hr' hM
  refine le_trans (le_of_eq ?_) (hS.trans ?_)
  · refine sum_congr rfl fun s _ => congrArg (fun t => μ s * Real.exp t) ?_
    change cU * (a₀ * ((D₀).score κ₀ b₀ w s.1 τ + (D₀).score κ₀ b₀ w s.2 τ)) =
      r₀ * ((F s.1 + F s.2) / 2)
    exact combine cU r₀ (c₀ b₀) _ _ (U₀).choose_spec.choose_spec.choose_spec.choose_spec.1
  · rw [← mul_assoc]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hrC hz)

local notation "V₀" => (Score.view hd Q ε h p x)
local notation "τ₀" => (D0.tolerance hd ε h)
local notation "pt₀" => (point hd Q ε h p x)

/-- Compare at a fixed sample, without integrating the statuses or the redraw. -/
theorem baseline_le (w : Word d x.t) (hw : (x.P.bareRun w).isSome) (η : H₀) :
    bslSumW x.t (bs L₀ p x w (pt₀ η)) ≤ W₀ w (V₀ η) η.2.1 := by
  let τ := D6.environment x L₀ p η
  have hD := D6.bdom x L₀ p hd w hw η
  have hB := D6.slot_cover x L₀ p (fun _ => 0) w hw η.2.1 τ
  rw [one_mul,zero_mul,add_zero] at hB
  refine (hD.trans hB).trans ?_
  change _ ≤ (D₀).score κ₀ b₀ w η.2.1 τ
  unfold RD13L.FcData.score
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (filter_subset
    (fun i => (D₀).len w τ i = 0) _) (fun i _ _ => ?_))
  · apply sum_le_sum
    intro i hi
    have he := (mem_filter.mp hi).2
    rw [he,Nat.cast_zero,mul_zero,neg_zero,Real.exp_zero,one_mul]
    simp only [D6.comparison,D6.staticWith,RD13L.rowBr,range_zero,sum_empty,add_zero,le_refl]
  · simp only [D6.comparison,D6.staticWith,RD13L.rowBr,range_zero,sum_empty,add_zero]
    exact mul_nonneg (Real.exp_pos _).le (sq_nonneg _)


theorem direction (hx : OK (L₀).K ε p x)
    (η : H₀) (a : A₀) (u : U3) (z v : ℂ) (c : Input hd Q ε h p x)
    {r : ℝ} (hr : 0 ≤ r) (hprice : d * r^2 ≤ (τ₀).ξ * a₀)
    (hc : ∀ l k, ‖c (V₀ η) a u z v l k‖ ≤ r)
    (w : Word d x.t) (hw : Good x w) :
    variation (scaled hd Q ε h p x c (V₀ η) a u z v) w ≤
      allowance hd Q ε h p x f₀ (V₀ η) a w := by
  have hξ := (D0.tolerance_pos hd ε h).2.2.2.1
  have ho : 0 ≤ D0.obstacle hd ε * (1 + SCB26.rObs x.P x.t w) :=
    mul_nonneg (zero_le_one.trans (obstacle_ge hd ε)) (add_nonneg zero_le_one (rObsB_nonneg _ _ _))
  refine (scaled_variation hd Q ε h p x hx w η a u z v c hr (fun _ _ k => hc _ k)).trans ?_
  refine (mul_le_mul hprice (baseline_le hd Q ε h p x w hw.1 η)
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mul_nonneg hξ.le
      (scale_pos hd ε h).le)).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (le_add_of_nonneg_right ho)) hξ.le
  exact mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left (row_nonneg hd Q ε h p x w (V₀ η) η.1)) (scale_pos hd ε h).le

/-- For these multipliers no admissible path loses an increment at the guard. -/
theorem unguarded (hx : OK (L₀).K ε p x)
    (η : H₀) (a : A₀) (u : U3) (z v : ℂ) (c : Input hd Q ε h p x)
    {r : ℝ} (hr : 0 ≤ r) (hprice : d * r^2 ≤ (τ₀).ξ * a₀)
    (hc : ∀ l k, ‖c (V₀ η) a u z v l k‖ ≤ r)
    (w : Word d x.t) (hw : Good x w) {j : ℕ} (hj : j < x.t) :
    play hd Q ε h p x f₀ (scaled hd Q ε h p x c) (V₀ η) a u z v ((wordToList w).take j) =
      scaled hd Q ε h p x c (V₀ η) a u z v ((wordToList w).take j) :=
  guard_eq _ _ _ (direction hd Q ε h p x hx η a u z v c hr hprice hc) w hw hj


/-- An interval with no nonzero baseline contributes nothing. For
all other intervals the exponential weight accounts for all choices
of the two endpoints of a containing window. -/
theorem window_le (w : Word d x.t) (hw : (x.P.bareRun w).isSome) (η : H₀) :
    winSumW x.t (2 * b₀) (env L₀ p x w (pt₀ η)) ≤
      RD13L.cWin (2 * b₀) * W₀ w (V₀ η) η.2.1 := by
  let τ := D6.environment x L₀ p η
  let y := (D₀).fv w η.2.1 τ
  have hβ := mul_pos (show (0 : ℝ) < 2 by norm_num) (D0.small_pos hd h)
  have hD := D6.wdom x L₀ p hd w hw η (2*b₀) hβ
  have hW := D6.window_cover x L₀ p w hw η.2.1 τ
  have he := RD13L.N.win_sum RD13L.N.win_count (2 * b₀) hβ x.t ((D₀).rows w τ)
    ((D₀).st w τ) ((D₀).len w τ) (fun i => y i ^ 2) (fun _ _ => sq_nonneg _)
  rw [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at he
  refine hD.trans (le_trans ?_ (he.trans ?_))
  · refine sum_le_sum fun j hj => sum_le_sum fun n hn =>
      mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    have hw' := hW j hj n hn
    rw [one_mul] at hw'
    exact hw'
  · change _ ≤ _ * (D₀).score κ₀ b₀ w η.2.1 τ
    simp only [y,RD13L.FcData.score,D6.comparison,D6.staticWith,RD13L.rowBr,
      range_zero,sum_empty,add_zero,le_refl]

def windowPrice := RD13L.cWin (2 * b₀)
local notation "κW" => (windowPrice hd ε)

/-- Simultaneous price of the two physical observables at fixed
sample. The comparison of their maximum avoids a factor two. -/
theorem observables (w : Word d x.t) (hw : (x.P.bareRun w).isSome) (η : H₀) (a : A₀) :
    a₀ * max (bslSumW x.t (bs L₀ p x w (pt₀ η)))
      (winSumW x.t (2 * b₀) (env L₀ p x w (pt₀ η)) / κW) ≤ f₀ w a (V₀ η) := by
  have hβ := D0.small_pos hd h
  have he : Real.exp (-(2 * b₀ / 2)) < 1 :=
    Real.exp_lt_one_iff.mpr (neg_neg_of_pos (by positivity))
  have hc : 0 < κW := one_div_pos.mpr (sq_pos_of_pos (sub_pos.mpr he))
  refine mul_le_mul_of_nonneg_left (le_trans (max_le (baseline_le hd Q ε h p x w hw η)
    ((div_le_iff₀ hc).mpr ?_)) (le_add_of_nonneg_left
      (row_nonneg hd Q ε h p x w (V₀ η) η.1))) (scale_pos hd ε h).le
  rw [mul_comm _ κW]
  exact window_le hd Q ε h p x w hw η

end CritFPTAS.CA1V2J.P16.Predict.Rows
end
