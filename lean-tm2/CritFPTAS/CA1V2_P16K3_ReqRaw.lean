import CritFPTAS.CA1V2_P16K3_ReqParts

/-! One uniform time charge for the actual weight of every placement.
Only the matrix indicator and the assignment of emitters are left outside. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqRead
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SCProb Predict P16 P16K SC.Words
open Classical altAgy altAgy.W2 altAgyR2 ConcreteD
set_option autoImplicit false
set_option maxHeartbeats 860000
set_option maxRecDepth 4096

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
  (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
  (u : U3) (z v : ℂ) (θ : Fin x.t → Fin m)
  (H : Fin (x.t+1) → ℝ)
local notation "L₀" => (plan hd Q ε h)
local notation "U₀" => (unitFixedRow L₀ p x w hd η)
local notation "C₀" => (D8.placements L₀ p x w)
local notation "r₀" => (D0.tube hd ε h)
local notation "R₀" => (rowUsed hd Q ε h p x w η v)
local notation "V₀" => (rawExact hd Q ε h p x w η a u z v θ)
local notation "K₀" => (capped hd Q ε h p x w η H)
local notation "T₀" => (Fin (x.t+1))
local notation "u₀" => (Stop.jointUnits hd Q ε h p x (shifted_mark hd) (shifted_slope hd))
local notation "E₁" => (scoreEOf hd Q ε h p x u₀ w η a)
local notation "χ₀" => (KBDTol.χ (D0.tolerance hd ε h))

theorem raw_used {c : List (Part d x.t)} (hne : V₀ c ≠ 0) :
    (P7.Matrix.darts x (P7.matrixRows x c)).Nodup ∧
    ∀ e ∈ P7.ordered x c, R₀ e := by
  have hnd : (P7.Matrix.darts x (P7.matrixRows x c)).Nodup := by
    by_contra hh
    exact hne (by simp [rawExact,hh])
  refine ⟨hnd,?_⟩
  have hn : unitStoppedRows L₀ p x w c hd η v ≠ 0 := by
    intro he
    exact hne (by simp [rawExact,he])
  rw [unitStoppedRows,unitFixedProduct] at hn
  obtain ⟨hu,hv⟩ := mul_ne_zero_iff.mp hn
  intro e he
  obtain ⟨o,rfl⟩ := List.mem_iff_get.mp he
  let e := (P7.ordered x c).get o
  have hU : U₀ e ≠ 0 := prod_ne_zero_iff.mp hu o (mem_univ _)
  refine ⟨hU, fun hz => ?_⟩
  have ha := (active_iff hd Q ε h p x w η hU).mpr hz
  have hs := prod_ne_zero_iff.mp hv o (mem_filter.mpr ⟨mem_univ _,ha⟩)
  by_contra hh
  apply hs
  refine sum_eq_zero fun B hB => ?_
  by_cases hp : D8.stoppedProb L₀ x (P7.ask x w hd e) (P7.deliveries x w c) B = 0
  · exact mul_eq_zero_of_left ((congrArg Complex.ofReal hp).trans Complex.ofReal_zero) _
  · have hsp := P8.sparse_stopped L₀ x (P7.ask x w hd e) (P7.deliveries x w c) B
      hd (P8.plan_decay hd Q ε h) (thDens_ok hd Q ε h p x) hp
    exact mul_eq_zero_of_right _ (Classical.byContradiction fun hn =>
      hh ⟨B,mem_powerset.mp hB,hsp,hn⟩)

theorem raw_le (hu : ∀ j, ‖u j‖ ≤ r₀) (hz : ‖z‖ ≤ Real.exp r₀) (c : List (Part d x.t)) :
    ‖V₀ c‖ ≤ r₀ ^ degTotal (D8.uGrade c) * Real.exp r₀ ^ D8.zGrade c *
      ‖Readers.outer L₀ p x w c η a‖ * ‖unitStoppedRows L₀ p x w c hd η v‖ := by
  have hdart : ‖if (P7.Matrix.darts x (P7.matrixRows x c)).Nodup then (1 : ℂ) else 0‖ ≤ 1 := by
    split <;> simp
  rw [rawExact,norm_mul]
  refine (mul_le_of_le_one_right (norm_nonneg _) (Copies.scalar_bound Q L₀ p x.P w hd θ c)).trans ?_
  rw [norm_mul,norm_mul,norm_pow,norm_mul,norm_mul,mul_assoc (_ * _) (‖Readers.outer _ _ _ _ _ _ _‖)]
  exact mul_le_mul
    (mul_le_mul (P4cx.mon_le hd ε h u hu _) (pow_le_pow_left₀ (norm_nonneg _) hz _)
      (pow_nonneg (norm_nonneg _) _) (pow_nonneg (D0.tube_pos hd ε h).le _))
    (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) hdart) (norm_nonneg _))
    (mul_nonneg (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
    (mul_nonneg (pow_nonneg (D0.tube_pos hd ε h).le _) (pow_nonneg (Real.exp_pos _).le _))

theorem total_discount (hr : 1 ≤ p.R) (hH : ∀ i, 0 ≤ H i)
    (X : T₀ → ℝ) (hX : ∀ i, 0 ≤ X i) {c : List (Part d x.t)} (hc : c ∈ C₀) :
    Real.exp (-(∑ i, (H + X) i)) * ‖unitStoppedRows L₀ p x w c hd η v‖ ≤
    Real.exp (-(∑ i ∈ Fibre.footprint L₀ c, X i)) *
      (ReqStop.rows hd Q ε h p x w η H c * NormCX.Stop.readerCost hd Q ε h p x w η v c) := by
  have hs : (∑ i ∈ Fibre.footprint L₀ c, (H + X) i) ≤ ∑ i, (H + X) i :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => add_nonneg (hH i) (hX i)
  refine (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hs)) (norm_nonneg _)).trans ?_
  simp only [Pi.add_apply,sum_add_distrib,neg_add,Real.exp_add]
  rw [unitStoppedRows,norm_mul,mul_comm (Real.exp (-(∑ i ∈ Fibre.footprint L₀ c, H i))),
    mul_assoc,← mul_assoc (Real.exp (-(∑ i ∈ Fibre.footprint L₀ c, H i)))]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (ReqStop.product_discount hd Q ε h p x w η H hr hH hc)
      (norm_nonneg _)) (Real.exp_pos _).le

theorem raw_capped (hr : 1 ≤ p.R) (ht : 1 ≤ x.t) (hw : (x.P.bareRun w).isSome)
    (hη : η.1 ∈ indepSets x.P.G x.P.S) :
    ∃ X : T₀ → ℝ, (∀ i, 0 ≤ X i) ∧ (∑ i, X i ≤ χ₀ * E₁ / 64) ∧
      ∀ H : T₀ → ℝ, (∀ i, 0 ≤ H i) → ∀ v ∈ InterpLog.tube (L₀).K.rv,
      ∀ (u : U3), (∀ j, ‖u j‖ ≤ r₀) → ∀ z : ℂ, ‖z‖ ≤ Real.exp r₀ → ∀ (θ : Fin x.t → Fin m),
      ∀ c ∈ C₀, Real.exp (-(∑ i, (H + X) i)) * ‖rawExact hd Q ε h p x w η a u z v θ c‖ ≤
      r₀ ^ degTotal (D8.uGrade c) * Real.exp r₀ ^ D8.zGrade c * ‖Readers.outer L₀ p x w c η a‖ *
      ∏ o : P7.Occ x c, capped hd Q ε h p x w η H c o := by
  obtain ⟨b,hb,hb',hz⟩ := zPrice_exists hd Q ε h p x w η a hr ht hw hη
  let X := fun i => 4 * payment hd Q ε h p x w η b i
  have hX : ∀ i, 0 ≤ X i := fun i => mul_nonneg (by norm_num) (payment_nn hd Q ε h p x w η b i)
  refine ⟨X,hX,payment_sum hd Q ε h p x w η a b ht hw hb',?_⟩
  intro H hH v hv u hu z hz' θ c hc
  have hp := product_le hd Q ε h p x w η b v H c hr ht hw hη hc hb (hz v hv c hc)
    (fun _ => 1) (fun _ => zero_le_one)
  simp only [one_mul] at hp
  have hm := (total_discount hd Q ε h p x w η v H hr hH X hX hc).trans hp
  refine (mul_le_mul_of_nonneg_left
    (raw_le hd Q ε h p x w η a u z v θ hu hz' c) (Real.exp_pos _).le).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hm (mul_nonneg (mul_nonneg (pow_nonneg (D0.tube_pos hd ε h).le _)
    (pow_nonneg (Real.exp_pos _).le _)) (norm_nonneg _))

end CritFPTAS.CA1V2J.P16.P16K3.ReqRead
end
