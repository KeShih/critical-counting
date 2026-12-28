import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P16K3_Norm_cx_Support
import CritFPTAS.CA1V2_P16_Rows

/-!
# Two marginal estimates for the numerical stop menu

The gate uses the retained level of the redraw and the link uses the
original spin. If an environment has zero status mass, those two
arguments need not agree on promoted pins. The shifted exposure can
still be paid on both marginals. Evaluate the gate a second time,
now at the original spin. Above the first test only increments
activated by the redraw alone can escape this second estimate.
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.NormCX.Stop.Pair
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SCProb Predict P16 P16K P16K2 P16K2S
open Classical altAgy altAgy.W2 altAgyR2 altAgy.ShiftedN15 ConcreteD

set_option autoImplicit false
set_option maxHeartbeats 460000
set_option maxRecDepth 4096

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par)
  (x : Instc d)
local notation "L₀" => (plan hd Q ε h)
local notation "K₀" => (D6.Grid L₀ p x)
local notation "X₀" => (D6.hidden x L₀ p)
local notation "s₀" => (D0.small hd ε)
local notation "M₀" => (D0.stopSlope hd)
local notation "N₀" => (D4.firstLevel L₀)
local notation "N₁" => (SCStops.Ng M₀ N₀)
local notation "V₀" => (Score.View hd Q ε h p x)
local notation "H₀" => (D6.Sample L₀ p x)
local notation "U₀" => (Predict.Units hd Q ε h p x)
local notation "χ₀" => (KBDTol.χ (D0.tolerance hd ε h))
local notation "λ₀" => (κ_sh hd / 8)
local notation "C₀" => (C_u6 hd ε h)

def diag (η : D6.Sample (plan hd Q ε h) p x) : H₀ := (η.1,η.1,η.2.2)

def clone (q : Score.View hd Q ε h p x) : V₀ := (q.1,q.2.1,q.2.1)

variable (β α : ℝ)
local notation "T₀" => (correction hd Q ε h p x β)
local notation "d₀" => (clone hd Q ε h p x)

def both : U₀ := fun b A q => (T₀ b A (d₀ q) + T₀ b A q) / 2
local notation "T₁" => (both hd Q ε h p x β)
local notation "F₀" => (enriched hd Q ε h p x T₁)

lemma nonneg (hb : 0 ≤ β) : Predict.Nonneg hd Q ε h p x T₁ := by
  intro b A q
  have ht := correction_nn hd Q ε h p x β hb
  exact div_nonneg (add_nonneg (ht b A _) (ht b A _)) (by norm_num)

theorem paid (hp : Paid hd Q ε h p x T₀) : Paid hd Q ε h p x T₁ := by
  intro b hb τ A
  let μ := Hid2.spinLaw (D7.PS x)
  let ν := SCB26.jointLaw2 K₀ (D7.PS x) (X₀).toV2 τ
  obtain ⟨hn,h₂,h₁⟩ := SCB26.N.jointLaw2_facts hd x.V K₀ (D7.PS x) (X₀).toV2 τ
  let c := (D0.u7 hd ε h).choose
  let f (s : Finset x.V) := c * T₀ b A (datOf (D7.PS x) K₀ (X₀).toV2 τ,s,s)
  have hr (s : Finset x.V × Finset x.V) :
      c * pay hd Q ε h p x T₀ b s τ A = f s.2 := by
    rfl
  have hs (s : Finset x.V × Finset x.V) :
      c * pay hd Q ε h p x T₁ b s τ A = (f s.1 + f s.2) / 2 := by
    change c * ((T₀ b A (datOf (D7.PS x) K₀ (X₀).toV2 τ,s.1,s.1) +
        pay hd Q ε h p x T₀ b s τ A) / 2) = _
    rw [← mul_div_assoc,mul_add,hr]
  have he : (∑ s, ν s * Real.exp (f s.2)) = ∑ i, μ i * Real.exp (f i) := by
    rw [Fintype.sum_prod_type,sum_comm]
    simp only [← Finset.sum_mul,ν,μ,h₂]
  change ∑ s, ν s * Real.exp (c * pay hd Q ε h p x T₁ b s τ A) ≤ _
  simp_rw [hs]
  refine (Predict.Rows.two_marginals μ ν hn h₁ h₂ f).trans ?_
  rw [← he]
  simp_rw [← hr]
  exact hp b hb τ A

variable (w : Word d x.t) (η : D6.Sample (plan hd Q ε h) p x)
  (a : D7.Cover (plan hd Q ε h) p x)
local notation "q₀" => (Score.view hd Q ε h p x η)
local notation "η₁" => (diag hd Q ε h p x η)
local notation "q₁" => (d₀ q₀)

def matched : Prop :=
  legal hd Q ε h p x q₀ ∧ Compatible hd Q ε h p x η

def pick : H₀ := if matched hd Q ε h p x η then η else η₁
local notation "η₂" => (pick hd Q ε h p x η)
local notation "q₂" => (Score.view hd Q ε h p x η₂)
local notation "U₂" => (upper hd Q ε h p x w q₂)
local notation "E₀" => (scoreEOf hd Q ε h p x F₀ w η a)
local notation "B₀" => (χ₀ * E₀ / 16)

lemma chosen_compatible (hy : η.1 ∈ indepSets x.P.G x.P.S) :
    (η₂).1 ∈ indepSets x.P.G x.P.S ∧ legal hd Q ε h p x q₂ ∧
      Compatible hd Q ε h p x η₂ := by
  unfold pick
  split
  next hm => exact ⟨hy,hm⟩
  exact ⟨hy,⟨hy,rfl⟩,compatible_diag hd Q ε h p x η₁ rfl⟩

theorem upper_chosen (hc : ShiftCaps hd)
    (hw : (x.P.bareRun w).isSome) (hy : η.1 ∈ indepSets x.P.G x.P.S) :
    ∑ i, U₂ i ≤ C₀ ^ 2 * exposure hd Q ε h p x λ₀ w a q₂ := by
  obtain ⟨hy',hl,hs⟩ := chosen_compatible hd Q ε h p x η hy
  obtain ⟨u,hu⟩ := compatible_sample hd Q ε h p x η₂ hy' hl hs
  exact upper_replaced hd Q ε h p x η₂ w a hc hw u hu

theorem chosen_price (hb : 0 ≤ β) (hp : Paid hd Q ε h p x T₀)
    (hw : (x.P.bareRun w).isSome) : T₀ w a q₂ ≤ 4 * E₀ := by
  have hh := enriched_share hd Q ε h p x w a T₁ q₀
  rw [adjust_view hd Q ε h p x T₁ (nonneg hd Q ε h p x β hb)
    (paid hd Q ε h p x β hp) w hw a η] at hh
  have hy : T₁ w a q₀ ≤ 2 * E₀ :=
    (le_add_of_nonneg_left (euStatic_nonneg hd Q ε h p x w a q₀)).trans
      (hh.trans (mul_le_mul_of_nonneg_left
        (units_le_scoreEOf hd ε h Q p x F₀ w η a) (by norm_num)))
  have ht := correction_nn hd Q ε h p x β hb
  change (T₀ w a q₁ + T₀ w a q₀) / 2 ≤ 2 * E₀ at hy
  unfold pick
  split
  · linarith only [hy,ht w a q₁]
  · change T₀ w a q₁ ≤ _
    linarith only [hy,ht w a q₀]

theorem square_budget (hc : ShiftCaps hd) (hb : 0 ≤ β)
    (hp : Paid hd Q ε h p x T₀) (ha : Calibrated hd Q ε h (β / 2) α)
    (hw : (x.P.bareRun w).isSome) (hy : η.1 ∈ indepSets x.P.G x.P.S) :
    α^2 * (∑ i, U₂ i) ≤ B₀ := by
  have hu := upper_chosen hd Q ε h p x w η a hc hw hy
  have hp' := chosen_price hd Q ε h p x β w η a hb hp hw
  have ha' : 32 / χ₀ * (α ^ 2 * ∑ i, U₂ i) ≤ 2 * E₀ := by
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu (sq_nonneg α))
      (div_nonneg (by norm_num) (D0.tolerance_pos hd ε h).1.le)).trans ?_
    rw [← mul_assoc,← mul_assoc]
    refine (mul_le_mul_of_nonneg_right ha.2.2 (exposure_nn ..)).trans ?_
    unfold correction at hp'
    linarith only [hp']
  rw [div_mul_eq_mul_div,div_le_iff₀ (D0.tolerance_pos hd ε h).1] at ha'
  linarith only [ha']

local notation "D₀" => (charge hd Q ε h p x w η₂ s₀ α)

theorem budget (hc : ShiftCaps hd) (hb : 0 ≤ β)
    (hp : Paid hd Q ε h p x T₀) (ha : Calibrated hd Q ε h (β / 2) α)
    (hw : (x.P.bareRun w).isSome) (hy : η.1 ∈ indepSets x.P.G x.P.S) :
    (∑ i, D₀ i) ≤ B₀ := by
  rw [charge_sum]
  refine le_trans (sum_le_sum fun i _ => log_le_upper hd Q ε h p x w q₂ i ha.2.1) ?_
  rw [← Finset.mul_sum]
  exact square_budget hd Q ε h p x β α w η a hc hb hp ha hw hy

section Gap
variable (i : Fin x.t)
local notation "I₀" => (idx x w i)
local notation "R₀" => (depth hd Q ε h p x w q₀ i)
local notation "R₂" => (depth hd Q ε h p x w q₂ i)
local notation "e₀" => (increment hd Q ε h p x w q₀ i)
local notation "e₂" => (increment hd Q ε h p x w q₂ i)
local notation "U₀'" => (upper hd Q ε h p x w q₀ i)

lemma depth_eq : R₂ = R₀ := by
  unfold pick
  split <;> rfl

lemma value_eq (g j : ℕ) :
    value hd Q ε h p x w q₂ i g j = value hd Q ε h p x w q₀ i g j := by
  unfold pick
  split <;> rfl

/-- At a fixed gap and level the only possible change is between
a closed gate and an open gate. -/
lemma compare (g j : ℕ) (hn : e₂ g j ≠ 0) : ‖e₀ g j‖ ≤ ‖e₂ g j‖ := by
  refine (increment_le_diff hd Q ε h p x w q₀ i g j).trans ?_
  rw [← value_eq hd Q ε h p x w η i g j,← value_eq hd Q ε h p x w η i g (j+1)]
  simp only [increment,SC.KID.RowSplitKind.termVal] at hn ⊢
  split_ifs at hn ⊢ <;> first | exact (hn rfl).elim | simp [norm_sub_rev] at hn ⊢

/-- The potentially unmatched terms. Their high-level price is zero
on every compatible legal pair, even with impossible statuses elsewhere. -/
def missed : ℝ :=
  ∑ g ∈ Icc 1 (x.t + 1), ∑ j ∈ Ico (N₁ g) R₀,
    if e₂ g j = 0 then Real.exp (s₀ * ((g:ℝ) + j)) * ‖e₀ g j‖ ^ 2 else 0

local notation "m₀" => (missed hd Q ε h p x w η i)

lemma missed_nn : 0 ≤ m₀ := sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
  ite_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _)) le_rfl

theorem missed_zero (hm : matched hd Q ε h p x η) : m₀ = 0 := by
  unfold missed pick
  rw [if_pos hm]
  refine sum_eq_zero fun g _ => sum_eq_zero fun j _ => ?_
  split
  next he => rw [he,norm_zero,zero_pow (by decide),mul_zero]
  rfl

/-- It suffices to compare gates at high levels with a nonzero
actual increment. Equality of the retained levels is unnecessary. -/
theorem missed_iff : m₀ = 0 ↔
    ∀ g ∈ Icc 1 (x.t + 1), ∀ j ∈ Ico (N₁ g) R₀, e₀ g j ≠ 0 → e₂ g j ≠ 0 := by
  constructor
  · intro he g hg j hj hn hz
    have hh : Real.exp (s₀ * ((g:ℝ) + j)) * ‖e₀ g j‖^2 ≤ m₀ := by
      unfold missed
      refine le_trans ?_ (single_le_sum (fun k _ => sum_nonneg fun r _ =>
        ite_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _)) le_rfl) hg)
      refine le_trans ?_ (single_le_sum (fun r _ =>
        ite_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _)) le_rfl) hj)
      rw [if_pos hz]
    rw [he] at hh
    exact (not_lt.mpr hh) (mul_pos (Real.exp_pos _) (sq_pos_of_pos (norm_pos_iff.mpr hn)))
  intro ht
  refine sum_eq_zero fun g hg => sum_eq_zero fun j hj => ?_
  split
  next hz =>
    rw [show e₀ g j = 0 from by_contra (fun hn => ht g hg j hj hn hz),norm_zero,
      zero_pow (by decide),mul_zero]
  rfl

theorem upper_le : U₀' ≤ U₂ i + m₀ := by
  unfold upper missed
  rw [depth_eq,← sum_add_distrib]
  refine sum_le_sum fun g hg => ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun j hj => ?_
  split
  · exact le_add_of_nonneg_left (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
  next hn =>
    rw [add_zero]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
      (compare hd Q ε h p x w η i g j hn) _) (Real.exp_pos _).le

def marker : ℝ := Real.sqrt (1 + α ^ 2 * U₂ i)

def remainder : ℝ := Real.sqrt (1 + α ^ 2 * m₀)

local notation "b₀" => (marker hd Q ε h p x α w η i)
local notation "r₀" => (remainder hd Q ε h p x α w η i)

lemma marker_ge : 1 ≤ b₀ := by
  apply Real.le_sqrt_of_sq_le
  rw [one_pow]
  exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (upper_nn ..))

lemma remainder_ge : 1 ≤ r₀ := by
  apply Real.le_sqrt_of_sq_le
  rw [one_pow]
  exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (missed_nn ..))

theorem remainder_one (hm : matched hd Q ε h p x η) : r₀ = 1 := by
  rw [remainder,missed_zero hd Q ε h p x w η i hm,mul_zero,add_zero,Real.sqrt_one]

theorem price_le (ha : α^2 * lowBound hd Q ε h ≤ 1) :
    price hd Q ε h p x w q₀ i s₀ α ≤ b₀ * r₀ := by
  have hb := marker_ge hd Q ε h p x α w η i
  have hr := remainder_ge hd Q ε h p x α w η i
  have hb' := one_le_mul_of_one_le_of_one_le hb hr
  refine max_le hb' ?_
  have hU := mul_nonneg (sq_nonneg α) (upper_nn hd Q ε h p x w q₂ i)
  have hm := mul_nonneg (sq_nonneg α) (missed_nn hd Q ε h p x w η i)
  apply le_of_sq_le_sq _ (zero_le_one.trans hb')
  rw [mul_pow,Real.sq_sqrt (load_nn ..),mul_pow,marker,remainder,
    Real.sq_sqrt (add_nonneg zero_le_one hU),Real.sq_sqrt (add_nonneg zero_le_one hm)]
  have ht := mul_le_mul_of_nonneg_left ((split_load hd Q ε h p x w q₀ i).trans
    (add_le_add le_rfl (upper_le hd Q ε h p x w η i))) (sq_nonneg α)
  linarith only [ha,ht,mul_nonneg hU hm]

theorem price_log : Real.log b₀ ≤ α^2 * U₂ i := by
  have hb := marker_ge hd Q ε h p x α w η i
  refine (Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hb)).trans ?_
  have h2 := le_self_pow₀ hb (by decide : (2:ℕ) ≠ 0)
  have he : b₀ ^ 2 = 1 + α^2 * U₂ i :=
    Real.sq_sqrt (add_nonneg zero_le_one (mul_nonneg (sq_nonneg _) (upper_nn ..)))
  linarith only [he,h2]

end Gap

def fee : Fin (x.t + 1) → ℝ :=
  Fin.snoc (fun i => Real.log (marker hd Q ε h p x α w η i)) 0

local notation "F₁" => (fee hd Q ε h p x α w η)

lemma fee_nn (l : Fin (x.t+1)) : 0 ≤ F₁ l := by
  refine Fin.lastCases ?_ (fun i => ?_) l
  · rw [fee,Fin.snoc_last]
  · rw [fee,Fin.snoc_castSucc]
    exact Real.log_nonneg (marker_ge ..)

theorem fee_budget (hc : ShiftCaps hd) (hb : 0 ≤ β)
    (hp : Paid hd Q ε h p x T₀) (ha : Calibrated hd Q ε h (β / 2) α)
    (hw : (x.P.bareRun w).isSome) (hy : η.1 ∈ indepSets x.P.G x.P.S) :
    (∑ i, F₁ i) ≤ B₀ := by
  simp only [fee,Fin.sum_univ_castSucc,Fin.snoc_castSucc,Fin.snoc_last,add_zero]
  refine le_trans (sum_le_sum fun i _ => price_log hd Q ε h p x α w η i) ?_
  rw [← Finset.mul_sum]
  exact square_budget hd Q ε h p x β α w η a hc hb hp ha hw hy

/-- The actual link weights still use the original pair. The sole
loss in the geometric price is local to the unmatched issuer. -/
theorem gap_bound (i : Fin x.t) (g : ℕ) (hα : 0 < α)
    (ha : α^2 * lowBound hd Q ε h ≤ 1) (hg : 1 ≤ g ∧ g ≤ x.t + 1)
    {ν : ℝ} (hν : ν < s₀/2) :
    Real.exp (-F₁ i.castSucc) *
      (∑ j ∈ range (depth hd Q ε h p x w q₀ i),
        Real.exp (ν * j) * ‖increment hd Q ε h p x w q₀ i g j‖) ≤
      Real.exp (-(s₀ * g / 2)) / α / (1 - Real.exp (ν - s₀ / 2)) *
        remainder hd Q ε h p x α w η i := by
  let b := marker hd Q ε h p x α w η i
  have hb : 0 < b := zero_lt_one.trans_le (marker_ge ..)
  have hl := normalized_gap hd Q ε h p x w q₀ i g s₀ α hα hg hν
  rw [← sum_div,div_le_iff₀ (price_pos ..)] at hl
  rw [fee,Fin.snoc_castSucc,Real.exp_neg,Real.exp_log hb,← div_eq_inv_mul,div_le_iff₀ hb,
    mul_assoc,mul_comm (remainder ..)]
  refine hl.trans (mul_le_mul_of_nonneg_left (price_le hd Q ε h p x α w η i ha) ?_)
  exact div_nonneg (div_nonneg (Real.exp_pos _).le hα.le)
    (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (sub_nonpos.mpr hν.le)))

end CritFPTAS.CA1V2J.P16.P16K3.NormCX.Stop.Pair
end
