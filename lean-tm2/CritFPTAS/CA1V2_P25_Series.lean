import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_D13
import CritFPTAS.RD4V4N_taylor_poly

/-!
# CA-1 v2, P25. Finite Taylor variation

Only orders through the retained horizon are priced. Use the
RD4V4 coefficient product rule, keep the triangle of contributing
pairs, then enlarge it to the square after taking norms.
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P25.Series
open Finset AH
open private taylorCoef_mul taylorCoef_sum from CritFPTAS.RD4V4N_taylor_poly
set_option maxHeartbeats 1200000

variable (N : ℕ) (r : ℝ) {f g : ℂ → ℂ}

def mass (f : ℂ → ℂ) : ℝ :=
  ∑ b ∈ range (N+1), ‖taylorCoef b f‖ * r ^ b

theorem nonneg (hr : 0 ≤ r) (f : ℂ → ℂ) : 0 ≤ mass N r f :=
  sum_nonneg fun _ _ => by positivity

theorem const_mul (c : ℂ) (f : ℂ → ℂ) :
    mass N r (fun v => c * f v) = ‖c‖ * mass N r f := by
  rw [mass,mass,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [taylorCoef,taylorCoef,iteratedDeriv_const_mul_field,mul_left_comm,norm_mul,mul_assoc]

theorem fixed (c : ℂ) : mass N r (fun _ => c) = ‖c‖ := by
  unfold mass
  rw [sum_eq_single_of_mem 0 (mem_range.mpr (Nat.succ_pos _))]
  · simp [taylorCoef]
  · intro b _ hb
    simp [taylorCoef,iteratedDeriv_const,hb]

theorem mul_le (hr : 0 ≤ r) (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    mass N r (fun v => f v * g v) ≤ mass N r f * mass N r g := by
  let u := fun i => ‖taylorCoef i f‖ * r ^ i
  let v := fun i => ‖taylorCoef i g‖ * r ^ i
  let t := fun q : ℕ × ℕ => u q.1 * v q.2
  have hd : Set.PairwiseDisjoint (↑(range (N+1))) (fun i : ℕ => antidiagonal i) := by
    intro a _ b _ hab
    exact disjoint_left.mpr fun k h₁ h₂ =>
      hab ((mem_antidiagonal.mp h₁).symm.trans (mem_antidiagonal.mp h₂))
  have hsub : ((range (N+1)).biUnion fun i => antidiagonal i) ⊆
      range (N+1) ×ˢ range (N+1) := by
    intro a ha
    obtain ⟨i,h₁,h₂⟩ := mem_biUnion.mp ha
    rw [mem_antidiagonal] at h₂
    simp only [mem_product,mem_range] at h₁ ⊢
    omega
  calc
    mass N r (fun v => f v * g v) ≤ ∑ i ∈ range (N+1), ∑ q ∈ antidiagonal i, t q := by
      apply sum_le_sum
      intro i hi
      rw [taylorCoef_mul hf.contDiffAt hg.contDiffAt,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (pow_nonneg hr i)).trans ?_
      rw [sum_mul]
      apply sum_le_sum
      intro k hk
      have hki := Nat.lt_succ_iff.mp (mem_range.mp hk)
      dsimp only [t,u,v]
      rw [norm_mul,mul_mul_mul_comm (‖taylorCoef k f‖) (r ^ k),← pow_add,Nat.add_sub_of_le hki]
    _ ≤ ∑ q ∈ range (N+1) ×ˢ range (N+1), t q := by
      rw [← sum_biUnion hd]
      exact sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by dsimp [t,u,v]; positivity)
    _ = _ := by rw [sum_product]; simp only [t,u,v,mass,sum_mul_sum]

theorem polynomial (c : ℕ → ℂ) : AnalyticAt ℂ (fun v => ∑ i ∈ range (N+1), c i * v^i) 0 :=
  Finset.analyticAt_fun_sum _ fun _ _ => analyticAt_const.mul (analyticAt_id.pow _)

theorem extract (c : ℕ → ℂ) {b : ℕ} (hb : b ≤ N) :
    taylorCoef b (fun v => ∑ i ∈ range (N+1), c i * v^i) = c b := by
  rw [taylorCoef_sum (range (N+1)) (fun i v => c i * v^i) b
    (fun _ _ => contDiffAt_const.mul (contDiffAt_id.pow _)),
    sum_eq_single_of_mem b (mem_range.mpr (Nat.lt_succ_of_le hb))]
  · simp only [taylorCoef,iteratedDeriv_const_mul_field,iteratedDeriv_fun_pow_zero,if_true]
    have hne : (b.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [mul_left_comm,inv_mul_cancel₀ hne,mul_one]
  · intro i _ hi
    simp only [taylorCoef,iteratedDeriv_const_mul_field,iteratedDeriv_fun_pow_zero,
      if_neg (Ne.symm hi),Nat.cast_zero,mul_zero]

/-- Vanishing includes the end degree. -/
def Vanishes (f : ℂ → ℂ) : Prop :=
  AnalyticAt ℂ f 0 ∧ ∀ b ≤ N, taylorCoef b f = 0

theorem tail (hf : AnalyticAt ℂ f 0) :
    Vanishes N (fun v => f v - ∑ b ∈ range (N+1), taylorCoef b f * v ^ b) := by
  have hg := polynomial N (fun b => taylorCoef b f)
  refine ⟨hf.sub hg,fun b hb => ?_⟩
  rw [taylorCoef,iteratedDeriv_fun_sub (n := b) hf.contDiffAt hg.contDiffAt,mul_sub]
  exact sub_eq_zero.mpr (extract N (fun i => taylorCoef i f) hb).symm

variable {N} in
theorem Vanishes.smul (hf : Vanishes N f) (c : ℂ) :
    Vanishes N (fun v => c * f v) := by
  refine ⟨analyticAt_const.mul hf.1,fun b hb => ?_⟩
  rw [taylorCoef,iteratedDeriv_const_mul_field,mul_left_comm]
  exact mul_eq_zero_of_right c (hf.2 b hb)

variable {N} in
theorem Vanishes.sum {ι : Type*} (s : Finset ι) (a : ι → ℂ → ℂ)
    (ha : ∀ i ∈ s, Vanishes N (a i)) :
    Vanishes N (fun v => ∑ i ∈ s, a i v) := by
  refine ⟨Finset.analyticAt_fun_sum _ fun i hi => (ha i hi).1,fun b hb => ?_⟩
  rw [taylorCoef_sum s a b (fun i hi => (ha i hi).1.contDiffAt)]
  exact sum_eq_zero (fun i hi => (ha i hi).2 b hb)

theorem plus_tail (hf : AnalyticAt ℂ f 0) (hg : Vanishes N g) :
    mass N r (fun v => f v + g v) = mass N r f := by
  refine sum_congr rfl fun b hb => ?_
  have h : taylorCoef b (fun v => f v + g v) = taylorCoef b f + taylorCoef b g := by
    unfold taylorCoef
    rw [iteratedDeriv_fun_add (n := b) hf.contDiffAt hg.1.contDiffAt,mul_add]
  rw [h,hg.2 b (Nat.lt_succ_iff.mp (mem_range.mp hb)),add_zero]

end CritFPTAS.CA1V2J.P25.Series
end
