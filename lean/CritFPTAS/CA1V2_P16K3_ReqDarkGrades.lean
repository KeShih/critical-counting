import CritFPTAS.CA1V2_P16K3_ReqWordCut
import CritFPTAS.CA1V2_P16K3_ReqSeries

/-! A common geometric bound for a marked role. The first degree pays
one factor of the tube, independently of all subsequent input data. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqDark
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SCProb Predict P16 P16K SC.Words
open altAgy altAgyR2 altAgy.W2
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 540000
set_option maxRecDepth 4096

variable {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε)
local notation "s₀" => (D0.small hd ε)
local notation "σ₀" => (D0.small hd ε / 65536)
local notation "ν₀" => (D0.tube hd ε h)
local notation "p₀" => (ReqWord.pref hd ε σ₀)
local notation "d₀" => (ReqWord.degree hd ε h σ₀)
local notation "l₀" => (optLRate hd ε)
local notation "u₀" => (Real.exp (-3*s₀))

def grades {t : ℕ} (I : Part d t) := (I.recd.base.kDeg,I.recd.base.lCont,I.recd.base.Gst)

include h in
theorem pref_nn : 0 ≤ p₀ :=
  (mul_nonneg (Nat.cast_nonneg _) (optPref_pos hd ε h).le).trans
    (ReqWord.pref_le hd ε h (D0.tube_le_fine hd ε h))

theorem degree_nn : 0 ≤ d₀ :=
  (mul_nonneg (mul_nonneg (linkBase_nonneg hd ε h zero_le_one)
    (zero_le_one.trans (ReqStop.prefixRate_one hd ε h (D0.Link.alpha hd ε h))))
      (sq_nonneg _)).trans (ReqWord.degree_le hd ε h (D0.tube_le_fine hd ε h))

def gradesPrice := p₀ * (2 * d₀ * ((1 - l₀)⁻¹ * (1 - u₀)⁻¹))

theorem gradesPrice_nn : 0 ≤ gradesPrice hd ε h := by
  have hl := sub_pos.mpr (optLRate_lt_one hd ε h)
  have hu : 0 < 1 - u₀ := sub_pos.mpr (Real.exp_lt_one_iff.mpr
    (mul_neg_of_neg_of_pos (by norm_num) (D0.small_pos hd h)))
  exact mul_nonneg (pref_nn hd ε h)
    (mul_nonneg (mul_nonneg (by norm_num) (degree_nn hd ε h))
      (mul_nonneg (inv_nonneg.mpr hl.le) (inv_nonneg.mpr hu.le)))

private theorem positive_series {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1/2) (s : Finset ℕ) :
    ∑ k ∈ s, (if 1 ≤ k then r^k else 0) ≤ 2*r := by
  let X := s.filter (1 ≤ ·)
  rw [← sum_filter]
  have hi : Set.InjOn (fun n : ℕ => n - 1) (X : Set ℕ) := by
    intro n hn m hm e
    have h₁ : 1 ≤ n := (mem_filter.mp hn).2
    have h₂ : 1 ≤ m := (mem_filter.mp hm).2
    dsimp only at e
    omega
  have hu := ReqSeries.geo_sum hr (by linarith) (X.image fun n => n - 1)
  rw [sum_image hi] at hu
  have h₂ : (1 - r)⁻¹ ≤ 2 := (inv_le_iff_one_le_mul₀ (by linarith : 0 < 1 - r)).mpr (by linarith)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hu.trans h₂) hr)
  rw [sum_mul]
  refine le_of_eq (sum_congr rfl fun k hk => ?_)
  rw [← pow_succ,Nat.sub_add_cancel (mem_filter.mp hk).2]

theorem grades_sum {X : Type*} (S : Finset X) (grade : X → ℕ × ℕ × ℕ) (W : X → ℝ)
    (ht : ν₀ * d₀ ≤ 1/2) {K : ℝ} (hK : 0 ≤ K)
    (hb : ∀ n ∈ S.image grade, 1 ≤ n.1 ∧
      ∑ γ ∈ S.filter (fun γ => grade γ = n), W γ ≤
        K * (p₀ * (ν₀ * d₀)^n.1 * l₀^n.2.1 * Real.exp (-3*s₀*n.2.2))) :
    ∑ γ ∈ S, W γ ≤ K * (gradesPrice hd ε h * ν₀) := by
  have ht₀ := mul_nonneg (D0.tube_pos hd ε h).le (degree_nn hd ε h)
  have hu : u₀ < 1 := Real.exp_lt_one_iff.mpr
    (mul_neg_of_neg_of_pos (by norm_num) (D0.small_pos hd h))
  have hL := (optLRate_pos hd ε).le
  have hU := (Real.exp_pos (-3*s₀)).le
  have hh := ReqSeries.pair_sum (f := fun k : ℕ => if 1 ≤ k then (ν₀*d₀)^k else 0)
    (g := fun i : ℕ × ℕ => l₀^i.1 * u₀^i.2)
    (fun i => ite_nonneg (pow_nonneg ht₀ _) le_rfl)
    (fun i => mul_nonneg (pow_nonneg hL _) (pow_nonneg hU _))
    (positive_series ht₀ ht)
    (ReqSeries.pair_sum (f := fun n : ℕ => l₀^n) (g := fun n : ℕ => u₀^n)
      (fun _ => pow_nonneg hL _) (fun _ => pow_nonneg hU _)
      (ReqSeries.geo_sum hL (optLRate_lt_one hd ε h))
      (ReqSeries.geo_sum hU hu)) (S.image grade)
  rw [← sum_fiberwise_of_maps_to (s := S) (t := S.image grade) (g := grade)
    (fun _ hy => mem_image_of_mem _ hy) W]
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hh (mul_nonneg hK (pref_nn hd ε h))).trans_eq ?_)
  · rw [mul_sum]
    refine sum_le_sum fun n hn => (hb n hn).2.trans_eq ?_
    rw [if_pos (hb n hn).1,← Real.exp_nat_mul,mul_comm (n.2.2:ℝ)]
    ring
  · unfold gradesPrice
    ring

/-- The degree restriction is set before the quadrature and all input data. -/
def gradesCap := (2 * (1 + d₀))⁻¹

theorem gradesCap_pos : 0 < gradesCap hd ε h :=
  inv_pos.mpr (mul_pos (by norm_num) (add_pos_of_pos_of_nonneg zero_lt_one (degree_nn hd ε h)))

theorem gradesCap_le (ht : ν₀ ≤ gradesCap hd ε h) :
    ν₀ * d₀ ≤ 1 / 2 := by
  have hd' : 0 < 2 * (1 + d₀) :=
    mul_pos (by norm_num) (add_pos_of_pos_of_nonneg zero_lt_one (degree_nn hd ε h))
  have hu : ν₀ * (2 * (1 + d₀)) ≤ 1 := (mul_le_mul_of_nonneg_right ht hd'.le).trans_eq (inv_mul_cancel₀ hd'.ne')
  linarith only [hu,D0.tube_pos hd ε h]
end CritFPTAS.CA1V2J.P16.P16K3.ReqDark
end
