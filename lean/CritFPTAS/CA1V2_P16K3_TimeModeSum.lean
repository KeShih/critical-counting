import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Six independent geometric series for the prices of time modes.
The two polynomial multiplicities use the negative binomial series. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.TimeMode
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1100000

private theorem moment_geom (k : ℕ) {x : ℝ} (hx : 0 ≤ x) (h : x < 1) (S : Finset ℕ) :
    ∑ n ∈ S, (1 + (n : ℝ)) ^ k * x ^ n ≤
      (k.factorial : ℝ) * (1 - x)⁻¹ ^ (k + 1) := by
  have hn : ‖x‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hx]
  have hc := hasSum_choose_mul_geometric_of_norm_lt_one k hn
  have hu : ∑ n ∈ S, ((n+k).choose k : ℝ) * x ^ n ≤ 1 / (1-x) ^ (k+1) := by
    rw [← hc.tsum_eq]
    exact hc.summable.sum_le_tsum S (fun n _ => by positivity)
  rw [inv_pow, ← one_div]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _))
  rw [Finset.mul_sum]
  refine sum_le_sum fun n _ => ?_
  rw [← mul_assoc, add_comm 1]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg hx _)
  have hm := Nat.pow_succ_le_ascFactorial (n+1) k
  rw [Nat.ascFactorial_eq_factorial_mul_choose] at hm
  exact_mod_cast hm

private theorem geom {x : ℝ} (hx : 0 ≤ x) (h : x < 1) (S : Finset ℕ) :
    ∑ n ∈ S, x ^ n ≤ (1 - x)⁻¹ := by
  simpa using moment_geom 0 hx h S

private theorem two_sums {α β : Type*} (f : α → ℝ) (g : β → ℝ)
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ j, 0 ≤ g j)
    {A B : ℝ} (hA : ∀ S : Finset α, ∑ i ∈ S, f i ≤ A)
    (hB : ∀ S : Finset β, ∑ j ∈ S, g j ≤ B) (S : Finset (α × β)) :
    ∑ u ∈ S, f u.1 * g u.2 ≤ A * B := by
  have hs : S ⊆ S.image Prod.fst ×ˢ S.image Prod.snd :=
    fun u hu => mem_product.mpr ⟨mem_image_of_mem _ hu,mem_image_of_mem _ hu⟩
  refine (sum_le_sum_of_subset_of_nonneg hs
    (fun u _ _ => mul_nonneg (hf u.1) (hg u.2))).trans ?_
  rw [sum_product]
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul]
  exact mul_le_mul (hA _) (hB _) (sum_nonneg fun i _ => hg i)
    ((sum_nonneg fun i _ => hf i).trans (hA ∅))

theorem mode_sum {α : Type*} (S : Finset α) (code : α → ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)
    (hvol : ∀ k l G m a t : ℕ,
      ((S.filter fun u => code u = (k,l,G,m,a,t)).card : ℝ) ≤
        576 * (1 + (G : ℝ)) ^ 2 * (1 + (m : ℝ)) ^ 5)
    (a b c d : ℝ) (ha : 0 ≤ a) (ha' : a < 1) (hb : 0 ≤ b) (hb' : b < 1)
    (hc : 0 ≤ c) (hc' : c < 1) (hd : 0 ≤ d) (hd' : d < 1) :
    ∑ u ∈ S, (3/4:ℝ) ^ (code u).1 * a ^ (code u).2.1 * b ^ (code u).2.2.1 *
      c ^ (code u).2.2.2.1 * c ^ (code u).2.2.2.2.1 * d ^ (code u).2.2.2.2.2 ≤
      576 * 4 * (1-a)⁻¹ * (2 * (1-b)⁻¹ ^ 3) * (120 * (1-c)⁻¹ ^ 6) * (1-c)⁻¹ * (1-d)⁻¹ := by
  let f₀ := fun k : ℕ => (3/4:ℝ) ^ k
  let f₁ := fun l : ℕ => a ^ l
  let f₂ := fun G : ℕ => (1 + (G : ℝ)) ^ 2 * b ^ G
  let f₃ := fun m : ℕ => (1 + (m : ℝ)) ^ 5 * c ^ m
  let f₄ := fun u : ℕ => c ^ u
  let f₅ := fun t : ℕ => d ^ t
  have h₀ (U : Finset ℕ) : ∑ k ∈ U, f₀ k ≤ 4 := by
    simpa only [show (1 - (3/4:ℝ))⁻¹ = 4 by norm_num] using
      geom (x := 3/4) (by norm_num) (by norm_num) U
  have h₂ (U : Finset ℕ) : ∑ G ∈ U, f₂ G ≤ 2 * (1-b)⁻¹ ^ 3 := by
    simpa only [show (Nat.factorial 2 : ℝ) = 2 by norm_num [Nat.factorial]] using
      moment_geom 2 hb hb' U
  have h₃ (U : Finset ℕ) : ∑ m ∈ U, f₃ m ≤ 120 * (1-c)⁻¹ ^ 6 := by
    simpa only [show (Nat.factorial 5 : ℝ) = 120 by norm_num [Nat.factorial]] using
      moment_geom 5 hc hc' U
  have h₄₅ := two_sums f₄ f₅ (fun _ => pow_nonneg hc _) (fun _ => pow_nonneg hd _)
    (geom hc hc') (geom hd hd')
  have h₃₅ := two_sums f₃ (fun v : ℕ × ℕ => f₄ v.1 * f₅ v.2)
    (by intro; unfold f₃; positivity) (by intro; unfold f₄ f₅; positivity) h₃ h₄₅
  have h₂₅ := two_sums f₂ (fun v : ℕ × ℕ × ℕ => f₃ v.1 * (f₄ v.2.1 * f₅ v.2.2))
    (by intro; unfold f₂; positivity) (by intro; unfold f₃ f₄ f₅; positivity) h₂ h₃₅
  have h₁₅ := two_sums f₁
    (fun v : ℕ × ℕ × ℕ × ℕ => f₂ v.1 * (f₃ v.2.1 * (f₄ v.2.2.1 * f₅ v.2.2.2)))
    (fun _ => pow_nonneg ha _) (by intro; unfold f₂ f₃ f₄ f₅; positivity)
    (geom ha ha') h₂₅
  have H := two_sums f₀ (fun v : ℕ × ℕ × ℕ × ℕ × ℕ =>
      f₁ v.1 * (f₂ v.2.1 * (f₃ v.2.2.1 * (f₄ v.2.2.2.1 * f₅ v.2.2.2.2))))
    (by intro; unfold f₀; positivity) (by intro; unfold f₁ f₂ f₃ f₄ f₅; positivity)
    h₀ h₁₅ (S.image code)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left H (by norm_num : (0:ℝ) ≤ 576)).trans_eq
    (by simp only [mul_assoc]))
  rw [← sum_fiberwise_of_maps_to (s := S) (t := S.image code) (g := code)
    (fun u hu => mem_image_of_mem code hu), Finset.mul_sum]
  refine sum_le_sum ?_
  rintro ⟨k,l,G,m,r,t⟩ _
  calc
    _ = ((S.filter fun u => code u = (k,l,G,m,r,t)).card : ℝ) *
        ((3/4:ℝ)^k * a^l * b^G * c^m * c^r * d^t) := by
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_congr rfl fun u hu => by rw [(mem_filter.mp hu).2]
    _ ≤ _ := (mul_le_mul_of_nonneg_right (hvol k l G m r t) (by positivity)).trans_eq
      (by dsimp only [f₀,f₁,f₂,f₃,f₄,f₅]; ring)

end CritFPTAS.CA1V2J.P16.P16K3.TimeMode
