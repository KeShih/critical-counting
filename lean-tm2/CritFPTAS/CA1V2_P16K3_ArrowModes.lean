import CritFPTAS.CA1V2_P16K3_ArrowTimePrice
import CritFPTAS.CA1V2_P16_alt_named_Kernel

/-! Combining profile estimates and summing the position of the cycle entry.
The square integral is taken after adding all profile contributions. -/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.Arrow
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 altAgy altAgy.W2
open P16K P16K.P3acx P16K2Skeptic.DartCX ArrowForest
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4096

theorem combine_sq {β J : Type*} [Fintype J] (S : Finset β) (X : β → J → ℝ)
    (c : β → ℝ) {Z : ℝ} (hZ : 0 ≤ Z) (hc : ∀ b ∈ S, 0 ≤ c b)
    (hX : ∀ b ∈ S, ∑ j, X b j ^ 2 ≤ (c b)^2 * Z) :
    ∑ j, (∑ b ∈ S, X b j)^2 ≤ (∑ b ∈ S, c b)^2 * Z := by
  have hpair (b : β) (hb : b ∈ S) (a : β) (ha : a ∈ S) :
      ∑ j, X b j * X a j ≤ c b * c a * Z := by
    refine le_of_sq_le_sq ?_ (mul_nonneg (mul_nonneg (hc _ hb) (hc _ ha)) hZ)
    refine (sum_mul_sq_le_sq_mul_sq univ (X b) (X a)).trans ?_
    refine (mul_le_mul (hX b hb) (hX a ha) (sum_nonneg fun _ _ => sq_nonneg _)
      (mul_nonneg (sq_nonneg _) hZ)).trans_eq ?_
    ring
  calc
    _ = ∑ b ∈ S, ∑ a ∈ S, ∑ j, X b j * X a j := by
      simp only [sq,sum_mul,mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun b _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _
    _ ≤ ∑ b ∈ S, ∑ a ∈ S, c b * c a * Z :=
      sum_le_sum fun b hb => sum_le_sum fun a ha => hpair b hb a ha
    _ = _ := by simp only [sq,← sum_mul,← mul_sum]

theorem modes_sq {α β J : Type*} [DecidableEq β] [Fintype J]
    (S : J → Finset α) (f : α → ℝ) (mode : α → β) (M : Finset β) (c : β → ℝ)
    {Z C : ℝ} (hZ : 0 ≤ Z)
    (hcover : ∀ j, ∀ u ∈ S j, mode u ∈ M)
    (hc : ∀ b ∈ M, 0 ≤ c b) (hC : ∑ b ∈ M, c b ≤ C)
    (hX : ∀ b ∈ M, ∑ j, (∑ u ∈ (S j).filter (fun u => mode u = b), f u)^2 ≤ (c b)^2 * Z) :
    ∑ j, (∑ u ∈ S j, f u)^2 ≤ C^2 * Z := by
  have h (j) := sum_fiberwise_of_maps_to (g := mode) (hcover j) f
  simp_rw [← h]
  exact (combine_sq M _ c hZ hc hX).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sum_nonneg hc) hC 2) hZ)

/-- The occurrence set of modes can satisfy arbitrary joint constraints.
Only the one-coordinate menu sums enter the bound. -/
theorem profiles_sq {α β ι J : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq β]
    [Fintype J] (S : J → Finset α) (f : α → ℝ) (mode : α → ι → β)
    (M : ι → Finset β) (c : ι → β → ℝ) {Z ρ : ℝ} (hZ : 0 ≤ Z)
    (hcover : ∀ j, ∀ u ∈ S j, ∀ i, mode u i ∈ M i)
    (hc : ∀ i, ∀ b ∈ M i, 0 ≤ c i b) (hρ : ∀ i, ∑ b ∈ M i, c i b ≤ ρ)
    (hX : ∀ b ∈ Fintype.piFinset M,
      ∑ j, (∑ u ∈ (S j).filter (fun u => mode u = b), f u)^2 ≤ (∏ i, c i (b i))^2 * Z) :
    ∑ j, (∑ u ∈ S j, f u)^2 ≤ (ρ ^ Fintype.card ι)^2 * Z := by
  refine modes_sq S f mode (Fintype.piFinset M) (fun b => ∏ i, c i (b i)) hZ
    (fun j u hu => Fintype.mem_piFinset.mpr (hcover j u hu)) ?_ ?_ hX
  · exact fun b hb => prod_nonneg fun i _ => hc i _ (Fintype.mem_piFinset.mp hb i)
  · rw [← prod_univ_sum M c]
    have h := prod_le_prod₀ (s := univ) (fun i _ => sum_nonneg (hc i)) (fun i _ => hρ i)
    simpa only [prod_const,card_univ] using h

variable {d t : ℕ} (hd : 2 ≤ d) (ε : ℝ)
  (D : Finset (CanonPart d t)) (G : Finset (Finset (CanonPart d t)))
  (b : CanonPart d t → ℝ) (η : ℝ)

/-- There are k+1 choices for the return index on a spine of length k+1. -/
theorem pivotSum_sq {ρ Z : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) (hZ : 0 ≤ Z)
    (hkr : ∀ k ∈ range D.card, ∀ r : Fin (k+1),
      ∑ j : Fin t, (∑ u ∈ menu D (pivotAt j) (Spine G) k r,
        Real.exp (η * (timeRadius hd ε (u 0) : ℝ)) * ∏ l, b (u l)) ^ 2 ≤ (ρ^(k+1))^2 * Z) :
    ∑ j, (pivotSum hd ε D G b η j)^2 ≤ (ρ / (1-ρ)^2)^2 * Z := by
  let Y := fun (k : ℕ) (r : Fin (k+1)) (j : Fin t) =>
    ∑ u ∈ menu D (pivotAt j) (Spine G) k r,
      Real.exp (η * (timeRadius hd ε (u 0) : ℝ)) * ∏ l, b (u l)
  have hk (k : ℕ) (hk : k ∈ range D.card) :
      ∑ j, (∑ r, Y k r j)^2 ≤ (((k : ℝ)+1) * ρ^(k+1))^2 * Z := by
    have hh := combine_sq univ (Y k) (fun _ => ρ^(k+1)) hZ (fun _ _ => pow_nonneg hρ _)
      (fun r _ => hkr k hk r)
    simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] using hh
  have hC : ∑ k ∈ range D.card, ((k : ℝ)+1) * ρ^(k+1) ≤ ρ / (1-ρ)^2 := by
    simp_rw [pow_succ,← mul_assoc]
    rw [← sum_mul]
    exact (mul_le_mul_of_nonneg_right (altNamed.sum_succ_pow_le hρ hρ1 D.card) hρ).trans_eq
      (by ring)
  refine (combine_sq (range D.card) (fun k j => ∑ r, Y k r j)
    (fun k => ((k : ℝ)+1) * ρ^(k+1)) hZ (fun _ _ => by positivity) hk).trans ?_
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (sum_nonneg fun _ _ => by positivity) hC 2) hZ

end CritFPTAS.CA1V2J.P16.P16K3.Arrow
