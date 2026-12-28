import CritFPTAS.CA1V2_P16K3_PredSqDist

/-! For a terminal at j, the links in a stretch of total gap G all
lie within G of j. Keep one error charge as a convolution at j. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.LinkSum
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi NormCX.PredSq
set_option autoImplicit false
set_option maxHeartbeats 320000

variable {d : ℕ} (x : Instc d) (r : ℝ) (M : Fin (x.t+1) → ℝ)

def spread (j : Fin x.t) :=
  ∑ i : Fin x.t, NormCX.PredSq.kernel x r (.inl j.castSucc) i * M i.castSucc

theorem spread_ge (hr : 0 ≤ r) (hM : ∀ i, 0 ≤ M i) (j i : Fin x.t)
    {G : ℕ} (hij : i ≤ j) (hg : j.val - i.val ≤ G) :
    M i.castSucc ≤ Real.exp (r * G) * spread x r M j := by
  have hk : Real.exp (-(r * G)) ≤ NormCX.PredSq.kernel x r (.inl j.castSucc) i := by
    change _ ≤ Real.exp (-r * (↑(max (j.val - i.val) (i.val - j.val)) : ℝ))
    have hmax : max (j.val - i.val) (i.val - j.val) ≤ G := by omega
    rw [neg_mul]
    exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left (by exact_mod_cast hmax) hr))
  have hpt : Real.exp (-(r * G)) * M i.castSucc ≤ spread x r M j :=
    (mul_le_mul_of_nonneg_right hk (hM _)).trans
      (single_le_sum (fun a _ => mul_nonneg (kernel_nn x r (.inl j.castSucc) a) (hM a.castSucc))
        (mem_univ i))
  have h := mul_le_mul_of_nonneg_left hpt (Real.exp_pos (r * G)).le
  rwa [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at h

theorem spread_pos (hr : 0 ≤ r) (hM : ∀ i, 0 < M i) (j : Fin x.t) :
    0 < spread x r M j := by
  have h := spread_ge x r M hr (fun i => (hM i).le) j j (G := 0) le_rfl (by omega)
  rw [Nat.cast_zero, mul_zero, Real.exp_zero, one_mul] at h
  exact lt_of_lt_of_le (hM _) h

theorem spread_sq (hr : 0 < r) (hM : ∀ i, 0 ≤ M i) :
    (∑ j, spread x r M j ^ 2) ≤ (2 * (1 - Real.exp (-r))⁻¹) ^ 2 * ∑ i, M i ^ 2 := by
  let g : Fin x.t → altAgy.Site' x := fun j => .inl j.castSucc
  let F := fun i : altAgy.Site' x => (∑ j, NormCX.PredSq.kernel x r i j * M j.castSucc) ^ 2
  have hg : Function.Injective g := fun i j he => Fin.castSucc_injective _ (Sum.inl.inj he)
  have h := kernel_sq x hr (fun j => M j.castSucc) (fun j => hM j.castSucc)
  change ∑ j, F (g j) ≤ _
  rw [← sum_image hg.injOn]
  refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ =>
    (show 0 ≤ F i from sq_nonneg _))).trans (h.trans ?_)
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [Fin.sum_univ_castSucc (fun i => M i ^ 2)]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem spread_mul_le (hr : 0 < r) (hM : ∀ i, 0 ≤ M i) (W : Fin x.t → ℝ) :
    (∑ j, spread x r M j * W j) ≤
      ((2 * (1 - Real.exp (-r))⁻¹) ^ 2 * (∑ i, M i ^ 2) + (∑ j, W j ^ 2)) / 2 := by
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2), sum_mul]
  refine le_trans ?_ (add_le_add (spread_sq x r M hr hM) le_rfl)
  rw [← sum_add_distrib]
  exact sum_le_sum fun j _ => by nlinarith only [sq_nonneg (spread x r M j - W j)]

end CritFPTAS.CA1V2J.P16.P16K3.LinkSum
