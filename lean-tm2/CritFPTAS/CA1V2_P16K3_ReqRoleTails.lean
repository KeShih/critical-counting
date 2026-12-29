import CritFPTAS.CA1V2_P16K3_ReqRoleCoupon

/-! Summation over the remaining roles of a pinned ring or an ordered path.
At length k the choices can be correlated. Enlarging to the product of the
coordinate projections counts only valid coupons. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqRole.Mode.Coupon
open Finset
open scoped Classical
set_option autoImplicit false

variable {P : ReqSeries.Rates} {ν z : ℝ} {k : ℕ}

/-- A fixed initial role is excluded from the list of the remaining k roles.
The same estimate applies to all positions when the initial role also varies. -/
theorem tails (hp : ReqSeries.Ready P) (hν : 0 ≤ ν) (hD : ν * ReqSeries.Dstar P ≤ 1/2)
    (S : Finset (Fin k → Coupon)) (hv : ∀ c ∈ S, ∀ i, (c i).Valid P)
    (K : ℝ) (hK : 0 ≤ K) :
    ∑ c ∈ S, K^k * ∏ i, ReqSeries.price P ν (c i).M.code ≤
      (factor * K * ReqSeries.U P * Real.sqrt ν)^k := by
  let T (i : Fin k) := S.image fun c => c i
  let f (_ : Fin k) (c : Coupon) := ReqSeries.price P ν c.M.code
  have hT : S ⊆ Fintype.piFinset T := by
    intro c hc
    exact Fintype.mem_piFinset.mpr (fun i => mem_image_of_mem (fun a => a i) hc)
  have hprice (i : Fin k) (c : Coupon) : 0 ≤ f i c := ReqSeries.price_nn hp hν _
  have hs (i : Fin k) : ∑ c ∈ T i, f i c ≤ factor * ReqSeries.U P * Real.sqrt ν := by
    refine sum hp hν hD (T i) ?_
    intro c hc
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hc
    exact hv a ha i
  rw [← Finset.mul_sum,show factor * K * ReqSeries.U P * Real.sqrt ν =
    K * (factor * ReqSeries.U P * Real.sqrt ν) by ring,mul_pow K]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hK _)
  calc
    _ ≤ ∑ c ∈ Fintype.piFinset T, ∏ i, f i (c i) :=
      sum_le_sum_of_subset_of_nonneg hT (fun c _ _ => prod_nonneg (fun i _ => hprice i _))
    _ = ∏ i, ∑ c ∈ T i, f i c := (prod_univ_sum T f).symm
    _ ≤ ∏ _i : Fin k, factor * ReqSeries.U P * Real.sqrt ν :=
      prod_le_prod₀ (fun i _ => sum_nonneg fun c _ => hprice i c) (fun i _ => hs i)
    _ = _ := by rw [prod_const,card_univ,Fintype.card_fin]

/-- Every nontrivial ring has at least one role besides the pinned one. -/
theorem rings (hz : 0 ≤ z) (hz' : z ≤ 1/2) (S : Finset ℕ) (b : ℕ → ℝ)
    (h : ∀ k ∈ S, 1 ≤ k ∧ b k ≤ z^k) :
    ∑ k ∈ S, b k ≤ 1 := by
  have h0 : 0 ∉ S := fun hk => Nat.not_succ_le_zero 0 (h 0 hk).1
  have ht : ∑ k ∈ insert 0 S, (1/2:ℝ)^k ≤ 2 :=
    (hasSum_geometric_two.summable.sum_le_tsum _ (fun _ _ => by positivity)).trans_eq
      hasSum_geometric_two.tsum_eq
  rw [sum_insert h0,pow_zero] at ht
  refine (sum_le_sum (s := S) (fun k hk =>
    (h k hk).2.trans (pow_le_pow_left₀ hz hz' k))).trans ?_
  linarith only [ht]

/-- There are k+1 choices for the first vertex of the periodic part. -/
theorem paths (hz : 0 ≤ z) (hz' : z ≤ 1/2) (S : Finset ℕ) (b : ℕ → ℝ)
    (h : ∀ k ∈ S, b k ≤ ((k:ℝ)+1) * z^k) :
    ∑ k ∈ S, b k ≤ 4 := by
  have hn : ‖(1/2:ℝ)‖ < 1 := by norm_num [Real.norm_eq_abs]
  have hc := hasSum_choose_mul_geometric_of_norm_lt_one 1 hn
  have ht : ∑ k ∈ S, ((k+1).choose 1 : ℝ) * (1/2:ℝ)^k ≤
      1 / (1 - (1/2:ℝ)) ^ (1+1:ℕ) := by
    rw [← hc.tsum_eq]
    exact hc.summable.sum_le_tsum S (fun _ _ => by positivity)
  simp only [Nat.choose_one_right,Nat.cast_add,Nat.cast_one] at ht
  refine le_trans ?_ (ht.trans_eq (by norm_num))
  exact sum_le_sum fun k hk => (h k hk).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz hz' _) (by positivity))

/-- Sum also the initial role when it has the ordinary price. -/
theorem rooted (hz : 0 ≤ z) (hz' : z ≤ 1/2) (S : Finset ℕ)
    (b : (k : ℕ) → Fin (k+1) → ℝ)
    (h : ∀ k ∈ S, ∀ i, b k i ≤ z^(k+1)) :
    ∑ k ∈ S, ∑ i, b k i ≤ 4 * z := by
  have ht := paths hz hz' S (fun k => ((k:ℝ)+1) * z^k) (fun _ _ => le_rfl)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ht hz)
  rw [Finset.sum_mul]
  refine sum_le_sum (fun k hk => ?_)
  refine (sum_le_sum (s := univ) (fun i _ => h k hk i)).trans_eq ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,
    pow_succ,mul_assoc]

end CritFPTAS.CA1V2J.P16.P16K3.ReqRole.Mode.Coupon
end
