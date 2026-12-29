import CritFPTAS.CA1V2_P16K3_ReqRoleTails
import CritFPTAS.CA1V2_P16K3_ReqArmHeader

/-! Summation with the prescribed scalar arm in the initial position.
Changing only the arm exponent preserves the validity of the coupons.
The initial role provides an extra square root of the radius. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqRole.Mode.Coupon
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {P : ReqSeries.Rates} {ν z : ℝ} {k : ℕ}

def firstRate (P : ReqSeries.Rates) : ReqSeries.Rates := {P with β := P.s / 16}

theorem first_ready (hp : ReqSeries.Ready P) (hs : 64 * P.σ ≤ P.s) :
    ReqSeries.Ready (firstRate P) := by
  refine ⟨hp.hs,hp.hσ,div_pos hp.hs (by norm_num),hp.hθ,hp.hD,hp.small,?_,hp.cont⟩
  change 4 * P.σ ≤ P.s / 16
  linarith only [hs]

theorem first_X (P : ReqSeries.Rates) (b : ReqSeries.Code) :
    ReqSeries.X (firstRate P) b = ReqSeries.X P b := by
  rcases b with ⟨_,_,_,_,_,_⟩ | ⟨_,_,_,_⟩ <;> rfl

theorem first_valid {c : Coupon} (hv : c.Valid P) : c.Valid (firstRate P) := by
  constructor
  · simpa only [Mode.Valid,first_X] using hv.mode
  · simpa only [Allowed,first_X] using hv.first
  · simpa only [Allowed,first_X] using hv.second
  · simpa only [first_X] using hv.anchor

private theorem first_degree (hp : ReqSeries.Ready P) (hν : 0 ≤ ν)
    (n l G m g r : ℕ) :
    (ν * P.D)^(n+1) * (P.θ * Real.exp (2*P.s))^l * Real.exp (-3*P.s*G) *
      Real.exp (ReqSeries.armCost (firstRate P) m g r) ≤
    Real.sqrt ν * ReqSeries.primaryPrice (firstRate P) ν (n+1) l G
      (P.K * (n+1) + l) m g r := by
  have he : (ν * P.D)^(n+1) =
      Real.sqrt ν * (Real.sqrt ν * P.D * (ν * P.D)^n) := by
    rw [pow_succ,← mul_assoc (Real.sqrt ν),← mul_assoc (Real.sqrt ν),
      Real.mul_self_sqrt hν,mul_comm]
  have hs := hp.hs
  have hD := hp.hD
  have ht := hp.hθ
  rw [ReqSeries.primary_eq, he,neg_mul 3 P.s]
  simp only [firstRate,Nat.add_sub_cancel,← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Real.exp_le_exp.mpr (le_add_of_nonneg_right (by positivity))

theorem first_fee (hp : ReqSeries.Ready P) (hν : 0 ≤ ν) (hs : 64 * P.σ ≤ P.s)
    (k l G m g r C : ℕ) (hk : 1 ≤ k) (hg : g ≤ C + 2 * r) :
    Real.exp (16 * P.σ * ((m:ℝ) + g + r)) * Real.exp (-(3 * P.s * m)) *
      (Real.exp (3*P.s) * Real.exp (-((16*P.s - 4*P.σ) * r))) *
      Real.exp (P.σ * (ReqSeries.X P (ReqSeries.primary k l G m g r) : ℝ)) *
      ((ν * P.D)^k * (P.θ * Real.exp (2*P.s))^l * Real.exp (-3*P.s*G)) ≤
    Real.exp (3*P.s + 24*P.σ*C) * Real.sqrt ν *
      ReqSeries.price (firstRate P) ν (ReqSeries.primary k l G m g r) := by
  cases k with
  | zero => omega
  | succ n =>
    have ht := hp.hθ
    have hD := hp.hD
    have ha := ReqDark.arm_header_rate hp.hσ.le hs le_rfl m g r C hg
    refine (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ha (Real.exp_pos _).le) (by positivity)).trans ?_
    let Q := firstRate P
    let b := ReqSeries.primary (n+1) l G m g r
    have hb : ReqSeries.price Q ν b =
        Real.exp (P.σ * (ReqSeries.X P b : ℝ)) *
          ReqSeries.primaryPrice Q ν (n+1) l G (P.K * (n+1) + l) m g r *
          Real.exp (-(63 * Q.β) * m) := by
      simp only [b,ReqSeries.primary,Nat.add_sub_cancel]
      rfl
    have h := mul_le_mul_of_nonneg_left (first_degree hp hν n l G m g r)
      (show 0 ≤ Real.exp (3*P.s + 24*P.σ*C) * Real.exp (P.σ * (ReqSeries.X P b : ℝ)) *
        Real.exp (-(63 * Q.β) * m) by positivity)
    rw [hb]
    convert h using 1 <;> simp only [Q,b,ReqSeries.armCost,firstRate] <;> ring

theorem first_sum (hp : ReqSeries.Ready P) (hν : 0 ≤ ν)
    (hD : ν * ReqSeries.Dstar P ≤ 1/2) (hs : 64 * P.σ ≤ P.s)
    (S : Finset Coupon) (hv : ∀ c ∈ S, c.Valid P) (B : ℝ) (hB : 0 ≤ B) :
    ∑ c ∈ S, B * Real.sqrt ν * ReqSeries.price (firstRate P) ν c.M.code ≤
      (factor * B * ReqSeries.U (firstRate P)) * ν := by
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left
    (sum (first_ready hp hs) hν hD S (fun c hc => first_valid (hv c hc)))
      (mul_nonneg hB (Real.sqrt_nonneg _))).trans_eq ?_
  rw [show ∀ a b c d : ℝ, a * b * (c * d * b) = (c * a * d) * (b*b) by
    intros; ring,Real.mul_self_sqrt hν]

/-- The first coordinate has the special scalar fee. Independence of the
coupon choices is unnecessary, including at k = 0. -/
theorem first_tails (hp : ReqSeries.Ready P) (hν : 0 ≤ ν)
    (hD : ν * ReqSeries.Dstar P ≤ 1/2) (hs : 64 * P.σ ≤ P.s)
    (S : Finset (Fin (k+1) → Coupon)) (hv : ∀ c ∈ S, ∀ i, (c i).Valid P)
    (K B : ℝ) (hK : 0 ≤ K) (hB : 0 ≤ B) :
    ∑ c ∈ S, (B * Real.sqrt ν * ReqSeries.price (firstRate P) ν (c 0).M.code) *
      (K^k * ∏ i : Fin k, ReqSeries.price P ν (c i.succ).M.code) ≤
      (factor * B * ReqSeries.U (firstRate P)) * ν *
        (factor * K * ReqSeries.U P * Real.sqrt ν)^k := by
  let F (c : Fin (k+1) → Coupon) := c 0
  let T (c : Fin (k+1) → Coupon) (i : Fin k) := c i.succ
  let A (c : Coupon) := B * Real.sqrt ν * ReqSeries.price (firstRate P) ν c.M.code
  let D (c : Fin k → Coupon) := K^k * ∏ i, ReqSeries.price P ν (c i).M.code
  let e (c : Fin (k+1) → Coupon) := (F c, T c)
  have split_inj : Function.Injective e := by
    intro c c' he
    have hh := congrArg Prod.fst he
    have ht := congrArg Prod.snd he
    funext i
    exact Fin.cases (motive := fun j => c j = c' j) hh (fun j => congrFun ht j) i
  have hF : ∀ a ∈ S.image F, a.Valid P := by
    intro a ha
    obtain ⟨c,hc,rfl⟩ := mem_image.mp ha
    exact hv _ hc 0
  have hT : ∀ a ∈ S.image T, ∀ i, (a i).Valid P := by
    intro a ha i
    obtain ⟨c,hc,rfl⟩ := mem_image.mp ha
    exact hv _ hc i.succ
  have hD' (c : Fin k → Coupon) : 0 ≤ D c :=
    mul_nonneg (pow_nonneg hK _) (prod_nonneg (fun _ _ => ReqSeries.price_nn hp hν _))
  have hA (a : Coupon) : 0 ≤ A a := mul_nonneg (mul_nonneg hB (Real.sqrt_nonneg _))
    (ReqSeries.price_nn (first_ready hp hs) hν _)
  have hsub : S.image e ⊆ (S.image F) ×ˢ (S.image T) := by
    intro u hu
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hu
    exact mem_product.mpr ⟨mem_image_of_mem F hc,mem_image_of_mem T hc⟩
  calc
    _ = ∑ u ∈ S.image e, A u.1 * D u.2 := by
      rw [sum_image (show Set.InjOn e ↑S from split_inj.injOn)]
    _ ≤ ∑ u ∈ (S.image F) ×ˢ (S.image T), A u.1 * D u.2 :=
      sum_le_sum_of_subset_of_nonneg hsub (fun u _ _ => mul_nonneg (hA _) (hD' _))
    _ = (∑ a ∈ S.image F, A a) * ∑ c ∈ S.image T, D c := by
      rw [sum_product]
      simp only [← Finset.mul_sum,← Finset.sum_mul]
    _ ≤ _ := mul_le_mul (first_sum hp hν hD hs _ hF B hB) (tails hp hν hD _ hT K hK)
      (sum_nonneg (fun c _ => hD' c)) (by
        have hu := ReqSeries.U_pos (first_ready hp hs)
        unfold factor
        positivity)

theorem first_paths (hp : ReqSeries.Ready P) (hν : 0 ≤ ν) (hs : 64 * P.σ ≤ P.s)
    (hz : 0 ≤ z) (hz' : z ≤ 1/2) (B : ℝ) (hB : 0 ≤ B)
    (S : Finset ℕ) (b : (k : ℕ) → Fin (k+1) → ℝ)
    (h : ∀ k ∈ S, ∀ i, b k i ≤ (factor * B * ReqSeries.U (firstRate P)) * ν * z^k) :
    ∑ k ∈ S, ∑ i, b k i ≤ 4 * (factor * B * ReqSeries.U (firstRate P)) * ν := by
  have ht := paths hz hz' S (fun k => ((k:ℝ)+1) * z^k) (fun _ _ => le_rfl)
  let W := (factor * B * ReqSeries.U (firstRate P)) * ν
  have hW : 0 ≤ W := by
    have hu := ReqSeries.U_pos (first_ready hp hs)
    unfold W factor
    positivity
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right ht hW).trans_eq (by unfold W; ring))
  rw [Finset.sum_mul]
  refine sum_le_sum (fun k hk => ?_)
  refine (sum_le_sum (s := univ) (fun i _ => h k hk i)).trans_eq ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  unfold W
  ring

end CritFPTAS.CA1V2J.P16.P16K3.ReqRole.Mode.Coupon
end
