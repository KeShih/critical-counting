import CritFPTAS.CA1V2_P16K3_ReqArmGeometry
import CritFPTAS.CA1V2_P16K3_ReqRoleFirst
import CritFPTAS.CA1V2_P16K3_ReqRoleTree
import CritFPTAS.CA1V2_P16K3_ReqDarkScalarRoot

/-! Sum the cost of a scalar arm over realized coupon words. Its degree,
continuation and gap are the grades of the selected home. All later
positions use the usual tree fee, with their full geometric decay. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqDark
open Finset ReqRole ReqRole.Mode ReqRole.Fibre
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 4096

abbrev ScalarPath := Σ k : ℕ, Σ _r : Fin (k+1), Fin (k+1) → Coupon

def headFactor (P : ReqSeries.Rates) (ν D f : ℝ) (M : Mode) : ℝ :=
  (Real.exp (3*P.s) * Real.exp (-((16*P.s - 4*P.σ) * M.slotCode.2.2))) *
    (f * (ν*D)^rootK M * (P.θ * Real.exp (2*P.s))^rootL M * Real.exp (-3*P.s*rootG M))

def tailFactor {k : ℕ} (P : ReqSeries.Rates) (ν B : ℝ)
    (C : Fin (k+1) → Coupon) : ℝ :=
  ∏ i ∈ univ.erase 0, (C i).M.treeFee P ν B

def scalarFactor {k : ℕ} (P : ReqSeries.Rates) (ν D f B : ℝ)
    (C : Fin (k+1) → Coupon) : ℝ :=
  headFactor P ν D f (C 0).M * tailFactor P ν B C

def pathPrice {k : ℕ} (d : ℕ) (P : ReqSeries.Rates) (ν D f B Z c K : ℝ)
    (C : Fin (k+1) → Coupon) : ℝ :=
  Real.exp (-(c/4 * (C 0).M.m)) * rootFee d (scalarFactor P ν D f B C) *
    (Z * Real.exp (-(3*P.s*(C 0).M.m)) * pinRate P.β K C)

def startPrice (d : ℕ) (P : ReqSeries.Rates) (g : ℕ) (f Z K : ℝ) :=
  Real.exp (3*P.s + 24*P.σ*g) * f * D0.Time.extPrice d * Z * K

variable {P : ReqSeries.Rates} {d t k g : ℕ} {ν D f B Z c K W : ℝ}
    {M : Mode} {C : Fin (k+1) → Coupon}

theorem headFactor_nn (hp : ReqSeries.Ready P) (hn : 0 ≤ ν)
    (hd : 0 ≤ D) (hf : 0 ≤ f) (M : Mode) : 0 ≤ headFactor P ν D f M := by
  have ht := hp.hθ
  unfold headFactor
  positivity

theorem tailFactor_nn (hp : ReqSeries.Ready P) (hn : 0 ≤ ν)
    (hb : 0 ≤ B) (C : Fin (k+1) → Coupon) : 0 ≤ tailFactor P ν B C :=
  prod_nonneg fun _ _ => Mode.treeFee_nn hp hn hb _

theorem scalarFactor_nn (hp : ReqSeries.Ready P) (hn : 0 ≤ ν)
    (hd : 0 ≤ D) (hf : 0 ≤ f) (hb : 0 ≤ B) (C : Fin (k+1) → Coupon) :
    0 ≤ scalarFactor P ν D f B C :=
  mul_nonneg (headFactor_nn hp hn hd hf _) (tailFactor_nn hp hn hb C)

theorem headFactor_le (hp : ReqSeries.Ready P) (hn : 0 ≤ ν)
    (hs : 64 * P.σ ≤ P.s) (hd : 0 ≤ D) (hD : D ≤ P.D)
    (hf : 0 ≤ f) (hc : 0 ≤ c)
    (hg : M.slotCode.2.1 ≤ g + 2 * M.slotCode.2.2)
    (he : M.code = ReqSeries.primary (rootK M) (rootL M) (rootG M)
      M.m M.slotCode.2.1 M.slotCode.2.2) :
    Real.exp (-(c/4 * M.m)) * headFactor P ν D f M * Real.exp (-(3*P.s*M.m)) ≤
      (Real.exp (3*P.s + 24*P.σ*g) * Real.sqrt ν *
        ReqSeries.price (Coupon.firstRate P) ν M.code) * f := by
  have hb := Coupon.first_fee hp hn hs (rootK M) (rootL M) (rootG M)
    M.m M.slotCode.2.1 M.slotCode.2.2 g (rootK_pos M) hg
  rw [← he] at hb
  have h0 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (show 0 ≤ c/4 * M.m by positivity))
  have h1 := (Real.one_le_exp_iff.mpr
    (show 0 ≤ 16*P.σ*((M.m:ℝ) + M.slotCode.2.1 + M.slotCode.2.2) by
      have := hp.hσ; positivity))
  have h2 := Real.one_le_exp_iff.mpr (show 0 ≤ P.σ * (ReqSeries.X P M.code:ℝ) by
    have := hp.hσ; positivity)
  have h3 := pow_le_pow_left₀ (mul_nonneg hn hd)
    (mul_le_mul_of_nonneg_left hD hn) (rootK M)
  have ht := hp.hθ
  have hp' := hp.hD
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hb hf)
  have hu := mul_le_mul (h0.trans h1) h3 (pow_nonneg (mul_nonneg hn hd) _)
    (Real.exp_pos _).le
  have hu' := mul_le_mul hu h2 zero_le_one (by positivity)
  have hz := mul_le_mul_of_nonneg_right hu'
    (show 0 ≤ Real.exp (-(3*P.s*M.m)) *
      (Real.exp (3*P.s) * Real.exp (-((16*P.s-4*P.σ)*M.slotCode.2.2))) *
      f * (P.θ * Real.exp (2*P.s))^rootL M * Real.exp (-3*P.s*rootG M) by positivity)
  unfold headFactor
  convert hz using 1 <;> ring

theorem tailFactor_le (hp : ReqSeries.Ready P) (hn : 0 ≤ ν) (hb : 0 ≤ B)
    (hK : 0 ≤ K) (hW : K ≤ W) (C : Fin (k+1) → Coupon) :
    tailFactor P ν B C * pinRate P.β K C ≤
      K * ((B * W)^k * ∏ i : Fin k, ReqSeries.price P ν (C i.succ).M.code) := by
  let M := fun i : Fin k => (C i.succ).M
  let Y : ℝ := ∑ i, ((M i).m:ℝ)
  have hy : 0 ≤ Y := sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hsum : (∑ i, ((C i).M.m:ℝ)) - ((C 0).M.m:ℝ) = Y := by
    rw [Fin.sum_univ_succ,add_sub_cancel_left]
  have ht : tailFactor P ν B C = ∏ i, (M i).treeFee P ν B := by
    have he : univ.erase (0:Fin (k+1)) = (univ : Finset (Fin k)).image Fin.succ := by
      ext i
      cases i using Fin.cases with
      | zero => simp
      | succ i => simp
    unfold tailFactor
    rw [he,prod_image (Fin.succ_injective k).injOn]
  have hA : pinRate P.β K C ≤ K * (W^k * Real.exp (-(63 * P.β) * Y)) := by
    unfold pinRate
    rw [hsum,pow_succ',mul_assoc]
    refine mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_left₀ hK hW k)
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ?_ hy))
      (Real.exp_pos _).le (pow_nonneg (hK.trans hW) _)) hK
    linarith only [hp.hβ]
  refine (mul_le_mul_of_nonneg_left hA (tailFactor_nn hp hn hb C)).trans_eq ?_
  rw [ht,mul_left_comm]
  have h := Mode.treeFee_product P ν B W M
  rw [Fintype.card_fin,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin] at h
  exact congrArg (K * ·) h

theorem pathPrice_le (hp : ReqSeries.Ready P) (hn : 0 ≤ ν)
    (hs : 64 * P.σ ≤ P.s) (hd : 0 ≤ D) (hD : D ≤ P.D)
    (hf : 0 ≤ f) (hc : 0 ≤ c) (hb : 0 ≤ B) (hz : 0 ≤ Z)
    (hK : 0 ≤ K) (hW : K ≤ W) (d : ℕ)
    (hg : (C 0).M.slotCode.2.1 ≤ g + 2 * (C 0).M.slotCode.2.2)
    (he : (C 0).M.code = ReqSeries.primary (rootK (C 0).M) (rootL (C 0).M) (rootG (C 0).M)
      (C 0).M.m (C 0).M.slotCode.2.1 (C 0).M.slotCode.2.2) :
    pathPrice d P ν D f B Z c K C ≤
      (startPrice d P g f Z K * Real.sqrt ν * ReqSeries.price (Coupon.firstRate P) ν (C 0).M.code) *
        ((B * W)^k * ∏ i : Fin k, ReqSeries.price P ν (C i.succ).M.code) := by
  have h₁ := headFactor_le hp hn hs hd hD hf hc hg he
  have h₂ := tailFactor_le hp hn hb hK hW C
  have h₃ := mul_le_mul_of_nonneg_right (mul_le_mul h₁ h₂
    (mul_nonneg (tailFactor_nn hp hn hb C) (pinRate_nn _ hK C))
    (mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _))
      (ReqSeries.price_nn (Coupon.first_ready hp hs) hn _)) hf))
      (mul_nonneg (show 0 ≤ D0.Time.extPrice d by unfold D0.Time.extPrice; positivity) hz)
  unfold pathPrice rootFee scalarFactor startPrice
  refine le_trans (le_of_eq ?_) (h₃.trans_eq ?_) <;> ring

def startValid (g : ℕ) (M : Mode) : Prop :=
  M.slotCode.2.1 ≤ g + 2 * M.slotCode.2.2 ∧
  M.code = ReqSeries.primary (rootK M) (rootL M) (rootG M) M.m M.slotCode.2.1 M.slotCode.2.2

theorem scalar_paths (hp : ReqSeries.Ready P) (hn : 0 ≤ ν)
    (hs : 64 * P.σ ≤ P.s) (hd : 0 ≤ D) (hD : D ≤ P.D)
    (hf : 0 ≤ f) (hc : 0 ≤ c) (hb : 0 ≤ B) (hz : 0 ≤ Z)
    (hK : 0 ≤ K) (hW : K ≤ W) (d : ℕ)
    (hr : ν * ReqSeries.Dstar P ≤ 1/2)
    (hy : Coupon.factor * (B * W) * ReqSeries.U P * Real.sqrt ν ≤ 1/2)
    (I : Finset ScalarPath)
    (hv : ∀ i ∈ I, ∀ j, (i.2.2 j).Valid P)
    (ha : ∀ i ∈ I, startValid g (i.2.2 0).M) :
    ∑ i ∈ I, pathPrice d P ν D f B Z c K i.2.2 ≤
      4 * (Coupon.factor * startPrice d P g f Z K * ReqSeries.U (Coupon.firstRate P)) * ν := by
  let T := I.image Sigma.fst
  let A (n : ℕ) (r : Fin (n+1)) :=
    I.preimage (fun C : Fin (n+1) → Coupon => (⟨n,r,C⟩ : ScalarPath)) (by
      intro u _ v _ he
      simpa using he)
  have hA (n : ℕ) (r : Fin (n+1)) (C : Fin (n+1) → Coupon) :
      C ∈ A n r ↔ (⟨n,r,C⟩ : ScalarPath) ∈ I :=
    Finset.mem_preimage (f := fun C : Fin (n+1) → Coupon => (⟨n,r,C⟩ : ScalarPath))
  have hI : I = T.sigma (fun n => univ.sigma (A n)) := by
    ext i
    obtain ⟨n,r,C⟩ := i
    simp only [mem_sigma,mem_univ,true_and]
    exact ⟨fun hi => ⟨mem_image_of_mem _ hi,(hA n r C).mpr hi⟩,fun h => (hA n r C).mp h.2⟩
  let b (n : ℕ) (r : Fin (n+1)) := ∑ C ∈ A n r, pathPrice d P ν D f B Z c K C
  have hsum : ∑ i ∈ I, pathPrice d P ν D f B Z c K i.2.2 = ∑ n ∈ T, ∑ r, b n r := by
    rw [hI,sum_sigma]
    exact sum_congr rfl fun _ _ => sum_sigma _ _ _
  rw [hsum]
  have hz' : 0 ≤ startPrice d P g f Z K := by
    unfold startPrice D0.Time.extPrice
    positivity
  have hbw := mul_nonneg hb (hK.trans hW)
  have hy' : 0 ≤ Coupon.factor * (B * W) * ReqSeries.U P * Real.sqrt ν :=
    mul_nonneg (mul_nonneg (mul_nonneg (by unfold Coupon.factor; norm_num) hbw)
      (ReqSeries.U_pos hp).le) (Real.sqrt_nonneg _)
  refine Coupon.first_paths hp hn hs hy' hy _ hz' T b ?_
  intro n _ r
  have hm (C) (hC : C ∈ A n r) : (⟨n,r,C⟩ : ScalarPath) ∈ I :=
    (hA n r C).mp hC
  refine le_trans ?_ (Coupon.first_tails hp hn hr hs (A n r)
    (fun C hC => hv _ (hm C hC)) _ _ hbw hz')
  refine sum_le_sum fun C hC => ?_
  exact pathPrice_le (C := C) (g := g) hp hn hs hd hD hf hc hb hz hK hW d
    (ha _ (hm C hC)).1 (ha _ (hm C hC)).2

end CritFPTAS.CA1V2J.P16.P16K3.ReqDark
end

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqDark
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 ReqRole ReqRole.Fibre
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 4096

variable {d m k : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d) (w : Word d x.t)
    (η : D6.Sample (plan hd Q ε h) p x)
    {U : Finset (D4.Inc d)} {C : Fin (k+1) → Mode.Coupon}
    {P : ReqSeries.Rates} {ν D f B : ℝ}
local notation "M₀" => (Mode.Coupon.M (C 0))

/-- Combine the fixed-home degree sum with the complete fibre of the selected
row. Other represented rows with the same arm can only enlarge the price. -/
theorem scalar_term (A : Finset (Fin (k+1) → ↥U))
    (hp : ReqSeries.Ready P) (hn : 0 ≤ ν)
    (hd' : 0 ≤ D) (hf : 0 ≤ f) (hb : 0 ≤ B)
    {q : D4.Inc d} {X Y : ℝ} (hx : 0 ≤ X) (hr : q.1.rho = (M₀).slotCode.2.2)
    (hy : Y ≤ X * ((Real.exp (3*P.s) * Real.exp (-((16*P.s-4*P.σ)*q.1.rho)) *
      (tailFactor P ν B C *
        ∑ ℓ ∈ A.filter (fun ℓ => (ℓ 0).val = q), tailCost hd Q ε h p x w η ℓ)) *
      (f * (ν * D)^rootK M₀ * (P.θ * Real.exp (2*P.s))^rootL M₀ * Real.exp (-3*P.s*rootG M₀)))) :
    Y ≤ X * ∑ z ∈ (A.image (fun ℓ => ℓ 0)).filter (fun z => rootKey z = (q.1.pos,D4.mainLeg q.1)),
      scalarFactor P ν D f B C * tailSum hd Q ε h p x w η A z := by
  refine hy.trans (mul_le_mul_of_nonneg_left ?_ hx)
  refine le_trans ?_ (root_sum hd Q ε h p x w η A (q := q) _
    (scalarFactor_nn hp hn hd' hf hb C))
  rw [hr]
  unfold scalarFactor headFactor
  exact le_of_eq (by ring)

end CritFPTAS.CA1V2J.P16.P16K3.ReqDark
end
