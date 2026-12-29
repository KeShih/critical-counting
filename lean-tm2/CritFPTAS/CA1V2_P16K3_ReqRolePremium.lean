import CritFPTAS.CA1V2_P16K3_ReqRole
import CritFPTAS.CA1V2_P16K3_ReqRep
import CritFPTAS.CA1V2_P16K3_W2Dom
import CritFPTAS.CA1V2_P16_alt_agy_OptShort

/-! Allocate marks, signatures, the cost per node, and the full dart
footprint before separating the roles of each real part. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqRole
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 altAgy altAgy.W2
open P16K2Skeptic.DartCX
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 4096

variable {d m t : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
  (η : D6.Sample (plan hd Q ε h) p x) (hx : OK (plan hd Q ε h).K ε p x) (hw : x.P.live w)
local notation "L₀" => (plan hd Q ε h)
local notation "G₀" => (ReqSelf.goodSelf hd Q ε h p x w η)
local notation "Γ₀" => (CanonComp d x.t)
local notation "U₀" => (CanonPart d x.t)
local notation "z₀" => (ReqSelf.stamp hd Q ε h p x w η)
local notation "r₀" => (altCore.cperm hd ε h)
local notation "B₀" => (max (4 : ℝ) r₀)

include hx hw in
theorem marks_degree {γ : Γ₀} (hγ : G₀ γ) :
    (compSig x w γ).card + (compMarks x w γ).card ≤
      ∑ u ∈ γ.image Prod.fst, degTotal u.core.intrinsic := by
  obtain ⟨j,hj,_⟩ := ReqSelf.rep hd Q ε h p x w η hx hw hγ
  rw [ReqRep.sig_eq hd Q ε h p x w hx j γ hj,ReqRep.marks_eq hd Q ε h p x w hx j γ hj]
  refine (Copies.marked_degree hd Q ε h p x w hx (x.P.sdl_bareLive_of_live w hw) j.1).trans ?_
  let c := (D8.placements L₀ p x w).get j.1
  have hn : (c.map (canonPart L₀ p)).Nodup := by
    have hp := placed_canon_pairwise_lt hd Q ε h p x w hx (P16K.P1.ePl hd Q ε h p x w hx j.1)
    rw [P16K.P1.ePl_spec] at hp
    exact hp.imp fun {_ _} hlt he => (Nat.ne_of_lt hlt)
      (congrArg (fun u : CanonPart d x.t => u.core.recd.base.first) he)
  have he : ∑ u ∈ γ.image Prod.fst, degTotal u.core.intrinsic = degTotal (D8.uGrade c) := by
    rw [← hj,List.sum_toFinset _ hn,degTotal_uGrade_eq_sum,List.map_map]
    rfl
  rw [he]
  unfold degTotal
  dsimp only [c]
  omega

def stampFee (u : CanonPart d t) : ℝ := Real.exp 1 * B₀ ^ degTotal u.core.intrinsic

theorem stampFee_one (u : CanonPart d t) : 1 ≤ stampFee hd ε h u := by
  have hb : 1 ≤ B₀ := le_trans (by norm_num : (1:ℝ) ≤ 4) (le_max_left ..)
  exact one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by norm_num)) (one_le_pow₀ hb)

include hx hw in
theorem marks_fee {γ : Γ₀} (hγ : G₀ γ) :
    Real.exp γ.card * (r₀ ^ (compSig x w γ).card * 4 ^ (compMarks x w γ).card) ≤
      ∏ u ∈ γ.image Prod.fst, stampFee hd ε h u := by
  have hc : γ.card = (γ.image Prod.fst).card := by
    conv_lhs => rw [ReqSelf.stamp_eq hd Q ε h p x w η hγ]
    exact card_image_of_injective _ (fun _ _ he => congrArg Prod.fst he)
  simp only [stampFee,prod_mul_distrib,← Real.exp_sum,Finset.sum_const,nsmul_eq_mul,mul_one,
    prod_pow_eq_pow_sum,hc]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  have hb : 1 ≤ B₀ := le_trans (by norm_num : (1:ℝ) ≤ 4) (le_max_left ..)
  refine le_trans ?_ (pow_le_pow_right₀ hb (marks_degree hd Q ε h p x w η hx hw hγ))
  rw [pow_add]
  exact mul_le_mul (pow_le_pow_left₀ (altCore.cperm_pos hd ε h).le (le_max_right ..) _)
    (pow_le_pow_left₀ (by norm_num) (le_max_left ..) _) (by positivity)
    (pow_nonneg (by linarith) _)

variable (W : CanonPart d x.t → ℝ) (E : P7.Entry d → CanonPart d x.t → ℝ)
  (b : CanonPart d x.t → ℝ) (c : Atom d x.t → ℝ)
  (hW : ∀ u, 0 ≤ W u) (hE : ∀ e u, 0 ≤ E e u)
  (hb : ∀ u, 0 ≤ b u) (hc : ∀ z, 0 ≤ c z)

include hx hw hW hE hb hc in
theorem cover_price {γ : Γ₀} (hγ : G₀ γ)
    (hreal : ∀ u ∈ γ.image Prod.fst, W u ≠ 0 →
      stampFee hd ε h u * b u * nodeWeight W E (z₀ u) ≤ ∏ z ∈ atoms u, c z)
    {R T : ℝ} (hR : 0 ≤ R) (hr : R ≤ ∏ u ∈ γ.image Prod.fst, stampFee hd ε h u)
    (ht : T ≤ ∏ u ∈ γ.image Prod.fst, b u) :
    R * (T * compWeight W E γ) ≤ ∏ z ∈ encode γ, c z := by
  have he : compWeight W E γ = ∏ u ∈ γ.image Prod.fst, nodeWeight W E (z₀ u) := by
    unfold compWeight
    conv_lhs => rw [ReqSelf.stamp_eq hd Q ε h p x w η hγ]
    rw [prod_image (fun i _ j _ he => congrArg Prod.fst he)]
  rw [he,prod_eq hd Q ε h x w η hx hw hγ c,← mul_assoc]
  have hn (u : CanonPart d x.t) := nodeWeight_nonneg hW hE (z₀ u)
  refine le_trans (mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left ht hR).trans (mul_le_mul_of_nonneg_right hr
      (prod_nonneg fun u _ => hb u))) (prod_nonneg fun u _ => hn u)) ?_
  rw [← prod_mul_distrib,← prod_mul_distrib]
  refine prod_le_prod₀ (fun u _ => mul_nonneg (mul_nonneg
    (zero_le_one.trans (stampFee_one hd ε h u)) (hb u)) (hn u)) ?_
  intro u hu
  by_cases hz : W u = 0
  · have hzero : nodeWeight W E (z₀ u) = 0 := by
      simp only [nodeWeight,ReqSelf.stamp,hz,zero_mul]
    rw [hzero,mul_zero]
    exact prod_nonneg (fun z _ => hc z)
  · exact hreal u hu hz

end CritFPTAS.CA1V2J.P16.P16K3.ReqRole
end
