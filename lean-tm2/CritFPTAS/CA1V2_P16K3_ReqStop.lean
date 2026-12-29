import CritFPTAS.CA1V2_P16K3_Norm_cx
import CritFPTAS.CA1V2_P16K3_JointUnits
import CritFPTAS.CA1V2_P16K3_LinkDiscount

/-! Allocate the time discounts on a required component to its actual numerical stops.
Distinct row identifiers prevent reusing an issue time, including across parts.
All other rows, matrix tests and readers are kept at their original costs. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqStop
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SCProb Predict P16 P16K P16K2 P16K2S
open Classical altAgy altAgy.W2 P16K.P3acx SC.Words
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 4096

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
  (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
  (v : ℂ) (H : Fin (x.t+1) → ℝ)
local notation "L₀" => (plan hd Q ε h)
local notation "C₀" => (D8.placements L₀ p x w)
local notation "G₀" => (Comp hd Q ε h p x w)

def issuer (e : P7.Entry d) : Fin (x.t+1) :=
  (D6.atFin (x.t+1) e.2.1.pos).getD (Fin.last x.t)

theorem issuer_eq {e : P7.Entry d} {j : Fin x.t} (hp : e.2.1.pos = j.val) :
    issuer x e = j.castSucc := by
  rw [issuer, hp, D6.atFin, dif_pos (Nat.lt_succ_of_lt j.isLt)]
  rfl

def atIssue (e : P7.Entry d) : ℝ :=
  if NormCX.Stop.numerical e then H (issuer x e) else 0

def row (e : P7.Entry d) : ℝ :=
  Real.exp (-atIssue x H e) * ‖unitFixedRow L₀ p x w hd η e‖

local notation "R₀" => (row hd Q ε h p x w η H)

theorem row_eq (e : P7.Entry d) (he : ¬ NormCX.Stop.numerical e) :
    R₀ e = ‖unitFixedRow L₀ p x w hd η e‖ := by
  rw [row, atIssue, if_neg he, neg_zero, Real.exp_zero, one_mul]

theorem row_nn (e : P7.Entry d) : 0 ≤ R₀ e :=
  mul_nonneg (Real.exp_pos _).le (norm_nonneg _)

def rows (c : List (Part d x.t)) : ℝ :=
  ∏ o : P7.Occ x c, R₀ ((P7.ordered x c).get o)

theorem rows_nn (c : List (Part d x.t)) : 0 ≤ rows hd Q ε h p x w η H c :=
  prod_nonneg fun _ _ => row_nn ..

theorem issue_spec (hr : 1 ≤ p.R) {c : List (Part d x.t)}
    (hc : c ∈ C₀) {e : P7.Entry d} (he : e ∈ P7.ordered x c)
    (hn : NormCX.Stop.numerical e) :
    issuer x e ∈ Fibre.footprint L₀ c ∧ e.2.2.rid = (issuer x e).val * (d+5) := by
  obtain ⟨hs,g,r,ht⟩ := hn
  obtain ⟨i,hi,_⟩ := NormCX.Stop.numerical_row hd Q ε h p x w hr hc he hs ht
  have hp : e.2.1.pos = i.val := by rw [hi]; rfl
  rw [issuer_eq x hp]
  exact ⟨NormCX.Stop.pos_mem hd Q ε h p x w hr hc he hp, by rw [hi]; rfl⟩

theorem sum_issue_le (hr : 1 ≤ p.R) (hH : ∀ i, 0 ≤ H i)
    {c : List (Part d x.t)} (hc : c ∈ C₀) :
    (∑ o : P7.Occ x c, atIssue x H ((P7.ordered x c).get o)) ≤
      ∑ i ∈ Fibre.footprint L₀ c, H i := by
  let b := fun o => (P7.ordered x c).get o
  let S := univ.filter (fun o => NormCX.Stop.numerical (b o))
  let k := fun o => issuer x (b o)
  have hk (o) (ho : o ∈ S) :
      k o ∈ Fibre.footprint L₀ c ∧ (b o).2.2.rid = (k o).val * (d+5) :=
    issue_spec hd Q ε h p x w hr hc (List.get_mem _ o) (mem_filter.mp ho).2
  have hin : Set.InjOn k S := by
    intro i hi j hj hkj
    have hn : ((P7.ordered x c).map fun e => e.2.2.rid).Nodup := P7.distinct_rids L₀ p x w hc
    apply Fin.ext
    apply (hn.getElem_inj_iff (i := i.val) (j := j.val)
      (hi := by simpa only [List.length_map] using i.isLt)
      (hj := by simpa only [List.length_map] using j.isLt)).mp
    simp only [List.getElem_map]
    exact (hk i hi).2.trans (by rw [hkj]; exact (hk j hj).2.symm)
  have hsub : S.image k ⊆ Fibre.footprint L₀ c := image_subset_iff.mpr (fun o ho => (hk o ho).1)
  refine le_trans (le_of_eq ?_) (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => hH _))
  rw [sum_image hin]
  unfold S
  rw [sum_filter]
  rfl

theorem product_discount (hr : 1 ≤ p.R) (hH : ∀ i, 0 ≤ H i)
    {c : List (Part d x.t)} (hc : c ∈ C₀) :
    Real.exp (-(∑ i ∈ Fibre.footprint L₀ c, H i)) *
      ‖unitFixedProduct L₀ p x w c hd η‖ ≤ rows hd Q ε h p x w η H c := by
  refine (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg
    (sum_issue_le hd Q ε h p x w H hr hH hc))) (norm_nonneg _)).trans_eq ?_
  rw [← sum_neg_distrib, Real.exp_sum, unitFixedProduct, norm_prod, ← prod_mul_distrib]
  rfl

def cost (γ : G₀) : ℝ :=
  let c := (C₀).get γ.1
  D0.tube hd ε h ^ P4cx.degree hd Q ε h p x w γ *
    (P4cx.outside hd Q ε h p x w η a γ *
      (rows hd Q ε h p x w η H c * NormCX.Stop.readerCost hd Q ε h p x w η v c)) *
        altCore.cperm hd ε h ^ (sigC hd Q ε h p x w γ).card

local notation "B₀" => (cost hd Q ε h p x w η a v H)
local notation "M₀" => (NormCX.mass hd Q ε h p x v w η a)

theorem cost_nn (γ : G₀) : 0 ≤ B₀ γ :=
  mul_nonneg (mul_nonneg (pow_nonneg (D0.tube_pos hd ε h).le _)
    (mul_nonneg (P4cx.outside_nonneg ..) (mul_nonneg (rows_nn ..) (norm_nonneg _))))
    (pow_nonneg (altCore.cperm_pos hd ε h).le _)

theorem mass_le (hr : 1 ≤ p.R) (hH : ∀ i, 0 ≤ H i) (γ : G₀) :
    M₀ H γ ≤ B₀ γ := by
  have hp := product_discount hd Q ε h p x w η H hr hH (List.get_mem C₀ γ.1)
  rw [NormCX.mass,P4cx.cost,unitStoppedRows,norm_mul,← mul_assoc (Real.exp (-_)),
    mul_left_comm (Real.exp (-_)),mul_left_comm (Real.exp (-_)),← mul_assoc (Real.exp (-_))]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hp (norm_nonneg _)) (P4cx.outside_nonneg ..))
    (pow_nonneg (D0.tube_pos hd ε h).le _)) (pow_nonneg (altCore.cperm_pos hd ε h).le _)

theorem mass_add_le (hr : 1 ≤ p.R) (hH : ∀ i, 0 ≤ H i)
    (X : Fin (x.t+1) → ℝ) (γ : G₀) :
    M₀ (H + X) γ ≤ Real.exp (-(∑ i ∈ fp hd Q ε h p x w γ.1, X i)) * B₀ γ := by
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (mass_le hd Q ε h p x w η a v H hr hH γ) (Real.exp_pos _).le)
  simp only [NormCX.mass, Pi.add_apply, sum_add_distrib, neg_add, Real.exp_add]
  rw [mul_comm (Real.exp _) (Real.exp _), mul_assoc]

end CritFPTAS.CA1V2J.P16.P16K3.ReqStop
