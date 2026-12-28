import CritFPTAS.CA1V2_P16K3_ReqArm

/-! Summing one scalar demand arm at a fixed tag and starting slot. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.Arrow

open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 P16K
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 4096

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (x : Instc d) (w : Word d x.t)

def scalarPrice (B : ℝ) (q : D4.Inc d) : ℝ :=
  if q.1.pos ∈ SCGeom.Jcap (P2cx.backbone x w) ConcreteCA1.L.CmT 1 (ReqRead.armIndex q.1)
  then B * ReqRead.armDecay d (ReqRead.armIndex q.1) *
    Real.exp (-(D0.small hd ε * (ReqRead.altIndex q.1 : ℝ))) *
    Real.exp (-(D0.small hd ε * (ReqRead.depth q.1 : ℝ)))
  else 0

theorem scalarPrice_nn {B : ℝ} (hB : 0 ≤ B) (q : D4.Inc d) :
    0 ≤ scalarPrice hd ε x w B q := by
  unfold scalarPrice
  split
  · exact mul_nonneg (mul_nonneg (mul_nonneg hB (ReqRead.armDecay_nn ..))
      (Real.exp_pos _).le) (Real.exp_pos _).le
  exact le_rfl

theorem scalarPrice_same (B : ℝ) {q q' : D4.Inc d} (he : P7K.S3w.Same q q') :
    scalarPrice hd ε x w B q' = scalarPrice hd ε x w B q :=
  he.inc (scalarPrice hd ε x w B) (fun _ _ => by rfl)

def scalarColumn (B : ℝ) : ℝ := B * ReqRead.geom (D0.small hd ε) / P2cx.basePrice d

theorem scalarColumn_nn {B : ℝ} (hB : 0 ≤ B) : 0 ≤ scalarColumn hd ε B :=
  div_nonneg (mul_nonneg hB (ReqRead.geom_nn _)) (P2cx.basePrice_pos hd).le

include hd in
private theorem scalar_radial (r : ℕ) {K : ℝ} (hK : 0 ≤ K) :
    K * ReqRead.armDecay d r ≤ (K / P2cx.basePrice d) * P2cx.allowance d r true := by
  have hp := P2cx.basePrice_pos hd
  have hl := ConcreteCA1.L.log_pos_of_two_le hd
  have he : Real.exp (Real.log d / 32768 * (r : ℝ)) ≤ (P2cx.ratio d ^ r)⁻¹ := by
    unfold P2cx.ratio
    rw [← Real.exp_nat_mul,← Real.exp_neg]
    refine Real.exp_le_exp.mpr ?_
    unfold SCGeom.gammaG1 ConcreteCA1.L.CmT
    push_cast
    linarith only [mul_nonneg hl.le (Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
  rw [P2cx.allowance_eq hd,div_pow,← mul_assoc (K / _) _ _,div_mul_cancel₀ K hp.ne']
  simpa only [ReqRead.armDecay,mul_assoc,div_eq_mul_inv] using mul_le_mul_of_nonneg_left he
    (show 0 ≤ K * ((d : ℝ)⁻¹)^r by positivity)

theorem scalarPrice_slot {B : ℝ} (hB : 0 ≤ B)
    (j : Fin x.t) (s : Fin d) (a : Key x.V) (r : ℕ) (c : Bool) (A : List x.V) (y : x.V)
    (hi : j.val ∈ P2cx.pivots x w r c)
    (hA : A ∈ SCGeom.armsTo (P2cx.backbone x w) j.val r y) :
    (∑ q ∈ (D4.atSlot (plan hd Q ε h) x w j.val j.val none s).toFinset.filter
      (fun q => D4.tagOf x q.1 = some a ∧ q.1.legs = [A.map ConcreteC.vEnc]),
          scalarPrice hd ε x w B q) ≤ scalarColumn hd ε B * P2cx.allowance d r c := by
  have hl : A.length - 1 = r := by rw [((SCGeom.mem_armsTo _).mp hA).2.1]; omega
  have hn (q : D4.Inc d) (hq : q.1.legs = [A.map ConcreteC.vEnc]) :
      ReqRead.armIndex q.1 = r := by
    simp [ReqRead.armIndex,D4.mainLeg,hq,hl]
  cases c with
  | false =>
    rw [sum_eq_zero]
    · exact mul_nonneg (scalarColumn_nn hd ε hB) (P2cx.allowance_nonneg hd r false)
    intro q hq
    obtain ⟨hslot,_,hleg⟩ := mem_filter.mp hq
    unfold scalarPrice
    refine if_neg ?_
    rw [(P7K.S3w.atSlot_facts (List.mem_toFinset.mp hslot)).2.2.1, hn q hleg]
    exact (mem_sdiff.mp hi).2
  | true =>
    have hc := mul_nonneg hB (ReqRead.armDecay_nn d r)
    refine le_trans (ReqRead.code_mass x w (plan hd Q ε h) j.val j.val none s A a hc
      (D0.small_pos hd h) ?_) ?_
    · intro q hq
      rw [scalarPrice,hn q (mem_filter.mp hq).2.2]
      split
      · exact le_rfl
      exact mul_nonneg (mul_nonneg hc (Real.exp_pos _).le) (Real.exp_pos _).le
    rw [mul_right_comm B _ (ReqRead.geom _)]
    exact scalar_radial hd r (mul_nonneg hB (ReqRead.geom_nn _))


end CritFPTAS.CA1V2J.P16.P16K3.Arrow
end
