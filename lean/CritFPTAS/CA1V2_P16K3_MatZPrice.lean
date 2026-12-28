import CritFPTAS.CA1V2_P16K3_ReqPrices
import CritFPTAS.CA1V2_P16K3_MatUSum

/-! The Z4 matrix row price uses both the two-arm estimate and the
shortening-radius estimate. The latter gets weight 1/131072. This
retains enough decay in the radius to pay for the alternative window,
including its activity, while counting the prefix only once. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.MatJoint
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words SC.Proj SCShort P16 P16K
open scoped Classical
open altAgy altAgy.W2 altAgyR2 ConcreteD ReqRead

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
local notation "s₀" => (D0.small hd ε)
local notation "ν₀" => (D0.tube hd ε h)
local notation "ρ₀" => (ReqRead.rate hd ε h)
local notation "W₀" => (Real.log d)
local notation "B₀" => (Real.log d / 1048576)
local notation "G₀" => (CgZ4 hd ε)
local notation "C₀" => (((d:ℝ)-1) * Cz4All hd ε h)
local notation "C₁" => (((d:ℝ)-1) * (CetaZ8 hd ε G₀ * Cz4All hd ε h) * ρ₀⁻¹)

def zBase : ℝ := (C₀ + C₁) * Real.exp (W₀ + s₀ * (4 * G₀ + 8))

private theorem coeffZ_nn : 0 ≤ C₀ ∧ 0 ≤ C₁ := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  exact ⟨mul_nonneg (by linarith only [hd2]) (Cz4All_nonneg hd ε h),
    mul_nonneg (mul_nonneg (by linarith only [hd2])
      (mul_nonneg (CetaZ8_nonneg hd ε G₀) (Cz4All_nonneg hd ε h)))
      (inv_nonneg.mpr (ReqRead.rate_pos hd ε h).le)⟩

theorem zBase_nn : 0 ≤ zBase hd ε h :=
  mul_nonneg (add_nonneg (coeffZ_nn hd ε h).1 (coeffZ_nn hd ε h).2)
    (Real.exp_pos _).le

include h in
private theorem zRates :
    1572864 * s₀ ≤ 3 * aZ2 hd ε / 4 ∧
    epsZ8 hd ε * W₀ ≤ W₀ / 131072 ∧ 3 * s₀ ≤ W₀ / 131072 := by
  have hc : 0 < (D0.cap hd ε : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (by decide : 0 < 97) (D0.cap_ge hd ε)
  have hl := ConcreteCA1.L.log_pos_of_two_le hd
  have hb := beta_le_tiny_log hd ε h
  have h₁ := epsZ8_le_decRate_half hd ε
  unfold decRate at h₁
  have h₂ := (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mp h₁
  have h₃ := (le_div_iff₀ (by positivity)).mp h₂
  refine ⟨?_,by linarith only [hl,hb,h₃],?_⟩
  · unfold D0.small aZ2
    field_simp
    linarith only [hl,mul_le_mul_of_nonneg_right hb hc.le,mul_pos hl hc]
  · linarith only [hl,hb,h₃,small_150_le_epsZ8_log hd ε h]

include h in
private theorem zMix (M N : ℕ) :
    min (W₀ * -((1 - epsZ8 hd ε) * ((M-1:ℕ):ℝ))) (-(3 * aZ2 hd ε / 4 * N)) ≤
      W₀ - W₀ * M + W₀/65536 * M - 12 * s₀ * N := by
  obtain ⟨hN,hM,_⟩ := zRates hd ε h
  have hl := ConcreteCA1.L.log_pos_of_two_le hd
  have he := mul_pos (epsZ8_pos hd ε h) hl
  have hp : W₀ * -((1 - epsZ8 hd ε) * ((M-1:ℕ):ℝ)) ≤ W₀ - W₀*M + W₀/131072*M := by
    have hj : (M:ℝ) ≤ ((M-1:ℕ):ℝ) + 1 := by exact_mod_cast (show M ≤ M - 1 + 1 by omega)
    have hk := Nat.cast_le (α:=ℝ) |>.mpr (Nat.sub_le M 1)
    linarith only [mul_le_mul_of_nonneg_left hj hl.le,
      mul_le_mul_of_nonneg_left hk he.le, mul_le_mul_of_nonneg_right hM (Nat.cast_nonneg (α:=ℝ) M)]
  rw [min_le_iff]
  by_contra! hbad
  linarith only [hp,hbad.1,hbad.2,hl,mul_nonneg hl.le (Nat.cast_nonneg (α:=ℝ) M),
    mul_le_mul_of_nonneg_right hN (Nat.cast_nonneg (α:=ℝ) N)]

private theorem zTraj (r : RowD) (ht : r.traj = legsEdgeCount r)
    (hl : r.legs.length ≤ 2) : r.traj ≤ 2 * length r := by
  have he : r.traj ≤ (r.legs.flatMap legEdges).length := ht.le.trans (List.toFinset_card_le _)
  have h₂ : r.traj ≤ ((D4.mainLeg r).length-1) + ((D4.testLeg r).length-1) := by
    generalize hr : r.legs = ll at hl he
    unfold D4.testLeg D4.mainLeg
    rw [hr]
    match ll with
    | [] => simp at he; omega
    | [u] => simp [legEdges] at he ⊢; omega
    | [u,v] => simp [legEdges] at he ⊢; omega
    | _::_::_::_ => simp at hl
  have hc : common r ≤ min ((D4.mainLeg r).length-1) ((D4.testLeg r).length-1) :=
    Nat.findGreatest_le _
  unfold length
  omega

private theorem zBudget (M K G T N : ℕ) (δ : ℝ)
    (hδ : δ ≤ 2 * s₀) (hG : G ≤ G₀ + 2*N) (hT : T ≤ 2*M) (hK : K ≤ T + G + N + 2) :
    ν₀ * K + (W₀ - W₀ * M + W₀/65536 * M - 12 * s₀ * N) +
        (δ * ((G+1:ℕ):ℝ) + s₀ * ((2+T:ℕ):ℝ)) ≤
      (W₀ + s₀ * (4 * G₀ + 8)) + W₀ * -(M : ℝ) +
        (24 * B₀ * M - s₀ * G) + -(s₀ * N) := by
  have hs := D0.small_pos hd h
  have h₁ := mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr hG) hs.le
  have h₂ := mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr hT) hs.le
  have h₃ := mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr hK) hs.le
  have h₄ := mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg (α:=ℝ) (G+1))
  have h₅ := mul_le_mul_of_nonneg_right (tube_le_small_div_16 hd ε h)
    (Nat.cast_nonneg (α:=ℝ) K)
  have h₆ := mul_le_mul_of_nonneg_right (zRates hd ε h).2.2 (Nat.cast_nonneg (α:=ℝ) M)
  push_cast at h₁ h₂ h₃ h₄ ⊢
  linarith only [hs,h₁,h₂,h₃,h₄,h₅,h₆,mul_nonneg hs.le (Nat.cast_nonneg (α:=ℝ) M),
    mul_nonneg hs.le (Nat.cast_nonneg (α:=ℝ) N),mul_nonneg hs.le (Nat.cast_nonneg (α:=ℝ) G₀)]

private theorem zJoint_radius (I : IRec2 d) (q : D4.Inc d) (hz : q.1.term = .z4) :
    zJoint hd Q ε h p x w I q ≤ Real.exp (ν₀ * q.1.kappa) *
      (C₁ * Real.exp (-(3 * aZ2 hd ε / 4 * q.1.rho))) := by
  refine (zJoint_le hd Q ε h p x w I q).trans ?_
  have hk : q.1.kappa = walkCost q.1 + (1 + q.1.rho) := by
    cases ha : q.1.alt <;> simp [RowD.kappa,hz,walkCost,ha]
  unfold zCode
  split
  · exact mul_nonneg (Real.exp_pos _).le
      (mul_nonneg (coeffZ_nn hd ε h).2 (Real.exp_pos _).le)
  · refine (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (sub_le_self _ (mul_nonneg (cZ8_pos hd ε _).le (by positivity))))
      (zWeight_nn ..)).trans_eq ?_
    simp only [hk,zWeight,zRadius,Nat.cast_add,mul_add,Real.exp_add]
    ring

private theorem zJoint_uniform (I : IRec2 d) (q : D4.Inc d) (hm : q.1.ch = .mat) :
    zJoint hd Q ε h p x w I q ≤ Real.exp (ν₀ * q.1.kappa) *
      (C₀ * Real.exp (W₀ * -((1 - epsZ8 hd ε) * ((length q.1-1:ℕ):ℝ)))) := by
  have h0 : 0 < (d:ℝ) := by exact_mod_cast (by omega : 0 < d)
  refine (zJoint_mat_le hd Q ε h p x w I q hm).trans_eq ?_
  rw [matUniform,dpow,show d-1+1=d by omega, Real.rpow_def_of_pos h0]
  ring

theorem zJoint_paid (I : IRec2 d) (q : D4.Inc d) (δ : ℝ) (hδ : δ ≤ 2 * s₀)
    {L : Plan d} {wd j : ℕ} {name : Option (TieName d)} {t : Fin d}
    (hq : q ∈ D4.atSlot L x w wd j name t) (hm : q.1.ch = .mat) (hz : q.1.term = .z4)
    (hwin : q.1.suppWin.card ≤ G₀ + 2*q.1.rho) :
    zJoint hd Q ε h p x w I q *
      Real.exp (δ * ((q.1.suppWin.card + 1:ℕ):ℝ) + s₀ * ((2 + q.1.traj:ℕ):ℝ)) ≤
    zValue hd ε (zBase hd ε h) q.1 := by
  have h0 : 0 < (d:ℝ) := by exact_mod_cast (by omega : 0 < d)
  let M := length q.1
  let N := q.1.rho
  let E := W₀ - W₀ * M + W₀/65536 * M - 12 * s₀ * N
  have hc := coeffZ_nn hd ε h
  have hC := add_nonneg hc.1 hc.2
  have hyn : zJoint hd Q ε h p x w I q ≤ Real.exp (ν₀ * q.1.kappa) *
      ((C₀+C₁) * Real.exp E) := by
    rcases min_le_iff.mp (zMix hd ε h M N) with h₁|h₂
    · exact (zJoint_uniform hd Q ε h p x w I q hm).trans
        (mul_le_mul_of_nonneg_left (mul_le_mul (le_add_of_nonneg_right hc.2)
          (Real.exp_le_exp.mpr h₁) (Real.exp_pos _).le hC) (Real.exp_pos _).le)
    · exact (zJoint_radius hd Q ε h p x w I q hz).trans
        (mul_le_mul_of_nonneg_left (mul_le_mul (le_add_of_nonneg_left hc.1)
          (Real.exp_le_exp.mpr h₂) (Real.exp_pos _).le hC) (Real.exp_pos _).le)
  have hA : (q.1.alt.map Prod.fst).getD 0 = q.1.suppWin.card := by
    cases ha : q.1.alt with
    | none => simp [RowD.suppWin,ha]
    | some pair =>
      obtain ⟨g,b⟩ := pair
      simp [RowD.suppWin,ha,Nat.card_Icc]
  have hK : q.1.kappa ≤ q.1.traj + q.1.suppWin.card + N + 2 := by
    rw [← hA]
    cases ha : q.1.alt <;> simp [RowD.kappa,hz,N,ha] <;> omega
  obtain ⟨ht,hl,_⟩ := Arms.atSlot x w L wd j name t hq
  have he := zBudget hd ε h M _ _ _ _ δ hδ hwin (zTraj q.1 ht hl) hK
  refine (mul_le_mul_of_nonneg_right hyn (Real.exp_pos _).le).trans ?_
  refine le_trans (le_of_eq ?_)
    ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) hC).trans_eq ?_)
  · simp only [E,N,Real.exp_add]
    ring
  · rw [zValue,zBase,hA,dpow,show d-1+1=d by omega, Real.rpow_def_of_pos h0]
    simp only [M,Real.exp_add]
    ring
end CritFPTAS.CA1V2J.P16.P16K3.MatJoint
end
