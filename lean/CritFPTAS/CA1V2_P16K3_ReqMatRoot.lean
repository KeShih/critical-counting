import CritFPTAS.CA1V2_P16K3_ReqMatAtom
import CritFPTAS.CA1V2_P16K3_ReqForeRows

/-! The distinguished matrix terminal is priced at its atom, including both
of its arms. Its numerical code can use zero arm lengths and zero window. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqRead.Kernel
open Finset AH ReadoutAsm CA2 SC.Phi SC.Proj SCShort D8 P8 P16 P16K altAgy altAgyR2
open Probe2Layout Probe2Layout.PTree SC.Words ConcreteD
open private matArmLength from CritFPTAS.CA1V2_P16K3_ReqMatAtom
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 4096

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t) (η : D6.Sample (plan hd Q ε h) p x)
local notation "s₀" => (D0.small hd ε)
local notation "σ₀" => (s₀ / 65536)
local notation "δ₀" => (δK hd ε h)
local notation "ν₀" => (D0.tube hd ε h)
local notation "a₂" => (aZ2 hd ε)
local notation "T₀" => (matTilt hd ε h)

theorem matData_length {e : P7.Entry d} {u : D4.Inc d}
    (he : matData hd Q ε h p x w η e u) :
    MatJoint.length e.2.1 ≤ 2 * e.2.1.rho + 2 := by
  obtain ⟨hf,hs⟩ := matArmLength hd ε x
    (atom_price hd Q ε h p x w η (G := ∅) he.1).1 he.2.2.2.2.1
  change (D4.mainLeg e.2.1).length ≤ e.2.1.rho + 2 at hf
  change (D4.testLeg e.2.1).length ≤ e.2.1.rho + 2 at hs
  unfold MatJoint.length
  omega

/-- Includes the entire terminal window as well as the attached tree cost.
The exponent on the right uses only the zero-arm code. -/
theorem matRoot_raise (r : RowD) (hr : MatJoint.length r ≤ 2 * r.rho + 2)
    {X Y : ℕ} (hX : X ≤ Y + 2 * MatJoint.length r + r.suppWin.card + r.rho) :
    Real.exp (σ₀ * X) * (Real.exp (δ₀ * ((r.suppWin.card:ℝ)+1)) *
        ReqFore.raise hd ε h r) ≤
      Real.exp (σ₀ * Y) * T₀ r := by
  have hs := D0.small_pos hd h
  have hsize : Terminal.size r = r.traj + r.suppWin.card := by
    cases ha : r.alt with
    | none => simp [Terminal.size,RowD.suppWin,ha]
    | some pair =>
      obtain ⟨n,b⟩ := pair
      simp [Terminal.size,RowD.suppWin,ha,Nat.card_Icc]
  have hX' : (X:ℝ) ≤ Y + 5 * (r.rho:ℝ) + 4 + (r.suppWin.card:ℝ) := by
    exact_mod_cast (show X ≤ Y + 5 * r.rho + 4 + r.suppWin.card by omega)
  rw [ReqFore.raise,matTilt,MatJoint.charge,hsize,← Real.exp_add,← Real.exp_add,
    ← Real.exp_add,Real.exp_le_exp]
  push_cast
  linarith only [hs,mul_le_mul_of_nonneg_left hX' hs.le,
    mul_nonneg hs.le (Nat.cast_nonneg (α:=ℝ) r.rho),
    mul_nonneg hs.le (Nat.cast_nonneg (α:=ℝ) r.traj),
    mul_nonneg hs.le (Nat.cast_nonneg (α:=ℝ) r.suppWin.card),
    mul_nonneg (aZ2_pos hd ε).le (Nat.cast_nonneg (α:=ℝ) r.rho)]

theorem matRoot_base (r : RowD) (hr : MatJoint.length r ≤ 2 * r.rho + 2)
    {X Y : ℕ} (hX : X ≤ Y + 2 * MatJoint.length r + r.suppWin.card + r.rho) :
    Real.exp (σ₀ * X) * (Real.exp (δ₀ * ((r.suppWin.card:ℝ)+1)) *
        Real.exp (ν₀ * r.kappa)) ≤
      Real.exp (σ₀ * Y) * T₀ r := by
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_
    (Real.exp_pos _).le) (Real.exp_pos _).le) (matRoot_raise hd ε h r hr hX)
  have hs := D0.small_pos hd h
  have hν := D0.tube_pos hd ε h
  rw [ReqFore.raise, Real.exp_le_exp]
  exact le_trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hν.le)
    ((le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity)))

theorem matRoot_ratio {e : P7.Entry d} {u : D4.Inc d}
    (he : matData hd Q ε h p x w η e u)
    {X Y : ℕ} (hX : X ≤ Y + 2 * MatJoint.length e.2.1 + e.2.1.suppWin.card + e.2.1.rho) :
    Real.exp (σ₀ * X) * (Real.exp (δ₀ * ((e.2.1.suppWin.card:ℝ)+1)) *
        ReqFore.raise hd ε h e.2.1) / T₀ e.2.1 ≤ Real.exp (σ₀ * Y) :=
  (div_le_iff₀ (Real.exp_pos _)).mpr
    (matRoot_raise hd ε h _ (matData_length hd Q ε h p x w η he) hX)

end CritFPTAS.CA1V2J.P16.P16K3.ReqRead.Kernel
end
