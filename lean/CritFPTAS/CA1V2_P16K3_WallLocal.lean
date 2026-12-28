import CritFPTAS.CA1V2_P16K3_WallPrice
import CritFPTAS.CA1V2_P16K3_WallNumeric
import CritFPTAS.CA1V2_P16K3_WallOuter
import CritFPTAS.CA1V2_P16K3_WallNode
import CritFPTAS.CA1V2_P16K3_WallVolume

/-! The duration discount for one placed wall. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqWall
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SCProb Predict P16 P16K SC.Words
open altAgy altAgy.W2 altAgyR2 ConcreteD ReqRead
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 4096

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
  (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
  (v : ℂ)
local notation "L₀" => (plan hd Q ε h)
local notation "s₀" => (D0.small hd ε)
local notation "r₀" => (D0.tube hd ε h)
local notation "α₀" => (D0.Link.alpha hd ε h)
local notation "σ₀" => (s₀ / 65536)
local notation "H₀" => (ReqStop.charge hd Q ε h p x w η α₀)
local notation "W₀" => (partW hd Q ε h p x w η a v H₀)
local notation "K₀" => (edgeCap hd Q ε h p x w)
local notation "F₀" => (canonPart L₀ p)
local notation "P₀" => (ReqStop.prefixPrice hd Q ε h p x w η α₀)
local notation "S₀" => (ReqSelf.stamp hd Q ε h p x w η)

local notation "Y₀" => (Readers.atTail L₀ p x η a (Prod.snd (Prod.snd (Prod.snd (P8.basePoint L₀ p x)))))
local notation "A₀" => (price hd Q ε h p x w η a v)
local notation "U₀" => (unitPrice hd ε h)

private theorem fold_exp {A B r V δ b z y D E : ℝ} {k : ℕ}
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hr : 0 ≤ r) (hv : 0 ≤ V)
    (he : 1 + δ + b + z + y ≤ (k:ℝ)*D + E) :
    Real.exp 1 * A^k * Real.exp δ * (r^k * Real.exp b * (B^k * Real.exp z) * V) *
      Real.exp y ≤ (A * B * Real.exp D * r)^k * Real.exp E * V := by
  calc
    _ = (A * B * r)^k * Real.exp (1 + δ + b + z + y) * V := by
        simp only [Real.exp_add,mul_pow]
        ring
    _ ≤ (A * B * r)^k * Real.exp ((k:ℝ)*D + E) * V :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (by positivity)) hv
    _ = _ := by
      rw [Real.exp_add,Real.exp_nat_mul]
      simp only [mul_pow]
      ring

private theorem fine_delta : δK hd ε h ≤ s₀ / 16 := by
  refine (D0.etaE_fine hd ε h (D0.tolerance hd ε h)).trans ?_
  linarith only [D0.small_pos hd h]

theorem price_le (hx : OK (L₀).K ε p x) {c : List (Part d x.t)}
    (hc : c ∈ D8.placements L₀ p x w) {I : Part d x.t} (hi : I ∈ c)
    (hk : I.recd.base.tkind = .wall) :
    A₀ (F₀ I) ≤ (U₀ * r₀) ^ degTotal I.intrinsic *
      Real.exp (-(s₀ * WallRun.time I.hist) + s₀ * gap I) * P₀ I := by
  have hpart : OfPart L₀ p x w (ReqRole.primary (F₀ I)) I :=
    ⟨⟨c,hc,hi⟩,rfl,hk⟩
  have hg := P16K.P1.g_two hd Q ε h
  obtain ⟨hdegree,_,_,_,hn,_⟩ := hpart.bounds hd hx.1 hg
  obtain ⟨hb,hl,hm⟩ := wall_volume hd hx.1 hg hc hi hk
  have hz : portSize (F₀ I) ≤ I.recd.base.last + 1 - I.recd.base.first + gap I + 1 := by
    obtain ⟨hf,he,_⟩ := permanent hd hx.1 hg hc hi hk
    have hg' : I.recd.base.Gst = gap I := by
      unfold IRec.Gst gap
      cases I.recd.base.strPiv <;> simp
    change I.recd.base.term.span + I.recd.base.Gst + 1 ≤ _
    rw [hg',SC.Phi.Rec.span,IRec.last]
    omega
  have hfee := fee_le (D0.small_pos hd h) (tube_le_small_div_16 hd ε h)
    (fine_delta hd ε h) hdegree hn hb hl hm hz
  have h₁ := node_bound hd Q ε h p x w η a v hx hc hi hk
  have h₂ := wall_outer hd Q ε h p x w Y₀ hx.1 hc hi hk
  have hr := (D0.tube_pos hd ε h).le
  have hp := ReqStop.prefixPrice_nn hd Q ε h p x w η α₀ I
  have hB := (markRate_pos hd ε h).le
  have hR := (replayUnit_pos d).le
  have h₃ := h₁.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h₂ (mul_nonneg (pow_nonneg hr _) (Real.exp_pos _).le)) hp)
  unfold price ReqDark.tilt
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h₃ (by positivity)) (Real.exp_pos _).le).trans ?_
  exact fold_exp hB (mul_nonneg (by norm_num) hR) hr hp hfee

end CritFPTAS.CA1V2J.P16.P16K3.ReqWall
end
