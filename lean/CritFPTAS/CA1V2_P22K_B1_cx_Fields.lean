import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P22K_B1_cx_Payload
import CritFPTAS.CA1V2_P22K_B1_cx_Tour
import CritFPTAS.CA1V2_P22K_A2_1_cx_Tape

/-! # P22K B1. Paying for all fixed fields of a record -/
noncomputable section
namespace CritFPTAS.CA1V2J.P22.K.B1.CX
open Finset AH AH.N ReadoutAsm CA2 SC.Phi
open private B1.CX.cost from CritFPTAS.CA1V2_P22K_B1_cx
set_option maxHeartbeats 1100000
set_option maxRecDepth 4096

variable {d m : ℕ} {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}

namespace Fields

private def weight (a : ℕ × Tape) := 2*a.2.length + 4

def partData (w : Word d x.t) (r : D11.Record L p x) :=
  ((D11.baseReads L x w r.parts).map weight).sum + (detailCost r 0 - 3)

private theorem partData_eq (w : Word d x.t) (r : D11.Record L p x) :
    partData w r = Payload.data L x w r.parts := by
  rw [partData,detailCost,show 3 * (0+1) = 3 from rfl,Nat.add_assoc 3,Nat.add_assoc 3,
    Nat.add_sub_cancel_left]
  rfl

section
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
local notation "L₀" => (plan hd Q ε h)
local notation "A" => (D0.margin hd ε + 1)
local notation "P" => (D0.lengthPrice hd ε + 1)

private theorem price_arith (d a b s l : ℕ) (hb : b+2 ≤ a) (hs : s+2 ≤ a) :
    128 * (256 * (d+2) * (64 * (s+b+1))) ≤ 4096 * (8192 * (d+2)^2 * a * (l+1)) := by
  calc
    _ ≤ 128 * (256 * (d+2) * (64 * (2*a))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega)))
    _ ≤ 4096 * (8192 * (d+2)^2 * a) :=
      by nlinarith [Nat.zero_le (d*d*a),Nat.zero_le (d*a)]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))

private theorem suffices_cost :
    128 * (256 * (d+2) * (64 * ((L₀).site + (L₀).block.Bbuf + 1))) ≤ (L₀).charge := by
  obtain ⟨_,_,hb,_,hs,_⟩ := B2.RowsCX.small_parameters hd Q ε h
  exact (price_arith d _ _ _ _ hb hs).trans (B2.RowsCX.contour_price hd Q ε h)

theorem partData_paid (hR : 1 ≤ p.R) (r : D11.Record L₀ p x) (hr : r ∈ D11.records L₀ p x w) :
    128 * partData w r ≤ (L₀).charge * D8.zGrade r.parts := by
  rw [partData_eq]
  have hh := Payload.recorded_data hd Q ε h hR r.parts (Contour.record_data p x L₀ w r hr).1
  refine (Nat.mul_le_mul_left _ hh).trans ?_
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (suffices_cost hd Q ε h)

private def signs (r : D11.Record L p x) :=
  (r.neg.toList.map fun a => 2 * (D10.signBits a.val.2).length + 4).sum

private theorem data_pos (w : Word d x.t) (r : D11.Record L p x) (hr : r ∈ D11.records L p x w) :
    1 ≤ partData w r + signs r := by
  have hn := (Contour.record_data p x L w r hr).2.2.1
  cases he : r.parts with
  | cons I l =>
    unfold partData detailCost B1.CX.cost
    rw [he,List.length_cons]
    omega
  | nil =>
    cases ho : r.neg.toList with
    | nil => simp [D11.footprints,he,ho] at hn
    | cons a l =>
      simp only [signs,ho,List.map_cons,List.sum_cons]
      omega

private theorem sign_price (d g a b : ℕ) (hh : 2*g+5 ≤ b+1) :
    128 * (2*g + 68) ≤ 4096 * (8192 * (d+2)^2 * (a+1) * (b+1)) := by
  have h1 : 1 ≤ (d+2)^2 * (a+1) := Nat.succ_le_of_lt (by positivity)
  calc
    _ ≤ 4096 * (8192 * 1 * (b+1)) := by omega
    _ ≤ 4096 * (8192 * ((d+2)^2 * (a+1)) * (b+1)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h1))
    _ ≤ _ := by rw [← Nat.mul_assoc 8192]

private theorem signs_paid (hR : 1 ≤ p.R) (r : D11.Record L₀ p x) :
    128 * signs r ≤ (L₀).charge * D11.signCost L₀ p x r.neg := by
  have hg : 2 ≤ (L₀).block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  have hh := (B2.RowsCX.small_parameters hd Q ε h).2.2.2.2.2.1
  have hb : 128 * (2*(L₀).block.g + 68) ≤ (L₀).charge :=
    (sign_price d _ (D0.margin hd ε) _ hh).trans (B2.RowsCX.contour_price hd Q ε h)
  exact le_trans (Nat.mul_le_mul_left _ (A2.CX.SignTape.sum_le hR hg r))
    (by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ hb)

theorem record_fields (hR : 1 ≤ p.R) (s : altKimi.Source L₀ p x) :
    16 * fieldsCost s ≤ A2.CX.price s.recd := by
  have hp := partData_paid hd Q ε h hR s.recd s.mem
  have hs := signs_paid hd Q ε h hR s.recd
  have hn := data_pos s.v s.recd s.mem
  have hle : fieldsCost s ≤ partData s.v s.recd + signs s.recd + 3 := by
    unfold fieldsCost partData signs weight
    omega
  rw [A2.CX.price,Nat.mul_add]
  omega

end
end Fields

theorem pieceFields_proof_cx : PieceFields := by
  intro d m hd Q ε h p x hx s _ _
  exact Fields.record_fields hd Q ε h hx.1 s

theorem pieceB1_of_parts_long (hp : PieceParts) (hl : PieceLong) : B2.PieceB1 :=
  pieceB1_of_parts_fields_long hp pieceFields_proof_cx hl

end CritFPTAS.CA1V2J.P22.K.B1.CX
end
