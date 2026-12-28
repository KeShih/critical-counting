import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P22K_B1_cx_Zones

/-! # P22K B1. Paying once for all support neighborhoods -/
noncomputable section
namespace CritFPTAS.CA1V2J.P22.K.B1.CX.Branches
open Finset AH AH.N ReadoutAsm CA2 SC.Phi SCLevelsN1518
open B2.RowsCX
set_option maxHeartbeats 260000
set_option maxRecDepth 4096

variable {d m : ℕ} {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
  {r : D11.Record L p x} {I : Part d x.t}

theorem support_count (hr : r ∈ D11.records L p x w) (hi : I ∈ r.parts)
    (he : I.cost = I.recd.base.cost L.block.toV1) :
    (D11.support L x w I).card ≤ (D11.raw L x I).card + 6 * I.cost := by
  have hl : (I.recd.base.rows.flatMap fun u => u.legs.flatten).length ≤ 6 * I.cost := by
    have hb : I.recd.base.rows.length + (I.recd.base.rows.map RowD.kappa).sum ≤ I.cost := by
      rw [he,IRec.cost]; omega
    refine le_trans (b := 6 * (I.recd.base.rows.length +
      (I.recd.base.rows.map RowD.kappa).sum)) ?_ (Nat.mul_le_mul_left _ hb)
    have hsum : (I.recd.base.rows.map fun u => 1 + u.kappa).sum =
        I.recd.base.rows.length + (I.recd.base.rows.map RowD.kappa).sum := by
      rw [List.sum_map_add]
      simp
    rw [List.length_flatMap,← hsum,← List.sum_map_mul_left]
    apply List.sum_le_sum
    intro u hu
    rw [← part_rows hr hi] at hu
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hu
    exact (row_arms hr hi hq).1
  refine (card_union_le _ _).trans (Nat.add_le_add card_image_le ?_)
  refine (List.toFinset_card_le _).trans ?_
  rw [List.length_map]
  exact hl

private theorem sup_bound (s l c n m : ℕ) (hn : n ≤ m + 6*c) (hc : m ≤ (s+2)*c)
    (hs : 2*s+1 ≤ l+1) : n ≤ 8 * (l+1) * c := by
  have hh := hc.trans (Nat.mul_le_mul_right c (show s+2 ≤ 2*(l+1) by omega))
  have : c ≤ (l+1)*c := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  rw [Nat.mul_assoc] at hh ⊢
  omega

private theorem big_bound (U d z a k : ℕ) (hl : U ≤ 8 * k * z) :
    512 * (U * a) ≤ 4096 * (8192 * (d+2)^2 * a * k) * z := by
  have hd' : 1 ≤ (d+2)^2 := Nat.succ_le_of_lt (by positivity)
  calc
    _ ≤ 512 * (8 * k * z * a) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hl)
    _ = 4096 * (1 * a * k) * z := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_right _ (by omega))))


private theorem cloud_count (w : Word d x.t) (a : D11.Record L p x)
    (margin scale : ℕ)
    (hball : (d+2)^(L.block.Dc + 2) ≤ margin)
    (hsup : ∀ I ∈ a.parts, (D11.support L x w I).card ≤ 8 * scale * I.cost) :
    512 * (cloud w a).card ≤
      4096 * (8192 * (d+2)^2 * margin * scale) * D8.zGrade a.parts := by
  let us := a.parts.flatMap fun I => (D11.support L x w I).toList
  have hu : us.toFinset.card ≤ 8 * scale * D8.zGrade a.parts := by
    refine (List.toFinset_card_le _).trans ?_
    rw [D8.zGrade,← List.sum_map_mul_left]
    dsimp only [us]
    rw [List.length_flatMap]
    apply List.sum_le_sum
    intro I hi
    change (D11.support L x w I).toList.length ≤ 8 * scale * I.cost
    rw [Finset.length_toList]
    exact hsup I hi
  have hv : (cloud w a).card ≤ us.toFinset.card * margin :=
    card_biUnion_le_card_mul us.toFinset (fun z => x.P.gsBall (L.block.Dc + 2) z) margin
      fun z _ => (x.P.gsBall_card_le (L.block.Dc + 2) z).trans hball
  exact (Nat.mul_le_mul_left 512 hv).trans (big_bound _ d _ margin scale hu)

section
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
local notation "L₀" => (plan hd Q ε h)
local notation "A" => (D0.margin hd ε + 1)
local notation "P" => (D0.lengthPrice hd ε + 1)

theorem ball_price : (d+2)^((L₀).block.Dc+2) ≤ A := by
  let K := D0.layout hd ε
  have hlast : 36 ≤ K.Blast := by
    change 36 ≤ D0.last d (D0.small hd ε)
    unfold D0.last Probe2Layout.Blast D0.len
    omega
  have he : (L₀).block.Dc = K.Blast+1 := rfl
  have hb : d + 2 ≤ d^2 := by nlinarith
  refine (Nat.pow_le_pow_left hb _).trans ?_
  rw [← pow_mul,he]
  refine le_trans (b := K.Dstar d) ?_ ?_
  · change _ ≤ d ^ (3*K.Blast + 3)
    exact Nat.pow_le_pow_right (by omega) (by omega)
  · unfold D0.margin
    dsimp only [K]
    omega

theorem cloud_paid {a : D11.Record L₀ p x} (hR : 1 ≤ p.R)
    (hr : a ∈ D11.records L₀ p x w) :
    512 * (cloud w a).card ≤ (L₀).charge * D8.zGrade a.parts := by
  refine (cloud_count w a A P (ball_price hd Q ε h) ?_).trans
    (Nat.mul_le_mul_right _ (B2.RowsCX.contour_price hd Q ε h))
  intro I hi
  have hb := B2.RowsCX.part_bounds hd Q ε h hR hr hi
  exact sup_bound (L₀).site (D0.lengthPrice hd ε) I.cost _ _ (support_count hr hi hb.1)
    hb.2.1 (B2.RowsCX.small_parameters hd Q ε h).2.2.2.2.2.2
end

end CritFPTAS.CA1V2J.P22.K.B1.CX.Branches
end
