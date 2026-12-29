import CritFPTAS.CA1V2_P16K3_ReqPrices

/-! Nonvanishing tests retained before passing to the reader price.
The alternative window and the stop gap obey the same affine bound. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqRead
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SCProb Predict P16 P16K SC.Words
open Classical altAgy altAgy.W2 altAgyR2 ConcreteD
open Probe2Layout Probe2Layout.PTree
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 4096

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
  (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
  (v : ℂ) (H : Fin (x.t+1) → ℝ)
local notation "L₀" => (plan hd Q ε h)
local notation "C₀" => (D8.placements L₀ p x w)
local notation "Ω₀" => (Comp hd Q ε h p x w)
local notation "c₀" => (fun γ : Ω₀ => List.get C₀ (Subtype.val γ))
local notation "A₀" => (P7.Active L₀ p x w hd (P7.Matrix.env L₀ p x η (P7.Matrix.initial L₀ p x)))
local notation "U₀" => (unitFixedRow L₀ p x w hd η)
local notation "s₀" => (D0.small hd ε)
local notation "g₀" => (CgZ4 hd ε)
local notation "b₀" => (aZ2 hd ε)
local notation "β₀" => (D0.tube hd ε h)

theorem mass_ne (γ : Ω₀) (hγ : NormCX.mass hd Q ε h p x v w η a H γ ≠ 0) :
    ∀ e ∈ P7.ordered x (c₀ γ), U₀ e ≠ 0 ∧ (e.2.1.term = .z4 →
      ∃ B, unitChange L₀ p x η (P7.ask x w hd e) B v ≠ 0) := by
  have hn : unitStoppedRows L₀ p x w (c₀ γ) hd η v ≠ 0 := by
    intro he
    apply hγ
    rw [NormCX.mass,P4cx.cost,he,norm_zero,mul_zero,mul_zero,zero_mul,mul_zero]
  rw [unitStoppedRows,unitFixedProduct] at hn
  obtain ⟨hu,hv⟩ := mul_ne_zero_iff.mp hn
  intro e he
  obtain ⟨o,rfl⟩ := List.mem_iff_get.mp he
  let e := (P7.ordered x (c₀ γ)).get o
  have hU : U₀ e ≠ 0 := prod_ne_zero_iff.mp hu o (mem_univ _)
  refine ⟨hU, fun hz => ?_⟩
  have ha : A₀ e := by
    by_contra hh
    apply hU
    change e.2.1.term = .z4 at hz
    unfold unitFixedRow
    cases D6.index x e.1 e.2 <;> simp [hz,hh]
  have hs := prod_ne_zero_iff.mp hv o (mem_filter.mpr ⟨mem_univ _,ha⟩)
  by_contra! hh
  exact hs (sum_eq_zero fun B _ => mul_eq_zero_of_right _ (hh B))

theorem suppWin_le (e : P7.Entry d)
    (hch : e.2.1.ch = .phys ∨ e.2.1.ch = .aux ∨ e.2.1.ch = .mat)
    (hu : ∃ B, unitChange L₀ p x η (P7.ask x w hd e) B v ≠ 0) :
    e.2.1.suppWin.card ≤ g₀ + 2*e.2.1.rho := by
  obtain ⟨B,hB⟩ := hu
  cases halt : e.2.1.alt with
  | none => simp [RowD.suppWin,halt]
  | some pair =>
    obtain ⟨g,b⟩ := pair
    have hlen := allPos_slot_length_le hd x w (P7.ask x w hd e).idx e.2.1.rho
    have hl : la (D0.len d s₀) (lamK (D6.Grid L₀ p x).omegaK4 g (D0.buffer d s₀)) ≤ e.2.1.rho := by
      refine le_of_not_gt fun hh => hB ?_
      exact unitChange_short_z4_eq_zero_large_g hd Q ε h p x η (P7.ask x w hd e)
        B v hch halt hlen hh
    have hg : g ≤ g₀ + 2*e.2.1.rho := by
      exact_mod_cast affine_gap hd ε _ (grid_omegaK4_le_half hd ε h Q p x) g e.2.1.rho hl
    simp only [RowD.suppWin,halt,Nat.card_Icc]
    omega

theorem zWeight_le_affine (g j : ℕ) (hg : g ≤ g₀ + 2*j) :
    zWeight hd ε h j ≤ Real.exp (32*s₀*g₀ - 32*s₀*g) * zWeightTail hd ε h j := by
  have hr : 64*s₀ ≤ b₀/4 := by
    have hc : 0 < (D0.cap hd ε : ℝ) := by
      exact_mod_cast lt_of_lt_of_le (by decide : 0 < 97) (D0.cap_ge hd ε)
    have hl := ConcreteCA1.L.log_pos_of_two_le hd
    unfold D0.small aZ2
    field_simp
    linarith only [hl,mul_le_mul_of_nonneg_right (beta_le_tiny_log hd ε h) hc.le,mul_pos hl hc]
  have hk : (g : ℝ) ≤ (g₀ : ℝ) + 2*j := by exact_mod_cast hg
  have hx : Real.exp (-(b₀/2)) ^ j ≤
      Real.exp (32*s₀*g₀ - 32*s₀*g) * Real.exp (-(b₀/4) * j) := by
    rw [← Real.exp_nat_mul,← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    linarith only [mul_le_mul_of_nonneg_left hk (D0.small_pos hd h).le,
      mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg (α := ℝ) j)]
  have hn := inv_nonneg.mpr (rate_pos hd ε h).le
  unfold zWeight zWeightTail
  refine (mul_le_mul_of_nonneg_right (zLevel_le hd ε h j) hn).trans ?_
  have hl := mul_le_mul_of_nonneg_left hx
    (mul_nonneg (mul_nonneg (Real.exp_pos β₀).le (zRadius_nn hd ε h 0)) hn)
  exact le_trans (le_of_eq (by ring)) (hl.trans_eq (by ring))

theorem zWeight_paid (g j : ℕ) (hg : g ≤ g₀ + 2*j) (δ : ℝ) (hδ : δ ≤ 32*s₀) :
    Real.exp (δ * g) * zWeight hd ε h j ≤ Real.exp (32*s₀*g₀) * zWeightTail hd ε h j := by
  refine (mul_le_mul_of_nonneg_left (zWeight_le_affine hd ε h g j hg) (Real.exp_pos _).le).trans ?_
  rw [← mul_assoc,← Real.exp_add]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (zWeightTail_nn ..)
  linarith only [mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg (α := ℝ) g)]

end CritFPTAS.CA1V2J.P16.P16K3.ReqRead
end
