import CritFPTAS.CA1V2_P16K3_InwardSites
import CritFPTAS.CA1V2_P16_Envelope

/-! The obstacle neighborhoods are short intervals in both directions. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.Inward
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 altAgy altAgy.W2 P21
open Classical P16K P16K.P3acx P16K.V2CX
set_option autoImplicit false
set_option maxHeartbeats 710000
set_option maxRecDepth 4096

variable {d m t : ℕ}

private theorem schur_pad (g : ℕ) (hg : 1 ≤ g) (U : Fin (t+1) → ℝ)
    (hu : ∀ j, 0 ≤ U j) :
    (∑ i : Fin (t+1), (∑ j ∈ univ.filter
      (fun j : Fin (t+1) => j.val ∈ padIv g i.val i.val), U j) ^ 2) ≤
      ((g : ℝ)+1)^2 * ∑ j, U j ^ 2 := by
  let K := fun i j : Fin (t+1) => if j.val ∈ padIv g i.val i.val then (1 : ℝ) else 0
  have hrow (i : Fin (t+1)) : ∑ j, K i j ≤ (g : ℝ)+1 := by
    unfold K
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    norm_cast
    refine (card_le_card_of_injOn Fin.val (t := padIv g i.val i.val)
      (fun j hj => (mem_filter.mp hj).2) Fin.val_injective.injOn).trans ?_
    rw [padIv,ell0,Nat.card_Icc]
    omega
  have hcol (j : Fin (t+1)) : ∑ i, K i j ≤ (g : ℝ)+1 := by
    unfold K
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    norm_cast
    refine (card_le_card_of_injOn Fin.val (t := Icc (j.val+1-g) (j.val+1))
      (fun i hi => ?_) Fin.val_injective.injOn).trans ?_
    · have hh := (mem_filter.mp hi).2
      have hI : i.val - 1 ≤ j.val ∧ j.val ≤ i.val + g - 1 := mem_Icc.mp hh
      have hle : j.val + 1 ≤ i.val + g := by
        have e := Nat.add_le_add_right hI.2 1
        rwa [Nat.sub_add_cancel (hg.trans (Nat.le_add_left g i.val))] at e
      exact mem_Icc.mpr ⟨Nat.sub_le_iff_le_add.mpr hle, Nat.sub_le_iff_le_add.mp hI.1⟩
    · rw [Nat.card_Icc]
      omega
  have hK (i j) : 0 ≤ K i j := by unfold K; split <;> simp
  have hs := Envelope.schur K U (by positivity : 0 ≤ (g : ℝ)+1)
    (by positivity : 0 ≤ (g : ℝ)+1) hK hu hrow hcol
  simpa only [K,ite_mul,one_mul,zero_mul,← sum_filter,sq] using hs

variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (F : List (Part d x.t) → Prop)
local notation "L₀" => (plan hd Q ε h)
local notation "W₀" => (Word d x.t)
local notation "H₀" => (D6.Sample L₀ p x)
local notation "A₀" => (D7.Cover L₀ p x)

def timeSquare (w : W₀) (η : H₀) (a : A₀) : ℝ :=
  ∑ j : Fin (x.t+1), (∑ z ∈ (universeW L₀ p x w).filter (fun z =>
    F z.2 ∧ j ∈ Fibre.footprint L₀ z.2), rawCost hd Q ε h p x w η a z)^2

theorem squares_le (hr : 1 ≤ p.R) (w : W₀) (η : H₀) (a : A₀) :
    (∑ i : Fin (x.t+1), load hd Q ε h p x F w η a i.val ^ 2) ≤
      (((L₀).block.g : ℝ)+1)^2 * timeSquare hd Q ε h p x F w η a := by
  let B := fun j : Fin (x.t+1) => (universeW L₀ p x w).filter (fun z =>
    F z.2 ∧ j ∈ Fibre.footprint L₀ z.2)
  let R := rawCost hd Q ε h p x w η a
  let U := fun j => ∑ z ∈ B j, R z
  have ht := D0.tube_pos hd ε h
  have hR (z : Tag d x.t) : 0 ≤ R z := by unfold R rawCost; positivity
  have hU (j) : 0 ≤ U j := sum_nonneg fun z _ => hR z
  refine le_trans ?_ (schur_pad (L₀).block.g
    (le_trans (by decide : 1 ≤ 2) (padded hd Q ε h)) U hU)
  refine sum_le_sum fun i _ => pow_le_pow_left₀ ?_ ?_ 2
  · exact sum_nonneg fun z _ => by unfold cost; positivity
  · refine (load_le_near hd Q ε h p x F hr w η a i).trans ?_
    let S := univ.filter (fun j : Fin (x.t+1) => j.val ∈ padIv (L₀).block.g i.val i.val)
    refine le_trans ?_ (I14.sum_biUnion_le_of_nonneg S B R hR)
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun z _ _ => hR z)
    intro z hz
    obtain ⟨hA,hf,j,hj,hp⟩ := mem_filter.mp hz
    exact mem_biUnion.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,hp⟩,mem_filter.mpr ⟨hA,hf.1,hj⟩⟩

end CritFPTAS.CA1V2J.P16.P16K3.Inward
end
