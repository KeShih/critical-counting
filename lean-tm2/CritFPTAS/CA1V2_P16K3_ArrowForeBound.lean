import CritFPTAS.CA1V2_P16K3_ArrowForeBase
import CritFPTAS.CA1V2_P16K3_MatEnergy
import CritFPTAS.CA1V2_P16K3_ArrowLabel
import CritFPTAS.CA1V2_P16K3_ArrowLoad

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.Arrow.ForeBound
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 altAgy altAgy.W2
open P16K P16K.P3acx NormCX P7K
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 4096

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d) (w : Word d x.t)
    (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
local notation "L₀" => (plan hd Q ε h)
local notation "ν₀" => (D0.tube hd ε h)
local notation "D₀" => (Multi.Signal.divisor hd Q ε h p x w η)
local notation "s₀" => (D0.small hd ε)
local notation "δ₀" => (δK hd ε h)
local notation "Z₀" => (corrected hd Q ε h p x w η)
local notation "V₀" => (V hd Q ε h p x w η)
local notation "Λ₀" => (Subtype (fun l => l ∈ labelMenu L₀ x w))

/-- The raw weight of a forecast label. Change terms never occur on the
optional support so they receive zero weight. -/
def f (l : Λ₀) : ℝ :=
  if l.val.2.2.1.ch = .fore ∧ l.val.2.2.1.term ≠ .z4 then
    Z₀ l.val.1 l.val.2.1 l.val.2.2.1.term else 0
local notation "f₀" => (f hd Q ε h p x w η)

theorem f_nn (l : Λ₀) : 0 ≤ f₀ l := by
  unfold f
  split
  · exact corrected_nn hd Q ε h p x w η _ _ _
  · exact le_rfl

theorem fore_alt {L : Plan d} {x : Instc d} {w : Word d x.t}
    (l : ↥(labelMenu L x w)) (hc : l.val.2.2.1.ch = .fore) (hz : l.val.2.2.1.term ≠ .z4) :
    l.val.2.2.1.alt = none := by
  have hq := LinkForm.back_of_mem ((mem_labelMenu _).mp l.property)
    (by simp [D4.short,hc]) hz
  rw [hq.1]; rfl

private theorem price_exp (j : Fin x.t) (s : Fin d) (e : P7.Entry d)
    (he : LinkForm.Back x w j.val s (S2w.unw e.2)) :
    Real.exp (MatJoint.charge hd ε h e.2.1) ≤
      Real.exp (1 + s₀ + 20 * s₀) * Real.exp (ν₀ * (foreTermKappa e.2.1.term : ℝ)) := by
  have hcost : MatJoint.charge hd ε h e.2.1 =
      ν₀ * ((foreTermKappa e.2.1.term + 1 : ℕ) : ℝ) + δ₀ + 20 * s₀ := by
    change MatJoint.charge hd ε h (S2w.unw e.2).1 =
      ν₀ * ((foreTermKappa (S2w.unw e.2).1.term + 1 : ℕ) : ℝ) + δ₀ + 20 * s₀
    rw [he.1]
    rcases he.2 with h₀ | ⟨r,_,h₀⟩ | ⟨r,_,h₀⟩ <;>
      rw [h₀] <;> simp [MatJoint.charge, P16K3.Terminal.size, D4.annotate, D4.vacant,
        RowD.kappa, RowD.suppWin, foreTermKappa] <;> ring
  rw [hcost, ← Real.exp_add, Real.exp_le_exp, Nat.cast_add, Nat.cast_one]
  have hν : ν₀ ≤ 1 := (D0.tube_le_forecastCap hd ε h).trans (min_le_left _ _)
  have hδ : δ₀ ≤ s₀ := D0.etaE_le_small hd ε h (D0.tolerance hd ε h)
  linarith only [hν,hδ]

private theorem rebate_eq (j : Fin x.t) (s : Fin d) (e : P7.Entry d)
    (he : LinkForm.Back x w j.val s (S2w.unw e.2))
    (hi : D6.index x e.1 e.2 = some (.inr (j.castSucc,s))) :
    rebate x D₀ e = if ∃ r, e.2.1.term = .n16E r then (D₀ j.castSucc)⁻¹ else 1 := by
  have hmark : marked e ↔ ∃ r, e.2.1.term = .n16E r := by
    have ht : e.2.1.term = .static ∨
        (∃ r < D4.depth x w j.val s, e.2.1.term = .n16A r) ∨
        ∃ r < D4.depth x w j.val s, e.2.1.term = .n16E r := he.2
    rcases ht with ht | ⟨r,_,ht⟩ | ⟨r,_,ht⟩ <;> simp [marked,ht]
  have hi' : issuing x e = j.castSucc := by unfold issuing; rw [hi]; rfl
  simp only [rebate, hmark, hi']

theorem fore_major (e : P7.Entry d) (l : Λ₀) (he : S2w.unw e.2 = l.val.2.2)
    (hc : e.2.1.ch = .fore) (hz : e.2.1.term ≠ .z4) :
    Real.exp (MatJoint.charge hd ε h e.2.1) * rowMajor hd Q ε h p x w η D₀ e ≤
      D0.Time.foreRow hd ε * f₀ l := by
  have hmem := (mem_labelMenu _).mp l.property
  rw [← he] at hmem
  have hn : D4.short (S2w.unw e.2).1 = false := by
    change D4.short e.2.1 = false
    simp [D4.short,hc]
  have hback := LinkForm.back_of_mem hmem hn hz
  let j := l.val.1
  let s := l.val.2.1
  have hi : D6.index x e.1 e.2 = some (.inr (j.castSucc,s)) := by
    change D6.index x e.1 (S2w.unw e.2) = _
    rw [hback.1]
    unfold D6.index D6.atFin
    simp [D4.annotate, D4.vacant, j, s, Nat.lt_succ_of_lt l.val.1.isLt, l.val.2.1.isLt]
    exact Fin.ext rfl
  have hraw := unitFixedRow_fore_le hd Q ε h p x w η e hc hz hi
  have hD := Multi.Signal.divisor_pos hd Q ε h p x w η j.castSucc
  have hreb : 0 ≤ rebate x D₀ e := by
    rw [rebate_eq hd Q ε h p x w η j s e hback hi]
    split <;> positivity
  have hm := mul_le_mul (price_exp hd ε h x w j s e hback)
    (mul_le_mul_of_nonneg_right hraw hreb) (mul_nonneg (norm_nonneg _) hreb)
    (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
  unfold rowMajor
  refine hm.trans_eq ?_
  rw [rebate_eq hd Q ε h p x w η j s e hback hi, f, ← he,
    if_pos (show (S2w.unw e.2).1.ch = .fore ∧ (S2w.unw e.2).1.term ≠ .z4 from ⟨hc,hz⟩)]
  unfold corrected D0.Time.foreRow LinkForm.terminalF
  have rearrange (A B C D E : ℝ) : A * B * (C * D * E) = C * A * (B * D * E) := by ring
  exact rearrange _ _ _ _ _

theorem f_pos (e : P7.Entry d) (l : Λ₀) (he : S2w.unw e.2 = l.val.2.2)
    (hc : e.2.1.ch = .fore) (hz : e.2.1.term ≠ .z4)
    (hne : unitFixedRow L₀ p x w hd η e ≠ 0) : 0 < f₀ l := by
  have hr : 0 < rebate x D₀ e := by
    unfold rebate
    split
    · exact inv_pos.mpr (Multi.Signal.divisor_pos hd Q ε h p x w η _)
    · exact zero_lt_one
  have hf : 0 < D0.Time.foreRow hd ε * f₀ l :=
    lt_of_lt_of_le (mul_pos (Real.exp_pos _) (mul_pos (norm_pos_iff.mpr hne) hr))
      (fore_major hd Q ε h p x w η e l he hc hz)
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hp : 0 ≤ D0.Time.foreRow hd ε :=
    mul_nonneg (by linarith only [hd'] : 0 ≤ (d : ℝ) - 1) (Real.exp_pos _).le
  exact pos_of_mul_pos_right hf hp

private theorem slot_mass (j : Fin x.t) (s : Fin d) (U : Finset Λ₀)
    (hU : ∀ l ∈ U, l.val.1 = j ∧ l.val.2.1 = s) :
    ∑ l ∈ U, f₀ l ≤ ∑ t ∈ LinkForm.menu x w j s, Z₀ j s t := by
  let P := fun l : Λ₀ => l.val.2.2.1.ch = .fore ∧ l.val.2.2.1.term ≠ .z4
  let S := U.filter P
  let t := fun l : Λ₀ => l.val.2.2.1.term
  have hb (l) (hl : l ∈ S) : LinkForm.Back x w j.val s l.val.2.2 := by
    obtain ⟨hu,hc,hz⟩ := mem_filter.mp hl
    obtain ⟨rfl,rfl⟩ := hU l hu
    exact LinkForm.back_of_mem ((mem_labelMenu _).mp l.property)
      (by simp [D4.short,hc]) hz
  have hsub : S.image t ⊆ LinkForm.menu x w j s := by
    intro r hr
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hr
    exact (LinkForm.mem_menu x w j s _).mpr (hb l hl).2
  have hinj : Set.InjOn t ↑S := by
    intro l hl l' hl' hh
    obtain ⟨hp,hs⟩ := hU l (mem_filter.mp hl).1
    obtain ⟨hp',hs'⟩ := hU l' (mem_filter.mp hl').1
    refine Subtype.ext (Prod.ext (hp.trans hp'.symm) (Prod.ext (hs.trans hs'.symm) ?_))
    rw [(hb l hl).1,(hb l' hl').1]
    change l.val.2.2.1.term = l'.val.2.2.1.term at hh
    rw [hh]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub
    (fun r _ _ => corrected_nn hd Q ε h p x w η j s r))
  rw [sum_image hinj]
  have he : ∑ l ∈ S, f₀ l = ∑ l ∈ U, f₀ l := by
    refine sum_subset (filter_subset P U) ?_
    intro l hl hn
    have hz : ¬ P l := fun h => hn (mem_filter.mpr ⟨hl,h⟩)
    rw [f,if_neg hz]
  rw [← he]
  refine le_of_eq (sum_congr rfl fun l hl => ?_)
  obtain ⟨hu,hp⟩ := mem_filter.mp hl
  obtain ⟨hj,hs⟩ := hU l hu
  rw [f, if_pos hp, hj, hs]

theorem mass (j : Fin x.t) :
    ∑ l ∈ univ.filter (fun l : Λ₀ => l.val.1 = j), f₀ l ≤ V₀ j := by
  rw [← sum_fiberwise _ (fun l : Λ₀ => l.val.2.1) f₀]
  refine sum_le_sum fun s _ => slot_mass hd Q ε h p x w η j s _ ?_
  exact fun _ hl => ⟨(mem_filter.mp (mem_filter.mp hl).1).2, (mem_filter.mp hl).2⟩

end CritFPTAS.CA1V2J.P16.P16K3.Arrow.ForeBound
