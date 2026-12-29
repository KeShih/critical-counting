import CritFPTAS.CA1V2_P16K3_ReqPrices
import CritFPTAS.CA1V2_P16K_P1_Graph

/-! Allocate the capped Z4 price to genuine reader-emitter edges.
A smaller set of possible emitters can only raise the charge per edge. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqRead
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 P16K P16K2 P16K2S
open scoped Classical
open altAgy altAgy.W2 altAgyR2
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4096

/-- A zero sum has only zero internal weights. Choosing factor one then
makes the multiplier antitone even for targets outside the set. -/
def edgeRatio (A S : ℝ) := if S ≤ A then 1 else A / S

theorem edgeRatio_nn {A S : ℝ} (hA : 0 ≤ A) : 0 ≤ edgeRatio A S := by
  unfold edgeRatio
  split
  · exact zero_le_one
  · rename_i hs
    exact div_nonneg hA (hA.trans (le_of_not_ge hs))

theorem edgeRatio_le {A S : ℝ} (hA : 0 ≤ A) : edgeRatio A S ≤ 1 := by
  unfold edgeRatio
  split
  · exact le_rfl
  · rename_i hs
    exact (div_le_one (hA.trans_lt (lt_of_not_ge hs))).mpr (le_of_not_ge hs)

theorem edgeRatio_mul {A S : ℝ} (hA : 0 ≤ A) : edgeRatio A S * S = min S A := by
  unfold edgeRatio
  split
  · rename_i hs
    exact (one_mul _).trans (min_eq_left hs).symm
  · rename_i hs
    have hS : 0 < S := hA.trans_lt (lt_of_not_ge hs)
    rw [div_mul_cancel₀ _ hS.ne',min_eq_right (le_of_not_ge hs)]

theorem edgeRatio_anti {A S T : ℝ} (hA : 0 ≤ A) (hst : S ≤ T) : edgeRatio A T ≤ edgeRatio A S := by
  by_cases hs : S ≤ A
  · rw [show edgeRatio A S = 1 from if_pos hs]
    exact edgeRatio_le hA
  · have ht : ¬T ≤ A := fun h => hs (hst.trans h)
    rw [edgeRatio,if_neg ht,edgeRatio,if_neg hs]
    exact div_le_div_of_nonneg_left hA (hA.trans_lt (lt_of_not_ge hs)) hst

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
local notation "L₀" => (plan hd Q ε h)
local notation "b₀" => (fun _ : ℕ => (rate hd ε h)⁻¹)
local notation "z₀" => (ReqRich.edgeW hd Q ε h p x w)
local notation "T₀" => (CanonPart d x.t)
local notation "G₀" => (Finset T₀)
local notation "f₀" => (canonPart L₀ p)

def targets (c : List (Part d x.t)) : G₀ :=
  univ.image (fun i : Fin c.length => f₀ (c.get i))

def edgeCap (e : P7.Entry d) : ℝ :=
  let a := min (z10RowBound hd Q ε h p x w b₀ e)
    (zRestricted hd Q ε h p x w e * (rate hd ε h)⁻¹)
  min (if e.2.1.ch = .mat then min a (matUniform hd ε h e.2.1) else a)
    (zChannelBound hd Q ε h p x w e)

local notation "a₀" => (edgeCap hd Q ε h p x w)
local notation "g₀" => (targets hd Q ε h p x)
local notation "Z₀" => (zPrice hd Q ε h p x w)

theorem edgeCap_nn (e : P7.Entry d) : 0 ≤ a₀ e := by
  have hb := inv_nonneg.mpr (rate_pos hd ε h).le
  have ha := le_min (z10RowBound_nonneg hd Q ε h p x w (bstar := b₀) (fun _ => hb) e)
    (mul_nonneg (zRestricted_nn hd Q ε h p x w e) hb)
  exact le_min (ite_nonneg (le_min ha (matUniform_nn ..)) ha) (zChannelBound_nn ..)

theorem edgeCap_uniform (e : P7.Entry d) :
    a₀ e ≤ ReqRich.uniform hd Q ε h p x (P7.ask x w hd e) :=
  (min_le_right _ _).trans (zChannelBound_uniform ..)

theorem edgeCap_fore (e : P7.Entry d) (hch : e.2.1.ch = .fore) :
    a₀ e ≤ zRestricted hd Q ε h p x w e * geomStar hd Q ε h x w e.2.1.pos := by
  have h₁ : a₀ e ≤ zChannelBound hd Q ε h p x w e := min_le_right _ _
  simp only [zChannelBound, if_pos hch] at h₁
  exact h₁.trans (min_le_right _ _)

theorem zPrice_eq_min (c : List (Part d x.t)) (e : P7.Entry d) :
    Z₀ c b₀ e = min (∑ i : Fin c.length, z₀ e (f₀ (c.get i))) (a₀ e) := by
  by_cases hm : e.2.1.ch = .mat <;>
    simp only [zPrice,zEdgeCap,edgeCap,hm,if_true,if_false,min_assoc,min_left_comm,min_comm]

def edgePrice (G : G₀) (e : P7.Entry d) (t : T₀) : ℝ :=
  edgeRatio (a₀ e) (∑ j ∈ G, z₀ e j) * z₀ e t

local notation "E₀" => (edgePrice hd Q ε h p x w)

theorem edgePrice_nn (G : G₀) (e : P7.Entry d) (t : T₀) : 0 ≤ E₀ G e t :=
  mul_nonneg (edgeRatio_nn (edgeCap_nn ..)) (ReqRich.edgeW_nonneg ..)

theorem edgePrice_le (G : G₀) (e : P7.Entry d) (t : T₀) : E₀ G e t ≤ z₀ e t :=
  mul_le_of_le_one_left (ReqRich.edgeW_nonneg ..) (edgeRatio_le (edgeCap_nn ..))

theorem edgePrice_le_z4EdgeW (G : G₀) (e : P7.Entry d) (t : T₀) :
    E₀ G e t ≤ z4EdgeW hd Q ε h p x w e t :=
  (edgePrice_le hd Q ε h p x w G e t).trans (ReqRich.edgeW_le hd Q ε h p x w e t)

theorem edgePrice_ne_zero (G : G₀) (e : P7.Entry d) (t : T₀) :
    E₀ G e t ≠ 0 → z4EdgeW hd Q ε h p x w e t ≠ 0 := by
  intro he hz
  exact he (le_antisymm ((edgePrice_le_z4EdgeW hd Q ε h p x w G e t).trans_eq hz)
    (edgePrice_nn hd Q ε h p x w G e t))

theorem edgePrice_anti {G K : G₀} (hs : G ⊆ K) (e : P7.Entry d) (t : T₀) :
    E₀ K e t ≤ E₀ G e t :=
  mul_le_mul_of_nonneg_right (edgeRatio_anti (edgeCap_nn ..)
    (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => ReqRich.edgeW_nonneg ..))) (ReqRich.edgeW_nonneg ..)

theorem edgePrice_sum (G : G₀) (e : P7.Entry d) :
    (∑ t ∈ G, E₀ G e t) = min (∑ t ∈ G, z₀ e t) (a₀ e) := by
  unfold edgePrice
  rw [← mul_sum,edgeRatio_mul (edgeCap_nn ..)]

theorem edgePrice_sum_uniform (G : G₀) (e : P7.Entry d) :
    (∑ t ∈ G, E₀ G e t) ≤ ReqRich.uniform hd Q ε h p x (P7.ask x w hd e) := by
  rw [edgePrice_sum]
  exact (min_le_right _ _).trans (edgeCap_uniform ..)

theorem edgePrice_sum_le (c : List (Part d x.t)) (e : P7.Entry d) :
    (∑ t ∈ g₀ c, E₀ (g₀ c) e t) ≤ Z₀ c b₀ e := by
  rw [edgePrice_sum,zPrice_eq_min]
  exact min_le_min (sum_image_le_of_nonneg fun _ _ => ReqRich.edgeW_nonneg ..) le_rfl

theorem edgePrice_sum_eq (c : List (Part d x.t))
    (hi : Function.Injective (fun i : Fin c.length => f₀ (c.get i))) (e : P7.Entry d) :
    (∑ t ∈ g₀ c, E₀ (g₀ c) e t) = Z₀ c b₀ e := by
  rw [edgePrice_sum,zPrice_eq_min,targets,sum_image hi.injOn]

theorem edgePrice_sum_get (c : List (Part d x.t))
    (hi : Function.Injective (fun i : Fin c.length => f₀ (c.get i))) (e : P7.Entry d) :
    (∑ i : Fin c.length, E₀ (g₀ c) e (f₀ (c.get i))) = Z₀ c b₀ e := by
  rw [← edgePrice_sum_eq hd Q ε h p x w c hi e]
  exact (sum_image hi.injOn).symm


/-- The envelope retains a nonvanishing delivered mass at an actual reader root. -/
theorem z4EdgeW_support {e : P7.Entry d} {t : T₀} (hne : z4EdgeW hd Q ε h p x w e t ≠ 0) :
    ∃ y ∈ D8.roots L₀ x (P7.ask x w hd e), ∃ lab ∈ canonDeliveries x w t,
      D8.massAt L₀ x (P7.ask x w hd e) y lab ≠ 0 := by
  by_contra ha
  apply hne
  unfold z4EdgeW
  dsimp only
  split
  · rfl
  · refine mul_eq_zero_of_right _ (sum_eq_zero (fun lab hl => ?_))
    unfold edgeMass
    refine sum_eq_zero fun y hy => mul_eq_zero_of_left ?_ _
    exact Classical.byContradiction fun hn => ha ⟨y,hy,lab,hl,hn⟩

theorem z4EdgeW_reads {c₁ c₂ : List (Part d x.t)} {e : P7.Entry d} (he : e ∈ P7.ordered x c₁)
    (hz : e.2.1.term = .z4) {J : Part d x.t} (hJ : J ∈ c₂) (hne : z4EdgeW hd Q ε h p x w e (f₀ J) ≠ 0) :
    Reads hd Q ε h x w c₁ c₂ := by
  obtain ⟨y,hy,lab,hl,hm⟩ := z4EdgeW_support hd Q ε h p x w hne
  rw [canonDeliveries_canonPart] at hl
  obtain ⟨n,hn,rfl⟩ := mem_image.mp hl
  exact ⟨e,he,hz,y,hy,_,mem_image_of_mem _ ((mem_sent_iff x w c₂ n).mpr ⟨J,hJ,hn⟩),hm⟩

theorem edgePrice_reads (G : G₀) {c₁ c₂ : List (Part d x.t)}
    {e : P7.Entry d} (he : e ∈ P7.ordered x c₁) (hz : e.2.1.term = .z4)
    {J : Part d x.t} (hJ : J ∈ c₂) (hne : E₀ G e (f₀ J) ≠ 0) :
    Reads hd Q ε h x w c₁ c₂ :=
  z4EdgeW_reads hd Q ε h p x w he hz hJ (edgePrice_ne_zero hd Q ε h p x w G _ _ hne)

end CritFPTAS.CA1V2J.P16.P16K3.ReqRead
end
