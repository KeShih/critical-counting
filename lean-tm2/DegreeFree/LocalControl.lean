import DegreeFree.Transport
import DegreeFree.Capacity

/-! Propagation through a full scan. Each step charges one unit of
remaining depth and the weighted square error of its two updates. -/

namespace CriticalCounting.Threshold
open Finset
noncomputable section

variable {d j : ℕ}

theorem blend_mono (hj : j < d) {l l' r r' : ℝ} (hl : l ≤ l') (hr : r ≤ r') :
    blend d j l r ≤ blend d j l' r' := by
  have h : (j:ℝ)+1 ≤ d := by exact_mod_cast hj
  exact div_le_div_of_nonneg_right
    (add_le_add (mul_le_mul_of_nonneg_left hl (by linarith)) hr) (by linarith)

theorem blend_add (d j : ℕ) (l r l' r' : ℝ) :
    blend d j (l+l') (r+r') = blend d j l r + blend d j l' r' := by
  unfold blend
  ring

theorem blend_self (hj : j < d) (b : ℝ) : blend d j b b = b := by
  have h : (j:ℝ) < d := by exact_mod_cast hj
  rw [blend,div_eq_iff (sub_ne_zero.mpr h.ne')]
  ring

theorem average_mono {f g : Fin d → ℝ} (h : ∀ i, f i ≤ g i) : average d f ≤ average d g :=
  div_le_div_of_nonneg_right (sum_le_sum fun i _ => h i) (Nat.cast_nonneg _)

theorem average_const (hd : 0 < d) (b : ℝ) : average d (fun _ => b) = b := by
  rw [average,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_div_cancel_left₀]
  exact_mod_cast hd.ne'

namespace Row
variable (s : Row d)

theorem blend_capacity (hd : 2 ≤ d) (hj : j < d) (m : ℝ) :
    blend d j (m * s.capacity (j+1) / (1 - 3/2*s.a j) + 1)
      (m * reserve (s.r j) / (1 - 3/2*s.a j) + 1) ≤ (m+1) * s.capacity j := by
  have h : (j:ℝ) < d := by exact_mod_cast hj
  have ht : 0 < 1 - 3/2*s.a j := by linarith [(s.coeff_bounds hd hj).2]
  rw [blend_add,blend_self hj]
  have hh : blend d j (m * s.capacity (j+1) / (1 - 3/2*s.a j))
      (m * reserve (s.r j) / (1 - 3/2*s.a j)) = m * s.capacity j := by
    rw [blend, ← mul_div_assoc, ← add_div, div_div, div_eq_iff
      (mul_pos ht (sub_pos.mpr h)).ne']
    linarith only [congrArg (m * ·) (s.capacity_step hd hj)]
  rw [hh]
  linarith only [s.one_le_capacity hd hj]

theorem update (hd : 2 ≤ d) (hj : j < d)
    {m e l r eL eR zL zR uL uR p : ℝ} (hm : 0 ≤ m) (hp : |p| ≤ s.a j)
    (hL : Control eL (m * s.capacity (j+1)) uL)
    (hR : Control eR (m * reserve (s.r j)) uR)
    (hl : l ≤ eL / (1 - |p|) + zL) (hr : r ≤ eR / (1 - |p|) + zR)
    (hzL : 0 ≤ zL ∧ zL ≤ 2) (hzR : 0 ≤ zR ∧ zR ≤ 2) (he : e ≤ blend d j l r) :
    Control e ((m+1) * s.capacity j) (blend d j (uL+2*zL^2) (uR+2*zR^2)) := by
  have ha := (s.coeff_bounds hd hj).2
  have h0 := mul_nonneg hm (s.capacity_nonneg hd hj)
  have h1 := mul_nonneg hm (zero_le_one.trans (reserve_bounds (s.r_bound j hj)).1)
  exact (Control.mix hj (hL.insert h0 hp ha hl hzL.1 hzL.2)
    (hR.insert h1 hp ha hr hzR.1 hzR.2)).mono he (s.blend_capacity hd hj m) le_rfl

end Row

theorem Block.update (s : Block d) (hd : 2 ≤ d) {e u : Fin d → ℝ} {m x : ℝ}
    (hm : 0 ≤ m) (h : ∀ i, Control (e i) (m * (s.row i).capacity 0) (u i))
    (hx : x ≤ average d e) :
    Control x (m * reserve s.initial) (average d u) := by
  refine (Control.avg h).mono hx ?_ le_rfl
  unfold average
  rw [← mul_sum, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (s.capacity hd) hm

#print axioms Row.update
#print axioms Block.update
end
end CriticalCounting.Threshold
