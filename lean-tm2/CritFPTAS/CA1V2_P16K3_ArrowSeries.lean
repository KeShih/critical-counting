import CritFPTAS.CA1V2_P16K3_LinkTotal
import CritFPTAS.CA1V2_P16_alt_agy_Replay

/-! # Summing the padded optional profiles over degree, length and gap

The unweighted route estimate is applied on each degree fibre before
inserting the extra degree factor for the front-row menu.
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.Arrow
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 altAgy altAgy.ETilt LinkSum
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 4096

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
local notation "L₀" => plan hd Q ε h
local notation "s₀" => D0.small hd ε
local notation "ν₀" => D0.tube hd ε h
local notation "R₀" => (Real.exp (-4 * s₀) * Real.exp s₀)
local notation "A₀" => SCAn.A20.a20C (PhiConst2.ε0 (D0.layout hd ε))

def profileDegree (K : ℝ) := degreePrice hd ε h 1 * (K * replayUnit d)
def profilePrice (K : ℝ) := 2 * A₀ * totalPrice hd ε h 1 R₀ * (K * replayUnit d)

include h in
theorem a20_pos : 0 < A₀ :=
  SCAn.A20.a20C_pos (by
    change 0 < s₀ / (2 * D0.tagPrice d s₀)
    exact div_pos (D0.small_pos hd h) (mul_pos (by norm_num) (D0.tagPrice_pos hd _)))

include h in
theorem profile_gap_lt : gapPrice hd ε R₀ < 1 := by
  unfold gapPrice
  rw [← Real.exp_add,← Real.exp_add,Real.exp_lt_one_iff]
  linarith only [D0.small_pos hd h]

theorem profileDegree_nn {K : ℝ} (hK : 0 ≤ K) : 0 ≤ profileDegree hd ε h K :=
  mul_nonneg (mul_nonneg (linkBase_nonneg hd ε h zero_le_one) (Real.exp_pos _).le)
    (mul_nonneg hK (replayUnit_pos d).le)

theorem profilePrice_nn {K : ℝ} (hK : 0 ≤ K) : 0 ≤ profilePrice hd ε h K := by
  have hp := a20_pos hd ε h
  have hb : 0 ≤ degreePrice hd ε h 1 :=
    mul_nonneg (linkBase_nonneg hd ε h zero_le_one) (Real.exp_pos _).le
  have hp₀ := pref_pos hd ε h
  have hl := sub_pos.mpr (ETilt.rates hd ε h).1.1
  have hg := sub_pos.mpr (profile_gap_lt hd ε h)
  have hr := replayUnit_pos d
  unfold profilePrice totalPrice
  positivity

theorem profile_series (p : Par) (x : Instc d)
    (hr : 1 ≤ p.R) (ht : (L₀).block.g + 1 < x.t)
    (j : Fin x.t) (S : Finset (P21.Path.Index d x.t × Part d x.t))
    (W : P21.Path.Index d x.t × Part d x.t → ℝ)
    (hw : ∀ e, 0 ≤ W e)
    (hS : ∀ e ∈ S, FreeIso L₀ p x e.1 e.2 ∧ e.2.recd.base.tmark = j.val)
    {K F : ℝ} (hK : 0 ≤ K) (hF : 0 ≤ F)
    (hroute : ∀ k l G, ∀ z ∈ P12.profiles hd ε h k l G, ∀ idx, ∀ T ⊆ S,
      (∀ e ∈ T, e.1 = idx ∧ e.2.recd.base.kDeg = k ∧ e.2.recd.base.lCont = l ∧
        e.2.recd.base.Gst = G ∧ P12.FitsProfile e.2 z) →
      ∑ e ∈ T, W e ≤ routePrice hd Q ε h 1 (Real.exp (-4 * s₀)) (2 * A₀ * F) k l G z)
    (hTube : ν₀ * profileDegree hd ε h K ≤ 1 / 2) :
    ∑ e ∈ S, (K * replayUnit d) ^ e.2.recd.base.kDeg *
      (Real.exp (2 * s₀ * (pad hd ε e.2.recd.base : ℝ)) * W e) ≤
      profilePrice hd ε h K * ν₀ * F := by
  have hR0 : 0 ≤ R₀ := by positivity
  have hgap := profile_gap_lt hd ε h
  have hbase := profileDegree_nn hd ε h hK
  have hF0 := mul_nonneg (mul_nonneg (show (0:ℝ) ≤ 2 by norm_num) (a20_pos hd ε h).le) hF
  have hslice' := route_slice hd Q ε h p x hr ht j S W hw hS zero_le_one
    (Real.exp_pos (-4 * s₀)).le (le_refl R₀) hF0 hroute
  have hslice (k l G : ℕ) :
      ∑ e ∈ S.filter (fun e =>
          e.2.recd.base.kDeg = k ∧ e.2.recd.base.lCont = l ∧ e.2.recd.base.Gst = G),
        (K * replayUnit d) ^ e.2.recd.base.kDeg *
          (Real.exp (2 * s₀ * (pad hd ε e.2.recd.base : ℝ)) * W e) ≤
        (if 1 ≤ k then
          pref hd ε h * (ν₀ * profileDegree hd ε h K) ^ k *
            (cont hd ε) ^ l * (gapPrice hd ε R₀) ^ G * (2 * A₀ * F)
        else 0) := by
    have hc := pow_nonneg (mul_nonneg hK (replayUnit_pos d).le) k
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left (hslice' k l G) hc).trans_eq ?_)
    · rw [mul_sum]
      refine le_of_eq (sum_congr rfl fun e he => ?_)
      rw [(mem_filter.mp he).2.1]
    · unfold profileDegree
      split
      · simp only [mul_pow]; ring
      · rw [mul_zero]
  set Kmax : ℕ := S.sup (fun xI => xI.2.recd.base.kDeg) + 1
  set Lmax : ℕ := S.sup (fun xI => xI.2.recd.base.lCont) + 1
  set Gmax : ℕ := S.sup (fun xI => xI.2.recd.base.Gst) + 1
  -- Partition `S` by `(kDeg, lCont, Gst)`
  have hpart : ∑ xI ∈ S, (K * replayUnit d) ^ xI.2.recd.base.kDeg * (Real.exp (2 * D0.small hd ε * (pad hd ε xI.2.recd.base : ℝ)) * W xI) =
      ∑ k ∈ range Kmax, ∑ l ∈ range Lmax, ∑ G ∈ range Gmax,
        ∑ xI ∈ S.filter (fun xI =>
            xI.2.recd.base.kDeg = k ∧ xI.2.recd.base.lCont = l ∧ xI.2.recd.base.Gst = G),
          (K * replayUnit d) ^ xI.2.recd.base.kDeg * (Real.exp (2 * D0.small hd ε * (pad hd ε xI.2.recd.base : ℝ)) * W xI) := by
    let key : P21.Path.Index d x.t × Part d x.t → ℕ × ℕ × ℕ := fun xI =>
      (xI.2.recd.base.kDeg, xI.2.recd.base.lCont, xI.2.recd.base.Gst)
    have hfib := Finset.sum_fiberwise_of_maps_to (s := S)
      (t := (range Kmax) ×ˢ ((range Lmax) ×ˢ (range Gmax))) (g := key)
      (f := fun xI => (K * replayUnit d) ^ xI.2.recd.base.kDeg * (Real.exp (2 * D0.small hd ε * (pad hd ε xI.2.recd.base : ℝ)) * W xI))
      (fun xI hxI => mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := fun y : P21.Path.Index d x.t × Part d x.t => y.2.recd.base.kDeg) hxI)),
        mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := fun y : P21.Path.Index d x.t × Part d x.t => y.2.recd.base.lCont) hxI)),
          mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := fun y : P21.Path.Index d x.t × Part d x.t => y.2.recd.base.Gst) hxI))⟩⟩)
    rw [← hfib, sum_product]
    refine sum_congr rfl fun k _ => ?_
    rw [sum_product]
    refine sum_congr rfl fun l _ => sum_congr rfl fun G _ => ?_
    refine sum_congr ?_ fun _ _ => rfl
    ext xI; simp [key]
  -- Sum over `(k, l, G)` via `triple_geom_sum_le`
  rw [hpart]
  refine (sum_le_sum fun k _ => sum_le_sum fun l _ => sum_le_sum fun G _ => hslice k l G).trans ?_
  have hpull :
      ∑ k ∈ range Kmax, ∑ l ∈ range Lmax, ∑ G ∈ range Gmax,
        (if 1 ≤ k then
          pref hd ε h * (D0.tube hd ε h * profileDegree hd ε h K) ^ k *
            (cont hd ε) ^ l * (gapPrice hd ε R₀) ^ G * (2 * A₀ * F)
        else 0) =
      pref hd ε h * (2 * A₀ * F) *
        ∑ k ∈ range Kmax, ∑ l ∈ range Lmax, ∑ G ∈ range Gmax,
          (if 1 ≤ k then
            (D0.tube hd ε h * profileDegree hd ε h K) ^ k * (cont hd ε) ^ l * (gapPrice hd ε R₀) ^ G
          else 0) := by
    rw [Finset.mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine sum_congr rfl fun l _ => ?_
    rw [Finset.mul_sum]
    refine sum_congr rfl fun G _ => ?_
    by_cases hk : 1 ≤ k
    · simp only [hk, ↓reduceIte]; ring
    · simp only [hk, ↓reduceIte, mul_zero]
  rw [hpull]
  have htrip := triple_geom_sum_le
    (mul_nonneg (D0.tube_pos hd ε h).le hbase) hTube
    (mul_pos (optLRate_pos hd ε) (Real.exp_pos _)).le (ETilt.rates hd ε h).1.1
    (mul_nonneg hR0 (Real.exp_pos _).le) hgap Kmax Lmax Gmax
  refine (mul_le_mul_of_nonneg_left htrip (mul_nonneg (pref_pos hd ε h).le hF0)).trans (le_of_eq ?_)
  unfold profilePrice totalPrice profileDegree cont gapPrice
  ring

end CritFPTAS.CA1V2J.P16.P16K3.Arrow
end
