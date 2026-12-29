import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P16K3_Norm_cx_Issuer
import CritFPTAS.CA1V2_P16_Truth_cx_Split

/-! Forecast calibration for single-site deletion. The comparison at radius
one follows ForecastCap. The factor of two in the last step permits the
uniform multiplier bound d in P3acx.collision_le. -/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.NormCX.Issuer
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SCProb Predict P16 P16K
open altAgy altAgy.W2 P16K.P3acx P16K.V2CX
open scoped Classical
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
set_option autoImplicit false

private theorem scalar_bounds {D P C a p c E t χ ξ : ℝ}
    (ht : 0 ≤ t) (he : 0 ≤ E) (hξ : 0 < ξ) (hp : 0 ≤ p)
    (ha : a ≤ D) (hv : p ≤ P) (hc : c ≤ C)
    (hcaps : t ≤ min (1 / (2 * (1 + |D|)))
      (min (Real.sqrt (ξ / (8 * (1 + P ^ 2) * (E + 1)))) (χ / (32 * (1 + |C|))))) :
    t * a ≤ 1 / 2 ∧ 4 * (2 * (p * t) ^ 2 * (E + 1)) ≤ ξ ∧ 4 * (c * t) ≤ χ / 8 := by
  obtain ⟨h₁, hrest⟩ := le_min_iff.mp hcaps
  obtain ⟨h₂, h₃⟩ := le_min_iff.mp hrest
  have hmain := (le_div_iff₀ (by positivity)).mp h₁
  have hdisc := (le_div_iff₀ (by positivity)).mp h₃
  have hvar := pow_le_pow_left₀ ht h₂ 2
  rw [Real.sq_sqrt (by positivity), le_div_iff₀ (by positivity)] at hvar
  refine ⟨?_, ?_, ?_⟩
  · have hx : a ≤ 1 + |D| :=
      (ha.trans (le_abs_self D)).trans (le_add_of_nonneg_left zero_le_one)
    rw [le_div_iff₀ (by norm_num)]
    calc
      t * a * 2 ≤ t * (1 + |D|) * 2 := by gcongr
      _ = t * (2 * (1 + |D|)) := by ring
      _ ≤ 1 := hmain
  · have hx : p ^ 2 ≤ 1 + P ^ 2 :=
      (pow_le_pow_left₀ hp hv 2).trans (le_add_of_nonneg_left zero_le_one)
    calc
      _ = t ^ 2 * (8 * p ^ 2 * (E + 1)) := by ring
      _ ≤ t ^ 2 * (8 * (1 + P ^ 2) * (E + 1)) := by gcongr
      _ ≤ ξ := hvar
  · have hx : c ≤ 1 + |C| :=
      (hc.trans (le_abs_self C)).trans (le_add_of_nonneg_left zero_le_one)
    rw [le_div_iff₀ (by norm_num)]
    calc
      4 * (c * t) * 8 ≤ 4 * ((1 + |C|) * t) * 8 := by gcongr
      _ = t * (32 * (1 + |C|)) := by ring
      _ ≤ χ := hdisc

variable {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε)

private theorem price_bounds (ht : D0.tube hd ε h ≤ 1) :
    optDegBase hd ε h ≤ Rates.degree hd ε 1 ∧
    C_rPred hd ε h ≤ Rates.pred hd ε h 1 ∧
    Rates.loss hd ε h (D0.tube hd ε h) ≤ Rates.loss hd ε h 1 := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  have hd0 := sub_nonneg.mpr hd'
  have hs := optTilt_pos hd ε
  have hs1 := sub_pos.mpr (optTilt_lt_one hd ε h)
  have hdg : optDegBase hd ε h ≤ Rates.degree hd ε 1 := by
    have hB : 0 ≤ ((d : ℝ) - 1) * |D0.proj5 hd ε| := mul_nonneg hd0 (abs_nonneg _)
    unfold optDegBase Rates.degree
    dsimp only
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    gcongr
  have hpf : optPref hd ε h ≤ Rates.pref hd ε 1 := by
    unfold optPref Rates.pref
    dsimp only
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    gcongr
  have hn : n16ASumConst hd ε h ≤ Rates.levels hd ε h 1 := by
    have hδ : 0 < (D0.stops hd ε h).δW := by
      change 0 < D0.levelRate hd / 16
      exact div_pos (D0.levelRate_pos hd) (by norm_num)
    have hq := inv_pos.mpr (sub_pos.mpr
      (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (half_pos hδ))))
    unfold n16ASumConst Rates.levels
    exact max_le_max (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr ht) hq.le)) le_rfl
  have hL := inv_pos.mpr (sub_pos.mpr (optLRate_lt_one hd ε h))
  have hG := inv_pos.mpr (sub_pos.mpr (optGRate_lt_one hd ε))
  have hdg0 := optDegBase_nonneg hd ε h
  have hpf0 := optPref_pos hd ε h
  have hn0 := n16ASumConst_nonneg hd ε h
  have hdg1 := hdg0.trans hdg
  have hpf1 := hpf0.le.trans hpf
  have hn1 := hn0.trans hn
  let L := (1 - optLRate hd ε)⁻¹
  let G := (1 - optGRate hd ε)⁻¹
  have hL0 : 0 < L := hL
  have hG0 : 0 < G := hG
  refine ⟨hdg, ?_, ?_⟩
  · change (d : ℝ) * (2 * optPref hd ε h * optDegBase hd ε h * L * G) * n16ASumConst hd ε h ≤
      (d : ℝ) * (2 * Rates.pref hd ε 1 * Rates.degree hd ε 1 * L * G) * Rates.levels hd ε h 1
    gcongr
  · let g := D0.gap d (D0.small hd ε)
    let k := D0.span d (D0.small hd ε) + 2 * g + 4
    let A := 8 * (k : ℝ) * L * G + 4 * L ^ 2 * G + 4 * L * G ^ 2 +
      2 * (4 * (g : ℝ) + 1) * L * G
    let B := Real.sqrt (2 * SCB25.cPiB25 d * (D0.envelope hd ε h + 1))
    have hA : 0 ≤ A := by unfold A; positivity
    have hB : 0 ≤ B := Real.sqrt_nonneg _
    change ((d : ℝ) - 1) * (d : ℝ) * optPref hd ε h * n16ASumConst hd ε h *
        (optDegBase hd ε h * A) * B ≤
      ((d : ℝ) - 1) * (d : ℝ) * Rates.pref hd ε 1 * Rates.levels hd ε h 1 *
        (Rates.degree hd ε 1 * A) * B
    gcongr

/-- The right side of the D0 forecast projection, written using the
radius-dependent rates so that it also works before that revision. -/
def cap : ℝ :=
  min 1 (min (1 / (2 * (1 + |Rates.degree hd ε 1|)))
    (min (Real.sqrt ((D0.tolerance hd ε h).ξ /
      (8 * (1 + Rates.pred hd ε h 1 ^ 2) * (D0.envelope hd ε h + 1))))
      ((D0.tolerance hd ε h).χ / (32 * (1 + |Rates.loss hd ε h 1|)))))

theorem bounds (hcap : D0.tube hd ε h ≤ cap hd ε h) :
    D0.tube hd ε h * optDegBase hd ε h ≤ 1 / 2 ∧
    4 * (2 * (C_rPred hd ε h * D0.tube hd ε h) ^ 2 * (D0.envelope hd ε h + 1)) ≤
      (D0.tolerance hd ε h).ξ ∧
    4 * (Rates.loss hd ε h (D0.tube hd ε h) * D0.tube hd ε h) ≤ (D0.tolerance hd ε h).χ / 8 := by
  unfold cap at hcap
  obtain ⟨h₁, h₂⟩ := le_min_iff.mp hcap
  obtain ⟨hdg, hv, hc⟩ := price_bounds hd ε h h₁
  exact scalar_bounds (D0.tube_pos hd ε h).le (D0.envelope_pos hd ε h).le
    (D0.tolerance_pos hd ε h).2.2.2.1 (C_rPred_nonneg hd ε h) hdg hv hc h₂


local notation "τ₀" => (D0.tolerance hd ε h)
local notation "r₀" => (D0.tube hd ε h)
local notation "C₀" => (Real.sqrt (2 * cPiB25 d * (D0.envelope hd ε h + 1)))

theorem factor_price (hcap : r₀ ≤ cap hd ε h) :
    (d : ℝ) * factor hd ε h * C₀ ≤ (τ₀).χ / 16 := by
  have hdisc := (bounds hd ε h hcap).2.2
  have he : Rates.loss hd ε h r₀ * r₀ = ((d : ℝ) - 1) * factor hd ε h * C₀ := by
    change ((d : ℝ) - 1) * (d : ℝ) * optPref hd ε h * n16ASumConst hd ε h *
        Rates.kernel hd ε r₀ * C₀ * r₀ =
      ((d : ℝ) - 1) * ((d : ℝ) * optPref hd ε h * n16ASumConst hd ε h *
        (Rates.kernel hd ε r₀ * r₀)) * C₀
    ring
  rw [he] at hdisc
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (show (d : ℝ) ≤ 2 * (d - 1 : ℝ) by linarith only [hd']) (factor_nn hd ε h))
    (show 0 ≤ C₀ from Real.sqrt_nonneg _)
  linarith only [hm, hdisc]

variable {m : ℕ} (Q : Quadrature d m) (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)

/-- Selection of the deleted sites uses just the cardinality estimate. -/
theorem subset_price (hcap : r₀ ≤ cap hd ε h)
    (hr : 1 ≤ p.R) (ht : (L₀).block.g + 1 < x.t) (w : Word d x.t) (hw : x.P.live w)
    (η : D6.Sample L₀ p x) (a : D7.Cover L₀ p x)
    {u : U3} (hu : ∀ i, ‖u i‖ ≤ (L₀).K.ρu)
    {z : ℂ} (hz : ‖z‖ ≤ Real.exp (L₀).K.ν)
    (S : Finset ℕ) (hs : S ⊆ range (x.t+1))
    (hn : (S.card : ℝ) ≤ cPiB25 d * scoreE hd Q ε h p x w η a) :
    (d : ℝ) * ∑ i ∈ S, issueLoad hd Q ε h p x w η a u z i ≤
      (τ₀).χ * scoreE hd Q ε h p x w η a / 16 := by
  let E := scoreE hd Q ε h p x w η a
  let q := issueLoad hd Q ε h p x w η a u z
  have he : 0 ≤ E := P4R.scoreE_nonneg hd Q ε h p x w η a
  have hπ := altAgyR2.cPiB25_pos d
  have hχ := (D0.tolerance_pos hd ε h).1
  have hE := D0.envelope_pos hd ε h
  have hs' : ∑ i ∈ S, q i ^ 2 ≤ factor hd ε h ^ 2 * (2 * (D0.envelope hd ε h + 1) * E) :=
    (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _)).trans
      (site_square hd Q ε h p x hr ht w hw η a hu hz (bounds hd ε h hcap).1)
  have hb : (d : ℝ) * factor hd ε h * C₀ * E ≤ (τ₀).χ * E / 16 := by
    rw [mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right (factor_price hd ε h hcap) he
  refine le_trans ?_ hb
  have hF := factor_nn hd ε h
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  calc
    _ ≤ (d : ℝ) ^ 2 * ((cPiB25 d * E) *
        (factor hd ε h ^ 2 * (2 * (D0.envelope hd ε h + 1) * E))) := by
      refine mul_le_mul_of_nonneg_left
        ((sq_sum_le_card_mul_sum_sq (s := S) (f := q)).trans ?_) (sq_nonneg _)
      exact mul_le_mul hn hs' (sum_nonneg fun _ _ => sq_nonneg _) (mul_nonneg hπ.le he)
    _ = _ := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      ring

end CritFPTAS.CA1V2J.P16.P16K3.NormCX.Issuer
end
