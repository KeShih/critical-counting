import CritFPTAS.CA1V2_P16_alt_agy_OptShortBijection
import CritFPTAS.CA1V2_P16_alt_agy_OptShortL1Series

/-!
# Absolute mass of the singleton static short components

The return to a preceding stretch controls the arm length by the gap.
We sum over issuing pivots before bounding the resulting gap series.
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.altAgy

open Finset MeasureTheory AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words D4 P21 P12 P12.altCodex P16
open CritFPTAS.CA1V2J.P16.altAgy.W2
open CritFPTAS.CA1V2J.P16.altAgyR2
open CritFPTAS.CA1V2J.P16.P16K
open P3acx

set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
set_option autoImplicit false

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)

def C_4a_l1 : ℝ :=
  ((d : ℝ) - 1) * C_4a_slice hd ε h * (2 * optDegBase4a hd ε h ^ 2) *
    (1 - optLRate4a hd ε)⁻¹ * (1 - optGRate4a hd ε * Real.exp (6 * shLoss d))⁻¹ *
    (1 - Real.exp (-(cAlt d / 2)))⁻¹ * shGapConst hd ε

lemma C_4a_l1_nonneg : 0 ≤ C_4a_l1 hd ε h := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 : 0 ≤ (d : ℝ) - 1 := by linarith
  have h2 := C_4a_slice_nonneg hd ε h
  have h3 := sub_nonneg.mpr (optLRate4a_lt_one hd ε h).le
  have h4 : 0 ≤ 1 - optGRate4a hd ε * Real.exp (6 * shLoss d) :=
    sub_nonneg.mpr (shGapRatio_lt hd ε h (δ := δOpt hd ε) le_rfl).le
  have h5 := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (half_pos (cAlt_pos hd)).le))
  have h6 := shGapConst_nonneg hd ε
  unfold C_4a_l1
  positivity

private lemma shTmark_lt (hr : 1 ≤ p.R) {w : Word d x.t}
    {xI : P21.Path.Index d x.t × Part d x.t}
    (hxI : xI ∈ emptyShortStaticPlaced hd Q ε h p x w) :
    xI.2.recd.base.tmark < x.t := by
  classical
  obtain ⟨hiso, hss, hdec, _, _, _⟩ := mem_filter.mp hxI
  obtain ⟨hidx, hsp⟩ := (P21.Occurrence.isolated_mem L₀ p x).mp (List.mem_toFinset.mp hiso)
  have hfp := emptyShortStaticPlaced_filterPair hd Q ε h p x hxI
  obtain ⟨_, _, _, j, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hjt, htm, _⟩ :=
    singleShortStatic_part_structure hd L₀ p x hr (two_le_plan_g hd Q ε h) w hidx hsp hdec hfp hss
  exact htm ▸ hjt

private lemma shRawBound (hr : 1 ≤ p.R) (ht : (L₀).block.g + 1 < x.t)
    (w : Word d x.t) (hbr : (x.P.bareRun w).isSome)
    (η : D6.Sample L₀ p x) (hη : η.1 ∈ indepSets x.P.G x.P.S)
    (a : D7.Cover L₀ p x)
    {u : U3} (hu : ∀ i, ‖u i‖ ≤ (L₀).K.ρu)
    {zv : ℂ} (hzv : ‖zv‖ ≤ Real.exp (L₀).K.ν)
    (hTube4a : D0.tube hd ε h * optDegBase4a hd ε h ≤ 1 / 2)
    (S : Finset (P21.Path.Index d x.t × Part d x.t))
    (hS : S ⊆ emptyShortStaticPlaced hd Q ε h p x w) :
    ((d : ℝ) - 1) * ∑ xI ∈ S,
       ‖rawExactNoMulShort hd Q ε h p x w η a u zv xI.2‖ *
          Real.exp (δOpt hd ε * ((footprint' L₀ x [xI.2]).card : ℝ)) ≤
     C_4a_l1 hd ε h * ((L₀).K.ρu) ^ 2 * P16K.scoreE hd Q ε h p x w η a := by
  classical
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  let r4a : ℝ := D0.tube hd ε h * optDegBase4a hd ε h
  let hAltOf : P21.Path.Index d x.t × Part d x.t → ℕ := fun xI =>
    (xI.2.recd.base.rows.getLast?.map fun q => (q.alt.map Prod.fst).getD 0).getD 0
  let Kmax : ℕ := S.sup (fun xI => xI.2.recd.base.kDeg) + 1
  let Lmax : ℕ := S.sup (fun xI => xI.2.recd.base.lCont) + 1
  let Gmax : ℕ := S.sup (fun xI => xI.2.recd.base.Gst) + 1
  let Hmax : ℕ := S.sup hAltOf + 1
  let E := P16K.scoreE hd Q ε h p x w η a
  have hE : 0 ≤ E := (GeomG2.zG_nonneg x.P.GS hd x.P.GS_degree_le _ _).trans
    (zN5_le_scoreB26 hd Q ε h p x w hbr η a)
  let v : Fin x.t → ℕ → ℝ := fun j G =>
    shLoopVecTrunc hd ε x w j.val (G + (D0.layout hd ε).Dc + 2)
  have hv : ∀ G, ∑ j, v j G ≤
      Real.exp (6 * shLoss d) ^ G * (shGapConst hd ε * E) := by
    intro G
    refine (shLoop_trunc_sum_le hd Q ε h p x w hbr η a G _
      (min_le_right (Fintype.card x.V) _)).trans_eq ?_
    ring
  have hr4a : 0 ≤ r4a :=
    mul_nonneg (D0.tube_pos hd ε h).le (optDegBase4a_nonneg hd ε h)
  have hgap : optGRate4a hd ε * Real.exp (6 * shLoss d) < 1 :=
    shGapRatio_lt hd ε h (δ := δOpt hd ε) le_rfl
  have hsys := shFiveSeries Kmax Lmax Gmax Hmax (C_4a_slice hd ε h)
    r4a (optLRate4a hd ε) (optGRate4a hd ε) (cAlt d / 2)
    (Real.exp (6 * shLoss d)) (shGapConst hd ε * E) v
    (C_4a_slice_nonneg hd ε h) hr4a (optLRate4a_pos hd ε).le (optGRate4a_pos hd ε).le
    (mul_nonneg (shGapConst_nonneg hd ε) hE) hv
    (sum_ge2_pow_le hr4a hTube4a Kmax)
    (sum_geom_le_inv (optLRate4a_pos hd ε).le (optLRate4a_lt_one hd ε h) Lmax)
    (sum_geom_le_inv (mul_nonneg (optGRate4a_pos hd ε).le (Real.exp_pos _).le) hgap Gmax)
    (sum_geom_le_inv (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (half_pos (cAlt_pos hd)))) Hmax)
    (Real.exp_pos _).le
  have hfib := sum_le_five_fiber_4a (n1 := x.t) S Kmax Lmax Gmax Hmax
    (fun xI => xI.2.recd.base.tmark) (fun xI => xI.2.recd.base.kDeg)
    (fun xI => xI.2.recd.base.lCont) (fun xI => xI.2.recd.base.Gst) hAltOf
    (fun xI => ‖rawExactNoMulShort hd Q ε h p x w η a u zv xI.2‖ *
      Real.exp (δOpt hd ε * ((footprint' L₀ x [xI.2]).card : ℝ)))
    (fun _ => mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)
    (fun _ hxI => shTmark_lt hd Q ε h p x hr (hS hxI))
    (fun _ hxI => Nat.lt_succ_of_le (le_sup (f := fun y : P21.Path.Index d x.t × Part d x.t =>
      y.2.recd.base.kDeg) hxI))
    (fun _ hxI => Nat.lt_succ_of_le (le_sup (f := fun y : P21.Path.Index d x.t × Part d x.t =>
      y.2.recd.base.lCont) hxI))
    (fun _ hxI => Nat.lt_succ_of_le (le_sup (f := fun y : P21.Path.Index d x.t × Part d x.t =>
      y.2.recd.base.Gst) hxI))
    (fun _ hxI => Nat.lt_succ_of_le (le_sup (f := hAltOf) hxI))
  refine (mul_le_mul_of_nonneg_left (hfib.trans (le_trans ?_ hsys))
    (show 0 ≤ (d : ℝ) - 1 by linarith only [hd'])).trans_eq ?_
  · refine sum_le_sum fun j _ => sum_le_sum fun k _ => sum_le_sum fun l _ =>
      sum_le_sum fun G _ => sum_le_sum fun ha _ => ?_
    let Ssub := S.filter (fun xI =>
      xI.2.recd.base.tmark = j.val ∧ xI.2.recd.base.kDeg = k ∧
      xI.2.recd.base.lCont = l ∧ xI.2.recd.base.Gst = G ∧ hAltOf xI = ha)
    refine singleShortStatic_slice_sum_trunc_le hd Q ε h p x hr ht w hbr η hη a hu hzv
      j k l G ha Ssub fun xI hxI => ?_
    obtain ⟨hxS, htm, hk', hl', hG', hha⟩ := mem_filter.mp hxI
    have hmem := hS hxS
    obtain ⟨hiso, hss, hdec, _, _, _⟩ := mem_filter.mp hmem
    obtain ⟨hidx, hsp⟩ := (P21.Occurrence.isolated_mem L₀ p x).mp (List.mem_toFinset.mp hiso)
    refine ⟨hidx, hsp, hdec, emptyShortStaticPlaced_filterPair hd Q ε h p x hmem,
      hss, htm, hk', hl', hG', ?_⟩
    rw [← hha]
    unfold hAltOf
    cases hrw : xI.2.recd.base.rows.getLast? with
    | some q => rfl
    | none =>
      obtain ⟨q, hq, _⟩ := hss.2.2
      simp [D4.rows, List.getLast?_eq_none_iff.mp hrw] at hq
  · change _ = C_4a_l1 hd ε h * D0.tube hd ε h ^ 2 * E
    unfold C_4a_l1 r4a
    ring

/-- Absolute mass with the full support tilt, for all points of the polydisc. -/
theorem singleShortStatic_l1_le (hx : OK (L₀).K ε p x) (ht : (L₀).block.g + 1 < x.t)
    (w : Word d x.t) (hw : x.P.live w)
    (η : D6.Sample L₀ p x) (hη : η.1 ∈ indepSets x.P.G x.P.S)
    (a : D7.Cover L₀ p x)
    {u : U3} (hu : ∀ i, ‖u i‖ ≤ (L₀).K.ρu)
    {zv : ℂ} (hzv : ‖zv‖ ≤ Real.exp (L₀).K.ν) (v : ℂ) (θ : Fin x.t → Fin m)
    (hTube4a : D0.tube hd ε h * optDegBase4a hd ε h ≤ 1 / 2) :
    ∑ γ ∈ singleShortStaticComps hd Q ε h p x w,
      ‖cutOptW hd Q ε h p x w η a u zv v θ γ‖ *
        Real.exp (δOpt hd ε * ((footprint' L₀ x γ.1.1.2).card : ℝ)) ≤
      C_4a_l1 hd ε h * ((L₀).K.ρu) ^ 2 * P16K.scoreE hd Q ε h p x w η a := by
  classical
  have hr : 1 ≤ p.R := hx.1
  have hbr : (x.P.bareRun w).isSome := x.P.sdl_bareLive_of_live w hw
  obtain ⟨Φ, hΦ_mem, hΦ_inj, hΦ_surj, hΦ_W, _, _, hΦ_fp⟩ :=
    singleShortStaticComps_bij_empty hd Q ε h p x hx w hw η a u zv v θ
  let S := (emptyShortStaticPlaced hd Q ε h p x w).filter
    (fun xI => D4.obstacles (L₀).block (permanents x.P w) xI.2.recd)
  have htrans :
      ∑ γ ∈ singleShortStaticComps hd Q ε h p x w,
        ‖cutOptW hd Q ε h p x w η a u zv v θ γ‖ *
          Real.exp (δOpt hd ε * ((footprint' L₀ x γ.1.1.2).card : ℝ)) =
      ∑ xI ∈ S, ‖rawExact hd Q ε h p x w η a u zv v θ [xI.2]‖ *
        Real.exp (δOpt hd ε * ((footprint' L₀ x [xI.2]).card : ℝ)) := by
    refine Finset.sum_bij Φ hΦ_mem hΦ_inj hΦ_surj fun γ hγ => ?_
    rw [hΦ_W γ hγ, hΦ_fp γ hγ]
  rw [htrans]
  refine le_trans ?_ (shRawBound hd Q ε h p x hr ht w hbr η hη a hu hzv hTube4a S
    (filter_subset _ _))
  rw [Finset.mul_sum]
  refine sum_le_sum fun xI hxI => ?_
  have hmem := (mem_filter.mp hxI).1
  obtain ⟨hiso, hss, hdec, _, _, _⟩ := mem_filter.mp hmem
  obtain ⟨hidx, hsp⟩ := (P21.Occurrence.isolated_mem L₀ p x).mp (List.mem_toFinset.mp hiso)
  have hfp := emptyShortStaticPlaced_filterPair hd Q ε h p x hmem
  have hjt := shTmark_lt hd Q ε h p x hr hmem
  rw [rawExact_eq_slotMul_mul_noMulShort hd Q ε h p x hr w η a u zv v θ hidx hsp hdec hfp hss hjt,
    norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_right (slotMul_norm_le hd _ _)
    (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)

/-- The singleton static short part of the nonpredictable logarithmic price. -/
theorem singleShortStatic_errorLog_le (hx : OK (L₀).K ε p x) (ht : (L₀).block.g + 1 < x.t)
    (w : Word d x.t) (hw : x.P.live w)
    (η : D6.Sample L₀ p x) (hη : η.1 ∈ indepSets x.P.G x.P.S)
    (a : D7.Cover L₀ p x) (H : Site' x → ℝ) (hH : ∀ i, 0 ≤ H i)
    (hTube4a : D0.tube hd ε h * optDegBase4a hd ε h ≤ 1 / 2) :
    ∑ γ ∈ singleShortStaticComps hd Q ε h p x w,
      Real.log (1 + Real.exp (-(∑ i ∈ footprint' L₀ x γ.1.1.2, H i)) *
       (Real.exp (δK hd ε h * ((footprint' L₀ x γ.1.1.2).card : ℝ)) *
         atRadius hd Q ε h p x w η a γ)) ≤
      C_4a_l1 hd ε h * ((L₀).K.ρu) ^ 2 * P16K.scoreE hd Q ε h p x w η a := by
  have hu : ∀ i : Fin 3, ‖(fun _ : Fin 3 => (D0.tube hd ε h : ℂ)) i‖ ≤ (L₀).K.ρu := by
    intro i
    rw [Complex.norm_real, Real.norm_of_nonneg (D0.tube_pos hd ε h).le]
    exact le_rfl
  have hz : ‖(Real.exp (L₀).K.ν : ℂ)‖ ≤ Real.exp (L₀).K.ν := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact (sum_le_sum fun γ _ => shLogPrice_le hd Q ε h p x w η a H hH γ).trans
    (singleShortStatic_l1_le hd Q ε h p x hx ht w hw η hη a
      (u := fun _ => (D0.tube hd ε h : ℂ)) hu hz 0 (firstOrder Q x.t) hTube4a)

/-- In the short component part of `NormCX.optionalPrices_of_buckets`, only
the numerical errors remain after the static budget. The displayed
logarithm is definitionally the one with `Split.discounted` on `V2CX.sites`. -/
theorem singleShort_errorLog_le_of_err
    (hTube4a : D0.tube hd ε h * optDegBase4a hd ε h ≤ 1 / 2)
    (hprice : C_4a_l1 hd ε h * D0.tube hd ε h ^ 2 ≤ (D0.tolerance hd ε h).χ / 256)
    (hx : OK (L₀).K ε p x) (ht : (L₀).block.g + 1 < x.t)
    (w : Word d x.t) (hw : x.P.live w)
    (η : D6.Sample L₀ p x) (hη : η.1 ∈ indepSets x.P.G x.P.S)
    (a : D7.Cover L₀ p x) (f : Predict.Units hd Q ε h p x)
    (hs : P16K.scoreE hd Q ε h p x w η a ≤ 4 * scoreEOf hd Q ε h p x f w η a)
    (he : ∃ H : Site' x → ℝ, (∀ i, 0 ≤ H i) ∧
      (∑ i, H i) + (∑ γ ∈ singleShortErrComps hd Q ε h p x w,
      Real.log (1 + Real.exp (-(∑ i ∈ footprint' L₀ x γ.1.1.2, H i)) *
       (Real.exp (δK hd ε h * ((footprint' L₀ x γ.1.1.2).card : ℝ)) *
         atRadius hd Q ε h p x w η a γ))) ≤
      (D0.tolerance hd ε h).χ * scoreEOf hd Q ε h p x f w η a / 64) :
    ∃ H : Site' x → ℝ, (∀ i, 0 ≤ H i) ∧
      (∑ i, H i) + (∑ γ ∈ singleShortOptComps hd Q ε h p x w,
      Real.log (1 + Real.exp (-(∑ i ∈ footprint' L₀ x γ.1.1.2, H i)) *
       (Real.exp (δK hd ε h * ((footprint' L₀ x γ.1.1.2).card : ℝ)) *
         atRadius hd Q ε h p x w η a γ))) ≤
      (D0.tolerance hd ε h).χ * scoreEOf hd Q ε h p x f w η a / 32 := by
  obtain ⟨H, hH, he⟩ := he
  refine ⟨H, hH, ?_⟩
  rw [singleShort_partition_static_err hd Q ε h p x w]
  have hbr : (x.P.bareRun w).isSome := x.P.sdl_bareLive_of_live w hw
  have hE : 0 ≤ P16K.scoreE hd Q ε h p x w η a :=
    (GeomG2.zG_nonneg x.P.GS hd x.P.GS_degree_le _ _).trans
      (zN5_le_scoreB26 hd Q ε h p x w hbr η a)
  have htst := singleShortStatic_errorLog_le hd Q ε h p x hx ht w hw η hη a H hH hTube4a
  have hc : C_4a_l1 hd ε h * (L₀).K.ρu ^ 2 ≤ (D0.tolerance hd ε h).χ / 256 := hprice
  have hb := htst.trans (mul_le_mul hc hs hE ((mul_nonneg (C_4a_l1_nonneg hd ε h)
      (sq_nonneg _)).trans hc))
  linarith only [he, hb]

end CritFPTAS.CA1V2J.P16.altAgy
