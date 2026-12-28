import CritFPTAS.SCCutsULDefs
import CritFPTAS.SCTransportFinal
import CritFPTAS.SCCutsPreFinal

/-!
# CUTS-UL node `ret_rsc_of_dy` (proved leaf node)

Proves `RetRscStmt d` (`proof/cuts.md:118`): for `0 < c0 ≤ 1` and `rx G d W x ≤ n`, retention at
the dyadic scale `dyScale n` implies retention at the batch scale `Rsc G d c0 W x`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CritFPTAS.SCCutsUL.N

open CritFPTAS.SCCutsUL

/-- Monotonicity of retention from `dyScale n` to `Rsc` (`proof/cuts.md:118`). -/
theorem ret_rsc_of_dy_proof {d : ℕ} (hd : 2 ≤ d) : RetRscStmt d := by
  intro V _ _ G _ hdeg Kth c0 A W x n hc0 hc01 hW hrx hret
  have hVc_pos : 0 < SCCutsPre.Vc G d W x := SCCutsPre.Vc_pos hd V G hdeg W hW x
  have hVc_le1 : SCCutsPre.Vc G d W x ≤ 1 := min_le_left _ _
  -- Step 1: `Rsc G d c0 W x ≤ dyScale n`
  have hRsc_le : SCBatches.Rsc G d c0 W x ≤ SCCutsPre.dyScale n := by
    unfold SCBatches.Rsc SCCutsPre.dyScale SCTransport.scIdx
    refine Nat.pow_le_pow_right (by norm_num) (Nat.log_mono_right ?_)
    have hlog_nn : 0 ≤ Real.logb d (1 / SCCutsPre.Vc G d W x) := by
      have hd1 : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
      exact Real.logb_nonneg hd1 ((one_le_div hVc_pos).2 hVc_le1)
    have hle_rx : Real.logb d (1 / SCCutsPre.Vc G d W x) ≤ (SCCutsPre.rx G d W x : ℝ) :=
      Nat.le_ceil _
    have hrx_n : (SCCutsPre.rx G d W x : ℝ) ≤ (n : ℝ) := by exact_mod_cast hrx
    have hprod : c0 * Real.logb d (1 / SCCutsPre.Vc G d W x) ≤ (n : ℝ) := by
      calc c0 * Real.logb d (1 / SCCutsPre.Vc G d W x)
          ≤ 1 * Real.logb d (1 / SCCutsPre.Vc G d W x) :=
            mul_le_mul_of_nonneg_right hc01 hlog_nn
        _ = Real.logb d (1 / SCCutsPre.Vc G d W x) := one_mul _
        _ ≤ (n : ℝ) := hle_rx.trans hrx_n
    exact Nat.floor_le_of_le hprod
  -- Step 2: `0 < u ≤ s` where `u = 1 / dyScale n`, `s = 1 / Rsc`
  have hRsc_pos : (0 : ℝ) < (SCBatches.Rsc G d c0 W x : ℝ) := by
    unfold SCBatches.Rsc; positivity
  have hdy_pos : (0 : ℝ) < (SCCutsPre.dyScale n : ℝ) := by
    unfold SCCutsPre.dyScale; positivity
  set u : ℝ := 1 / (SCCutsPre.dyScale n : ℝ) with hudef
  set s : ℝ := 1 / (SCBatches.Rsc G d c0 W x : ℝ) with hsdef
  have hu : 0 < u := div_pos one_pos hdy_pos
  have hs : 0 < s := div_pos one_pos hRsc_pos
  have hus : u ≤ s := one_div_le_one_div_of_le hRsc_pos (by exact_mod_cast hRsc_le)
  -- Step 3: resolvent antitone in `s` via `resolv_identity` and `resolv_basic`
  have hres_le : ∀ a b : V, SCTransport.resolv G d s a b ≤ SCTransport.resolv G d u a b := by
    intro a b
    have hid := SCTransport.resolv_identity hd G hdeg hu hs
    have hbu := (SCTransport.resolv_basic hd G hdeg hu).2.1
    have hbs := (SCTransport.resolv_basic hd G hdeg hs).2.1
    have hdiff : SCTransport.resolv G d u a b - SCTransport.resolv G d s a b =
        (s - u) * ∑ y, SCTransport.resolv G d u a y * SCTransport.resolv G d s y b := by
      have := congrArg (fun M => M a b) hid
      simpa [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul] using this
    have hnn : 0 ≤ (s - u) * ∑ y, SCTransport.resolv G d u a y * SCTransport.resolv G d s y b :=
      mul_nonneg (sub_nonneg.2 hus) (Finset.sum_nonneg fun y _ => mul_nonneg (hbu a y) (hbs y b))
    linarith
  have hmv_le : Matrix.mulVec (SCTransport.resolv G d s) (SCTransport.ind A) x ≤
      Matrix.mulVec (SCTransport.resolv G d u) (SCTransport.ind A) x := by
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_le_sum fun y _ => ?_
    have hind_nn : 0 ≤ SCTransport.ind A y := by unfold SCTransport.ind; split_ifs <;> norm_num
    exact mul_le_mul_of_nonneg_right (hres_le x y) hind_nn
  -- Step 4: conclude `x ∉ Hset G d Kth s A`
  intro hxH
  apply hret
  obtain ⟨hxA, hgt⟩ := Finset.mem_filter.1 hxH
  exact Finset.mem_filter.2 ⟨hxA, lt_of_lt_of_le hgt hmv_le⟩

end CritFPTAS.SCCutsUL.N
