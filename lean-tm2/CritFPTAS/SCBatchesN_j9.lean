import CritFPTAS.SCBatchesStmts
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.MeanValue

/-!
# SC-BATCHES node [J9] `j9`: proof (the frozen type `J9Stmt`)

Source: `proof/batches.md:99-106`. No `may_assume` inputs.

Proof: elementary first-order expansions with quadratic remainders for products `∏ (1 + z_i)`,
`Fd`, `T0D` (by interval integration), and `(1 + x)^m` (two applications of the 1D mean value
theorem `Convex.norm_image_sub_le_of_norm_hasDerivWithin_le`), together with the exact cancellation
of the linear terms on `Fin d` given `alphaJ` and `betaJ`. Sorry-free.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset

namespace CritFPTAS.SCBatches.N

open CritFPTAS.SCBatches

/-! ## Product expansions -/

private lemma prod_one_add_abs_le {ι : Type*} [DecidableEq ι] (s : Finset ι) (z : ι → ℝ)
    (hz : ∀ i ∈ s, |z i| ≤ 1) :
    |∏ i ∈ s, (1 + z i)| ≤ (2 : ℝ) ^ s.card := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hza : |z a| ≤ 1 := hz a (mem_insert_self a s)
    have hzs : ∀ i ∈ s, |z i| ≤ 1 := fun i hi => hz i (mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, abs_mul, pow_succ']
    refine mul_le_mul ?_ (ih hzs) (abs_nonneg _) (by positivity)
    calc |1 + z a| ≤ |1| + |z a| := abs_add_le 1 (z a)
      _ ≤ 1 + 1 := by simp [hza]
      _ = 2 := by norm_num

private lemma prod_one_add_sub_one_abs_le {ι : Type*} [DecidableEq ι] (s : Finset ι) (z : ι → ℝ)
    (hz : ∀ i ∈ s, |z i| ≤ 1) :
    |(∏ i ∈ s, (1 + z i)) - 1| ≤ (2 : ℝ) ^ s.card * ∑ i ∈ s, |z i| := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hzs : ∀ i ∈ s, |z i| ≤ 1 := fun i hi => hz i (mem_insert_of_mem hi)
    have h1 : (∏ i ∈ insert a s, (1 + z i)) - 1 =
        ((∏ i ∈ s, (1 + z i)) - 1) + z a * ∏ i ∈ s, (1 + z i) := by
      rw [Finset.prod_insert ha]; ring
    rw [h1, Finset.card_insert_of_notMem ha, Finset.sum_insert ha]
    have hsum_nn : 0 ≤ |z a| + ∑ i ∈ s, |z i| :=
      add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    calc |((∏ i ∈ s, (1 + z i)) - 1) + z a * ∏ i ∈ s, (1 + z i)|
        ≤ |(∏ i ∈ s, (1 + z i)) - 1| + |z a * ∏ i ∈ s, (1 + z i)| := abs_add_le _ _
      _ = |(∏ i ∈ s, (1 + z i)) - 1| + |z a| * |∏ i ∈ s, (1 + z i)| := by rw [abs_mul]
      _ ≤ (2 : ℝ) ^ s.card * (∑ i ∈ s, |z i|) + |z a| * (2 : ℝ) ^ s.card := by
          gcongr
          · exact ih hzs
          · exact prod_one_add_abs_le s z hzs
      _ = (2 : ℝ) ^ s.card * (|z a| + ∑ i ∈ s, |z i|) := by ring
      _ ≤ (2 : ℝ) ^ (s.card + 1) * (|z a| + ∑ i ∈ s, |z i|) := by
          gcongr
          · norm_num
          · omega

private lemma prod_one_add_sub_lin_abs_le {ι : Type*} [DecidableEq ι] (s : Finset ι) (z : ι → ℝ)
    (hz : ∀ i ∈ s, |z i| ≤ 1) :
    |(∏ i ∈ s, (1 + z i)) - (1 + ∑ i ∈ s, z i)| ≤ (2 : ℝ) ^ s.card * (∑ i ∈ s, |z i|) ^ 2 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hzs : ∀ i ∈ s, |z i| ≤ 1 := fun i hi => hz i (mem_insert_of_mem hi)
    have h1 : (∏ i ∈ insert a s, (1 + z i)) - (1 + ∑ i ∈ insert a s, z i) =
        ((∏ i ∈ s, (1 + z i)) - (1 + ∑ i ∈ s, z i)) + z a * ((∏ i ∈ s, (1 + z i)) - 1) := by
      rw [Finset.prod_insert ha, Finset.sum_insert ha]; ring
    rw [h1, Finset.card_insert_of_notMem ha, Finset.sum_insert ha]
    set A : ℝ := ∑ i ∈ s, |z i|
    have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hza : 0 ≤ |z a| := abs_nonneg _
    calc |((∏ i ∈ s, (1 + z i)) - (1 + ∑ i ∈ s, z i)) + z a * ((∏ i ∈ s, (1 + z i)) - 1)|
        ≤ |(∏ i ∈ s, (1 + z i)) - (1 + ∑ i ∈ s, z i)| + |z a * ((∏ i ∈ s, (1 + z i)) - 1)| :=
          abs_add_le _ _
      _ = |(∏ i ∈ s, (1 + z i)) - (1 + ∑ i ∈ s, z i)| + |z a| * |(∏ i ∈ s, (1 + z i)) - 1| := by
          rw [abs_mul]
      _ ≤ (2 : ℝ) ^ s.card * A ^ 2 + |z a| * ((2 : ℝ) ^ s.card * A) := by
          gcongr
          · exact ih hzs
          · exact prod_one_add_sub_one_abs_le s z hzs
      _ = (2 : ℝ) ^ s.card * (A ^ 2 + |z a| * A) := by ring
      _ ≤ (2 : ℝ) ^ s.card * (|z a| + A) ^ 2 := by
          gcongr
          nlinarith
      _ ≤ (2 : ℝ) ^ (s.card + 1) * (|z a| + A) ^ 2 := by
          gcongr
          · norm_num
          · omega

/-! ## Expansion of `Fd` -/

private lemma Fd_sub_lin_abs_le {d : ℕ} (hd : 2 ≤ d) (z : Fin d → ℝ) (hz : ∀ i, |z i| ≤ 1) :
    |Fd d z - (-(d : ℝ)⁻¹ * ∑ i, z i)| ≤ ((d : ℝ) + 1) * (2 : ℝ) ^ d * ∑ i, z i ^ 2 := by
  set P : ℝ := ∏ i : Fin d, (1 + z i)
  set S : ℝ := ∑ i : Fin d, z i
  set A : ℝ := ∑ i : Fin d, |z i|
  have hd_pos : (0 : ℝ) < d := by positivity
  have hd_ge2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hP_nn : 0 ≤ P := Finset.prod_nonneg fun i _ => by linarith [(abs_le.1 (hz i)).1]
  have hden_ge1 : 1 ≤ (d : ℝ) - 1 + P := by linarith
  have hden_pos : 0 < (d : ℝ) - 1 + P := by linarith
  have hident : Fd d z - (-(d : ℝ)⁻¹ * S) =
      ((d : ℝ) * (1 + S - P) + S * (P - 1)) / ((d : ℝ) * ((d : ℝ) - 1 + P)) := by
    unfold Fd
    change (1 - P) / ((d : ℝ) - 1 + P) - (-(d : ℝ)⁻¹ * S) = _
    field_simp [hd_pos.ne', hden_pos.ne']
    ring
  have hS_le : |S| ≤ A := Finset.abs_sum_le_sum_abs _ _
  have hP1 : |P - 1| ≤ (2 : ℝ) ^ d * A := by
    simpa [P, A] using prod_one_add_sub_one_abs_le (univ : Finset (Fin d)) z (fun i _ => hz i)
  have hPlin : |1 + S - P| ≤ (2 : ℝ) ^ d * A ^ 2 := by
    rw [abs_sub_comm]
    simpa [P, S, A] using prod_one_add_sub_lin_abs_le (univ : Finset (Fin d)) z (fun i _ => hz i)
  have hA2 : A ^ 2 ≤ (d : ℝ) * ∑ i : Fin d, z i ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin d))) (f := fun i => |z i|)
    simpa [A, sq_abs] using h
  have hnum : |(d : ℝ) * (1 + S - P) + S * (P - 1)| ≤ ((d : ℝ) + 1) * (2 : ℝ) ^ d * A ^ 2 := by
    calc |(d : ℝ) * (1 + S - P) + S * (P - 1)|
        ≤ |(d : ℝ) * (1 + S - P)| + |S * (P - 1)| := abs_add_le _ _
      _ = (d : ℝ) * |1 + S - P| + |S| * |P - 1| := by
          rw [abs_mul, abs_mul, abs_of_pos hd_pos]
      _ ≤ (d : ℝ) * ((2 : ℝ) ^ d * A ^ 2) + A * ((2 : ℝ) ^ d * A) := by
          gcongr
      _ = ((d : ℝ) + 1) * (2 : ℝ) ^ d * A ^ 2 := by ring
  rw [hident, abs_div, abs_of_pos (mul_pos hd_pos hden_pos)]
  calc |(d : ℝ) * (1 + S - P) + S * (P - 1)| / ((d : ℝ) * ((d : ℝ) - 1 + P))
      ≤ (((d : ℝ) + 1) * (2 : ℝ) ^ d * A ^ 2) / ((d : ℝ) * 1) := by
        refine div_le_div₀ (by positivity) hnum (by positivity) ?_
        exact mul_le_mul_of_nonneg_left hden_ge1 hd_pos.le
    _ ≤ (((d : ℝ) + 1) * (2 : ℝ) ^ d * ((d : ℝ) * ∑ i, z i ^ 2)) / (d : ℝ) := by
        rw [mul_one]
        gcongr
    _ = ((d : ℝ) + 1) * (2 : ℝ) ^ d * ∑ i, z i ^ 2 := by
        field_simp [hd_pos.ne']

/-! ## Expansion of `T0D` -/

private lemma integral_one_add_mul (c : ℝ) :
    ∫ t in (0 : ℝ)..1, (1 + c * t) = 1 + c / 2 := by
  have h1 : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) MeasureTheory.volume 0 1 :=
    continuous_const.intervalIntegrable 0 1
  have h2 : IntervalIntegrable (fun t : ℝ => c * t) MeasureTheory.volume 0 1 :=
    (continuous_const.mul continuous_id).intervalIntegrable 0 1
  rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, integral_id]
  norm_num
  ring

private lemma T0D_sub_one_abs_le {d : ℕ} (a : ℝ) (g : Fin d → ℝ) (ha : |a| ≤ 1)
    (hg : ∀ w, |g w| ≤ 1) (v : Fin d) :
    |T0D d a g v - 1| ≤ |a| + (2 : ℝ) ^ (d + 1) * ∑ w, |g w| := by
  set s : Finset (Fin d) := univ.erase v
  set I : ℝ := ∫ t in (0 : ℝ)..1, ∏ w ∈ s, (1 + t * g w)
  have hcont : Continuous fun t : ℝ => ∏ w ∈ s, (1 + t * g w) :=
    continuous_finsetProd s fun w _ => continuous_const.add (continuous_id.mul continuous_const)
  have hIsub : I - 1 = ∫ t in (0 : ℝ)..1, ((∏ w ∈ s, (1 + t * g w)) - 1) := by
    rw [intervalIntegral.integral_sub (hcont.intervalIntegrable 0 1)
      (continuous_const.intervalIntegrable 0 1), intervalIntegral.integral_const]
    norm_num; rfl
  have hI_le : |I - 1| ≤ (2 : ℝ) ^ d * ∑ w, |g w| := by
    rw [hIsub, ← Real.norm_eq_abs]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (C := (2 : ℝ) ^ d * ∑ w, |g w|)
      (f := fun t => (∏ w ∈ s, (1 + t * g w)) - 1) fun t ht => by
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
      have ht0 : 0 ≤ t := ht.1.le
      have ht1 : t ≤ 1 := ht.2
      have htg : ∀ w ∈ s, |t * g w| ≤ 1 := fun w _ => by
        rw [abs_mul, abs_of_nonneg ht0]
        calc t * |g w| ≤ 1 * 1 := mul_le_mul ht1 (hg w) (abs_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      rw [Real.norm_eq_abs]
      calc |(∏ w ∈ s, (1 + t * g w)) - 1|
          ≤ (2 : ℝ) ^ s.card * ∑ w ∈ s, |t * g w| := prod_one_add_sub_one_abs_le s _ htg
        _ ≤ (2 : ℝ) ^ d * ∑ w, |g w| := by
            gcongr
            · norm_num
            · exact (Finset.card_le_univ s).trans (by simp)
            · calc ∑ w ∈ s, |t * g w|
                  ≤ ∑ w ∈ s, |g w| := Finset.sum_le_sum fun w _ => by
                    rw [abs_mul, abs_of_nonneg ht0]
                    exact mul_le_of_le_one_left (abs_nonneg _) ht1
                _ ≤ ∑ w : Fin d, |g w| :=
                    Finset.sum_le_univ_sum_of_nonneg fun w => abs_nonneg (g w)
    simpa using hbd
  have hT_eq : T0D d a g v - 1 = a + (1 + a) * (I - 1) := by
    unfold T0D; change (1 + a) * I - 1 = _; ring
  have h1a : |1 + a| ≤ 2 := by
    calc |1 + a| ≤ |1| + |a| := abs_add_le 1 a
      _ ≤ 1 + 1 := by simp [ha]
      _ = 2 := by norm_num
  rw [hT_eq]
  calc |a + (1 + a) * (I - 1)|
      ≤ |a| + |(1 + a) * (I - 1)| := abs_add_le _ _
    _ = |a| + |1 + a| * |I - 1| := by rw [abs_mul]
    _ ≤ |a| + 2 * ((2 : ℝ) ^ d * ∑ w, |g w|) := by gcongr
    _ = |a| + (2 : ℝ) ^ (d + 1) * ∑ w, |g w| := by rw [pow_succ']; ring

private lemma T0D_sub_lin_abs_le {d : ℕ} (hd : 2 ≤ d) (a : ℝ) (g : Fin d → ℝ) (ha : |a| ≤ 1)
    (hg : ∀ w, |g w| ≤ 1) (v : Fin d) :
    |T0D d a g v - (1 + (a + (1 / 2) * ∑ w ∈ univ.erase v, g w))| ≤
      ((d : ℝ) + (2 : ℝ) ^ (d + 1) * (d : ℝ)) * (a ^ 2 + ∑ w, g w ^ 2) := by
  set s : Finset (Fin d) := univ.erase v
  set I : ℝ := ∫ t in (0 : ℝ)..1, ∏ w ∈ s, (1 + t * g w)
  set S_s : ℝ := ∑ w ∈ s, g w
  set Q : ℝ := a ^ 2 + ∑ w, g w ^ 2
  have hcont : Continuous fun t : ℝ => ∏ w ∈ s, (1 + t * g w) :=
    continuous_finsetProd s fun w _ => continuous_const.add (continuous_id.mul continuous_const)
  have hcontL : Continuous fun t : ℝ => (1 : ℝ) + S_s * t :=
    continuous_const.add (continuous_const.mul continuous_id)
  have hIsub : I - (1 + (1 / 2) * S_s) =
      ∫ t in (0 : ℝ)..1, ((∏ w ∈ s, (1 + t * g w)) - (1 + S_s * t)) := by
    rw [intervalIntegral.integral_sub (hcont.intervalIntegrable 0 1) (hcontL.intervalIntegrable 0 1),
      integral_one_add_mul]
    ring
  have hA2 : (∑ w : Fin d, |g w|) ^ 2 ≤ (d : ℝ) * ∑ w : Fin d, g w ^ 2 := by
    simpa [sq_abs] using sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin d)))
      (f := fun w => |g w|)
  have hI_le : |I - (1 + (1 / 2) * S_s)| ≤ (2 : ℝ) ^ d * (d : ℝ) * ∑ w, g w ^ 2 := by
    rw [hIsub, ← Real.norm_eq_abs]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (C := (2 : ℝ) ^ d * (d : ℝ) * ∑ w, g w ^ 2)
      (f := fun t => (∏ w ∈ s, (1 + t * g w)) - (1 + S_s * t)) fun t ht => by
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
      have ht0 : 0 ≤ t := ht.1.le
      have ht1 : t ≤ 1 := ht.2
      have htg : ∀ w ∈ s, |t * g w| ≤ 1 := fun w _ => by
        rw [abs_mul, abs_of_nonneg ht0]
        calc t * |g w| ≤ 1 * 1 := mul_le_mul ht1 (hg w) (abs_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      have hlin_eq : S_s * t = ∑ w ∈ s, (t * g w) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
      rw [Real.norm_eq_abs, hlin_eq]
      calc |(∏ w ∈ s, (1 + t * g w)) - (1 + ∑ w ∈ s, (t * g w))|
          ≤ (2 : ℝ) ^ s.card * (∑ w ∈ s, |t * g w|) ^ 2 :=
            prod_one_add_sub_lin_abs_le s _ htg
        _ ≤ (2 : ℝ) ^ d * (∑ w : Fin d, |g w|) ^ 2 := by
            gcongr
            · norm_num
            · exact (Finset.card_le_univ s).trans (by simp)
            · calc ∑ w ∈ s, |t * g w|
                  ≤ ∑ w ∈ s, |g w| := Finset.sum_le_sum fun w _ => by
                    rw [abs_mul, abs_of_nonneg ht0]
                    exact mul_le_of_le_one_left (abs_nonneg _) ht1
                _ ≤ ∑ w : Fin d, |g w| :=
                    Finset.sum_le_univ_sum_of_nonneg fun w => abs_nonneg (g w)
        _ ≤ (2 : ℝ) ^ d * ((d : ℝ) * ∑ w, g w ^ 2) := by gcongr
        _ = (2 : ℝ) ^ d * (d : ℝ) * ∑ w, g w ^ 2 := by ring
    simpa using hbd
  have hT_eq : T0D d a g v - (1 + (a + (1 / 2) * S_s)) =
      a * ((1 / 2) * S_s) + (1 + a) * (I - (1 + (1 / 2) * S_s)) := by
    unfold T0D; change (1 + a) * I - (1 + (a + (1 / 2) * S_s)) = _; ring
  have h1a : |1 + a| ≤ 2 := by
    calc |1 + a| ≤ |1| + |a| := abs_add_le 1 a
      _ ≤ 1 + 1 := by simp [ha]
      _ = 2 := by norm_num
  have haS : |a * ((1 / 2) * S_s)| ≤ (d : ℝ) * Q := by
    have h2ag : 2 * |a| * ∑ w : Fin d, |g w| ≤ (d : ℝ) * a ^ 2 + ∑ w : Fin d, g w ^ 2 := by
      have hsum : ∑ w : Fin d, 2 * |a| * |g w| ≤ ∑ w : Fin d, (a ^ 2 + g w ^ 2) :=
        Finset.sum_le_sum fun w _ => by
          nlinarith [sq_nonneg (|a| - |g w|), sq_abs a, sq_abs (g w)]
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul] at hsum
      exact hsum
    have hSs_le : |S_s| ≤ ∑ w : Fin d, |g w| :=
      (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_univ_sum_of_nonneg fun w => abs_nonneg (g w))
    have hd_ge1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
    have hsum_nn : 0 ≤ ∑ w : Fin d, g w ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hle1 : |a| * ((1 / 2) * |S_s|) ≤ (1 / 4) * ((d : ℝ) * a ^ 2 + ∑ w : Fin d, g w ^ 2) := by
      calc |a| * ((1 / 2) * |S_s|)
          ≤ |a| * ((1 / 2) * ∑ w : Fin d, |g w|) := by gcongr
        _ = (1 / 4) * (2 * |a| * ∑ w : Fin d, |g w|) := by ring
        _ ≤ (1 / 4) * ((d : ℝ) * a ^ 2 + ∑ w : Fin d, g w ^ 2) := by gcongr
    have hle2 : (d : ℝ) * a ^ 2 + ∑ w : Fin d, g w ^ 2 ≤ (d : ℝ) * Q := by
      dsimp only [Q]; nlinarith
    have hQ_nn : 0 ≤ Q := add_nonneg (sq_nonneg a) hsum_nn
    nlinarith
  have hsum_le_Q : ∑ w : Fin d, g w ^ 2 ≤ Q := le_add_of_nonneg_left (sq_nonneg a)
  rw [hT_eq]
  calc |a * ((1 / 2) * S_s) + (1 + a) * (I - (1 + (1 / 2) * S_s))|
      ≤ |a * ((1 / 2) * S_s)| + |(1 + a) * (I - (1 + (1 / 2) * S_s))| := abs_add_le _ _
    _ = |a * ((1 / 2) * S_s)| + |1 + a| * |I - (1 + (1 / 2) * S_s)| := by
        rw [abs_mul (1 + a)]
    _ ≤ (d : ℝ) * Q + 2 * ((2 : ℝ) ^ d * (d : ℝ) * ∑ w, g w ^ 2) := by gcongr
    _ ≤ (d : ℝ) * Q + 2 * ((2 : ℝ) ^ d * (d : ℝ) * Q) := by gcongr
    _ = ((d : ℝ) + (2 : ℝ) ^ (d + 1) * (d : ℝ)) * Q := by rw [pow_succ']; ring

/-! ## Quadratic remainder for `(1 + x)^m` -/

private lemma rpow_one_add_sub_lin_abs_le (m x : ℝ) (hx : |x| ≤ 1 / 2) :
    |(1 + x) ^ m - (1 + m * x)| ≤
      (|m * (m - 1)| * ((1 / 2 : ℝ) ^ (m - 2) + (3 / 2 : ℝ) ^ (m - 2))) * x ^ 2 := by
  set M : ℝ := |m * (m - 1)| * ((1 / 2 : ℝ) ^ (m - 2) + (3 / 2 : ℝ) ^ (m - 2))
  set φ : ℝ → ℝ := fun t => (1 + t) ^ m
  set φ' : ℝ → ℝ := fun t => m * (1 + t) ^ (m - 1)
  set φ'' : ℝ → ℝ := fun t => m * (m - 1) * (1 + t) ^ (m - 2)
  have hφ : ∀ t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), HasDerivAt φ (φ' t) t := by
    intro t ht
    have hpos : (1 : ℝ) + t ≠ 0 := by linarith [ht.1]
    have h1 : HasDerivAt (fun u : ℝ => 1 + u) 1 t := (hasDerivAt_id t).const_add (1 : ℝ)
    have h2 : HasDerivAt φ (m * (1 + t) ^ (m - 1) * 1) t :=
      (Real.hasDerivAt_rpow_const (p := m) (Or.inl hpos)).comp t h1
    simpa only [mul_one] using h2
  have hφ' : ∀ t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), HasDerivAt φ' (φ'' t) t := by
    intro t ht
    have hpos : (1 : ℝ) + t ≠ 0 := by linarith [ht.1]
    have h1 : HasDerivAt (fun u : ℝ => 1 + u) 1 t := (hasDerivAt_id t).const_add (1 : ℝ)
    have h2 : HasDerivAt φ' (m * ((m - 1) * (1 + t) ^ (m - 1 - 1) * 1)) t :=
      ((Real.hasDerivAt_rpow_const (p := m - 1) (Or.inl hpos)).comp t h1).const_mul m
    have heq : m * ((m - 1) * (1 + t) ^ (m - 1 - 1) * 1) = φ'' t := by
      dsimp only [φ'']
      have hsub : m - 1 - 1 = m - 2 := by ring
      rw [hsub]; ring
    exact heq ▸ h2
  have hφ''_bd : ∀ t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), ‖φ'' t‖ ≤ M := by
    intro t ht
    have hlo : (1 / 2 : ℝ) ≤ 1 + t := by linarith [ht.1]
    have hhi : 1 + t ≤ 3 / 2 := by linarith [ht.2]
    have hpow_le : (1 + t) ^ (m - 2) ≤ (1 / 2 : ℝ) ^ (m - 2) + (3 / 2 : ℝ) ^ (m - 2) := by
      rcases le_total 0 (m - 2) with h2 | h2
      · linarith [Real.rpow_le_rpow (by linarith) hhi h2,
          Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (m - 2)]
      · linarith [Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 1 / 2) hlo h2,
          Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2) (m - 2)]
    rw [Real.norm_eq_abs]
    dsimp only [φ'']
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
    exact mul_le_mul_of_nonneg_left hpow_le (abs_nonneg _)
  have hstep1 : ∀ u ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), ‖φ' u - m‖ ≤ M * |u| := by
    intro u hu
    have h0 : (0 : ℝ) ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := by constructor <;> norm_num
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t ht => (hφ' t ht).hasDerivWithinAt) hφ''_bd (convex_Icc _ _) h0 hu
    have hφ'0 : φ' 0 = m := by simp [φ']
    simpa [hφ'0, Real.norm_eq_abs] using hmv
  set ψ : ℝ → ℝ := fun t => φ t - (1 + m * t)
  have hsub : Set.Icc (-|x|) |x| ⊆ Set.Icc (-1 / 2 : ℝ) (1 / 2) := fun u hu =>
    ⟨by linarith [hu.1, hx], by linarith [hu.2, hx]⟩
  have hψ : ∀ u ∈ Set.Icc (-|x|) |x|, HasDerivWithinAt ψ (φ' u - m) (Set.Icc (-|x|) |x|) u := by
    intro u hu
    have h1 := hφ u (hsub hu)
    have h2 : HasDerivAt (fun t : ℝ => 1 + m * t) m u := by
      simpa using ((hasDerivAt_id u).const_mul m).const_add (1 : ℝ)
    exact (h1.sub h2).hasDerivWithinAt
  have hψ'_bd : ∀ u ∈ Set.Icc (-|x|) |x|, ‖φ' u - m‖ ≤ M * |x| := by
    intro u hu
    have hM_nn : 0 ≤ M := by positivity
    have hu_abs : |u| ≤ |x| := abs_le.2 ⟨hu.1, hu.2⟩
    exact (hstep1 u (hsub hu)).trans (mul_le_mul_of_nonneg_left hu_abs hM_nn)
  have h0x : (0 : ℝ) ∈ Set.Icc (-|x|) |x| := ⟨by linarith [abs_nonneg x], abs_nonneg x⟩
  have hxx : x ∈ Set.Icc (-|x|) |x| := ⟨neg_abs_le x, le_abs_self x⟩
  have hmv2 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hψ hψ'_bd (convex_Icc _ _) h0x hxx
  have hψ0 : ψ 0 = 0 := by simp [ψ, φ]
  rw [hψ0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, mul_assoc, ← sq, sq_abs] at hmv2
  exact hmv2

/-! ## Exact linear cancellation on `Fin d` -/

private lemma lin_cancel {d : ℕ} (hd : 2 ≤ d) (m a : ℝ) (g : Fin d → ℝ) :
    (d : ℝ)⁻¹ * ∑ v : Fin d,
      (1 + m * (a + (1 / 2) * ∑ w ∈ univ.erase v, g w) +
        m * (-(alphaJ d / (d : ℝ)) * (a + ∑ w ∈ univ.erase v, g w) + betaJ d * g v)) =
      1 + m * (alphaJ d * a + betaJ d * (-(d : ℝ)⁻¹ * ∑ w, g w)) := by
  set S : ℝ := ∑ w : Fin d, g w
  have hd_pos : (0 : ℝ) < d := by positivity
  have hd1_ne : (d : ℝ) + 1 ≠ 0 := by linarith
  have hterm : ∀ v : Fin d,
      1 + m * (a + (1 / 2) * ∑ w ∈ univ.erase v, g w) +
        m * (-(alphaJ d / (d : ℝ)) * (a + ∑ w ∈ univ.erase v, g w) + betaJ d * g v) =
      (1 + m * ((1 - alphaJ d / (d : ℝ)) * a + ((1 / 2) - alphaJ d / (d : ℝ)) * S)) +
        m * (-(1 / 2) + alphaJ d / (d : ℝ) + betaJ d) * g v := by
    intro v
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ v)]
    ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum]
  dsimp only [S]
  unfold betaJ alphaJ
  have h1p : (1 : ℝ) + (d : ℝ)⁻¹ ≠ 0 := by positivity
  field_simp [hd_pos.ne', hd1_ne, h1p]
  ring

/-! ## [J9] main proof -/

/-- **[J9]** (`proof/batches.md:99-106`). -/
theorem j9_proof {d : ℕ} (hd : 2 ≤ d) : J9Stmt d := by
  intro m hm
  have hd_pos : (0 : ℝ) < d := by positivity
  have hd_ge1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  set δ₀ : ℝ := (2 * (1 + (2 : ℝ) ^ (d + 1) * (d : ℝ)))⁻¹
  have hδ₀_pos : 0 < δ₀ := by positivity
  have hδ₀_le1 : δ₀ ≤ 1 := by
    rw [inv_le_one₀ (by positivity)]
    have : (0 : ℝ) ≤ (2 : ℝ) ^ (d + 1) * (d : ℝ) := by positivity
    linarith
  set M : ℝ := |m * (m - 1)| * ((1 / 2 : ℝ) ^ (m - 2) + (3 / 2 : ℝ) ^ (m - 2))
  set CT : ℝ := (d : ℝ) + (2 : ℝ) ^ (d + 1) * (d : ℝ)
  set CTsq : ℝ := 2 * ((2 : ℝ) ^ (d + 1)) ^ 2 * (d : ℝ)
  set C1 : ℝ := M * CTsq + m * CT
  set CF : ℝ := ((d : ℝ) + 1) * (2 : ℝ) ^ d
  set C2 : ℝ := m * |alphaJ d| * CF
  set KL : ℝ := m * (|alphaJ d| + |betaJ d|)
  set C3 : ℝ := m * KL * (2 * (d : ℝ)) + C1 * (1 + KL * (1 + (d : ℝ))) +
    (1 + m * (1 + (d : ℝ))) * C2 + C1 * (1 + (d : ℝ)) * C2
  set C : ℝ := C3 + m * |betaJ d| * CF
  refine ⟨δ₀, C, hδ₀_pos, by positivity, fun a g ha hg => ?_⟩
  have ha1 : |a| ≤ 1 := ha.trans hδ₀_le1
  have hg1 : ∀ w, |g w| ≤ 1 := fun w => (hg w).trans hδ₀_le1
  set S : ℝ := ∑ w : Fin d, g w
  set A : ℝ := ∑ w : Fin d, |g w|
  set Q : ℝ := a ^ 2 + ∑ w : Fin d, g w ^ 2
  have hA_nn : 0 ≤ A := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hsumsq_nn : 0 ≤ ∑ w : Fin d, g w ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hQ_nn : 0 ≤ Q := add_nonneg (sq_nonneg a) hsumsq_nn
  have hA_le_d : A ≤ (d : ℝ) := by
    calc A ≤ ∑ _w : Fin d, (1 : ℝ) := Finset.sum_le_sum fun w _ => hg1 w
      _ = (d : ℝ) := by simp
  have hA_le_dδ : A ≤ (d : ℝ) * δ₀ := by
    calc A ≤ ∑ _w : Fin d, δ₀ := Finset.sum_le_sum fun w _ => hg w
      _ = (d : ℝ) * δ₀ := by simp
  have hQ_le : Q ≤ 1 + (d : ℝ) := by
    have ha2 : a ^ 2 ≤ 1 := by nlinarith [sq_abs a, abs_nonneg a]
    have hg2 : ∑ w : Fin d, g w ^ 2 ≤ (d : ℝ) := by
      calc ∑ w : Fin d, g w ^ 2 ≤ ∑ _w : Fin d, (1 : ℝ) :=
            Finset.sum_le_sum fun w _ => by nlinarith [sq_abs (g w), abs_nonneg (g w), hg1 w]
        _ = (d : ℝ) := by simp
    linarith
  have hA2 : A ^ 2 ≤ (d : ℝ) * ∑ w : Fin d, g w ^ 2 := by
    simpa [A, sq_abs] using sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin d)))
      (f := fun w => |g w|)
  have haA_sq : (|a| + A) ^ 2 ≤ 2 * (d : ℝ) * Q := by
    have h1 : (|a| + A) ^ 2 ≤ 2 * a ^ 2 + 2 * A ^ 2 := by
      nlinarith [sq_nonneg (|a| - A), sq_abs a]
    have h2 : 2 * a ^ 2 ≤ 2 * (d : ℝ) * a ^ 2 := by nlinarith [sq_nonneg a]
    dsimp only [Q]
    nlinarith
  -- Per-child quadratic bound
  set Δ : Fin d → ℝ := fun v => a + (1 / 2) * ∑ w ∈ univ.erase v, g w
  set LH : Fin d → ℝ := fun v =>
    m * (-(alphaJ d / (d : ℝ)) * (a + ∑ w ∈ univ.erase v, g w) + betaJ d * g v)
  have hchild : ∀ v : Fin d,
      |T0D d a g v ^ m * Hm d m (aNextD d a g v) (g v) - (1 + m * Δ v + LH v)| ≤ C3 * Q := by
    intro v
    -- 1. `|T0D - 1| ≤ 1/2` and `(T0D - 1)^2 ≤ CTsq * Q`
    have hT1 := T0D_sub_one_abs_le a g ha1 hg1 v
    have hT_half : |T0D d a g v - 1| ≤ 1 / 2 := by
      calc |T0D d a g v - 1| ≤ |a| + (2 : ℝ) ^ (d + 1) * A := hT1
        _ ≤ δ₀ + (2 : ℝ) ^ (d + 1) * ((d : ℝ) * δ₀) := by gcongr
        _ = (1 + (2 : ℝ) ^ (d + 1) * (d : ℝ)) * δ₀ := by ring
        _ = 1 / 2 := by
            dsimp only [δ₀]
            have hpos : (1 : ℝ) + (2 : ℝ) ^ (d + 1) * (d : ℝ) ≠ 0 := by positivity
            field_simp [hpos]
    have hT_sq : (T0D d a g v - 1) ^ 2 ≤ CTsq * Q := by
      have hle : (T0D d a g v - 1) ^ 2 ≤ (|a| + (2 : ℝ) ^ (d + 1) * A) ^ 2 := by
        nlinarith [sq_abs (T0D d a g v - 1), abs_nonneg (T0D d a g v - 1), hT1,
          add_nonneg (abs_nonneg a) (mul_nonneg (by positivity) hA_nn)]
      have hsq2 : (|a| + (2 : ℝ) ^ (d + 1) * A) ^ 2 ≤
          2 * a ^ 2 + 2 * ((2 : ℝ) ^ (d + 1)) ^ 2 * A ^ 2 := by
        nlinarith [sq_nonneg (|a| - (2 : ℝ) ^ (d + 1) * A), sq_abs a]
      have hcoef : (1 : ℝ) ≤ ((2 : ℝ) ^ (d + 1)) ^ 2 * (d : ℝ) := by
        have h2p : (1 : ℝ) ≤ (2 : ℝ) ^ (d + 1) := one_le_pow₀ (by norm_num)
        nlinarith
      dsimp only [CTsq, Q]
      nlinarith [sq_nonneg a]
    -- 2. `e1 := T0D^m - (1 + m * Δ v)` satisfies `|e1| ≤ C1 * Q`
    set e1 : ℝ := T0D d a g v ^ m - (1 + m * Δ v)
    have he1 : |e1| ≤ C1 * Q := by
      have hrp := rpow_one_add_sub_lin_abs_le m (T0D d a g v - 1) hT_half
      rw [add_sub_cancel] at hrp
      have hTlin := T0D_sub_lin_abs_le hd a g ha1 hg1 v
      have hdecomp : e1 = (T0D d a g v ^ m - (1 + m * (T0D d a g v - 1))) +
          m * (T0D d a g v - (1 + Δ v)) := by dsimp only [e1]; ring
      rw [hdecomp]
      calc |(T0D d a g v ^ m - (1 + m * (T0D d a g v - 1))) + m * (T0D d a g v - (1 + Δ v))|
          ≤ |T0D d a g v ^ m - (1 + m * (T0D d a g v - 1))| +
              |m * (T0D d a g v - (1 + Δ v))| := abs_add_le _ _
        _ = |T0D d a g v ^ m - (1 + m * (T0D d a g v - 1))| +
              m * |T0D d a g v - (1 + Δ v)| := by rw [abs_mul, abs_of_pos hm]
        _ ≤ M * (T0D d a g v - 1) ^ 2 + m * (CT * Q) := by gcongr
        _ ≤ M * (CTsq * Q) + m * (CT * Q) := by gcongr
        _ = C1 * Q := by dsimp only [C1]; ring
    -- 3. `e2 := Hm (aNextD) (g v) - (1 + LH v)` satisfies `|e2| ≤ C2 * Q`
    set z : Fin d → ℝ := Function.update g v a
    have hz1 : ∀ w, |z w| ≤ 1 := fun w => by
      by_cases h : w = v
      · subst h; simpa [z] using ha1
      · simpa [z, h] using hg1 w
    have hz_sum : ∑ w : Fin d, z w = a + ∑ w ∈ univ.erase v, g w := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
      simp only [z, Function.update_self]
      congr 1
      exact Finset.sum_congr rfl fun w hw => Function.update_of_ne (Finset.ne_of_mem_erase hw) a g
    have hz_sq : ∑ w : Fin d, z w ^ 2 ≤ Q := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
      simp only [z, Function.update_self]
      have hcongr : ∑ w ∈ univ.erase v, (Function.update g v a w) ^ 2 =
          ∑ w ∈ univ.erase v, g w ^ 2 :=
        Finset.sum_congr rfl fun w hw => by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hw)]
      rw [hcongr]
      have hsub : ∑ w ∈ univ.erase v, g w ^ 2 ≤ ∑ w : Fin d, g w ^ 2 :=
        Finset.sum_le_univ_sum_of_nonneg fun w => sq_nonneg (g w)
      dsimp only [Q]
      linarith
    set e2 : ℝ := Hm d m (aNextD d a g v) (g v) - (1 + LH v)
    have he2 : |e2| ≤ C2 * Q := by
      have hF := Fd_sub_lin_abs_le hd z hz1
      rw [hz_sum] at hF
      have he2_eq : e2 = m * alphaJ d *
          (Fd d z - (-(d : ℝ)⁻¹ * (a + ∑ w ∈ univ.erase v, g w))) := by
        dsimp only [e2, Hm, aNextD, LH, z]; ring
      rw [he2_eq, abs_mul, abs_mul, abs_of_pos hm]
      calc m * |alphaJ d| * |Fd d z - (-(d : ℝ)⁻¹ * (a + ∑ w ∈ univ.erase v, g w))|
          ≤ m * |alphaJ d| * (CF * ∑ w, z w ^ 2) := by gcongr
        _ ≤ m * |alphaJ d| * (CF * Q) := by gcongr
        _ = C2 * Q := by dsimp only [C2]; ring
    -- 4. Linear bounds on `|m * Δ v|` and `|LH v|`
    have hsum_er_le : |∑ w ∈ univ.erase v, g w| ≤ A :=
      (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_univ_sum_of_nonneg fun w => abs_nonneg (g w))
    have hΔ_le : |Δ v| ≤ |a| + A := by
      dsimp only [Δ]
      calc |a + (1 / 2) * ∑ w ∈ univ.erase v, g w|
          ≤ |a| + |(1 / 2) * ∑ w ∈ univ.erase v, g w| := abs_add_le _ _
        _ = |a| + (1 / 2) * |∑ w ∈ univ.erase v, g w| := by
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        _ ≤ |a| + 1 * A := by linarith [hsum_er_le, hA_nn]
        _ = |a| + A := by ring
    have hLH_le : |LH v| ≤ KL * (|a| + A) := by
      have hgv_le : |g v| ≤ |a| + A := by
        have h1 : |g v| ≤ A :=
          Finset.single_le_sum (f := fun w => |g w|) (fun w _ => abs_nonneg (g w)) (Finset.mem_univ v)
        linarith [abs_nonneg a]
      have hd_inv_le : (d : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hd_ge1
      dsimp only [LH, KL]
      rw [abs_mul, abs_of_pos hm]
      have h1 : |-(alphaJ d / (d : ℝ)) * (a + ∑ w ∈ univ.erase v, g w) + betaJ d * g v| ≤
          (|alphaJ d| + |betaJ d|) * (|a| + A) := by
        calc |-(alphaJ d / (d : ℝ)) * (a + ∑ w ∈ univ.erase v, g w) + betaJ d * g v|
            ≤ |-(alphaJ d / (d : ℝ)) * (a + ∑ w ∈ univ.erase v, g w)| + |betaJ d * g v| :=
              abs_add_le _ _
          _ = |alphaJ d| * (d : ℝ)⁻¹ * |a + ∑ w ∈ univ.erase v, g w| + |betaJ d| * |g v| := by
              rw [abs_mul, abs_neg, abs_div, abs_of_pos hd_pos, div_eq_mul_inv, abs_mul]
          _ ≤ |alphaJ d| * 1 * (|a| + A) + |betaJ d| * (|a| + A) := by
              gcongr
              exact (abs_add_le _ _).trans (by linarith [hsum_er_le])
          _ = (|alphaJ d| + |betaJ d|) * (|a| + A) := by ring
      calc m * |-(alphaJ d / (d : ℝ)) * (a + ∑ w ∈ univ.erase v, g w) + betaJ d * g v|
          ≤ m * ((|alphaJ d| + |betaJ d|) * (|a| + A)) := by gcongr
        _ = m * (|alphaJ d| + |betaJ d|) * (|a| + A) := by ring
    have h1LH : |1 + LH v| ≤ 1 + KL * (1 + (d : ℝ)) := by
      calc |1 + LH v| ≤ |1| + |LH v| := abs_add_le _ _
        _ ≤ 1 + KL * (|a| + A) := by simp [hLH_le]
        _ ≤ 1 + KL * (1 + (d : ℝ)) := by gcongr
    have h1Δ : |1 + m * Δ v| ≤ 1 + m * (1 + (d : ℝ)) := by
      calc |1 + m * Δ v| ≤ |1| + |m * Δ v| := abs_add_le _ _
        _ = 1 + m * |Δ v| := by rw [abs_one, abs_mul, abs_of_pos hm]
        _ ≤ 1 + m * (|a| + A) := by gcongr
        _ ≤ 1 + m * (1 + (d : ℝ)) := by gcongr
    -- 5. Combine the four error terms of the product
    have hprod_eq : T0D d a g v ^ m * Hm d m (aNextD d a g v) (g v) - (1 + m * Δ v + LH v) =
        (m * Δ v) * LH v + e1 * (1 + LH v) + (1 + m * Δ v) * e2 + e1 * e2 := by
      dsimp only [e1, e2]; ring
    have ht1 : |(m * Δ v) * LH v| ≤ m * KL * (2 * (d : ℝ)) * Q := by
      rw [abs_mul, abs_mul, abs_of_pos hm]
      calc m * |Δ v| * |LH v|
          ≤ m * (|a| + A) * (KL * (|a| + A)) := by gcongr
        _ = m * KL * (|a| + A) ^ 2 := by ring
        _ ≤ m * KL * (2 * (d : ℝ) * Q) := by gcongr
        _ = m * KL * (2 * (d : ℝ)) * Q := by ring
    have ht2 : |e1 * (1 + LH v)| ≤ C1 * (1 + KL * (1 + (d : ℝ))) * Q := by
      rw [abs_mul]
      calc |e1| * |1 + LH v| ≤ (C1 * Q) * (1 + KL * (1 + (d : ℝ))) := by gcongr
        _ = C1 * (1 + KL * (1 + (d : ℝ))) * Q := by ring
    have ht3 : |(1 + m * Δ v) * e2| ≤ (1 + m * (1 + (d : ℝ))) * C2 * Q := by
      rw [abs_mul]
      calc |1 + m * Δ v| * |e2| ≤ (1 + m * (1 + (d : ℝ))) * (C2 * Q) := by gcongr
        _ = (1 + m * (1 + (d : ℝ))) * C2 * Q := by ring
    have ht4 : |e1 * e2| ≤ C1 * (1 + (d : ℝ)) * C2 * Q := by
      rw [abs_mul]
      have he1_bd : |e1| ≤ C1 * (1 + (d : ℝ)) := he1.trans (mul_le_mul_of_nonneg_left hQ_le (by positivity))
      calc |e1| * |e2| ≤ (C1 * (1 + (d : ℝ))) * (C2 * Q) := by gcongr
        _ = C1 * (1 + (d : ℝ)) * C2 * Q := by ring
    rw [hprod_eq]
    calc |(m * Δ v) * LH v + e1 * (1 + LH v) + (1 + m * Δ v) * e2 + e1 * e2|
        ≤ |(m * Δ v) * LH v + e1 * (1 + LH v) + (1 + m * Δ v) * e2| + |e1 * e2| := abs_add_le _ _
      _ ≤ |(m * Δ v) * LH v + e1 * (1 + LH v)| + |(1 + m * Δ v) * e2| + |e1 * e2| := by
          linarith [abs_add_le ((m * Δ v) * LH v + e1 * (1 + LH v)) ((1 + m * Δ v) * e2)]
      _ ≤ |(m * Δ v) * LH v| + |e1 * (1 + LH v)| + |(1 + m * Δ v) * e2| + |e1 * e2| := by
          linarith [abs_add_le ((m * Δ v) * LH v) (e1 * (1 + LH v))]
      _ ≤ m * KL * (2 * (d : ℝ)) * Q + C1 * (1 + KL * (1 + (d : ℝ))) * Q +
            (1 + m * (1 + (d : ℝ))) * C2 * Q + C1 * (1 + (d : ℝ)) * C2 * Q := by linarith
      _ = C3 * Q := by dsimp only [C3]; ring
  -- Average over `v : Fin d` and apply linear cancellation
  have hcancel := lin_cancel hd m a g
  have hmain_eq : (d : ℝ)⁻¹ * ∑ v, T0D d a g v ^ m * Hm d m (aNextD d a g v) (g v) -
      Hm d m a (Fd d g) =
      (d : ℝ)⁻¹ * ∑ v, (T0D d a g v ^ m * Hm d m (aNextD d a g v) (g v) - (1 + m * Δ v + LH v)) -
        m * betaJ d * (Fd d g - (-(d : ℝ)⁻¹ * S)) := by
    rw [Finset.sum_sub_distrib, mul_sub]
    have hc' : (d : ℝ)⁻¹ * ∑ v : Fin d, (1 + m * Δ v + LH v) =
        1 + m * (alphaJ d * a + betaJ d * (-(d : ℝ)⁻¹ * S)) := hcancel
    rw [hc']
    dsimp only [Hm, S]
    ring
  have hFg := Fd_sub_lin_abs_le hd g hg1
  have hsum_le_Q : ∑ w : Fin d, g w ^ 2 ≤ Q := le_add_of_nonneg_left (sq_nonneg a)
  have havg_le : |(d : ℝ)⁻¹ * ∑ v,
      (T0D d a g v ^ m * Hm d m (aNextD d a g v) (g v) - (1 + m * Δ v + LH v))| ≤ C3 * Q := by
    rw [abs_mul, abs_of_pos (inv_pos.2 hd_pos)]
    calc (d : ℝ)⁻¹ * |∑ v, (T0D d a g v ^ m * Hm d m (aNextD d a g v) (g v) -
            (1 + m * Δ v + LH v))|
        ≤ (d : ℝ)⁻¹ * ∑ v : Fin d,
            |T0D d a g v ^ m * Hm d m (aNextD d a g v) (g v) - (1 + m * Δ v + LH v)| := by
          gcongr
          exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ (d : ℝ)⁻¹ * ∑ _v : Fin d, (C3 * Q) := by
          gcongr with v _
          exact hchild v
      _ = (d : ℝ)⁻¹ * ((d : ℝ) * (C3 * Q)) := by simp
      _ = C3 * Q := by field_simp [hd_pos.ne']
  rw [hmain_eq]
  calc |(d : ℝ)⁻¹ * ∑ v, (T0D d a g v ^ m * Hm d m (aNextD d a g v) (g v) -
          (1 + m * Δ v + LH v)) - m * betaJ d * (Fd d g - (-(d : ℝ)⁻¹ * S))|
      ≤ |(d : ℝ)⁻¹ * ∑ v, (T0D d a g v ^ m * Hm d m (aNextD d a g v) (g v) -
          (1 + m * Δ v + LH v))| + |m * betaJ d * (Fd d g - (-(d : ℝ)⁻¹ * S))| :=
        abs_sub _ _
    _ = |(d : ℝ)⁻¹ * ∑ v, (T0D d a g v ^ m * Hm d m (aNextD d a g v) (g v) -
          (1 + m * Δ v + LH v))| + m * |betaJ d| * |Fd d g - (-(d : ℝ)⁻¹ * S)| := by
        rw [abs_mul (m * betaJ d), abs_mul m (betaJ d), abs_of_pos hm]
    _ ≤ C3 * Q + m * |betaJ d| * (CF * ∑ w, g w ^ 2) := by gcongr
    _ ≤ C3 * Q + m * |betaJ d| * (CF * Q) := by gcongr
    _ = C * Q := by dsimp only [C]; ring

end CritFPTAS.SCBatches.N
