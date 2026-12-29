import CritFPTAS.SCTransportBDefs
import CritFPTAS.SCTransportFinal

/-!
# TRANSPORT-B node [Q6-T1]: trace sum, case 1 (proof/transport.md:107)
-/

noncomputable section

namespace CritFPTAS.SCTransportB

open Finset Walks SCPositive

private lemma rIdx_bounds {d : ℕ} (hd : 2 ≤ d) {v : ℝ} (hv : 0 < v) (hv1 : v ≤ 1) :
    ((d : ℝ)⁻¹) ^ SCTransport.rIdx d v ≤ v ∧
      v ≤ (d : ℝ) * ((d : ℝ)⁻¹) ^ SCTransport.rIdx d v := by
  have hd1 : (1 : ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  have hd0 : (0 : ℝ) < d := by linarith
  have h1v : 0 < 1 / v := by positivity
  set r := SCTransport.rIdx d v with hr
  have hrdef : r = ⌈Real.logb d (1 / v)⌉₊ := rfl
  constructor
  · have hle : Real.logb d (1 / v) ≤ (r : ℝ) := by rw [hrdef]; exact Nat.le_ceil _
    have hp : 1 / v ≤ (d : ℝ) ^ (r : ℝ) := (Real.logb_le_iff_le_rpow hd1 h1v).1 hle
    rw [Real.rpow_natCast, one_div] at hp
    rw [inv_pow]
    exact (inv_le_comm₀ (pow_pos hd0 r) hv).2 hp
  · rcases hr_eq : r with _ | m
    · rw [pow_zero, mul_one]; linarith
    · have hmlt : (m : ℝ) < Real.logb d (1 / v) := by
        rw [← Nat.add_one_le_ceil_iff, ← hrdef, hr_eq]
      have hp : (d : ℝ) ^ (m : ℝ) < 1 / v := (Real.lt_logb_iff_rpow_lt hd1 h1v).1 hmlt
      rw [Real.rpow_natCast, one_div] at hp
      have hvinv : v < ((d : ℝ) ^ m)⁻¹ := (lt_inv_comm₀ hv (pow_pos hd0 m)).2 hp
      have heq : (d : ℝ) * ((d : ℝ)⁻¹) ^ (m + 1) = ((d : ℝ) ^ m)⁻¹ := by
        rw [pow_succ', ← mul_assoc, mul_inv_cancel₀ hd0.ne', one_mul, inv_pow]
      linarith

private lemma one_add_pow12_le_exp2 (r : ℕ) :
    (1 + (r : ℝ)) ^ 12 ≤ (2 / (Real.log 2 / 12) ^ 12) * (2 : ℝ) ^ r := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set α : ℝ := Real.log 2 / 12 with hα
  have hα0 : 0 < α := by positivity
  have h1r : 0 ≤ 1 + (r : ℝ) := by positivity
  have hle : α * (1 + (r : ℝ)) ≤ Real.exp (α * (1 + (r : ℝ))) := by
    linarith [Real.add_one_le_exp (α * (1 + (r : ℝ)))]
  have hpow : (α * (1 + (r : ℝ))) ^ 12 ≤ (Real.exp (α * (1 + (r : ℝ)))) ^ 12 :=
    pow_le_pow_left₀ (mul_nonneg hα0.le h1r) hle 12
  have hexp : (Real.exp (α * (1 + (r : ℝ)))) ^ 12 = 2 * (2 : ℝ) ^ r := by
    rw [← Real.exp_nat_mul]
    have hmul : (12 : ℕ) * (α * (1 + (r : ℝ))) = Real.log 2 + (r : ℕ) * Real.log 2 := by
      rw [hα]; push_cast; ring
    rw [hmul, Real.exp_add, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  rw [mul_pow, hexp] at hpow
  have hα12 : 0 < α ^ 12 := pow_pos hα0 12
  calc (1 + (r : ℝ)) ^ 12 = (α ^ 12)⁻¹ * (α ^ 12 * (1 + (r : ℝ)) ^ 12) := by field_simp
    _ ≤ (α ^ 12)⁻¹ * (2 * (2 : ℝ) ^ r) := mul_le_mul_of_nonneg_left hpow (inv_nonneg.2 hα12.le)
    _ = (2 / α ^ 12) * (2 : ℝ) ^ r := by ring

/-- **[Q6-T1]** Trace sum, case 1 (proof/transport.md:107). -/
theorem q6_t1_proof {d : ℕ} (hd : 2 ≤ d) : TrBT1Stmt d := by
  intro K C₁ Ch Cl CL hC₁ hCh
  obtain ⟨Cv0, hCv0, Hv0⟩ := SCTransport.v0_bundle hd Ch
  obtain ⟨Cv, hCv, Hv⟩ := SCTransport.v_bundle hd Ch
  have hd1 : (1 : ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  have hd0 : (0 : ℝ) < d := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set M : ℝ := 2 / (Real.log 2 / 12) ^ 12 with hMdef
  have hM0 : 0 ≤ M := by positivity
  set C0 : ℝ := Cv0 * Cv + (d : ℝ) ^ Cl + (1 + (CL : ℝ)) ^ 12 * Cv ^ 2 * (M * (d : ℝ)) with hC0def
  have hC0 : 0 ≤ C0 := by positivity
  refine ⟨C0 * C₁ * Cv, by positivity, ?_⟩
  intro V _ _ G _ hdeg h W hh hGh hW P ι _ _ R hshift hwA hlen
  obtain ⟨hV0_bnd, hE_le, -, -, -⟩ := Hv0 V G hdeg h hh hGh
  obtain ⟨hV_bnd, -, hV_adj, hSop_l1⟩ := Hv V G hdeg h hh hGh W hW
  have hpt : ∀ i : ι, q7Bd G d h (R.sorg i) (R.len i) ≤ C0 * SCTransport.Vfun G d h W (R.org i) := by
    intro i
    set z := R.org i
    set z' := R.sorg i
    set l := R.len i
    set v := SCTransport.Vfun G d h W z
    set r := SCTransport.rIdx d v
    have hv_pos : 0 < v := (hV_bnd z).1
    have hv_le1 : v ≤ 1 := (hV_bnd z).2.1
    have hV0_nonneg : 0 ≤ SCTransport.V0 G d h z' :=
      le_trans (inv_nonneg.2 (Nat.cast_nonneg _)) (hV0_bnd z').1
    have hV_shift : SCTransport.Vfun G d h W z' ≤ Cv * v := by
      rcases (hshift i).2 with heq | hadj
      · rw [show z' = z from heq]; nlinarith
      · exact hV_adj z' z hadj.symm
    have hV0_le : SCTransport.V0 G d h z' ≤ Cv * v :=
      (hV_bnd z').2.2.trans hV_shift
    have ht1 : SCPos0.posE G d z' ≤ Cv0 * Cv * v := by
      calc SCPos0.posE G d z' ≤ Cv0 * SCTransport.V0 G d h z' := (hE_le z').1
        _ ≤ Cv0 * (Cv * v) := mul_le_mul_of_nonneg_left hV0_le (by linarith)
        _ = Cv0 * Cv * v := by ring
    obtain ⟨hr_lo, hr_hi⟩ := rIdx_bounds hd hv_pos hv_le1
    have ht2 : ((d : ℝ)⁻¹) ^ l ≤ (d : ℝ) ^ Cl * v := by
      have hle_exp : r ≤ l + Cl := (hlen i).1
      have hdinv_le1 : (d : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hd1.le
      have hpow_le : ((d : ℝ)⁻¹) ^ (l + Cl) ≤ ((d : ℝ)⁻¹) ^ r :=
        pow_le_pow_of_le_one (inv_nonneg.2 hd0.le) hdinv_le1 hle_exp
      have heq : ((d : ℝ)⁻¹) ^ l = (d : ℝ) ^ Cl * ((d : ℝ)⁻¹) ^ (l + Cl) := by
        rw [pow_add, ← mul_assoc, mul_comm ((d : ℝ) ^ Cl), mul_assoc, ← mul_pow,
          mul_inv_cancel₀ hd0.ne', one_pow, mul_one]
      rw [heq]
      exact mul_le_mul_of_nonneg_left (hpow_le.trans hr_lo) (pow_nonneg hd0.le Cl)
    have ht3 : (1 + (l : ℝ)) ^ 12 * SCTransport.V0 G d h z' ^ 2 ≤
        (1 + (CL : ℝ)) ^ 12 * Cv ^ 2 * (M * (d : ℝ)) * v := by
      have hl_ub : (l : ℝ) ≤ (CL : ℝ) * (1 + (r : ℝ)) := by
        exact_mod_cast (hlen i).2
      have h1l : 1 + (l : ℝ) ≤ (1 + (CL : ℝ)) * (1 + (r : ℝ)) := by
        have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
        nlinarith
      have h1l12 : (1 + (l : ℝ)) ^ 12 ≤ (1 + (CL : ℝ)) ^ 12 * (1 + (r : ℝ)) ^ 12 := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (by positivity) h1l 12
      have hV0_sq : SCTransport.V0 G d h z' ^ 2 ≤ Cv ^ 2 * v ^ 2 := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ hV0_nonneg hV0_le 2
      have hdinv_le2 : (d : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ :=
        inv_anti₀ (by norm_num) (by exact_mod_cast hd)
      have hv_le2 : v ≤ (d : ℝ) * ((2 : ℝ)⁻¹) ^ r :=
        hr_hi.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (inv_nonneg.2 hd0.le) hdinv_le2 r) hd0.le)
      have hr12_v : (1 + (r : ℝ)) ^ 12 * v ≤ M * (d : ℝ) := by
        have h1 := one_add_pow12_le_exp2 r
        calc (1 + (r : ℝ)) ^ 12 * v
            ≤ (M * (2 : ℝ) ^ r) * ((d : ℝ) * ((2 : ℝ)⁻¹) ^ r) :=
              mul_le_mul h1 hv_le2 hv_pos.le (by positivity)
          _ = M * (d : ℝ) * (((2 : ℝ) * (2 : ℝ)⁻¹) ^ r) := by rw [mul_pow]; ring
          _ = M * (d : ℝ) := by norm_num
      calc (1 + (l : ℝ)) ^ 12 * SCTransport.V0 G d h z' ^ 2
          ≤ ((1 + (CL : ℝ)) ^ 12 * (1 + (r : ℝ)) ^ 12) * (Cv ^ 2 * v ^ 2) :=
            mul_le_mul h1l12 hV0_sq (sq_nonneg _) (by positivity)
        _ = (1 + (CL : ℝ)) ^ 12 * Cv ^ 2 * ((1 + (r : ℝ)) ^ 12 * v) * v := by ring
        _ ≤ (1 + (CL : ℝ)) ^ 12 * Cv ^ 2 * (M * (d : ℝ)) * v := by
            have hfac : 0 ≤ (1 + (CL : ℝ)) ^ 12 * Cv ^ 2 := by positivity
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr12_v hfac) hv_pos.le
    unfold q7Bd
    rw [hC0def]
    linarith
  have hsum_i : ∑ i, R.wt i * q7Bd G d h (R.sorg i) (R.len i) ≤
      C0 * ∑ z, orgWt R z * SCTransport.Vfun G d h W z := by
    have h1 : ∑ i, R.wt i * q7Bd G d h (R.sorg i) (R.len i) ≤
        C0 * ∑ i, R.wt i * SCTransport.Vfun G d h W (R.org i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      calc R.wt i * q7Bd G d h (R.sorg i) (R.len i)
          ≤ R.wt i * (C0 * SCTransport.Vfun G d h W (R.org i)) :=
            mul_le_mul_of_nonneg_left (hpt i) (hshift i).1
        _ = C0 * (R.wt i * SCTransport.Vfun G d h W (R.org i)) := by ring
    refine h1.trans (le_of_eq ?_)
    congr 1
    rw [← Finset.sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := R.org)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun z _ => ?_
    unfold orgWt
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [(Finset.mem_filter.1 hi).2]
  have hsum_z : ∑ z, orgWt R z * SCTransport.Vfun G d h W z ≤
      C₁ * ∑ z ∈ SCTransport.setA G P, SCTransport.Vfun G d h W z := by
    calc ∑ z, orgWt R z * SCTransport.Vfun G d h W z
        ≤ ∑ z, (C₁ * SCTransport.ind (SCTransport.setA G P) z) * SCTransport.Vfun G d h W z :=
          Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_right (hwA z) (hV_bnd z).1.le
      _ = C₁ * ∑ z, SCTransport.ind (SCTransport.setA G P) z * SCTransport.Vfun G d h W z := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ => by ring
      _ = C₁ * ∑ z ∈ SCTransport.setA G P, SCTransport.Vfun G d h W z := by
          congr 1
          simp only [SCTransport.ind, ite_mul, one_mul, zero_mul, Finset.sum_ite_mem,
            Finset.univ_inter]
  have hSop0 : ∀ z, 0 ≤ SCTransport.Sop G d W z := fun z =>
    Finset.sum_nonneg fun l _ => mul_nonneg (by positivity)
      (Finset.sum_nonneg fun y _ => mul_nonneg (SCPos0.greenLen_nonneg G d l z y) (hW y))
  have hsum_A : ∑ z ∈ SCTransport.setA G P, SCTransport.Vfun G d h W z ≤
      Cv * (zTB1 G d K h P + ∑ x, W x) := by
    have hV_le : ∀ z, SCTransport.Vfun G d h W z ≤ SCTransport.V0 G d h z + SCTransport.Sop G d W z :=
      fun z => min_le_right _ _
    have h1 : ∑ z ∈ SCTransport.setA G P, SCTransport.Vfun G d h W z ≤
        (∑ z ∈ SCTransport.setA G P, SCTransport.V0 G d h z) +
          ∑ z ∈ SCTransport.setA G P, SCTransport.Sop G d W z := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun z _ => hV_le z
    have htheta0 : 0 ≤ SCTransport.thetaDy G d K (SCTransport.setA G P) :=
      tsum_nonneg fun k => by positivity
    have hV0A_le : ∑ z ∈ SCTransport.setA G P, SCTransport.V0 G d h z ≤ zTB1 G d K h P := by
      unfold zTB1; linarith
    have hzTB1_0 : 0 ≤ zTB1 G d K h P := by
      have hsumV0 : 0 ≤ ∑ z ∈ SCTransport.setA G P, SCTransport.V0 G d h z :=
        Finset.sum_nonneg fun z _ => le_trans (inv_nonneg.2 (Nat.cast_nonneg _)) (hV0_bnd z).1
      unfold zTB1; linarith
    have hSopA_le : ∑ z ∈ SCTransport.setA G P, SCTransport.Sop G d W z ≤ Cv * ∑ x, W x :=
      (Finset.sum_le_univ_sum_of_nonneg hSop0).trans hSop_l1
    nlinarith
  calc ∑ i, R.wt i * q7Bd G d h (R.sorg i) (R.len i)
      ≤ C0 * ∑ z, orgWt R z * SCTransport.Vfun G d h W z := hsum_i
    _ ≤ C0 * (C₁ * ∑ z ∈ SCTransport.setA G P, SCTransport.Vfun G d h W z) :=
        mul_le_mul_of_nonneg_left hsum_z hC0
    _ ≤ C0 * (C₁ * (Cv * (zTB1 G d K h P + ∑ x, W x))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_A hC₁) hC0
    _ = C0 * C₁ * Cv * (zTB1 G d K h P + ∑ x, W x) := by ring

end CritFPTAS.SCTransportB
