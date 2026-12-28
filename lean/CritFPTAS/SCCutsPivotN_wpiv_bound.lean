import CritFPTAS.SCCutsPivotDefs
import CritFPTAS.SCCutsPreFinal
import CritFPTAS.SCTransportFinal

/-!
# CUTS-PIVOT node `wpiv_bound` (proved)

Proves `WpivBoundStmt d` (`proof/cuts.md:277–279`): `wpiv ≥ 0`, `V₀ ≤ Vpiv ≤ 1`,
multiply-attached root count `≤ C · zPiv`, `∑_X wpiv ≤ C · zPiv`, and `∑_X Vpiv ≤ C · zPiv`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CritFPTAS.SCCutsPivot.N

open CritFPTAS.SCCutsPivot

private lemma pow6_le_2500_mul_two_pow : ∀ l : ℕ, ((2 + (l : ℝ)) ^ 6) ≤ 2500 * (2 : ℝ) ^ (l + 1)
  | 0 => by norm_num
  | 1 => by norm_num
  | 2 => by norm_num
  | 3 => by norm_num
  | 4 => by norm_num
  | 5 => by norm_num
  | 6 => by norm_num
  | 7 => by norm_num
  | k + 8 => by
    have ih := pow6_le_2500_mul_two_pow (k + 7)
    have hk : (9 : ℝ) ≤ 2 + ((k + 7 : ℕ) : ℝ) := by push_cast; linarith
    have hstep : (2 + ((k + 8 : ℕ) : ℝ)) ^ 6 ≤ 2 * (2 + ((k + 7 : ℕ) : ℝ)) ^ 6 := by
      set t : ℝ := 2 + ((k + 7 : ℕ) : ℝ)
      have ht1 : (2 + ((k + 8 : ℕ) : ℝ)) = t + 1 := by simp only [t]; push_cast; ring
      rw [ht1]
      have hrat : (t + 1) ^ 6 ≤ ((10 / 9 : ℝ) * t) ^ 6 := by
        refine pow_le_pow_left₀ (by linarith) ?_ 6
        linarith
      have hconst : ((10 / 9 : ℝ) ^ 6) ≤ 2 := by norm_num
      have ht6 : 0 ≤ t ^ 6 := by positivity
      calc (t + 1) ^ 6 ≤ ((10 / 9 : ℝ) * t) ^ 6 := hrat
        _ = (10 / 9 : ℝ) ^ 6 * t ^ 6 := by rw [mul_pow]
        _ ≤ 2 * t ^ 6 := mul_le_mul_of_nonneg_right hconst ht6
    calc (2 + ((k + 8 : ℕ) : ℝ)) ^ 6
        ≤ 2 * (2 + ((k + 7 : ℕ) : ℝ)) ^ 6 := hstep
      _ ≤ 2 * (2500 * (2 : ℝ) ^ (k + 7 + 1)) := by linarith
      _ = 2500 * (2 : ℝ) ^ (k + 8 + 1) := by rw [pow_succ]; ring

private lemma inv_pow_le_2500_inv_pow6 {d : ℕ} (hd : 2 ≤ d) (l : ℕ) :
    ((d : ℝ)⁻¹) ^ (l + 1) ≤ 2500 * ((2 + (l : ℝ)) ^ 6)⁻¹ := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hinv : (d : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hd2
  have h1 : ((d : ℝ)⁻¹) ^ (l + 1) ≤ ((2 : ℝ)⁻¹) ^ (l + 1) :=
    pow_le_pow_left₀ (by positivity) hinv (l + 1)
  refine h1.trans ?_
  rw [inv_pow]
  have hpos1 : (0 : ℝ) < (2 : ℝ) ^ (l + 1) := by positivity
  have hpos2 : (0 : ℝ) < (2 + (l : ℝ)) ^ 6 := by positivity
  rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ hpos1 hpos2]
  linarith [pow6_le_2500_mul_two_pow l]

/-- **[WPIV-BOUND]** (`proof/cuts.md:277–279`): `wpiv ≥ 0`, `V₀ ≤ Vpiv ≤ 1`, multiply-attached
root count `≤ C · zPiv`, `∑_X wpiv ≤ C · zPiv`, and `∑_X Vpiv ≤ C · zPiv`. -/
theorem wpiv_bound_proof {d : ℕ} (hd : 2 ≤ d) : WpivBoundStmt d := by
  obtain ⟨Ch, -, hchg⟩ := SCCutsPre.p4_charge hd
  obtain ⟨Cv0, -, hV0B⟩ := SCTransport.v0_bundle hd Ch
  set C0 : ℝ := 2500 * (17 * (d : ℝ) ^ 2 + 64 * ((d : ℝ) + 1) ^ 2) with hC0_def
  set C : ℝ := C0 + 1 with hC_def
  refine ⟨C, by positivity, ?_⟩
  intro V _ _ G _ hdeg P
  have hd1 : 1 ≤ d := by omega
  obtain ⟨hh, hG, -⟩ := hchg V G hdeg
  have hV0_all := (hV0B V G hdeg (SCCutsPre.cutCharge G d) hh hG).1
  have hV0_le1 : ∀ x : V, SCCutsPre.V0c G d x ≤ 1 := fun x => (hV0_all x).2
  have hV0_nn : ∀ x : V, 0 ≤ SCCutsPre.V0c G d x := fun x =>
    (SCCutsPre.V0c_pos hd V G hdeg x).le
  have hcc_nn : ∀ x : V, 0 ≤ SCCutsPre.cutCharge G d x := fun x => (hh x).1
  have hN1_ge1 : 1 ≤ SCPathCount.pcN1a d V G P :=
    SCCutsPre.N.p5_aux.pcN1a_ge_one G d P
  have hwpiv_nn : ∀ x : V, 0 ≤ wpiv G d P x := by
    intro x
    unfold wpiv
    split_ifs with hx
    · exact tsum_nonneg fun l => mul_nonneg (by positivity)
        (SCCutsPre.N.p5_aux.bExt_bounds G d (hd := hd1) hdeg P hx (l + 1)).1
    · exact le_rfl
  have hVpiv_bds : ∀ x : V, SCCutsPre.V0c G d x ≤ Vpiv G d P x ∧ Vpiv G d P x ≤ 1 := by
    intro x
    unfold Vpiv
    refine ⟨le_min (hV0_le1 x) ?_, min_le_left _ _⟩
    linarith [hwpiv_nn x]
  have hzPiv_ge_N1 : SCPathCount.pcN1a d V G P ≤ zPiv G d P := by
    unfold zPiv
    have h1 : 0 ≤ ∑ a ∈ SCTransport.setA G P, SCCutsPre.cutCharge G d a :=
      Finset.sum_nonneg fun a _ => hcc_nn a
    have h2 : 0 ≤ ∑ a ∈ SCTransport.setA G P, SCCutsPre.V0c G d a :=
      Finset.sum_nonneg fun a _ => hV0_nn a
    linarith
  have hzPiv_ge_cc : ∑ a ∈ SCTransport.setA G P, SCCutsPre.cutCharge G d a ≤ zPiv G d P := by
    unfold zPiv
    have h2 : 0 ≤ ∑ a ∈ SCTransport.setA G P, SCCutsPre.V0c G d a :=
      Finset.sum_nonneg fun a _ => hV0_nn a
    linarith
  have hzPiv_ge_v0 : ∑ a ∈ SCTransport.setA G P, SCCutsPre.V0c G d a ≤ zPiv G d P := by
    unfold zPiv
    have h1 : 0 ≤ ∑ a ∈ SCTransport.setA G P, SCCutsPre.cutCharge G d a :=
      Finset.sum_nonneg fun a _ => hcc_nn a
    linarith
  have hzPiv_nn : 0 ≤ zPiv G d P := by linarith
  -- Multiply-attached root count
  have hX2 : (((SCCutsPre.exRoots G P).filter (fun x =>
        2 ≤ (SCCutsPre.pivots G P x).card)).card : ℝ) ≤ C * zPiv G d P := by
    have h1 := SCCutsPre.N.p5_aux.card_multi_exRoots_le G d hd P
    have hcoeff : 9 * (d : ℝ) ^ 2 ≤ C := by
      rw [hC_def, hC0_def]
      have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      nlinarith
    calc (((SCCutsPre.exRoots G P).filter (fun x =>
            2 ≤ (SCCutsPre.pivots G P x).card)).card : ℝ)
        ≤ 9 * (d : ℝ) ^ 2 * SCPathCount.pcN1a d V G P := h1
      _ ≤ 9 * (d : ℝ) ^ 2 * zPiv G d P :=
          mul_le_mul_of_nonneg_left hzPiv_ge_N1 (by positivity)
      _ ≤ C * zPiv G d P := mul_le_mul_of_nonneg_right hcoeff hzPiv_nn
  -- `∑_{x ∈ X} wpiv x ≤ C0 * zPiv ≤ C * zPiv`
  have hwpiv_sum0 : ∑ x ∈ SCCutsPre.exRoots G P, wpiv G d P x ≤ C0 * zPiv G d P := by
    have hpt : ∀ x ∈ SCCutsPre.exRoots G P,
        wpiv G d P x ≤ 2500 * ∑' l : ℕ, ((2 + (l : ℝ)) ^ 6)⁻¹ * SCCutsPre.bExt G d P x (l + 1) := by
      intro x hx
      unfold wpiv
      rw [if_pos hx, ← tsum_mul_left]
      have hsumm_rhs : Summable (fun l : ℕ =>
          2500 * (((2 + (l : ℝ)) ^ 6)⁻¹ * SCCutsPre.bExt G d P x (l + 1))) := by
        refine (SCCutsPre.N.p5_aux.summable_inv_pow6_shift2.of_nonneg_of_le
          (fun l => mul_nonneg (by positivity)
            (SCCutsPre.N.p5_aux.bExt_bounds G d (hd := hd1) hdeg P hx (l + 1)).1)
          (fun l => by
            have h1 := (SCCutsPre.N.p5_aux.bExt_bounds G d (hd := hd1) hdeg P hx (l + 1)).2
            have h0 : (0 : ℝ) ≤ ((2 + (l : ℝ)) ^ 6)⁻¹ := by positivity
            nlinarith)).mul_left 2500
      have hle_term : ∀ l : ℕ,
          ((d : ℝ)⁻¹) ^ (l + 1) * SCCutsPre.bExt G d P x (l + 1) ≤
            2500 * (((2 + (l : ℝ)) ^ 6)⁻¹ * SCCutsPre.bExt G d P x (l + 1)) := by
        intro l
        have hb0 := (SCCutsPre.N.p5_aux.bExt_bounds G d (hd := hd1) hdeg P hx (l + 1)).1
        have hinv := inv_pow_le_2500_inv_pow6 hd l
        nlinarith
      have hsumm_lhs : Summable (fun l : ℕ =>
          ((d : ℝ)⁻¹) ^ (l + 1) * SCCutsPre.bExt G d P x (l + 1)) :=
        hsumm_rhs.of_nonneg_of_le
          (fun l => mul_nonneg (by positivity)
            (SCCutsPre.N.p5_aux.bExt_bounds G d (hd := hd1) hdeg P hx (l + 1)).1)
          hle_term
      exact hsumm_lhs.tsum_le_tsum hle_term hsumm_rhs
    have hp1 := SCCutsPre.N.p5_aux.part1_bound G d (hd := hd) hdeg P
    calc ∑ x ∈ SCCutsPre.exRoots G P, wpiv G d P x
        ≤ ∑ x ∈ SCCutsPre.exRoots G P,
            2500 * ∑' l : ℕ, ((2 + (l : ℝ)) ^ 6)⁻¹ * SCCutsPre.bExt G d P x (l + 1) :=
          Finset.sum_le_sum hpt
      _ = 2500 * ∑ x ∈ SCCutsPre.exRoots G P,
            ∑' l : ℕ, ((2 + (l : ℝ)) ^ 6)⁻¹ * SCCutsPre.bExt G d P x (l + 1) := by
          rw [Finset.mul_sum]
      _ ≤ 2500 * (17 * (d : ℝ) ^ 2 * SCPathCount.pcN1a d V G P +
            64 * ((d : ℝ) + 1) ^ 2 * ∑ a ∈ SCTransport.setA G P, SCCutsPre.cutCharge G d a) :=
          mul_le_mul_of_nonneg_left hp1 (by norm_num)
      _ ≤ 2500 * (17 * (d : ℝ) ^ 2 * zPiv G d P + 64 * ((d : ℝ) + 1) ^ 2 * zPiv G d P) := by
          refine mul_le_mul_of_nonneg_left (add_le_add
            (mul_le_mul_of_nonneg_left hzPiv_ge_N1 (by positivity))
            (mul_le_mul_of_nonneg_left hzPiv_ge_cc (by positivity))) (by norm_num)
      _ = C0 * zPiv G d P := by rw [hC0_def]; ring
  have hwpiv_sum : ∑ x ∈ SCCutsPre.exRoots G P, wpiv G d P x ≤ C * zPiv G d P := by
    rw [hC_def]; linarith
  -- `∑_{x ∈ X} Vpiv x ≤ ∑_A V₀ + ∑_X wpiv ≤ (1 + C0) * zPiv = C * zPiv`
  have hVpiv_sum : ∑ x ∈ SCCutsPre.exRoots G P, Vpiv G d P x ≤ C * zPiv G d P := by
    have hle1 : ∑ x ∈ SCCutsPre.exRoots G P, Vpiv G d P x ≤
        (∑ x ∈ SCCutsPre.exRoots G P, SCCutsPre.V0c G d x) +
          ∑ x ∈ SCCutsPre.exRoots G P, wpiv G d P x := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun x _ => min_le_right _ _
    have hle2 : ∑ x ∈ SCCutsPre.exRoots G P, SCCutsPre.V0c G d x ≤
        ∑ x ∈ SCTransport.setA G P, SCCutsPre.V0c G d x :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun x _ _ => hV0_nn x)
    rw [hC_def]
    linarith
  exact ⟨hwpiv_nn, hVpiv_bds, hX2, hwpiv_sum, hVpiv_sum⟩

end CritFPTAS.SCCutsPivot.N
