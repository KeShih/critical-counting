import CritFPTAS.SCCutsULDefs
import CritFPTAS.SCCutsPreFinal

/-!
# CUTS-UL node `disc_p2` (proved leaf node)

Proves `DiscP2Stmt d` (`proof/cuts.md:89`): deterministic bound `Σ_{discSetP2} M_i² ≤ C' Θ_dy`
for the unretained rows of `(P2)` using root `SCCutsPre.p8`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CritFPTAS.SCCutsUL.N

open CritFPTAS.SCCutsUL

/-- Deterministic bound for unretained `(P2)` rows via `(P8)` (`proof/cuts.md:89`). -/
theorem disc_p2_proof {d : ℕ} (hd : 2 ≤ d) : DiscP2Stmt d := by
  intro K C m Kt hKt
  obtain ⟨Cp, hCp, Hp8⟩ := SCCutsPre.p8 hd K C
  refine ⟨2 * (m : ℝ) * Cp ^ 2, by positivity, ?_⟩
  intro V _ _ G _ hdeg A ι _ _ a x Vi T hadj hroot hmult hv0 hle1 hadm σ
  classical
  set J := discSetP2 G d Kt A x Vi with hJdef
  let kOf : ι → ℕ := fun i => Nat.log 2 (SCTransport.rIdx d (Vi i))
  -- Group `J` by dyadic scale index `k = Nat.log 2 (rIdx d (Vi i))`
  set Ks : Finset ℕ := J.image kOf with hKsdef
  have hfib : ∑ i ∈ J, SCCutsPre.Mrow (SCCutsPre.muC G d) (a i) (x i) (T i) σ ^ 2 =
      ∑ k ∈ Ks, ∑ i ∈ J.filter (fun i => kOf i = k),
        SCCutsPre.Mrow (SCCutsPre.muC G d) (a i) (x i) (T i) σ ^ 2 := by
    rw [Finset.sum_fiberwise_of_maps_to (s := J) (t := Ks) (g := kOf)
      (fun i hi => Finset.mem_image_of_mem kOf hi)]
  rw [hfib]
  -- Bound each scale `k`
  have hscale : ∀ k ∈ Ks,
      ∑ i ∈ J.filter (fun i => kOf i = k),
          SCCutsPre.Mrow (SCCutsPre.muC G d) (a i) (x i) (T i) σ ^ 2 ≤
        2 * (m : ℝ) * Cp ^ 2 *
          ((1 / 2 : ℝ) ^ (k + 1) * ((SCTransport.Hset G d Kt ((1 / 2 : ℝ) ^ k) A).card : ℝ)) := by
    intro k _
    have hterm : ∀ i ∈ J.filter (fun i => kOf i = k),
        SCCutsPre.Mrow (SCCutsPre.muC G d) (a i) (x i) (T i) σ ^ 2 ≤
          2 * Cp ^ 2 * (1 / 2 : ℝ) ^ (k + 1) := by
      intro i hi
      have hki : kOf i = k := (Finset.mem_filter.1 hi).2
      have hp8 := Hp8 V G hdeg (a i) (x i) (hadj i) (Vi i) (hv0 i) (hle1 i) (T i) (hadm i) σ
      set n := SCTransport.rIdx d (Vi i) with hndef
      have h1n : (0 : ℝ) < 1 + (n : ℝ) := by positivity
      have hsq : SCCutsPre.Mrow (SCCutsPre.muC G d) (a i) (x i) (T i) σ ^ 2 ≤
          Cp ^ 2 / (1 + (n : ℝ)) := by
        have h1 := pow_le_pow_left₀ (abs_nonneg _) hp8 2
        rw [sq_abs, div_pow, Real.sq_sqrt h1n.le] at h1
        exact h1
      have h2k_le : (2 : ℝ) ^ k ≤ 1 + (n : ℝ) := by
        have hnat : 2 ^ k ≤ 1 + n := by
          rw [← hki]
          change 2 ^ Nat.log 2 (SCTransport.rIdx d (Vi i)) ≤ 1 + n
          rw [← hndef]
          by_cases hn0 : n = 0
          · simp [hn0]
          · have := Nat.pow_log_le_self 2 hn0
            omega
        exact_mod_cast hnat
      have hinv_le : (1 + (n : ℝ))⁻¹ ≤ 2 * (1 / 2 : ℝ) ^ (k + 1) := by
        have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
        have hle1 : (1 + (n : ℝ))⁻¹ ≤ ((2 : ℝ) ^ k)⁻¹ := inv_anti₀ h2k_pos h2k_le
        have heq : ((2 : ℝ) ^ k)⁻¹ = 2 * (1 / 2 : ℝ) ^ (k + 1) := by
          rw [pow_succ, one_div, inv_pow]; ring
        linarith
      calc SCCutsPre.Mrow (SCCutsPre.muC G d) (a i) (x i) (T i) σ ^ 2
          ≤ Cp ^ 2 / (1 + (n : ℝ)) := hsq
        _ = Cp ^ 2 * (1 + (n : ℝ))⁻¹ := div_eq_mul_inv _ _
        _ ≤ Cp ^ 2 * (2 * (1 / 2 : ℝ) ^ (k + 1)) := mul_le_mul_of_nonneg_left hinv_le (sq_nonneg _)
        _ = 2 * Cp ^ 2 * (1 / 2 : ℝ) ^ (k + 1) := by ring
    have hcard_le : ((J.filter (fun i => kOf i = k)).card : ℝ) ≤
        (m : ℝ) * ((SCTransport.Hset G d Kt ((1 / 2 : ℝ) ^ k) A).card : ℝ) := by
      have hmaps : ∀ i ∈ J.filter (fun i => kOf i = k),
          x i ∈ SCTransport.Hset G d Kt ((1 / 2 : ℝ) ^ k) A := by
        intro i hi
        have ⟨hiJ, hki⟩ := Finset.mem_filter.1 hi
        have hnotRet : ¬ SCCutsPre.Retained G d Kt A
            (SCCutsPre.dyScale (SCTransport.rIdx d (Vi i))) (x i) := (Finset.mem_filter.1 hiJ).2
        unfold SCCutsPre.Retained at hnotRet
        rw [not_not] at hnotRet
        have hs_eq : (1 : ℝ) / (SCCutsPre.dyScale (SCTransport.rIdx d (Vi i)) : ℝ) =
            (1 / 2 : ℝ) ^ k := by
          unfold SCCutsPre.dyScale
          rw [show Nat.log 2 (SCTransport.rIdx d (Vi i)) = k from hki]
          push_cast
          rw [one_div, one_div, inv_pow]
        rwa [hs_eq] at hnotRet
      have hnat : (J.filter (fun i => kOf i = k)).card ≤
          m * (SCTransport.Hset G d Kt ((1 / 2 : ℝ) ^ k) A).card := by
        have h1 : (J.filter (fun i => kOf i = k)).card =
            ∑ z ∈ SCTransport.Hset G d Kt ((1 / 2 : ℝ) ^ k) A,
              ((J.filter (fun i => kOf i = k)).filter (fun i => x i = z)).card := by
          rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to hmaps]
          refine Finset.sum_congr rfl fun z _ => by rw [Finset.card_eq_sum_ones]
        rw [h1]
        calc ∑ z ∈ SCTransport.Hset G d Kt ((1 / 2 : ℝ) ^ k) A,
              ((J.filter (fun i => kOf i = k)).filter (fun i => x i = z)).card
            ≤ ∑ _z ∈ SCTransport.Hset G d Kt ((1 / 2 : ℝ) ^ k) A, m := by
              refine Finset.sum_le_sum fun z _ => ?_
              exact (Finset.card_le_card fun i hi =>
                Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hi).2⟩).trans (hmult z)
          _ = (SCTransport.Hset G d Kt ((1 / 2 : ℝ) ^ k) A).card * m := by simp
          _ = m * (SCTransport.Hset G d Kt ((1 / 2 : ℝ) ^ k) A).card := Nat.mul_comm _ _
      exact_mod_cast hnat
    calc ∑ i ∈ J.filter (fun i => kOf i = k),
          SCCutsPre.Mrow (SCCutsPre.muC G d) (a i) (x i) (T i) σ ^ 2
        ≤ ∑ _i ∈ J.filter (fun i => kOf i = k), (2 * Cp ^ 2 * (1 / 2 : ℝ) ^ (k + 1)) :=
          Finset.sum_le_sum hterm
      _ = ((J.filter (fun i => kOf i = k)).card : ℝ) * (2 * Cp ^ 2 * (1 / 2 : ℝ) ^ (k + 1)) := by
          simp
      _ ≤ ((m : ℝ) * ((SCTransport.Hset G d Kt ((1 / 2 : ℝ) ^ k) A).card : ℝ)) *
            (2 * Cp ^ 2 * (1 / 2 : ℝ) ^ (k + 1)) :=
          mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ = 2 * (m : ℝ) * Cp ^ 2 *
            ((1 / 2 : ℝ) ^ (k + 1) * ((SCTransport.Hset G d Kt ((1 / 2 : ℝ) ^ k) A).card : ℝ)) := by
          ring
  -- Summability of `thetaDy` series (bounded by `(1/2)^(k+1) * A.card`)
  have hsumm : Summable (fun k : ℕ =>
      (1 / 2 : ℝ) ^ (k + 1) * ((SCTransport.Hset G d Kt ((1 / 2 : ℝ) ^ k) A).card : ℝ)) := by
    have hgeom : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1) * (A.card : ℝ)) := by
      have h1 : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ k) :=
        summable_geometric_of_lt_one (by norm_num) (by norm_num)
      exact ((h1.mul_left (1 / 2 : ℝ)).mul_right (A.card : ℝ)).congr fun k => by
        rw [pow_succ]; ring
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) hgeom
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
  calc ∑ k ∈ Ks, ∑ i ∈ J.filter (fun i => kOf i = k),
        SCCutsPre.Mrow (SCCutsPre.muC G d) (a i) (x i) (T i) σ ^ 2
      ≤ ∑ k ∈ Ks, 2 * (m : ℝ) * Cp ^ 2 *
          ((1 / 2 : ℝ) ^ (k + 1) * ((SCTransport.Hset G d Kt ((1 / 2 : ℝ) ^ k) A).card : ℝ)) :=
        Finset.sum_le_sum hscale
    _ = 2 * (m : ℝ) * Cp ^ 2 * ∑ k ∈ Ks,
          ((1 / 2 : ℝ) ^ (k + 1) * ((SCTransport.Hset G d Kt ((1 / 2 : ℝ) ^ k) A).card : ℝ)) := by
        rw [← Finset.mul_sum]
    _ ≤ 2 * (m : ℝ) * Cp ^ 2 * SCTransport.thetaDy G d Kt A := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact hsumm.sum_le_tsum Ks (fun k _ => by positivity)

end CritFPTAS.SCCutsUL.N
