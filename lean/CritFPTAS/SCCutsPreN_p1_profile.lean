import CritFPTAS.SCCutsPreStmts

/-!
# CUTS-PRE node [P1-PROFILE] `p1_profile`: proof (the frozen type `P1ProfileStmt`)

Source (cuts.md:107): "At depth `k=n_i−j` the leaf mass of a row is at most `Cd^{-j}` by (P1), with
`j≥−O(1)`." Frozen statement `P1ProfileStmt` (`SCCutsPreStmts.lean`, round-0 sha256 `0221dd06…`).
No `may_assume` inputs.

## Proof

* `n = ⌈log_d(1/V_i)⌉ < log_d(1/V_i) + 1`, so `V_i ≤ d · d^{-n}` (`rIdx_upper`).
* The leaves at depth `k` contribute `levelMass k = (#leaves at depth k)·d^{-k}
  = (#leaves at depth k)·d^{-2k}·d^k ≤ leafMass · d^k ≤ C V_i d^k ≤ C d · d^{k−n}`.
* Depths: `n + C ≤ n + C₀`. The constant is `C₀ = C·d + C`, fixed before the graph.

Sorry-free; axioms `[propext, Classical.choice, Quot.sound]`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CritFPTAS.SCCutsPre.N

open CritFPTAS.SCCutsPre

/-- `v ≤ d · d^{-⌈log_d(1/v)⌉}` for `0 < v ≤ 1`, `d ≥ 2`. -/
lemma rIdx_upper {d : ℕ} (hd : 2 ≤ d) {v : ℝ} (hv : 0 < v) (hv1 : v ≤ 1) :
    v ≤ (d : ℝ) * ((d : ℝ)⁻¹) ^ SCTransport.rIdx d v := by
  have hd1 : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  have hd0 : (0 : ℝ) < d := by linarith
  unfold SCTransport.rIdx
  set t := Real.logb d (1 / v) with ht_def
  have ht0 : 0 ≤ t := Real.logb_nonneg hd1 (one_le_one_div hv hv1)
  have hlt : ((⌈t⌉₊ : ℕ) : ℝ) < t + 1 := Nat.ceil_lt_add_one ht0
  have h1 : (d : ℝ) ^ t = 1 / v := Real.rpow_logb hd0 (ne_of_gt hd1) (by positivity)
  have h2 : (d : ℝ) ^ (((⌈t⌉₊ : ℕ) : ℝ) - 1) ≤ (d : ℝ) ^ t :=
    Real.rpow_le_rpow_of_exponent_le hd1.le (by linarith)
  rw [Real.rpow_sub hd0, Real.rpow_natCast, Real.rpow_one, h1] at h2
  have hpos : 0 < (d : ℝ) ^ ⌈t⌉₊ := by positivity
  rw [div_le_div_iff₀ hd0 hv] at h2
  rw [inv_pow, le_mul_inv_iff₀ hpos]
  linarith

/-- **[P1-PROFILE]**. -/
theorem p1_profile_proof {d : ℕ} (hd : 2 ≤ d) : P1ProfileStmt d := by
  intro K C
  refine ⟨C * d + C, fun V _ _ G Gm _ x pre Vi T hVi hVi1 hadm => ?_⟩
  set n := SCTransport.rIdx d Vi with hn
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hdi : (0 : ℝ) ≤ (d : ℝ)⁻¹ := inv_nonneg.2 hd0.le
  refine ⟨⟨fun γ hγ => (hadm.depth.1 γ hγ).trans (by nlinarith),
    fun γ hγ hm => (hadm.depth.2 γ hγ hm).trans (by nlinarith)⟩, fun k => ?_⟩
  -- the leaves at depth `k` against the squared leaf mass
  set Pk := T.P.filter (fun γ => γ.length = k) with hPk
  set Sk := T.S.filter (fun γ => γ.length + 1 = k) with hSk
  set X : ℝ := ((Pk.card : ℕ) : ℝ) + ∑ γ ∈ Sk, (missing d pre T γ : ℝ) with hX
  have hA : ((Pk.card : ℕ) : ℝ) * ((d : ℝ)⁻¹) ^ (2 * k) ≤
      ∑ γ ∈ T.P, ((d : ℝ)⁻¹) ^ (2 * γ.length) := by
    have e : ((Pk.card : ℕ) : ℝ) * ((d : ℝ)⁻¹) ^ (2 * k) =
        ∑ γ ∈ Pk, ((d : ℝ)⁻¹) ^ (2 * γ.length) := by
      rw [Finset.sum_congr rfl (fun γ hγ => by rw [(mem_filter.1 hγ).2]), Finset.sum_const,
        nsmul_eq_mul]
    rw [e]
    exact Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun _ _ _ => pow_nonneg hdi _)
  have hB : (∑ γ ∈ Sk, (missing d pre T γ : ℝ)) * ((d : ℝ)⁻¹) ^ (2 * k) ≤
      ∑ γ ∈ T.S, (missing d pre T γ : ℝ) * ((d : ℝ)⁻¹) ^ (2 * (γ.length + 1)) := by
    rw [Finset.sum_mul]
    have e : ∑ γ ∈ Sk, (missing d pre T γ : ℝ) * ((d : ℝ)⁻¹) ^ (2 * k) =
        ∑ γ ∈ Sk, (missing d pre T γ : ℝ) * ((d : ℝ)⁻¹) ^ (2 * (γ.length + 1)) :=
      Finset.sum_congr rfl (fun γ hγ => by rw [(mem_filter.1 hγ).2])
    rw [e]
    exact Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun _ _ _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hdi _))
  have hX0 : 0 ≤ X := add_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
  have hXm : X * ((d : ℝ)⁻¹) ^ (2 * k) ≤ leafMass d pre T := by
    unfold leafMass
    rw [hX, add_mul]
    exact add_le_add hA hB
  have hup := rIdx_upper hd hVi hVi1
  have hmass := hadm.mass
  have hdk : ((d : ℝ)⁻¹) ^ k * (d : ℝ) ^ k = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ hd0.ne', one_pow]
  have hz : (d : ℝ) ^ ((k : ℤ) - (n : ℤ)) = (d : ℝ) ^ k * ((d : ℝ)⁻¹) ^ n := by
    rw [zpow_sub₀ hd0.ne', zpow_natCast, zpow_natCast, div_eq_mul_inv, inv_pow]
  have hC0 : (0 : ℝ) ≤ (C : ℝ) := Nat.cast_nonneg C
  have hdkpos : (0 : ℝ) ≤ (d : ℝ) ^ k := pow_nonneg hd0.le k
  calc levelMass d pre T k = X * ((d : ℝ)⁻¹) ^ k := rfl
    _ = X * ((d : ℝ)⁻¹) ^ (2 * k) * (d : ℝ) ^ k := by
        rw [mul_assoc, two_mul, pow_add, mul_assoc, hdk, mul_one]
    _ ≤ leafMass d pre T * (d : ℝ) ^ k := mul_le_mul_of_nonneg_right hXm hdkpos
    _ ≤ (C : ℝ) * Vi * (d : ℝ) ^ k := mul_le_mul_of_nonneg_right hmass hdkpos
    _ ≤ (C : ℝ) * ((d : ℝ) * ((d : ℝ)⁻¹) ^ n) * (d : ℝ) ^ k :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hup hC0) hdkpos
    _ = ((C : ℝ) * d) * ((d : ℝ) ^ k * ((d : ℝ)⁻¹) ^ n) := by ring
    _ ≤ ((C * d + C : ℕ) : ℝ) * (d : ℝ) ^ ((k : ℤ) - (n : ℤ)) := by
        rw [hz]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        push_cast; linarith

end CritFPTAS.SCCutsPre.N

#print axioms CritFPTAS.SCCutsPre.N.p1_profile_proof
