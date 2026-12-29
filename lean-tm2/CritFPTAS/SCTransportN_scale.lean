import CritFPTAS.SCTransportDefs

/-!
# SC-TRANSPORT-A node [SCALE] `scale_bounds`: proof

The statement is verbatim the frozen node `SCTransport.scale_bounds` of `SCTransportNodes.lean`
(here named `scale_bounds_proof`). Source: transport.md §2: "Thus for `R > 1`,
`d^{-2R/c₀} < V(x) ≤ d^{-R/c₀}` (`x ∈ A_R`)." Imports only the sorry-free `SCTransportDefs`.
-/

namespace CritFPTAS
namespace SCTransport

/-- **[SCALE]** (proof of the frozen node `scale_bounds`). -/
theorem scale_bounds_proof {d : ℕ} (hd : 2 ≤ d) {c₀ v : ℝ} (hc₀ : 0 < c₀) (hv : 0 < v)
    (hv1 : v ≤ 1) :
    (d : ℝ) ^ (-(2 * (2 : ℝ) ^ scIdx d c₀ v) / c₀) < v ∧
      (1 ≤ scIdx d c₀ v → v ≤ (d : ℝ) ^ (-((2 : ℝ) ^ scIdx d c₀ v) / c₀)) := by
  have hd1 : (1 : ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  have hd0 : (0 : ℝ) < d := by linarith
  have hiv : 0 < 1 / v := by positivity
  have hiv1 : 1 ≤ 1 / v := by rw [le_div_iff₀ hv]; linarith
  set L := Real.logb d (1 / v) with hL
  have hL0 : 0 ≤ L := Real.logb_nonneg hd1 hiv1
  set y := c₀ * L with hy
  have hy0 : 0 ≤ y := mul_nonneg hc₀.le hL0
  set k := scIdx d c₀ v with hk
  have hkdef : k = Nat.log 2 ⌊y⌋₊ := rfl
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  refine ⟨?_, fun hk1 => ?_⟩
  · -- `⌊y⌋₊ < 2^{k+1}` hence `y < 2·2^k`
    have hlt : ⌊y⌋₊ < 2 ^ (k + 1) := by
      rw [hkdef]; exact Nat.lt_pow_succ_log_self (by norm_num) _
    have hylt : y < 2 * (2 : ℝ) ^ k := by
      have h1 : y < (⌊y⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one y
      have h2 : ((⌊y⌋₊ : ℕ) : ℝ) + 1 ≤ ((2 ^ (k + 1) : ℕ) : ℝ) := by exact_mod_cast hlt
      push_cast at h2
      rw [pow_succ] at h2
      linarith
    have hLlt : L < 2 * (2 : ℝ) ^ k / c₀ := by
      rw [lt_div_iff₀ hc₀]; linarith
    have hpow : 1 / v < (d : ℝ) ^ (2 * (2 : ℝ) ^ k / c₀) :=
      (Real.logb_lt_iff_lt_rpow hd1 hiv).1 hLlt
    have e : (d : ℝ) ^ (-(2 * (2 : ℝ) ^ k) / c₀) = ((d : ℝ) ^ (2 * (2 : ℝ) ^ k / c₀))⁻¹ := by
      rw [neg_div, Real.rpow_neg hd0.le]
    rw [e]
    have hpos : (0 : ℝ) < (d : ℝ) ^ (2 * (2 : ℝ) ^ k / c₀) := Real.rpow_pos_of_pos hd0 _
    rw [inv_lt_comm₀ hpos hv]
    rwa [one_div] at hpow
  · -- `k ≥ 1` forces `⌊y⌋₊ ≥ 2^k`, hence `y ≥ 2^k`
    have hne : ⌊y⌋₊ ≠ 0 := by
      intro h0
      have : k = 0 := by rw [hkdef, h0]; simp
      omega
    have hle : 2 ^ k ≤ ⌊y⌋₊ := by rw [hkdef]; exact Nat.pow_log_le_self 2 hne
    have hyge : (2 : ℝ) ^ k ≤ y := by
      have h1 : ((2 ^ k : ℕ) : ℝ) ≤ (⌊y⌋₊ : ℝ) := by exact_mod_cast hle
      push_cast at h1
      exact h1.trans (Nat.floor_le hy0)
    have hLge : (2 : ℝ) ^ k / c₀ ≤ L := by
      rw [div_le_iff₀ hc₀]; linarith
    have hpow : (d : ℝ) ^ ((2 : ℝ) ^ k / c₀) ≤ 1 / v :=
      (Real.le_logb_iff_rpow_le hd1 hiv).1 hLge
    have e : (d : ℝ) ^ (-((2 : ℝ) ^ k) / c₀) = ((d : ℝ) ^ ((2 : ℝ) ^ k / c₀))⁻¹ := by
      rw [neg_div, Real.rpow_neg hd0.le]
    rw [e]
    have hpos : (0 : ℝ) < (d : ℝ) ^ ((2 : ℝ) ^ k / c₀) := Real.rpow_pos_of_pos hd0 _
    rw [le_inv_comm₀ hv hpos]
    rwa [one_div] at hpow

end SCTransport
end CritFPTAS
