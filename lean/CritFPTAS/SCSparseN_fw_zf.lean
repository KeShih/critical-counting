import CritFPTAS.SCSparseDefsNodes

/-!
# SPARSE-CORE node [FW-ZF] `fw_zf` (PROVED)

`FwZfStmt` (frozen, `SCSparseDefsNodes.lean`; sparse.md:13): the numerator of `F_ω` is the vacancy prefactor
`∏_{i∈Y'} ℓ_{y_i}(0)/ℓ_{u_i}(0)` times `Z_J` at the complex root activities `rootActC(y_i)` on `Y'`.
Proof: per independent set `I`, split `I` and `Y'` along `I ∩ Y'`; at `k ∈ I ∩ Y'` the pointwise identity
`rootAct(u_k)·ℓ_{y_k}(1)/ℓ_{u_k}(1) = (ℓ_{y_k}(0)/ℓ_{u_k}(0))·rootActC(y_k)` (both `= λ_c(1−y)/(1+u/(d−1))`).
-/

noncomputable section

namespace CritFPTAS
namespace SCSparse

open Finset SCArms

/-- The pointwise identity at an occupied test root. -/
theorem fw_zf_point {d : ℕ} {u : ℝ} {y : ℂ} (hu1 : u ≠ 1) (hu0 : ellC d (u : ℂ) false ≠ 0)
    (hy0 : ellC d y false ≠ 0) :
    ((rootAct d u : ℝ) : ℂ) * (ellC d y true / ellC d (u : ℂ) true) =
      ellC d y false / ellC d (u : ℂ) false * rootActC d y := by
  have hu1' : (1 : ℂ) - (u : ℂ) ≠ 0 := by
    intro h; apply hu1; exact_mod_cast (sub_eq_zero.1 h).symm
  unfold ellC xSpin at *
  unfold rootAct rootActC
  simp only [Bool.false_eq_true, if_false, if_true] at *
  push_cast at *
  have e1 : (1 : ℂ) + (u : ℂ) * -1 = 1 - u := by ring
  have e2 : (1 : ℂ) + y * -1 = 1 - y := by ring
  have e3 : (1 : ℂ) + (u : ℂ) / ((d : ℂ) - 1) = 1 + (u : ℂ) * (1 / ((d : ℂ) - 1)) := by ring
  have e4 : (1 : ℂ) + y / ((d : ℂ) - 1) = 1 + y * (1 / ((d : ℂ) - 1)) := by ring
  have hu0' : (1 : ℂ) + (u : ℂ) / ((d : ℂ) - 1) ≠ 0 := by rw [e3]; exact hu0
  have hy0' : (1 : ℂ) + y / ((d : ℂ) - 1) ≠ 0 := by rw [e4]; exact hy0
  rw [e1, e2]
  rw [div_mul_div_comm, mul_div_assoc]
  field_simp

/-- **[FW-ZF]** (sparse.md:13). -/
theorem fw_zf_proof {d : ℕ} (_hd : 2 ≤ d) : FwZfStmt d := by
  intro V _ _ H _ X u Y' D ω hY y hy
  classical
  unfold fNum SCGen.Zf
  rw [mul_sum]
  refine sum_congr rfl fun I _ => ?_
  -- split `Y'` along `I`, and `I` along `Y'`
  have hY1 : ∏ k ∈ Y', ellC d (y k) (decide (k ∈ I)) / ellC d (u k : ℂ) (decide (k ∈ I)) =
      (∏ k ∈ Y'.filter (· ∈ I), ellC d (y k) true / ellC d (u k : ℂ) true) *
        ∏ k ∈ Y'.filter (· ∉ I), ellC d (y k) false / ellC d (u k : ℂ) false := by
    rw [← prod_filter_mul_prod_filter_not Y' (· ∈ I)]
    congr 1
    · exact prod_congr rfl fun k hk => by rw [decide_eq_true (mem_filter.1 hk).2]
    · exact prod_congr rfl fun k hk => by rw [decide_eq_false (mem_filter.1 hk).2]
  have hY2 : ∏ k ∈ Y', ellC d (y k) false / ellC d (u k : ℂ) false =
      (∏ k ∈ Y'.filter (· ∈ I), ellC d (y k) false / ellC d (u k : ℂ) false) *
        ∏ k ∈ Y'.filter (· ∉ I), ellC d (y k) false / ellC d (u k : ℂ) false :=
    (prod_filter_mul_prod_filter_not Y' (· ∈ I) _).symm
  have hI1 : ((∏ v ∈ I, extAct d X u v : ℝ) : ℂ) =
      (∏ v ∈ I.filter (· ∈ Y'), ((extAct d X u v : ℝ) : ℂ)) *
        ∏ v ∈ I.filter (· ∉ Y'), ((extAct d X u v : ℝ) : ℂ) := by
    push_cast
    exact (prod_filter_mul_prod_filter_not I (· ∈ Y') _).symm
  have hI2 : ∏ v ∈ I, actLab X d u Y' y v =
      (∏ v ∈ I.filter (· ∈ Y'), rootActC d (y v)) *
        ∏ v ∈ I.filter (· ∉ Y'), ((extAct d X u v : ℝ) : ℂ) := by
    rw [← prod_filter_mul_prod_filter_not I (· ∈ Y')]
    congr 1
    · exact prod_congr rfl fun v hv => by unfold actLab; rw [if_pos (mem_filter.1 hv).2]
    · exact prod_congr rfl fun v hv => by unfold actLab; rw [if_neg (mem_filter.1 hv).2]
  have hfil : I.filter (· ∈ Y') = Y'.filter (· ∈ I) := by
    ext v; simp [and_comm]
  have hpt : (∏ v ∈ Y'.filter (· ∈ I), ((extAct d X u v : ℝ) : ℂ)) *
      ∏ k ∈ Y'.filter (· ∈ I), ellC d (y k) true / ellC d (u k : ℂ) true =
      (∏ k ∈ Y'.filter (· ∈ I), ellC d (y k) false / ellC d (u k : ℂ) false) *
        ∏ v ∈ Y'.filter (· ∈ I), rootActC d (y v) := by
    rw [← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun k hk => ?_
    have hkY := (mem_filter.1 hk).1
    obtain ⟨hkX, hu1, hu0⟩ := hY k hkY
    have hext : extAct d X u k = rootAct d (u k) := by unfold extAct; rw [if_pos hkX]
    rw [hext]
    exact fw_zf_point hu1 hu0 (hy k hkY)
  rw [hY1, hI1, hY2, hI2, hfil]
  calc (∏ v ∈ Y'.filter (· ∈ I), ((extAct d X u v : ℝ) : ℂ)) *
        (∏ v ∈ I.filter (· ∉ Y'), ((extAct d X u v : ℝ) : ℂ)) *
        ((∏ k ∈ Y'.filter (· ∈ I), ellC d (y k) true / ellC d (u k : ℂ) true) *
          ∏ k ∈ Y'.filter (· ∉ I), ellC d (y k) false / ellC d (u k : ℂ) false)
      = ((∏ v ∈ Y'.filter (· ∈ I), ((extAct d X u v : ℝ) : ℂ)) *
          ∏ k ∈ Y'.filter (· ∈ I), ellC d (y k) true / ellC d (u k : ℂ) true) *
        ((∏ v ∈ I.filter (· ∉ Y'), ((extAct d X u v : ℝ) : ℂ)) *
          ∏ k ∈ Y'.filter (· ∉ I), ellC d (y k) false / ellC d (u k : ℂ) false) := by ring
    _ = _ := by rw [hpt]; ring

end SCSparse
end CritFPTAS
