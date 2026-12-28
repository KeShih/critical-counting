import CritFPTAS.Imports

/-!
# Critical parameters of the hard-core model

Source: `proof/algorithm.md` §1 and `paper/parts/ratios.tex` §1 (hashes in
`formalization/sources/sources-20261221.sha256`).

For `Δ = d + 1 ≥ 3` the critical activity is `λ_c = d^d/(d-1)^{d+1}`, and `q = (d-1)/d` is the
fixed point of the `d`-ary tree recursion `z ↦ 1/(1+λ_c z^d)`, where the derivative is exactly `-1`.
-/

namespace CritFPTAS

/-- `q = (d-1)/d`, the critical vacancy. -/
noncomputable def qd (d : ℕ) : ℝ := ((d : ℝ) - 1) / d

/-- The critical activity `λ_c(d+1) = d^d/(d-1)^{d+1}`. -/
noncomputable def lamc (d : ℕ) : ℝ := (d : ℝ) ^ d / ((d : ℝ) - 1) ^ (d + 1)

variable {d : ℕ}

private lemma basic_cast_two (hd : 2 ≤ d) : (2 : ℝ) ≤ d := by exact_mod_cast hd

private lemma basic_sub_pos (hd : 2 ≤ d) : 0 < (d : ℝ) - 1 := by
  have := basic_cast_two hd; linarith

theorem qd_pos (hd : 2 ≤ d) : 0 < qd d := by
  have h1 := basic_sub_pos hd
  have h2 := basic_cast_two hd
  unfold qd; positivity

theorem qd_lt_one (hd : 2 ≤ d) : qd d < 1 := by
  have h2 := basic_cast_two hd
  unfold qd
  rw [div_lt_one (by linarith)]; linarith

theorem lamc_pos (hd : 2 ≤ d) : 0 < lamc d := by
  have h1 := basic_sub_pos hd
  have h2 := basic_cast_two hd
  unfold lamc; positivity

/-- `λ_c = 1/(d q^{d+1})`, the form used in (A1). -/
theorem lamc_eq (hd : 2 ≤ d) : lamc d = 1 / ((d : ℝ) * qd d ^ (d + 1)) := by
  have h1 := basic_sub_pos hd
  have h2 := basic_cast_two hd
  have h1' : (d : ℝ) - 1 ≠ 0 := h1.ne'
  have h2' : (d : ℝ) ≠ 0 := by positivity
  unfold lamc qd
  rw [div_pow]
  field_simp
  ring

/-- `λ_c q^d = 1/(d-1)`. -/
theorem lamc_mul_qd_pow (hd : 2 ≤ d) : lamc d * qd d ^ d = 1 / ((d : ℝ) - 1) := by
  have h1 := basic_sub_pos hd
  have h2 := basic_cast_two hd
  have h1' : (d : ℝ) - 1 ≠ 0 := h1.ne'
  have h2' : (d : ℝ) ≠ 0 := by positivity
  unfold lamc qd
  rw [div_pow]
  field_simp
  ring

/-- `q` is the fixed point of the tree recursion at `λ_c`. -/
theorem fixed_point (hd : 2 ≤ d) : 1 / (1 + lamc d * qd d ^ d) = qd d := by
  have h1 := basic_sub_pos hd
  have h2 := basic_cast_two hd
  have h1' : (d : ℝ) - 1 ≠ 0 := h1.ne'
  have h2' : (d : ℝ) ≠ 0 := by positivity
  rw [lamc_mul_qd_pow hd]
  unfold qd
  field_simp
  ring

/-- Criticality: the tree recursion has derivative exactly `-1` at its fixed point. -/
theorem hasDerivAt_recursion (hd : 2 ≤ d) :
    HasDerivAt (fun z : ℝ => 1 / (1 + lamc d * z ^ d)) (-1) (qd d) := by
  have h1 := basic_sub_pos hd
  have h2 := basic_cast_two hd
  have h1' : (d : ℝ) - 1 ≠ 0 := h1.ne'
  have h2' : (d : ℝ) ≠ 0 := by positivity
  have hq := qd_pos hd
  have hl := lamc_pos hd
  have hpow := lamc_mul_qd_pow hd
  have hden : (1 + lamc d * qd d ^ d) ≠ 0 := by positivity
  have hinner : HasDerivAt (fun z : ℝ => 1 + lamc d * z ^ d)
      (lamc d * ((d : ℝ) * qd d ^ (d - 1))) (qd d) :=
    ((hasDerivAt_pow d (qd d)).const_mul (lamc d)).const_add 1
  have h := hinner.inv hden
  have hval : -(lamc d * ((d : ℝ) * qd d ^ (d - 1))) / (1 + lamc d * qd d ^ d) ^ 2 = -1 := by
    obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at *
    rw [pow_succ] at hpow
    have hqm : qd (m + 1) ^ m ≠ 0 := by positivity
    have hkey : lamc (m + 1) * qd (m + 1) ^ m = 1 / (((m + 1 : ℕ) : ℝ) - 1) / qd (m + 1) := by
      rw [← hpow]; field_simp
    have e1 : lamc (m + 1) * (((m + 1 : ℕ) : ℝ) * qd (m + 1) ^ m)
        = ((m + 1 : ℕ) : ℝ) * (lamc (m + 1) * qd (m + 1) ^ m) := by ring
    have e2 : lamc (m + 1) * qd (m + 1) ^ (m + 1)
        = lamc (m + 1) * qd (m + 1) ^ m * qd (m + 1) := by ring
    rw [e1, e2, hkey]
    unfold qd
    push_cast at h1' h2' ⊢
    field_simp
    ring
  have hfun : (fun z : ℝ => 1 / (1 + lamc d * z ^ d)) = (fun z => 1 + lamc d * z ^ d)⁻¹ := by
    funext z; simp [one_div]
  rw [hfun, ← hval]
  exact h

end CritFPTAS
