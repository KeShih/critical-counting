import CritFPTAS.Basic

/-!
# The continuation rate θ < d^{-1/2} of `proof/words.md` (W3)/(W8)

Source: `proof/words.md` §3: `ρ = (1+√(1+4λ_c))/2`, `θ = (p/q)/(1+(ρ-1)q^{d-1})` with `p = 1/d`,
`q = (d-1)/d`. The readout (`proof/readout.md` (R18)–(R23)) needs `θ < d^{-1/2}`; the reviewers (W-A)
found `θ√d = 0.794` at `d = 2` (sharp but strict). The integrated bound uses the path recurrence
`Z_b = Z_{b-1} + λ Z_{b-2}`, `Z_0 = 1`, `Z_1 = 1+λ`, and `Z_b ≥ ρ^b`.
-/

namespace CritFPTAS

/-- `ρ = (1+√(1+4λ_c))/2`, the larger root of `ρ² = ρ + λ_c`. -/
noncomputable def rhoW (d : ℕ) : ℝ := (1 + Real.sqrt (1 + 4 * lamc d)) / 2

/-- The continuation rate `θ = (p/q)/(1+(ρ-1)q^{d-1})`, `p = 1/d`. -/
noncomputable def thetaW (d : ℕ) : ℝ :=
  ((1 / (d : ℝ)) / qd d) / (1 + (rhoW d - 1) * qd d ^ (d - 1))

/-- Partition function of a path of `b` vertices at activity `lam` (by the path recurrence). -/
noncomputable def pathZ (lam : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => 1 + lam
  | b + 2 => pathZ lam (b + 1) + lam * pathZ lam b

variable {d : ℕ}

private lemma wordsRate_cast_two (hd : 2 ≤ d) : (2 : ℝ) ≤ d := by exact_mod_cast hd

private lemma wordsRate_sqrt_sq (hd : 2 ≤ d) :
    Real.sqrt (1 + 4 * lamc d) ^ 2 = 1 + 4 * lamc d := by
  have hl := lamc_pos hd
  exact Real.sq_sqrt (by linarith)

private lemma wordsRate_one_lt_sqrt (hd : 2 ≤ d) : 1 < Real.sqrt (1 + 4 * lamc d) := by
  have hl := lamc_pos hd
  have hs := wordsRate_sqrt_sq hd
  have h0 := Real.sqrt_nonneg (1 + 4 * lamc d)
  nlinarith

theorem rhoW_sq (hd : 2 ≤ d) : rhoW d ^ 2 = rhoW d + lamc d := by
  have hs := wordsRate_sqrt_sq hd
  unfold rhoW
  nlinarith [hs]

theorem one_lt_rhoW (hd : 2 ≤ d) : 1 < rhoW d := by
  have hs := wordsRate_one_lt_sqrt hd
  unfold rhoW
  linarith

/-- `p/q = 1/(d-1)`. -/
theorem p_div_q (hd : 2 ≤ d) : (1 / (d : ℝ)) / qd d = 1 / ((d : ℝ) - 1) := by
  have h2 := wordsRate_cast_two hd
  have h1' : (d : ℝ) - 1 ≠ 0 := by intro h; linarith
  have h2' : (d : ℝ) ≠ 0 := by positivity
  unfold qd
  field_simp

theorem thetaW_pos (hd : 2 ≤ d) : 0 < thetaW d := by
  have hq := qd_pos hd
  have hr := one_lt_rhoW hd
  have h2 := wordsRate_cast_two hd
  have hr' : 0 < rhoW d - 1 := by linarith
  unfold thetaW
  have : (0 : ℝ) < d := by linarith
  positivity

/-- `θ < p/q = 1/(d-1)`. -/
theorem thetaW_lt (hd : 2 ≤ d) : thetaW d < 1 / ((d : ℝ) - 1) := by
  have hq := qd_pos hd
  have hr := one_lt_rhoW hd
  have h2 := wordsRate_cast_two hd
  have hr' : 0 < rhoW d - 1 := by linarith
  have hB : 1 < 1 + (rhoW d - 1) * qd d ^ (d - 1) := by
    have : 0 < (rhoW d - 1) * qd d ^ (d - 1) := by positivity
    linarith
  have hA : 0 < 1 / ((d : ℝ) - 1) := by
    have : (0 : ℝ) < d - 1 := by linarith
    positivity
  unfold thetaW
  rw [p_div_q hd]
  exact div_lt_self hA hB

/-- At `d = 2`: `θ = (√17 - 3)/2`. -/
theorem thetaW_two : thetaW 2 = (Real.sqrt 17 - 3) / 2 := by
  have hq : qd 2 = 1 / 2 := by unfold qd; norm_num
  have hl : lamc 2 = 4 := by unfold lamc; norm_num
  have hr : rhoW 2 = (1 + Real.sqrt 17) / 2 := by
    unfold rhoW; rw [hl]; norm_num
  have hs : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  have hs0 := Real.sqrt_nonneg 17
  unfold thetaW
  rw [hq, hr]
  norm_num
  have hpos : (0 : ℝ) < 3 + Real.sqrt 17 := by linarith
  field_simp
  have e : (2 : ℝ) ^ 2 + (1 + Real.sqrt 17 - 2) = 3 + Real.sqrt 17 := by ring
  rw [e, div_eq_iff hpos.ne']
  nlinarith [hs]

/-- **The rate of (W3): `θ √d < 1` for every `d ≥ 2`.** -/
theorem thetaW_mul_sqrt_lt_one (hd : 2 ≤ d) : thetaW d * Real.sqrt d < 1 := by
  rcases Nat.lt_or_ge d 3 with h | h
  · have hd2 : d = 2 := by omega
    subst hd2
    rw [thetaW_two]
    have hs : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
    have hs0 := Real.sqrt_nonneg 17
    have ht : Real.sqrt ((2 : ℕ) : ℝ) ^ 2 = 2 := by
      rw [Real.sq_sqrt (by positivity)]; norm_num
    have ht0 := Real.sqrt_nonneg ((2 : ℕ) : ℝ)
    have hs4 : 4 < Real.sqrt 17 := by nlinarith
    have hs5 : Real.sqrt 17 < 5 := by nlinarith
    set s := Real.sqrt 17
    set t := Real.sqrt ((2 : ℕ) : ℝ)
    have hu0 : 0 ≤ (s - 3) * t := by
      have : 0 ≤ s - 3 := by linarith
      positivity
    have hu2 : ((s - 3) * t) ^ 2 < 4 := by
      have : ((s - 3) * t) ^ 2 = (s - 3) ^ 2 * t ^ 2 := by ring
      rw [this, ht]
      nlinarith
    have hu : (s - 3) * t < 2 := by nlinarith
    have : (s - 3) / 2 * t = (s - 3) * t / 2 := by ring
    rw [this]
    linarith
  · have h3 : (3 : ℝ) ≤ d := by exact_mod_cast h
    have hθ := thetaW_lt hd
    have hθ0 := thetaW_pos hd
    have hd1 : (0 : ℝ) < d - 1 := by linarith
    have hr := Real.sq_sqrt (show (0 : ℝ) ≤ d by linarith)
    have hr0 := Real.sqrt_nonneg (d : ℝ)
    have hrle : Real.sqrt d ≤ (d : ℝ) - 1 := by nlinarith
    have hθ' : thetaW d * ((d : ℝ) - 1) < 1 := by
      rw [lt_div_iff₀ hd1] at hθ; exact hθ
    calc thetaW d * Real.sqrt d ≤ thetaW d * ((d : ℝ) - 1) :=
          mul_le_mul_of_nonneg_left hrle hθ0.le
      _ < 1 := hθ'

/-- `Z_b ≥ ρ^b` for the path recurrence at `λ_c`. -/
theorem rhoW_pow_le_pathZ (hd : 2 ≤ d) (b : ℕ) : rhoW d ^ b ≤ pathZ (lamc d) b := by
  have hl := lamc_pos hd
  have hr := one_lt_rhoW hd
  have hsq := rhoW_sq hd
  have h1 : rhoW d ≤ 1 + lamc d := by
    have hs := wordsRate_sqrt_sq hd
    have hs0 := Real.sqrt_nonneg (1 + 4 * lamc d)
    have : Real.sqrt (1 + 4 * lamc d) ≤ 1 + 2 * lamc d := by nlinarith
    unfold rhoW
    linarith
  have key : ∀ n : ℕ, rhoW d ^ n ≤ pathZ (lamc d) n ∧
      rhoW d ^ (n + 1) ≤ pathZ (lamc d) (n + 1) := by
    intro n
    induction n with
    | zero => simp [pathZ, h1]
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      have e : rhoW d ^ (n + 1 + 1) = rhoW d ^ (n + 1) + lamc d * rhoW d ^ n := by
        have : rhoW d ^ (n + 1 + 1) = rhoW d ^ n * rhoW d ^ 2 := by ring
        rw [this, hsq]; ring
      rw [e]
      show _ ≤ pathZ (lamc d) (n + 1) + lamc d * pathZ (lamc d) n
      have := mul_le_mul_of_nonneg_left ih.1 hl.le
      linarith [ih.2]
  exact (key b).1

end CritFPTAS
