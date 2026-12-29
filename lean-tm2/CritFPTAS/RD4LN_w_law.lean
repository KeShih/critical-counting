import CritFPTAS.RD4LDefs

/-!
# Proof of node `w_law` (`RD4LN_w_law`, sorry-free)

Source: `packets.md:46`; `AHPacket.lean:237` (`exists_finite_W_law`).
-/

namespace CritFPTAS.RD4L

open Finset CritFPTAS.SC.Phi CritFPTAS.AH

/-- A8 (L6): the explicit `W` law has mean one and vanishing moments `2 ≤ b ≤ N` (`packets.md:46`; `AHPacket.lean:237`). -/
theorem w_law_proof : NWLaw := by
  intro N
  dsimp only [wP, wV]
  set M := wK N
  have hM : M = N + 3 := rfl
  have hM0 : (M : ℂ) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
  have hMr : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hpc : ∀ k : Fin M, (((1 + Real.cos (2 * Real.pi * k / M)) / M : ℝ) : ℂ) =
      (1 + (unitRoot M k + (starRingEnd ℂ) (unitRoot M k)) / 2) / M := by
    intro k
    have hθ : unitRoot M k = Complex.exp (((2 * Real.pi * k / M : ℝ) : ℂ) * Complex.I) := by
      unfold unitRoot; congr 1; push_cast; ring
    have hcos : ((Real.cos (2 * Real.pi * k / M) : ℝ) : ℂ) =
        (unitRoot M k + (starRingEnd ℂ) (unitRoot M k)) / 2 := by
      rw [hθ, ← Complex.exp_conj, Complex.ofReal_cos, Complex.cos,
        show (starRingEnd ℂ) (((2 * Real.pi * k / M : ℝ) : ℂ) * Complex.I) =
          -((2 * Real.pi * k / M : ℝ) : ℂ) * Complex.I by
          rw [map_mul, Complex.conj_ofReal, Complex.conj_I]; ring]
    simp only [Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_natCast]
    rw [hcos]
  have hpow := sum_unitRoot_pow (m := M) (by omega)
  have hcpow : ∀ j, ∑ k : Fin M, (starRingEnd ℂ) (unitRoot M k) * unitRoot M k ^ (j + 1) =
      ∑ k : Fin M, unitRoot M k ^ j := fun j =>
    Finset.sum_congr rfl fun k _ => conj_unitRoot_mul_pow M k j
  have hmom : ∀ b, 1 ≤ b → ∑ k : Fin M, (((1 + Real.cos (2 * Real.pi * k / M)) / M : ℝ) : ℂ) *
      (2 * unitRoot M k) ^ b = 2 ^ b / M * ((∑ k : Fin M, unitRoot M k ^ b) +
        ((∑ k : Fin M, unitRoot M k ^ (b + 1)) + ∑ k : Fin M, unitRoot M k ^ (b - 1)) / 2) := by
    intro b hb
    obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    rw [← hcpow b']
    simp only [Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hpc k]
    field_simp
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k
    have := Real.neg_one_le_cos (2 * Real.pi * k / M)
    exact div_nonneg (by linarith) hMr.le
  · rw [← Finset.sum_div, Finset.sum_add_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have hcos : ∑ k : Fin M, Real.cos (2 * Real.pi * k / M) = 0 := by
      have h1 := sum_unitRoot (m := M) (by omega)
      have h2 : ∀ k : Fin M, Real.cos (2 * Real.pi * k / M) = (unitRoot M k).re := by
        intro k
        unfold unitRoot
        rw [show (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / (M : ℂ)) =
          ((2 * Real.pi * k / M : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_ofReal_mul_I_re]
      simp_rw [h2]
      rw [← Complex.re_sum, h1, Complex.zero_re]
    rw [hcos, add_zero]
    field_simp
  · have := hmom 1 le_rfl
    simp only [pow_one] at this
    rw [this, sum_unitRoot (by omega), hpow 2, hpow 0, if_neg, if_pos (dvd_zero _)]
    · field_simp
      ring
    · intro h; have := Nat.le_of_dvd (by norm_num) h; omega
  · intro b hb2 hbN
    rw [hmom b (by omega), hpow, hpow, hpow, if_neg, if_neg, if_neg]
    · simp
    · intro h; have := Nat.le_of_dvd (by omega) h; omega
    · intro h; have := Nat.le_of_dvd (by omega) h; omega
    · intro h; have := Nat.le_of_dvd (by omega) h; omega

end CritFPTAS.RD4L
