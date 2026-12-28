import CritFPTAS.CITNM_gEntM_time

/-!
# Uniform price of `cgFinM` for CN-M2

The centre-Gram final weight has the same arithmetic shape as `ygFinM`; its price is bounded by
`CS.ygB` (`CITNM_gEntM_time.lean:21`).  Searches found no separate `cgFinM` time lemma.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS.CITNM.CS

open CriticalCounting.Ising.Cost CriticalCounting.Ising.Cost.TimeM CriticalCounting.Walks.Cost
open CritFPTAS CritFPTAS.EngA CritFPTAS.KEnum CritFPTAS.CITN CritFPTAS.CITNM

/-- An explicit uniform price of `cgFinM`. -/
def cgB (V : Type) [Fintype V] (d : ℕ) (θ B : ℚ) (J : ℕ) : ℕ :=
  2 * ceW V d + 2 * (2 * J + 4) +
    ((sizeQ θ + 3) ^ 2 + (2 * J + 4) ^ 2 +
      ((2 * J + 2) * ((2 * J + 3) * (2 * sizeQ θ + 5) + 3) ^ 2 +
        ((2 * sizeQ B + 1) ^ 2 + ((2 * J + 2) * (2 * sizeQ θ + 5) + 2 + 2 * sizeQ B + 1) ^ 2)))

/-- `cgFinM` has a state-independent uniform price. -/
theorem cgFinM_time_le {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} (θ B : ℚ) (J : ℕ)
    (u : CSt V J 0) : (cgFinM θ B J u).time ≤ cgB V d θ B J := by
  obtain ⟨w, a, b, t⟩ := u
  unfold cgB
  have ha := a.isLt
  have hsa := size_le_self a.val
  have hsJ := size_le_self J
  have hl : (leN a.val J).time ≤ 2 * J + 4 := by simp only [leN_time, sizeN]; omega
  have he : (eqN a.val b.val).time ≤ 2 * J + 4 := by
    simp only [eqN_time, sizeN]
    have hb := b.isLt
    have hsb := size_le_self b.val
    omega
  have hx : sizeQ (1 + θ) ≤ 2 * sizeQ θ + 5 := by
    have := sizeQ_add_le 1 θ; rw [sizeQ_one] at this; omega
  have hk : 2 * a.val ≤ 2 * J + 2 := by omega
  have hmul : (mulN 2 a.val).time ≤ (2 * J + 4) ^ 2 := by
    simp only [mulN, time_charge, sizeN]
    have h2 := size_le_self 2
    exact Nat.pow_le_pow_left (by omega) 2
  have hadd : (addQ 1 θ).time ≤ (sizeQ θ + 3) ^ 2 := by
    show (sizeQ 1 + sizeQ θ + 1) ^ 2 ≤ _
    rw [sizeQ_one]; exact Nat.pow_le_pow_left (by omega) 2
  have hpow : (powQ (1 + θ) (2 * a.val)).time ≤
      (2 * J + 2) * ((2 * J + 3) * (2 * sizeQ θ + 5) + 3) ^ 2 := by
    refine (powQ_time _ _).trans ?_
    have h1 : (2 * a.val + 1) * sizeQ (1 + θ) + 3 ≤
        (2 * J + 3) * (2 * sizeQ θ + 5) + 3 := by
      have := Nat.mul_le_mul (show 2 * a.val + 1 ≤ 2 * J + 3 by omega) hx
      omega
    exact Nat.mul_le_mul hk (Nat.pow_le_pow_left h1 2)
  have hB2 : (mulQ B B).time ≤ (2 * sizeQ B + 1) ^ 2 := by
    show (sizeQ B + sizeQ B + 1) ^ 2 ≤ _
    exact Nat.pow_le_pow_left (by omega) 2
  have hy : sizeQ ((1 + θ) ^ (2 * a.val)) ≤ (2 * J + 2) * (2 * sizeQ θ + 5) + 2 := by
    refine (sizeQ_pow_le _ _).trans ?_
    have : (2 * a.val) * sizeQ (1 + θ) ≤ (2 * J + 2) * (2 * sizeQ θ + 5) :=
      Nat.mul_le_mul hk hx
    omega
  have hdiv : (divQ ((1 + θ) ^ (2 * a.val)) (B * B)).time ≤
      ((2 * J + 2) * (2 * sizeQ θ + 5) + 2 + 2 * sizeQ B + 1) ^ 2 := by
    show (sizeQ ((1 + θ) ^ (2 * a.val)) + sizeQ (B * B) + 1) ^ 2 ≤ _
    have := sizeQ_mul_le B B
    exact Nat.pow_le_pow_left (by omega) 2
  cases w with
  | dead => simp [cgFinM]
  | dart p c =>
    simp only [cgFinM, time_bind]
    have hev : (eqN a.val b.val).val = decide (a.val = b.val) := rfl
    have hlv : (leN a.val J).val = decide (a.val ≤ J) := rfl
    rw [hev, hlv]
    split
    · simp only [time_bind]
      have e1 : (addQ 1 θ).val = 1 + θ := rfl
      have e2 : (mulN 2 a.val).val = 2 * a.val := rfl
      have e3 : (powQ (1 + θ) (2 * a.val)).val = (1 + θ) ^ (2 * a.val) := powQ_val _ _
      have e4 : (mulQ B B).val = B * B := rfl
      rw [e1, e2, e3, e4]
      omega
    · simp only [time_pure]
      omega

end CritFPTAS.CITNM.CS
