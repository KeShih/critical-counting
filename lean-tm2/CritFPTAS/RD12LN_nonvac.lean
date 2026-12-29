import CritFPTAS.CoefficientRules
import CritFPTAS.RD12LN_mono_l1

/-!
# RD12 node `nonvac`: proof (`RD12LN_nonvac`, sorry-free)

Frozen statement: `RD12LNodes.lean` (`CritFPTAS.RD12L.N.nonvac`); design log `reports/RD12-design.md` §4.
-/

namespace CritFPTAS.RD12L.N

open Finset CritFPTAS.Probe2A6A4

/-- N-NONVAC proof: an explicit one-term model (`readout.md:33`; LOCAL_WORKFLOW §2). -/
theorem nonvac_proof : NonVacStmt := by
  intro d hd θ CW ηW Cpr CU ε₁ εA Ctag εZ Cside p m hθ hCW hCpr hCU hεA hCtag hεZ hCside
  let M0 : ImplModel Unit Unit Unit Unit :=
    { sides := {()}, descs := fun _ _ => {()},
      w0 := fun _ k' l' _ => if k' = 1 ∧ l' = 0 then 1 else 0,
      pr := fun _ _ _ => 1, w1 := fun _ _ _ _ => 0, sl := fun _ _ _ _ => 0,
      lk := fun _ _ _ _ _ => 0, nm := fun _ _ => 1, yf := fun _ _ => 1, ntag := fun _ _ => 0,
      zf := fun _ _ => 1, Dset := fun _ _ => ∅, Rset := fun _ _ => ∅, chg := fun _ => 0 }
  let h0 : Unit × TermData Unit := ((), ⟨0, fun _ => 1, fun _ => 0, Fin.elim0, fun _ => ()⟩)
  let R : ImplRep Unit Unit Unit Unit Unit :=
    { Beta := Unit, π := fun _ => 1, M := fun _ => M0, hist := fun _ => {h0},
      mono := fun _ => d7Mono (1, 0, 0) 0 0 0 }
  have hd1 : (0 : ℝ) ≤ (d : ℝ) - 1 := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  refine ⟨R, fun _ => d7Mono (1, 0, 0) 0 0 0, ?_, ?_, ?_⟩
  · rw [d7Mono_eq]
    intro h
    have := congrArg ((AddMonoidAlgebra.coeff · (Finsupp.single 0 (1, 0, 0).1 + Finsupp.single 1 (1, 0, 0).2.1 +
      Finsupp.single 2 (1, 0, 0).2.2 + Finsupp.single 3 0 + Finsupp.single 4 0 + Finsupp.single 5 0))) h
    rw [CritFPTAS.CoefficientRules.coeff_monomial, if_pos rfl, CritFPTAS.CoefficientRules.coeff_zero] at this
    exact one_ne_zero this
  · refine ⟨fun _ => zero_le_one, by simp [R], ?_, ?_, ?_, ?_⟩
    · intro n _
      simp [R, ImplRep.mix, termWt, M0, h0]
    · intro n _ h _
      exact (mono_l1_proof (1, 0, 0) 0 0 0)
    · intro n _ β h hh
      simp only [R, mem_singleton] at hh
      subst hh
      refine ⟨by simp [R, M0], fun _ => le_rfl, fun b => Fin.elim0 b, by simp [h0], by simp [h0],
        by simp [h0], fun _ => by simp [R, M0]⟩
    · intro n hn n' hn' hne
      exact absurd (Subsingleton.elim n n') hne
  · intro β
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun _ _ _ => rfl⟩
    · intro s _ k' l' _
      simp only [R, M0, sum_singleton]
      split_ifs with hkl
      · obtain ⟨rfl, rfl⟩ := hkl
        simp only [norm_one, Nat.cast_zero, mul_zero, Real.exp_zero, mul_one, pow_zero]
        exact one_le_pow₀ hCW
      · rw [norm_zero]; positivity
    · intro s _ k' l' _
      simp only [R, M0, sum_singleton, norm_zero]
      positivity
    · intro s _ k' δ
      simp only [R, M0, norm_one]
      exact one_le_pow₀ hCpr
    · intro s _ k' l' δ
      simpa [R, M0] using hd1
    · intro s _ k' l' δ g _
      simp only [R, M0, norm_zero]
      positivity
    · intro s _ t; simp [R, M0]
    · intro s _ t; simp [R, M0]
    · intro s _ t; simp only [R, M0, Nat.cast_zero]; positivity
    · intro s _ t; simp [R, M0]
    · intro s _ t; simp [R, M0]
    · simp only [R, M0, card_singleton, Nat.cast_one]
      have : (1 : ℝ) ≤ (1 + m) ^ p := one_le_pow₀ (by linarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)])
      nlinarith

end CritFPTAS.RD12L.N
