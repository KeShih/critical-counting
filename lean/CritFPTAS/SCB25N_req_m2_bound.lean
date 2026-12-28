import CritFPTAS.SCB25Defs

/-!
# SC-B25 node `req_m2_bound`, v2 (`proof/combination.md:105`; `SCTiesDefs.lean:448`)

v2 of the statement review of 2026-12-25 (`SCB25-design.md` §9): SC-TIES's budget `b60` is carried
through; the proof is the root `TieData.m2` at the shifted budget `E' = E + b60 / a`
(SC-TIES design §7.4 item 3), used only inside this proof.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCB25

open Finset

/-- Proof of node `req_m2_bound` v2 (`proof/combination.md:105`). -/
theorem req_m2_bound_proof {Name Row Wrd SetId Comp : Type*} [Fintype Name] [DecidableEq Name]
    [DecidableEq Row] [Fintype Comp] [DecidableEq Comp]
    (S : Probe2A2.CompSys Name Row Wrd SetId Comp) {χ' E b60 : ℝ}
    (hTies : TiesPerTypeIface S (χ' / 2) E b60) :
    S.tieData.total ∅ ≤ Real.exp (2 * χ' * E + 4 * b60) := by
  obtain ⟨ha0, ha, hE, hb60, h1, h2, hop, hhs, hKJ⟩ := hTies
  set a : ℝ := χ' / 2 with hadef
  set E' : ℝ := E + b60 / a with hE'def
  have hba : 0 ≤ b60 / a := div_nonneg hb60 ha0.le
  have hEE' : E ≤ E' := by rw [hE'def]; linarith
  have hab : a * (b60 / a) = b60 := by field_simp
  have hM1 : S.tieData.M1Hyp a E' :=
    { ha0 := ha0
      ha := ha
      hE := hE.trans hEE'
      class1 := by
        have : a * E' = a * E + b60 := by rw [hE'def, mul_add, hab]
        rw [this]; exact h1
      class2 := h2.trans (mul_le_mul_of_nonneg_left hEE' (sq_nonneg a))
      opnorm := hop
      hs := hhs.trans (mul_le_mul_of_nonneg_left hEE' (sq_nonneg a))
      KJ := hKJ }
  have h := S.tieData.m2 a E' hM1 ∅
  rw [Finset.card_empty, pow_zero, one_mul] at h
  have e : 4 * a * E' = 2 * χ' * E + 4 * b60 := by
    calc 4 * a * E' = 4 * a * E + 4 * (a * (b60 / a)) := by rw [hE'def]; ring
      _ = 2 * χ' * E + 4 * b60 := by rw [hab, hadef]; ring
  rwa [e] at h

end CritFPTAS.SCB25
