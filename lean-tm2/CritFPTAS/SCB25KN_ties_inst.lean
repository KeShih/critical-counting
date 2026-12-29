import CritFPTAS.SCB25KDefs

/-!
# SC-B25 K-layer node `ties_inst` (`ties.md:50–64`; `combination.md:105`; SC-TIES `H60Stmt`)

Class-1 mass = the four per-type masses (`Probe2A2.CompSys.class1Mass_split`); `fixedRecv` is paid by
SC-TIES `H60Stmt` part 1 at activity `q`, giving `b60 = 2Nq(1 - e^{-(κ-ε)})⁻¹ |Ext|`; small `q` and
`|Ext| ≤ C_ext |Π| ≤ C_ext C_π ℰ` give `b60 ≤ (χ'/8) ℰ`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCB25

open Finset Real

/-- Proof of node `ties_inst` (`ties.md:50–64`). -/
theorem ties_inst_proof (hH60 : SCTies.H60Stmt) {N κ ε Cext Cpi : ℝ} (hN : 0 ≤ N) (hε : 0 ≤ ε)
    (hεκ : ε < κ) (hCext : 0 ≤ Cext) (hCpi : 0 ≤ Cpi) {χ' : ℝ} (hχ' : 0 < χ') (hχ'1 : χ' ≤ 1) :
    ∃ q₀ : ℝ, 0 < q₀ ∧ ∀ q : ℝ, 0 ≤ q → q ≤ q₀ →
      ∀ {Name Row Wrd SetId Comp : Type} [Fintype Name] [DecidableEq Name] [DecidableEq Row]
        [Fintype Comp] [DecidableEq Comp] (S : Probe2A2.CompSys Name Row Wrd SetId Comp)
        (tp : TiesPt S) (E piCard : ℝ),
        1 ≤ E → 0 ≤ piCard → piCard ≤ Cpi * E → tp.Ok q N κ ε (χ' / 2) E Cext piCard →
        ∃ b60 : ℝ, TiesPerTypeIface S (χ' / 2) E b60 ∧ b60 ≤ χ' / 8 * E := by
  set Kd : ℝ := 1 - Real.exp (-(κ - ε)) with hKddef
  have hKd : 0 < Kd := by
    have h := Real.exp_lt_exp.2 (show -(κ - ε) < 0 by linarith)
    rw [Real.exp_zero] at h
    linarith
  set B : ℝ := 16 * (N + 1) * (Cext + 1) * (Cpi + 1) with hBdef
  have hB : 0 < B := by positivity
  set q₀ : ℝ := min (1 / (2 * (N + 1))) (χ' * Kd / B) with hq₀def
  have hq₀ : 0 < q₀ := lt_min (by positivity) (by positivity)
  refine ⟨q₀, hq₀, ?_⟩
  intro q hq0 hqq Name Row Wrd SetId Comp _ _ _ _ _ S tp E piCard hE hpi0 hpiE htp
  obtain ⟨hconv, hcopy, hreq, h58, h95, h101, hb, hr3, hr7, hM3, hG11g, hr, hop, hhs, hk, hExt,
    hrows, hcount, hrecv, hExtCard⟩ := htp
  have hq1 : q ≤ 1 / (2 * (N + 1)) := hqq.trans (min_le_left _ _)
  have hq2 : q ≤ χ' * Kd / B := hqq.trans (min_le_right _ _)
  have hNq : N * q ≤ 1 / 2 := by
    have h2 : q * (2 * (N + 1)) ≤ 1 := by
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (N + 1))).1 hq1
      linarith only [this]
    have e : q * (2 * (N + 1)) = 2 * (N * q) + 2 * q := by ring
    linarith only [h2, e, hq0]
  have h60 := hH60.1 S tp.Ext tp.extOf tp.shp tp.kσ tp.Mσ hk hExt hrows N q ε κ hN hq0 hNq hε
    hεκ hcount hrecv
  set b60 : ℝ := 2 * (N * q) * (1 - Real.exp (-(κ - ε)))⁻¹ * (tp.Ext.card : ℝ) with hb60def
  have hb60 : 0 ≤ b60 := by
    rw [hb60def, ← hKddef]
    have : 0 ≤ Kd⁻¹ := (inv_pos.2 hKd).le
    positivity
  refine ⟨b60, ⟨by positivity, by linarith, hE, hb60, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [S.class1Mass_split hreq]
    linarith only [h58, h60, h95, h101, hb]
  · simp_rw [S.gVec_split]
    exact (Probe2A2.CompSys.sum_sq_add_le _ _ tp.r3 tp.r7 hr3 hr7 hM3 hG11g).trans hr
  · simp_rw [S.Kmat_eq_KT]; exact hop
  · simp_rw [S.Kmat_eq_KT]; exact hhs
  · exact S.tieData_KJ hconv hcopy
  · -- smallness of the fixed-receiver budget
    have hcard : (tp.Ext.card : ℝ) ≤ Cext * Cpi * E := by
      calc (tp.Ext.card : ℝ) ≤ Cext * piCard := hExtCard
        _ ≤ Cext * (Cpi * E) := mul_le_mul_of_nonneg_left hpiE hCext
        _ = Cext * Cpi * E := by ring
    have hqB : q * B ≤ χ' * Kd := (le_div_iff₀ hB).1 hq2
    have hE0 : 0 ≤ E := by linarith only [hE]
    have hcard0 : (0 : ℝ) ≤ tp.Ext.card := Nat.cast_nonneg _
    have hmain : b60 * Kd ≤ χ' / 8 * E * Kd := by
      have e1 : b60 * Kd = 2 * (N * q) * (tp.Ext.card : ℝ) := by
        rw [hb60def, ← hKddef]; field_simp
      rw [e1]
      have hNC : N * (Cext * Cpi) ≤ (N + 1) * (Cext + 1) * (Cpi + 1) := by
        have e : (Cext + 1) * (Cpi + 1) = Cext * Cpi + (Cext + Cpi + 1) := by ring
        have h1 : Cext * Cpi ≤ (Cext + 1) * (Cpi + 1) := by linarith only [e, hCext, hCpi]
        have h3 := mul_le_mul (show N ≤ N + 1 by linarith only) h1 (mul_nonneg hCext hCpi)
          (by linarith only [hN])
        calc N * (Cext * Cpi) ≤ (N + 1) * ((Cext + 1) * (Cpi + 1)) := h3
          _ = (N + 1) * (Cext + 1) * (Cpi + 1) := by ring
      calc 2 * (N * q) * (tp.Ext.card : ℝ) ≤ 2 * (N * q) * (Cext * Cpi * E) :=
            mul_le_mul_of_nonneg_left hcard (by positivity)
        _ = 2 * q * E * (N * (Cext * Cpi)) := by ring
        _ ≤ 2 * q * E * ((N + 1) * (Cext + 1) * (Cpi + 1)) :=
            mul_le_mul_of_nonneg_left hNC (by positivity)
        _ = (q * B) * E / 8 := by rw [hBdef]; ring
        _ ≤ (χ' * Kd) * E / 8 := by
            have := mul_le_mul_of_nonneg_right hqB hE0
            linarith only [this]
        _ = χ' / 8 * E * Kd := by ring
    exact le_of_mul_le_mul_right hmain hKd

end CritFPTAS.SCB25
