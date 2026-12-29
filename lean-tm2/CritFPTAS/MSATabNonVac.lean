import CritFPTAS.MSATabDefs

/-!
# MS-A TABLE-CONSTRUCT: non-vacuity checks (obligation `msatab`; sorry-free)

Design log `reports/MSATAB-design.md` §5.

* `covIso_refl`: `CovIso` is satisfiable (by every table with itself), so TC-4a is not vacuous.
* `approxHypTq_of_approxReadNat`: the explicit-table hypothesis `ApproxReadNat` (TC-2's
  conclusion, TC-3's input) implies the frozen `ApproxHypTq` (`RQ1Defs.lean:93`); it is not weaker.
* `paramOK_exists`: the parameter conditions `ParamOK` (TC-3's output, TC-4d's input) are
  satisfiable at every `d ≥ 1`.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS.MSATab

open CritFPTAS.MSA (TabParams)

/-- `CovIso` is reflexive. -/
theorem covIso_refl {V : Type} [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)
    (𝔗 : PublicTable V d) : CovIso P 𝔗 𝔗 :=
  ⟨Equiv.refl _, fun _ _ _ _ _ _ => ⟨id, Set.bijOn_id _, fun _ _ => ⟨rfl, List.Perm.refl _⟩⟩⟩

/-- **`ApproxReadNat ⇒ ApproxHypTq`** (same table, resources by `AH.readTable_res`). -/
theorem approxHypTq_of_approxReadNat {d : ℕ} (hd : 2 ≤ d) (hAR : ApproxReadNat d hd) :
    ApproxHypTq d hd := by
  obtain ⟨rb₀, h⟩ := hAR
  refine ⟨rb₀, fun rb hrb => ?_⟩
  obtain ⟨bexp₀, h⟩ := h rb hrb
  refine ⟨bexp₀, fun bexp hb => ?_⟩
  obtain ⟨C, a, κ, c, B, CH, CQ, r₁, hC, hP, h⟩ := h bexp hb
  obtain ⟨Cres, CJ, hCres, hCJ, hres⟩ :=
    AH.readTable_res hd hP.1 hP.2.1 hP.2.2.1 hP.2.2.2.1 hP.2.2.2.2 (CH : ℝ) (CQ : ℝ) r₁
  refine ⟨max Cres C, a, CJ,
    fun {V} _ _ P _ n _ s => AH.readTable P (AH.cutL (CH : ℝ) n s) κ c B (AH.cutL (CQ : ℝ) n s) r₁,
    le_max_of_le_left hCres, hP.2.2.1, hCJ, fun V _ _ P Dp n t s hs hs2 hn hV hD => ?_⟩
  have hL : 0 ≤ scaleL n s := (AH.scaleL_pos' hs hs2).le
  refine ⟨AH.TabRes.mono (hres V P n s hs hs2) (le_max_left _ _) hL, ?_⟩
  obtain ⟨fa, hfa, herr⟩ := h V P Dp n t s hs hs2 hn hV hD
  exact ⟨fa, hfa.mono (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_max_right _ _) hL)),
    herr⟩

/-- **`ParamOK` is satisfiable** (`κ = 1/3`, `c = 1`, `a = 1`, `B = 3(d+2)² + 1`). -/
theorem paramOK_exists {d : ℕ} (hd : 1 ≤ d) : ∃ (tp : TabParams) (a : ℝ), ParamOK d tp a := by
  refine ⟨⟨1 / 3, 1, 3 * (d + 2) ^ 2 + 1, 0, 0, 0, 0, 0, 0, [], []⟩, 1, ?_⟩
  have he := Real.exp_one_lt_d9
  have hd' : (1 : ℚ) ≤ d := by exact_mod_cast hd
  refine ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by linarith⟩, one_pos, ?_, ?_⟩
  · push_cast; linarith
  · push_cast
    have : (0 : ℝ) ≤ ((d : ℝ) + 2) ^ 2 := sq_nonneg _
    nlinarith

end CritFPTAS.MSATab
