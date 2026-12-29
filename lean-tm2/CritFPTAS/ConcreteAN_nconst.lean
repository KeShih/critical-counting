import CritFPTAS.ConcreteADefs

/-! # ConcreteA node N-CONST (proof; design log `reports/CONCRETEA-design.md` §4) -/

namespace CritFPTAS.ConcreteA

/-- N-CONST: `RD12ConstOK` and the constant bounds at the normal form (`RD12LFinal.lean:142`). -/
theorem nconst_proof : NConst := by
  intro C
  refine ⟨le_max_left _ _, le_max_left _ _, ?_, fun ε hε => ?_⟩
  · unfold RawConst.rHolN
    split_ifs with h
    · exact h
    · norm_num
  · refine ⟨le_max_left _ _, le_max_left _ _, le_max_left _ _, le_max_left _ _, le_max_left _ _,
      le_max_left _ _, ?_, ?_, ?_⟩
    · have := min_le_right (C.ηW ε) (3 * ε / 4)
      unfold RawConst.ηWN
      linarith
    · have := min_le_right (C.ε₁ ε) (3 * ε / 4)
      unfold RawConst.ε₁N
      linarith
    · unfold RawConst.CtagN
      split_ifs with h
      · exact h
      · rw [mul_zero]
        linarith

end CritFPTAS.ConcreteA
