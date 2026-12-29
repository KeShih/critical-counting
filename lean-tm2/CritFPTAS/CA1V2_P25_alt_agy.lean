import CritFPTAS.CA1V2_P25
import CritFPTAS.CA1V2_P25_alt_agy_Configs
import CritFPTAS.CA1V2_P25_alt_agy_Tables
import CritFPTAS.CA1V2_P25_alt_agy_RowsZ4

/-!
# CA-1 v2, P25 (altAgy). Unconditional proofs of `Budget.Rows` and `out.normQ`

Combines the independent sorry-free proofs of:
- `P25.SourceCount.Configurations` (`altAgy.Configs.configurations`,
  `CA1V2_P25_alt_agy_Configs.lean`),
- `P25.Budget.Tables` (`altAgy.Tables.tables`,
  `CA1V2_P25_alt_agy_Tables.lean`),
- `VariationBumpBounds` (`altAgy.RowsZ4Bounds.variationBumpBounds`,
  `CA1V2_P25_alt_agy_RowsZ4Bounds.lean`, using Revision 5's `D0.bumpCost` in `D0.variation`), and
- `P25.Budget.Rows` (`altAgy.RowsZ4.rows`,
  `CA1V2_P25_alt_agy_Rows{Base,Before,Z4Disk,Z4Change,Z4Loc,Z4Inspects,Z4Bounds,Z4}.lean`),
with `P25.normQ_of_budget` (`CA1V2_P25.lean`), proving `out.normQ`
(`CA1V2JSelected.lean:170`, hypothesis `h_normQ` of `CA1V2_Asm.lean`) unconditionally.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P25.altAgy
open AH ReadoutAsm CA2

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d)
local notation "L₀" => plan hd Q ε h

/-- The two `someContDiffBumpBase ℝ`-dependent inequalities installed in `D0.variation`
at Revision 5 (`bumpDerivMax ≤ base` and `P25.fourierBound (plan …) ≤ base`). -/
abbrev VariationBumpBounds {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) : Prop :=
  RowsZ4Bounds.VariationBumpBounds hd Q ε h

theorem variationBumpBounds_proof : VariationBumpBounds hd Q ε h :=
  RowsZ4Bounds.variationBumpBounds hd Q ε h

theorem configurations_proof (hr : 1 ≤ p.R) :
    SourceCount.Configurations p x hd Q ε h :=
  Configs.configurations p x hd Q ε h hr

theorem tables_proof (hr : 1 ≤ p.R) :
    Budget.Tables hd Q ε h p x :=
  Tables.tables hd Q ε h p x hr

theorem rows_of_bump_bounds (hr : 1 ≤ p.R) (hb : VariationBumpBounds hd Q ε h) :
    Budget.Rows hd Q ε h p x :=
  RowsZ4.rows_of_bump_bounds hd Q ε h p x hr hb

theorem rows_proof (hr : 1 ≤ p.R) :
    Budget.Rows hd Q ε h p x :=
  RowsZ4.rows hd Q ε h p x hr

theorem normQ_of_rows (hx : OK (L₀).K ε p x) (hc : Budget.Rows hd Q ε h p x) :
    FieldNormQ (make hd Q ε h p x).kit.model (L₀).K.ru (L₀).K.rz (L₀).K.rvv
      (L₀).K.re (L₀).K.CQs p.Ccap x.n x.s :=
  normQ_of_budget Q p x hd ε h hx
    (configurations_proof hd Q ε h p x hx.1)
    (tables_proof hd Q ε h p x hx.1)
    hc

theorem normQ_of_bump_bounds (hx : OK (L₀).K ε p x) (hb : VariationBumpBounds hd Q ε h) :
    FieldNormQ (make hd Q ε h p x).kit.model (L₀).K.ru (L₀).K.rz (L₀).K.rvv
      (L₀).K.re (L₀).K.CQs p.Ccap x.n x.s :=
  normQ_of_rows hd Q ε h p x hx (rows_of_bump_bounds hd Q ε h p x hx.1 hb)

/-- Unconditional proof of `out.normQ` (`CA1V2JSelected.lean:170`), matching `h_normQ` of
`CA1V2_Asm.lean` verbatim. -/
theorem out.normQ_proof (hx : OK (plan hd Q ε h).K ε p x) :
    let K := (plan hd Q ε h).K
    FieldNormQ (make hd Q ε h p x).kit.model K.ru K.rz K.rvv K.re K.CQs p.Ccap x.n x.s :=
  normQ_of_rows hd Q ε h p x hx (rows_proof hd Q ε h p x hx.1)

alias normQ_proof := out.normQ_proof

end CritFPTAS.CA1V2J.P25.altAgy
end
