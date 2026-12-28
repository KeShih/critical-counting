import CritFPTAS.SpecV3Defs
import CritFPTAS.SpecV3NonVac

/-!
# specv3 node C2 `linOracleSpecCCP_chainObj`

Frozen statement: `SpecV3Nodes.lean:70` (`CritFPTAS.SpecV3.linOracleSpecCCP_chainObj`); design
report `formalization/reports/SPECV3-design.md` §10–§11.  `may_assume`: C1
`CritFPTAS.SpecV3.chainObj_ccp` (`SpecV3Nodes.lean:61`), taken here as the explicit hypothesis
`H_chainObj_ccp`, verbatim.

Source (statement review v1, P4): "No NonVac node shows that the CCP-conditional accuracy clause has
content at `t ≥ 1` … add a width-1 objective with core 1 … which is `LayerCCP` … with `optT ≥ 1`".

## Proof

Take the constant `C` of `LinOracleSpecCCP` and its body at `(V, chainObj κ t, t, η₀)`; the third
conjunct is `LayerCCP t → optT t − η₀ ≤ valRep t (lo …)`.  C1 gives `LayerCCP t` and `1 ≤ optT t`
for `chainObj κ t`; `linarith`.  This is the planner proof `PlanN.linOracleSpecCCP_chainObj`
(`scratch/specv3/PlanCheck.lean`), copied verbatim.

Reused: `CritFPTAS.SpecV3.LinOracleSpecCCP` (SpecV3Defs), `CritFPTAS.SpecV3.chainObj`
(SpecV3NonVac), `CritFPTAS.ObjRepT.LayerCCP`, `CritFPTAS.ObjRepT.optT`, `CritFPTAS.ObjRepT.valRep`;
Mathlib `linarith`.  No new definitions.
-/

namespace CritFPTAS.SpecV3N

open CritFPTAS CritFPTAS.SpecV3

variable {d : ℕ}

/-- **C2 from C1.**  The frozen statement `SpecV3.linOracleSpecCCP_chainObj`, with the frozen
statement `SpecV3.chainObj_ccp` as the explicit hypothesis `H_chainObj_ccp`. -/
theorem linOracleSpecCCP_chainObj
    (H_chainObj_ccp : ∀ {V : Type} [DecidableEq V] (κ : TKey V d) (t : ℕ),
      (chainObj κ t).LayerCCP t ∧ 1 ≤ (chainObj κ t).optT t)
    {lo : LinOracleProcT d} (h : LinOracleSpecCCP lo)
    (V : Type) [Fintype V] [DecidableEq V] (κ : TKey V d) (t : ℕ) (η₀ : ℚ) (hη : 0 < η₀) :
    1 - (η₀ : ℝ) ≤ (chainObj κ t).valRep t (lo V (chainObj κ t) t η₀) := by
  obtain ⟨C, hC⟩ := h
  obtain ⟨-, -, hacc, -⟩ := hC V (chainObj κ t) t η₀ hη
  obtain ⟨hccp, h1⟩ := H_chainObj_ccp κ t
  have := hacc hccp
  linarith

/-- The same theorem under the name of the round-1 workflow task. -/
theorem linOracleSpecCCP_chainObj_proof
    (H_chainObj_ccp : ∀ {V : Type} [DecidableEq V] (κ : TKey V d) (t : ℕ),
      (chainObj κ t).LayerCCP t ∧ 1 ≤ (chainObj κ t).optT t)
    {lo : LinOracleProcT d} (h : LinOracleSpecCCP lo)
    (V : Type) [Fintype V] [DecidableEq V] (κ : TKey V d) (t : ℕ) (η₀ : ℚ) (hη : 0 < η₀) :
    1 - (η₀ : ℝ) ≤ (chainObj κ t).valRep t (lo V (chainObj κ t) t η₀) :=
  linOracleSpecCCP_chainObj H_chainObj_ccp h V κ t η₀ hη

end CritFPTAS.SpecV3N
