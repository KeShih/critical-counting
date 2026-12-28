import CritFPTAS.SpecV3Endpoint
import CritFPTAS.SpecV3Prop
import CritFPTAS.SpecV3NonVac
import CritFPTAS.specv3N_runEndpointBoundT_v3
import CritFPTAS.specv3N_chainObj_ccp
import CritFPTAS.specv3N_linOracleSpecCCP_chainObj
import CritFPTAS.specv3N_proposition_fptasT_v3_endpoint
import CritFPTAS.specv3N_proposition_fptasT_v3_prec_endpoint

/-!
# SPEC-V3 round 1 (obligation `specv3`): assembly

Design, statement review and parallel proving plan: `formalization/reports/SPECV3-design.md`
§10–§11 (assembly: §11.5; prover logs: §11.7; assembler round log: §12).  This file restates,
**verbatim and with their docstrings**, the five frozen open-node statements of the skeleton
template `SpecV3Nodes.lean` (frozen copy `frozen/specv3/SpecV3Nodes.lean`,
sha256 `373316238f5eb6f2510127000dd7ebade6e3532c5ab0c8eb4e9ca6d30c1c1e19`): everything from
`set_option linter.unusedSectionVars false` to the end of the skeleton is copied unchanged, except
that each `sorry` is replaced by its assembly proof.  Each statement is proved by its node theorem
(namespace `CritFPTAS.SpecV3N`, file `specv3N_<node>.lean`), applied to the assembled statements it
may assume, in topological order (file order E1, C1, C2, E2, E3):

| node | statement | proved by | may assume (applied here) |
|---|---|---|---|
| E1 | `SpecV3.runEndpointBoundT_v3` | `SpecV3N.runEndpointBoundT_v3` | — |
| C1 | `SpecV3.chainObj_ccp` | `SpecV3N.chainObj_ccp` | — |
| C2 | `SpecV3.linOracleSpecCCP_chainObj` | `SpecV3N.linOracleSpecCCP_chainObj` | C1 |
| E2 | `proposition_fptasT_v3_endpoint` | `SpecV3N.proposition_fptasT_v3_endpoint` | E1 |
| E3 | `proposition_fptasT_v3_prec_endpoint` | `SpecV3N.proposition_fptasT_v3_prec_endpoint` | E2 |

Every node is proved (no open node remains), so the five statements are sorry-free and rest only on
the three standard axioms and on the hypotheses written in the statements themselves.

## Hypotheses

As in the skeleton: the analytic hypothesis is `ApproxHypT` (E2, E3) or the body `UADATBody` (E1);
the procedure hypotheses are the V3 specifications plus the endpoint clause `ContactEndpointAt`
(`SpecV3Endpoint.lean`).  Whether `ContactIntSpecTAt` and `ContactEndpointAt` hold together for one
procedure is INTERFACE-PENDING, to be discharged by CIT-N's `contactQ`; until then E1–E3 have
content only to the extent that this conjunction is satisfiable (SPECV3-design §10, P1/P2, V16).

This file never imports the template `SpecV3Nodes` (it declares the same names).
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS

open Finset

namespace SpecV3

variable {d : ℕ}

/-- **E1. The endpoint bound on the V3 run** (COMPUTABLE-SIMPLIFIED.md §1.2 status table: "on
the run, `c(o) ≤ poly` (via `a5_term_decomp`, `Σ|σ| ≤ C₁(ρ+1)`, and CIT-N endpoints) [SKETCH],
cost layer"; statement review v1, P1: "a run-level theorem in the style of `RunPolyBoundT` stating
that under `ContactEndpointAt` every oracle input on the V3 run has `c(o) ≤ (n+N+2)^D`").  Same
hypotheses as `run_size_polyT` (with the V3 specs at the run's constants `(a, CJ, ⌊C⌋₊)`), plus
the endpoint clause at these constants. -/
theorem runEndpointBoundT_v3 (hd : 2 ≤ d) {r : ℕ} (tab : LocalTable d r) {K C a CJ : ℝ}
    (tabsF : TableCon d) (hB : UADATBody hd tab K C a CJ tabsF) {compress : CompressProcT d}
    {linOracle : LinOracleProcT d} {contactInt : ContactIntProcT d}
    (hcp : CompressSpecTAt hd a CJ ⌊C⌋₊ compress) (hlo : LinOracleSpecCCP linOracle)
    (hci : ContactIntSpecTAt hd tab a CJ ⌊C⌋₊ contactInt)
    (hE : ContactEndpointAt a CJ ⌊C⌋₊ contactInt) (c : AlgConsts) (hK : 1 ≤ c.Kop)
    (hKb : 1 ≤ c.Kb) (hCg : C ≤ (c.Cg : ℝ)) :
    ∃ D : ℕ, RunEndpointBoundT c tabsF compress linOracle contactInt D := by
  exact SpecV3N.runEndpointBoundT_v3 hd tab tabsF hB hcp hlo hci hE c hK hKb hCg

/-- **C1. The chain objective is `LayerCCP` at level `t` with optimum `≥ 1`** (statement review v1,
P4: "No NonVac node shows that the CCP-conditional accuracy clause has content at `t ≥ 1` … add a
width-1 objective with core 1 … which is `LayerCCP` … with `optT ≥ 1`"; here at every level `t`). -/
theorem chainObj_ccp {V : Type} [DecidableEq V] (κ : TKey V d) (t : ℕ) :
    (chainObj κ t).LayerCCP t ∧ 1 ≤ (chainObj κ t).optT t := by
  exact SpecV3N.chainObj_ccp κ t

/-- **C2. The CCP-conditional accuracy clause has content at every level** (statement review v1,
P4).  Every oracle meeting `LinOracleSpecCCP` returns, on the chain objective at level `t`, a
mixture of value `≥ 1 − η₀`; in particular no oracle whose output there has value `0` (e.g. the
zero oracle, `valRep t MixRepT.zero = 0`) meets the spec, at any `t`. -/
theorem linOracleSpecCCP_chainObj {lo : LinOracleProcT d} (h : LinOracleSpecCCP lo)
    (V : Type) [Fintype V] [DecidableEq V] (κ : TKey V d) (t : ℕ) (η₀ : ℚ) (hη : 0 < η₀) :
    1 - (η₀ : ℝ) ≤ (chainObj κ t).valRep t (lo V (chainObj κ t) t η₀) := by
  exact SpecV3N.linOracleSpecCCP_chainObj (@CritFPTAS.SpecV3.chainObj_ccp d) h V κ t η₀ hη

end SpecV3

section Targets

variable {d : ℕ}

/-- **E2. The V3 Proposition with polynomial sizes and polynomial endpoints** (the cost-layer form
of `proposition_fptasT_v3`; statement review v1, P1: "This is the piece MS-A consumes").  As
`proposition_fptasT_v3`, with the endpoint clause `ContactEndpointAt` at the exposed constants as
an additional hypothesis on the contact integrator, and `RunEndpointBoundT` as an additional
conclusion. -/
theorem proposition_fptasT_v3_endpoint (hd : 2 ≤ d) (hAH : ApproxHypT d hd) :
    ∃ (r : ℕ) (tab : LocalTable d r) (tabsF : TableCon d) (c : AlgConsts) (a CJ : ℝ) (k₀ : ℕ),
      0 < a ∧ 0 ≤ CJ ∧
      ∀ (compress : CompressProcT d) (linOracle : LinOracleProcT d)
        (contactInt : ContactIntProcT d) (dampP : DampProcT d),
      CompressSpecTAt hd a CJ k₀ compress → LinOracleSpecCCP linOracle →
      ContactIntSpecTAt hd tab a CJ k₀ contactInt → ContactEndpointAt a CJ k₀ contactInt →
      DampSpecT dampP →
      (∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
        (nbl : V → List V) (hnbl : ∀ v u, u ∈ nbl v ↔ G.Adj v u) (hnodup : ∀ v, (nbl v).Nodup)
        (hdeg : ∀ v, (nbl v).length ≤ d + 1) (order : List V), (∀ v, v ∈ order) → order.Nodup →
        ∀ ε : ℚ, 0 < ε → ε ≤ 1 →
        |((fptasEstT c tabsF dampP compress linOracle contactInt G nbl hnbl hnodup hdeg order ε :
            ℚ) : ℝ) / Z G (lamc d) Finset.univ - 1| ≤ ε) ∧
      (∃ D : ℕ, RunPolyBoundT c tabsF compress linOracle contactInt D) ∧
      ∃ D : ℕ, RunEndpointBoundT c tabsF compress linOracle contactInt D := by
  exact SpecV3N.proposition_fptasT_v3_endpoint (@CritFPTAS.SpecV3.runEndpointBoundT_v3 d) hd
    hAH

/-- **E3. The precision-family form with endpoints** (COMPUTABLE-SIMPLIFIED.md §1.1(A): "'∃
concrete `fptasAlg`' becomes '∃ `p : Prec`, the concrete `fptasAlg p` is an FPTAS'"; §3 Step 8;
statement review v1, P1: "make the CIT-N/CONTACT-ASM target `ContactFamAt ∧
ContactEndpointFamAt`").  For families meeting `PrecFamSpecV3E`, some precision `p` gives accuracy,
polynomial sizes and polynomial endpoints on the run.  A table-indexed `contactQ` is instantiated
at the existential `tab`, as in `proposition_accuracy_v3_step8`. -/
theorem proposition_fptasT_v3_prec_endpoint (hd : 2 ≤ d) (hAH : ApproxHypT d hd) :
    ∃ (r : ℕ) (tab : LocalTable d r) (tabsF : TableCon d) (c : AlgConsts),
      ∀ (compressF : Prec → CompressProcT d) (linOracle : LinOracleProcT d)
        (contactF : Prec → ContactIntProcT d) (dampP : DampProcT d),
      PrecFamSpecV3E hd tab compressF contactF → LinOracleSpecCCP linOracle → DampSpecT dampP →
      ∃ p : Prec,
      (∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
        (nbl : V → List V) (hnbl : ∀ v u, u ∈ nbl v ↔ G.Adj v u) (hnodup : ∀ v, (nbl v).Nodup)
        (hdeg : ∀ v, (nbl v).length ≤ d + 1) (order : List V), (∀ v, v ∈ order) → order.Nodup →
        ∀ ε : ℚ, 0 < ε → ε ≤ 1 →
        |((fptasEstT c tabsF dampP (compressF p) linOracle (contactF p) G nbl hnbl hnodup hdeg
            order ε : ℚ) : ℝ) / Z G (lamc d) Finset.univ - 1| ≤ ε) ∧
      (∃ D : ℕ, RunPolyBoundT c tabsF (compressF p) linOracle (contactF p) D) ∧
      ∃ D : ℕ, RunEndpointBoundT c tabsF (compressF p) linOracle (contactF p) D := by
  exact SpecV3N.proposition_fptasT_v3_prec_endpoint
    (@CritFPTAS.proposition_fptasT_v3_endpoint d) hd hAH

end Targets

end CritFPTAS
