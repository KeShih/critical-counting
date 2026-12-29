import CritFPTAS.SpecV3Endpoint
import CritFPTAS.SpecV3Prop

/-!
# SPEC-V3 round 1, node E3: `proposition_fptasT_v3_prec_endpoint` (from E2)

Frozen statement: `lean/CritFPTAS/SpecV3Nodes.lean` (`CritFPTAS.proposition_fptasT_v3_prec_endpoint`);
design, plan and frozen hashes: `formalization/reports/SPECV3-design.md` §10–§11.

This node file imports only sorry-free modules (`SpecV3Endpoint`, `SpecV3Prop`) and never the
skeleton `SpecV3Nodes`.  The single upstream input is the frozen node E2,
`CritFPTAS.proposition_fptasT_v3_endpoint` (same file), taken as the explicit hypothesis
`H_proposition_fptasT_v3_endpoint`, copied verbatim (LOCAL_WORKFLOW §4c).  At integration it is
discharged by the proved E2:

`fun {d} => @SpecV3N.proposition_fptasT_v3_prec_endpoint_proof d
  (@CritFPTAS.proposition_fptasT_v3_endpoint d)`.

The same theorem is also exported under the node-file convention name of SPECV3-design §11.2/§11.5,
`SpecV3N.proposition_fptasT_v3_prec_endpoint` (an alias with the identical type), so the
assembly `specv3Final.lean` may use either name.  The binder of the unused `ApproxHypT` argument
inside the hypothesis is written `_hAH` (as in the planner's copy) to silence the unused-variable
linter; binder names do not enter the type (`Expr.eqv` check in `scratch/specv3/E3Check.lean`).

Reused (no new infrastructure): `CritFPTAS.PrecFamSpecV3E.exists_prec` (`SpecV3Endpoint.lean`),
which, for the run's exposed table constants `(a, CJ, k₀)`, yields one precision `p` meeting
`CompressSpecTAt`, `ContactIntSpecTAt` and `ContactEndpointAt` at these constants; the proof is
the planner's `PlanN.proposition_fptasT_v3_prec_endpoint`
(`scratch/specv3/PlanCheck.lean`), copied.

Hypotheses: `H_proposition_fptasT_v3_endpoint` (the frozen E2, verbatim); otherwise those of the
frozen statement (`ApproxHypT` as the only analytic hypothesis).
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS

namespace SpecV3N

open Finset

variable {d : ℕ}

/-- **E3 from E2.** The precision-family form with endpoints (COMPUTABLE-SIMPLIFIED.md §1.1(A):
"'∃ concrete `fptasAlg`' becomes '∃ `p : Prec`, the concrete `fptasAlg p` is an FPTAS'"; §3
Step 8; statement review v1, P1).  The hypothesis `H_proposition_fptasT_v3_endpoint` is the
frozen statement of `CritFPTAS.proposition_fptasT_v3_endpoint` (node E2), verbatim.  Proof: E2
gives the run's tables, constants and exposed table constants `(a, CJ, k₀)`; for a family meeting
`PrecFamSpecV3E`, `PrecFamSpecV3E.exists_prec` at `(a, CJ, k₀)` gives a precision `p` whose
members meet the three specifications at these constants, and E2 applies to them. -/
theorem proposition_fptasT_v3_prec_endpoint_proof
    (H_proposition_fptasT_v3_endpoint : ∀ (hd : 2 ≤ d) (_hAH : ApproxHypT d hd),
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
      ∃ D : ℕ, RunEndpointBoundT c tabsF compress linOracle contactInt D)
    (hd : 2 ≤ d) (hAH : ApproxHypT d hd) :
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
  obtain ⟨r, tab, tabsF, c, a, CJ, k₀, ha, hCJ, h⟩ := H_proposition_fptasT_v3_endpoint hd hAH
  refine ⟨r, tab, tabsF, c, fun compressF lo contactF dampP hF hlo hD => ?_⟩
  obtain ⟨p, hcp, hci, hE⟩ := hF.exists_prec a CJ k₀ ha hCJ
  exact ⟨p, h (compressF p) lo (contactF p) dampP hcp hlo hci hE hD⟩

/-- **E3 from E2**, under the node-file convention name (SPECV3-design §11.2, §11.5): an alias of
`proposition_fptasT_v3_prec_endpoint_proof` with the identical type. -/
theorem proposition_fptasT_v3_prec_endpoint :
    type_of% @proposition_fptasT_v3_prec_endpoint_proof :=
  @proposition_fptasT_v3_prec_endpoint_proof

end SpecV3N

end CritFPTAS
