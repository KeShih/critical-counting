import CritFPTAS.SpecV3Endpoint
import CritFPTAS.SpecV3Prop
import CritFPTAS.SpecV3NonVac

/-!
# SPEC-V3 node E2 `proposition_fptasT_v3_endpoint` (round 1)

Frozen statement: `SpecV3Nodes.lean:86` (`CritFPTAS.proposition_fptasT_v3_endpoint`; `SpecV3Nodes.lean`
sha256 `37331623…1e19`, as in `frozen/specv3/SHA256SUMS`); design report
`formalization/reports/SPECV3-design.md` §10–§11 (node E2, §11.3; hint §11.4), prover log §11.7.

`may_assume`: **E1 `SpecV3.runEndpointBoundT_v3`** (`SpecV3Nodes.lean:49`).

* `SpecV3N.proposition_fptasT_v3_endpoint` — the plan form (§11.2, tested in
  `scratch/specv3/PlanCheck.lean` as `PlanN.proposition_fptasT_v3_endpoint`, copied verbatim): one
  explicit hypothesis `H_runEndpointBoundT_v3`, the frozen E1 type at the same `d`, then the frozen
  E2 statement.  Discharged in `specv3Final.lean` by `(@SpecV3.runEndpointBoundT_v3 d)`.
* `SpecV3N.proposition_fptasT_v3_endpoint_proof` — the workflow-task form: the frozen E1 verbatim
  (quantified over `d`) as the first hypothesis, then the frozen E2 verbatim; its type is
  `type_of% @SpecV3.runEndpointBoundT_v3 → type_of% @proposition_fptasT_v3_endpoint` (checked by
  `example` in `scratch/specv3-proposition_fptasT_v3_endpoint/E2Check.lean`).

Source (statement review v1, P1: "This is the piece MS-A consumes"): the cost-layer form of
`proposition_fptasT_v3`, with the endpoint clause `ContactEndpointAt` at the exposed constants as an
additional hypothesis on the contact integrator and `RunEndpointBoundT` as an additional conclusion.

## Proof

1. `uadatConcl_iff` + `ua_to_da_T hd (hypm hd) hAH` give the body `UADATBody hd tab K C a CJ tabsF`.
2. `algorithmT_accuracy_v3` gives the constants `c` with `1 ≤ Kop`, `1 ≤ Kb`, `C ≤ Cg` and the
   accuracy clause for every quadruple of procedures meeting the V3 specs at `(a, CJ, ⌊C⌋₊)`.
3. Sizes: `run_size_polyT` on the patched procedures (`compressSpecT_patchCP`,
   `linOracleSpecT_patchLO`, `contactIntSpecT_patchCI`, with the noncomputable witnesses
   `I5.exists_compressSpecT`, `LOT.linOracleSpecT_linOracleMin`, `I4.exists_contactIntSpecT`), then
   `runPolyBoundT_patch` transports `RunPolyBoundT` back to the given procedures.
4. Endpoints: the hypothesis `H_runEndpointBoundT_v3` (E1) at the same body, specs and constants.

Hypotheses used: `ApproxHypT d hd` (the analytic hypothesis) and E1.  No other input.

## Reused (root, exact names)
`uadatConcl_iff` (AlgTBridge), `ua_to_da_T` (UADAT), `hypm` (ScaleHYPM), `algorithmT_accuracy_v3`,
`compressSpecT_patchCP`, `linOracleSpecT_patchLO`, `contactIntSpecT_patchCI`, `runPolyBoundT_patch`
(SpecV3Prop), `run_size_polyT` (AlgTCost), `I5.exists_compressSpecT` (IntegT5Nodes),
`I4.exists_contactIntSpecT` (IntegT4Nodes), `LOT.linOracleSpecT_linOracleMin` (LinOracleT).
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS

namespace SpecV3N

open CritFPTAS.SpecV3

section Plan

variable {d : ℕ}

/-- **E2 from E1 (plan form).**  Copied verbatim from `PlanN.proposition_fptasT_v3_endpoint`
(`scratch/specv3/PlanCheck.lean`).  The hypothesis is the frozen `SpecV3.runEndpointBoundT_v3` at
the same `d`. -/
theorem proposition_fptasT_v3_endpoint
    (H_runEndpointBoundT_v3 : ∀ (hd : 2 ≤ d) {r : ℕ} (tab : LocalTable d r) {K C a CJ : ℝ}
      (tabsF : TableCon d) (_hB : UADATBody hd tab K C a CJ tabsF) {compress : CompressProcT d}
      {linOracle : LinOracleProcT d} {contactInt : ContactIntProcT d}
      (_hcp : CompressSpecTAt hd a CJ ⌊C⌋₊ compress) (_hlo : LinOracleSpecCCP linOracle)
      (_hci : ContactIntSpecTAt hd tab a CJ ⌊C⌋₊ contactInt)
      (_hE : ContactEndpointAt a CJ ⌊C⌋₊ contactInt) (c : AlgConsts) (_hK : 1 ≤ c.Kop)
      (_hKb : 1 ≤ c.Kb) (_hCg : C ≤ (c.Cg : ℝ)),
      ∃ D : ℕ, RunEndpointBoundT c tabsF compress linOracle contactInt D)
    (hd : 2 ≤ d) (hAH : ApproxHypT d hd) :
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
  obtain ⟨r, tab, K, C, a, CJ, tabsF, hB⟩ :=
    (uadatConcl_iff hd).1 (ua_to_da_T hd (hypm hd) hAH : UADATConcl d hd)
  obtain ⟨c, hK, hKb, hCg, hacc⟩ := algorithmT_accuracy_v3 hd tab tabsF hB
  refine ⟨r, tab, tabsF, c, a, CJ, ⌊C⌋₊, hB.2.2.1, hB.2.2.2.1,
    fun cp lo ci dampP hcp hlo hci hE hD => ⟨hacc cp lo ci dampP hcp hlo hci hD, ?_,
      H_runEndpointBoundT_v3 hd tab tabsF hB hcp hlo hci hE c hK hKb hCg⟩⟩
  obtain ⟨cpF, hcpF⟩ := I5.exists_compressSpecT hd
  obtain ⟨ciF, hciF⟩ := I4.exists_contactIntSpecT hd tab
  have hloF := LOT.linOracleSpecT_linOracleMin (d := d)
  obtain ⟨D, hD'⟩ := run_size_polyT hd tab tabsF hB (compressSpecT_patchCP hd hcp hcpF)
    (linOracleSpecT_patchLO hlo hloF) (contactIntSpecT_patchCI (ciF := ciF) hd tab hci hciF) c hK
    hKb hCg
  exact ⟨D, runPolyBoundT_patch hd tab tabsF hB c hK hKb hcp hcpF hlo hloF hci hD'⟩

end Plan

/-- **E2 from E1 (workflow-task form).**  First hypothesis: the frozen `SpecV3.runEndpointBoundT_v3`
verbatim (`SpecV3Nodes.lean:49`, quantified over `d`); then the frozen
`proposition_fptasT_v3_endpoint` verbatim (`SpecV3Nodes.lean:86`). -/
theorem proposition_fptasT_v3_endpoint_proof
    (H_runEndpointBoundT_v3 : ∀ {d : ℕ} (hd : 2 ≤ d) {r : ℕ} (tab : LocalTable d r) {K C a CJ : ℝ}
      (tabsF : TableCon d) (_hB : UADATBody hd tab K C a CJ tabsF) {compress : CompressProcT d}
      {linOracle : LinOracleProcT d} {contactInt : ContactIntProcT d}
      (_hcp : CompressSpecTAt hd a CJ ⌊C⌋₊ compress) (_hlo : LinOracleSpecCCP linOracle)
      (_hci : ContactIntSpecTAt hd tab a CJ ⌊C⌋₊ contactInt)
      (_hE : ContactEndpointAt a CJ ⌊C⌋₊ contactInt) (c : AlgConsts) (_hK : 1 ≤ c.Kop)
      (_hKb : 1 ≤ c.Kb) (_hCg : C ≤ (c.Cg : ℝ)),
      ∃ D : ℕ, RunEndpointBoundT c tabsF compress linOracle contactInt D)
    {d : ℕ} (hd : 2 ≤ d) (hAH : ApproxHypT d hd) :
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
      ∃ D : ℕ, RunEndpointBoundT c tabsF compress linOracle contactInt D :=
  proposition_fptasT_v3_endpoint (d := d) (@H_runEndpointBoundT_v3 d) hd hAH

end SpecV3N

end CritFPTAS
