import CritFPTAS.RQ1Defs
import CritFPTAS.RQ1N_acc
import CritFPTAS.RQ1N_uadat
import CritFPTAS.RQ1N_m1
import CritFPTAS.RQ1N_m2
import CritFPTAS.specv3Final
import CritFPTAS.PropositionM2

/-!
# R-Q1 (obligation `rq1`): assembly (sorry-free)

Design, reuse list, DAG, node statements, frozen hashes: `formalization/reports/RQ1-design.md`.
Definitions (sorry-free): `RQ1Defs.lean`.  Node proofs: `RQ1N_acc.lean` (A1–A5), `RQ1N_uadat.lean`
(B1), `RQ1N_m1.lean` (C1–C4), `RQ1N_m2.lean` (C5).  **This file is the frozen skeleton
`RQ1Nodes.lean` verbatim (from `set_option linter.unusedSectionVars false` to the end), each node
`sorry` replaced by `exact RQ1N.<node> …`.**  It never imports `RQ1Nodes`.

## Why (A5 V4, PROBE2-SYNTHESIS §2.4, §4.2 M2-3)

"the clause `Fintype.card V ≤ n` must be added to `ApproxHyp`, `ApproxHypT`, `ReadoutHyp` **and
`UADATConcl`**. The chain ends at n = card V, so **the top-level statement (over graphs) is
unchanged**.  The M1/M2 producers only become easier."

## Approach (patching, as SPEC-V3 J1, as far as it goes)

A hypothesis cannot be patched the way SPEC-V3 patched procedures: every frozen consumer takes the
hypothesis `UADATBody` as a black box, and it demands the instances `P.S.card ≤ n < Fintype.card V` that the primed
hypothesis does not provide.  So the frozen chain is reused as follows:
* every lemma that does not mention the body or the hypothesis is reused unchanged (all of
  `AlgTRun`, the patch lemmas N2/N3/N4/N5/N6/N18 of SPEC-V3, `phiRead`, `k2_cutoff`, the witnesses);
* the theorems that **apply** the body or the hypothesis at an instance (eleven, nodes A1–A5, B1,
  C1–C5) are verbatim copies with the instance changed: the UA-DA-T consumers take the
  consumers' instance `UADATBodyV` (`n := Fintype.card V`), the producers thread the clause;
* the wrappers above them are re-assembled from the nodes (targets TA–TK), with the frozen
  statements verbatim except for the hypothesis.

## Targets (all conclusions verbatim those of the frozen theorems)

* M1/M2 producers: `AH.v_asm_atq`, `AH.m1_approxHypTq_paired`, `AH.approxHypTq_of_m2q`.
* v2 chain: `algorithmT_accuracyV`, `algorithmT_accuracy_of_conclq`, `fptasT_of_specsV`,
  `proposition_accuracy_of_approxHypTq` (`_lo`, `_compress`, **`_all`**), `proposition_accuracy_of_m1q`,
  `proposition_accuracy_of_m2q`.
* SPEC-V3 chain: `algorithmT_accuracy_v3V`, `fptasT_of_specs_v3V`, `proposition_accuracy_v3q`,
  `proposition_fptasT_v3q`, `proposition_accuracy_v3_precq`, `proposition_accuracy_v3_step8q`,
  `proposition_accuracy_v3_of_m1q`, `proposition_accuracy_v3_of_m2q`,
  `proposition_fptasT_v3_endpointq`, `proposition_fptasT_v3_prec_endpointq`.
* The bridge `approxHypTq_of_approxHypT` (T1) is in `RQ1Defs.lean`.

## Remaining hypotheses (P16 rule 6)

The analytic hypotheses are exactly the primed source inputs, each weaker than its frozen
counterpart (`RQ1Defs.lean` bridges): `ApproxHypTq`; `AH.I2Hypq`, `AH.V9Hypq`, `AH.V6CoefReadq`
(M1); `AH.V6ReadoutHypq` (M2).  The procedure hypotheses are those of the frozen theorems,
unchanged.  `HYPM` is discharged by the proved `hypm`.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS

open Finset
open scoped RealInnerProductSpace
open CriticalCounting.Ising.Cost (sizeQ)

/-! ## Nodes A1–A5: the consumers of the UA-DA-T body, at `n := Fintype.card V` -/

section ConsumersV

variable {d : ℕ}

set_option maxHeartbeats 1000000 in
/-- **A1 (node). Accuracy of the v2 estimator from the consumers' instance `UADATBodyV`**
(`proof/algorithm.md` §2, "**Proposition.** The approximation hypothesis implies a deterministic
FPTAS for \(Z\) at \(\lambda\) on the graphs of maximum degree at most \(\Delta\)"; accuracy
part).  The frozen `algorithmT_accuracy_raw` (`AlgTBridge.lean:166`) with `UADATBody` replaced by
`UADATBodyV`: its only use of the body (`AlgTBridge.lean:286`) is at `n := Fintype.card V` (set at `:189`).
Proof: verbatim copy, that one application changed. -/
theorem algorithmT_accuracy_rawV (hd : 2 ≤ d) {r : ℕ} (tab : LocalTable d r) {K C a CJ : ℝ}
    (tabsF : TableCon d) (hB : UADATBodyV hd tab K C a CJ tabsF) :
    ∃ c : AlgConsts, 1 ≤ c.Kop ∧ 1 ≤ c.Kb ∧ C ≤ (c.Cg : ℝ) ∧ ∀ (compress : CompressProcT d)
      (linOracle : LinOracleProcT d) (contactInt : ContactIntProcT d) (dampP : DampProcT d),
      CompressSpecT hd compress → LinOracleSpecT linOracle → ContactIntSpecT hd tab contactInt →
      DampSpecT dampP →
      ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
        (nbl : V → List V) (hnbl : ∀ v u, u ∈ nbl v ↔ G.Adj v u) (hnodup : ∀ v, (nbl v).Nodup)
        (hdeg : ∀ v, (nbl v).length ≤ d + 1) (order : List V), (∀ v, v ∈ order) → order.Nodup →
        ∀ ε : ℚ, 0 < ε → ε ≤ 1 →
        |((zEstQ (lamcQ d) nbl (zhatFamT c tabsF dampP compress linOracle contactInt G nbl hnbl
            hnodup hdeg ε) Finset.univ order : ℚ) : ℝ) / Z G (lamc d) Finset.univ - 1| ≤ ε := by
  exact RQ1N.algorithmT_accuracy_rawV hd tab tabsF hB

/-- **A2 (node). Polynomial step count and representation sizes from `UADATBodyV`** (the v2 size
bound `run_size_polyT`, `AlgTCost.lean:192`; `proof/algorithm.md` §2, "The time bound is polynomial
in \(n\) and \(1/\varepsilon\) for each fixed \(\Delta\)", representation-size part).  The frozen
statement with `UADATBody` replaced by `UADATBodyV`; the body is used once, at
`n := Fintype.card V` (`AlgTCost.lean:241`; set at `:224`).  Proof: verbatim copy. -/
theorem run_size_polyTV (hd : 2 ≤ d) {r : ℕ} (tab : LocalTable d r) {K C a CJ : ℝ}
    (tabsF : TableCon d) (hB : UADATBodyV hd tab K C a CJ tabsF) {compress : CompressProcT d}
    {linOracle : LinOracleProcT d} {contactInt : ContactIntProcT d}
    (hC : CompressSpecT hd compress) (hL : LinOracleSpecT linOracle)
    (hI : ContactIntSpecT hd tab contactInt) (c : AlgConsts) (hK : 1 ≤ c.Kop) (hKb : 1 ≤ c.Kb)
    (hCg : C ≤ (c.Cg : ℝ)) :
    ∃ D : ℕ, RunPolyBoundT c tabsF compress linOracle contactInt D := by
  exact RQ1N.run_size_polyTV hd tab tabsF hB hC hL hI c hK hKb hCg

namespace SpecV3

/-- **A3 (node). On the run, the patched procedures are the V3 procedures** (SPEC-V3 N7,
`SpecV3Prop.lean:231`; COMPUTABLE-SIMPLIFIED.md §3 Step 1, "Expose `(a, CJ, ⌊C⌋₊)` from
`UADATBody`"), from `UADATBodyV`; the body is used once, at `n := Fintype.card V`
(`SpecV3Prop.lean:266`; set at `:248`).  Proof: verbatim copy. -/
theorem fptasEstT_patch_eqV (hd : 2 ≤ d) {r : ℕ} (tab : LocalTable d r) {K C a CJ : ℝ}
    (tabsF : TableCon d) (hB : UADATBodyV hd tab K C a CJ tabsF) (c : AlgConsts) (hK : 1 ≤ c.Kop)
    (hKb : 1 ≤ c.Kb) {cp cpF : CompressProcT d} {lo loF : LinOracleProcT d}
    {ci ciF : ContactIntProcT d} {dampP : DampProcT d}
    (hcp : CompressSpecTAt hd a CJ ⌊C⌋₊ cp) (hcpF : CompressSpecT hd cpF)
    (hlo : LinOracleSpecCCP lo) (hloF : LinOracleSpecT loF)
    (hci : ContactIntSpecTAt hd tab a CJ ⌊C⌋₊ ci) (hD : DampSpecT dampP)
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (nbl : V → List V) (hnbl : ∀ v u, u ∈ nbl v ↔ G.Adj v u) (hnodup : ∀ v, (nbl v).Nodup)
    (hdeg : ∀ v, (nbl v).length ≤ d + 1) (order : List V) (ε : ℚ) (hε : 0 < ε) :
    fptasEstT c tabsF dampP (patchCP cp cpF a CJ ⌊C⌋₊) (patchLO lo loF)
        (patchCI ci ciF a CJ ⌊C⌋₊) G nbl hnbl hnodup hdeg order ε =
      fptasEstT c tabsF dampP cp lo ci G nbl hnbl hnodup hdeg order ε := by
  exact RQ1N.fptasEstT_patch_eqV hd tab tabsF hB c hK hKb hcp hcpF hlo hloF hci hD G nbl hnbl hnodup hdeg order ε hε

/-- **A4 (node). The polynomial bound of the patched run transfers to the V3 run** (SPEC-V3 N8,
`SpecV3Prop.lean:279`), from `UADATBodyV`; the body is used once, at `n := Fintype.card V`
(`SpecV3Prop.lean:301`; set at `:293`).  Proof: verbatim copy. -/
theorem runPolyBoundT_patchV (hd : 2 ≤ d) {r : ℕ} (tab : LocalTable d r) {K C a CJ : ℝ}
    (tabsF : TableCon d) (hB : UADATBodyV hd tab K C a CJ tabsF) (c : AlgConsts) (hK : 1 ≤ c.Kop)
    (hKb : 1 ≤ c.Kb) {cp cpF : CompressProcT d} {lo loF : LinOracleProcT d}
    {ci ciF : ContactIntProcT d}
    (hcp : CompressSpecTAt hd a CJ ⌊C⌋₊ cp) (hcpF : CompressSpecT hd cpF)
    (hlo : LinOracleSpecCCP lo) (hloF : LinOracleSpecT loF)
    (hci : ContactIntSpecTAt hd tab a CJ ⌊C⌋₊ ci) {D : ℕ}
    (h : RunPolyBoundT c tabsF (patchCP cp cpF a CJ ⌊C⌋₊) (patchLO lo loF)
      (patchCI ci ciF a CJ ⌊C⌋₊) D) :
    RunPolyBoundT c tabsF cp lo ci D := by
  exact RQ1N.runPolyBoundT_patchV hd tab tabsF hB c hK hKb hcp hcpF hlo hloF hci h

/-- **A5 (node). The endpoint bound on the V3 run** (SPEC-V3 E1,
`specv3N_runEndpointBoundT_v3.lean:68`; COMPUTABLE-SIMPLIFIED.md §1.2 status table: "on the run,
`c(o) ≤ poly` (via `a5_term_decomp`, `Σ|σ| ≤ C₁(ρ+1)`, and CIT-N endpoints) [SKETCH], cost
layer"), from `UADATBodyV`; the body is used once, at `n := Fintype.card V` (`:114`; set at `:104`).  May assume
A2, A4.  Proof: verbatim copy. -/
theorem runEndpointBoundT_v3V (hd : 2 ≤ d) {r : ℕ} (tab : LocalTable d r) {K C a CJ : ℝ}
    (tabsF : TableCon d) (hB : UADATBodyV hd tab K C a CJ tabsF) {compress : CompressProcT d}
    {linOracle : LinOracleProcT d} {contactInt : ContactIntProcT d}
    (hcp : CompressSpecTAt hd a CJ ⌊C⌋₊ compress) (hlo : LinOracleSpecCCP linOracle)
    (hci : ContactIntSpecTAt hd tab a CJ ⌊C⌋₊ contactInt)
    (hE : ContactEndpointAt a CJ ⌊C⌋₊ contactInt) (c : AlgConsts) (hK : 1 ≤ c.Kop)
    (hKb : 1 ≤ c.Kb) (hCg : C ≤ (c.Cg : ℝ)) :
    ∃ D : ℕ, RunEndpointBoundT c tabsF compress linOracle contactInt D := by
  exact RQ1N.runEndpointBoundT_v3V hd tab tabsF hB hcp hlo hci hE c hK hKb hCg

end SpecV3

end ConsumersV

/-! ## Node B1: UA-DA-T from the primed hypothesis -/

/-- **B1 (node). UA-DA-T from the primed approximation hypothesis** (`proof/algorithm.md` §3, "Set a
cutoff \(H_0=C\log((2n+2)/s)\) … Shrinking the accuracy parameter of the hypothesis by a factor
\(e^{-O(H_0)}\) gives gauge \(e^{O(L)}\) and error at most \(s\) for \(DA\)"):
`ua_to_da_T_assembled` (`UADATAssemble.lean:114`) with `ApproxHypT` replaced by `ApproxHypTq` and
the clause `Fintype.card V ≤ n` added to the conclusion, which is therefore `UADATConclq`
(`ua_to_da_Tq_concl`).  The hypothesis is applied only at the conclusion's own `n`
(`UADATAssemble.lean:191`), where the clause is available.  Proof: verbatim copy. -/
theorem ua_to_da_Tq {d : ℕ} (hd : 2 ≤ d) (hHYPM : HYPM d hd) (hAH : ApproxHypTq d hd) :
    ∃ (r : ℕ) (tab : LocalTable d r) (K C a CJ : ℝ)
      (tabs : ∀ {V : Type} [Fintype V] [DecidableEq V],
        DirectedProblem V d → (V → ℚ) → ℕ → ℝ → ℕ → PublicTable V d),
      1 ≤ K ∧ 0 ≤ C ∧ 0 < a ∧ 0 ≤ CJ ∧
      (∀ (V : Type) [DecidableEq V] (P : DirectedProblem V d),
        MomentBound (P.toTree hd) K (P.tableFactor tab)) ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (Dp : V → ℚ)
        (n : ℕ) (s : ℝ), 0 < s → s < 1 / 2 → P.S.card ≤ n → Fintype.card V ≤ n →
        P.DampSandwich (fun v => (Dp v : ℝ)) n →
        (∀ t, TableResA C a CJ n s (tabs P Dp n s t)) ∧
        ∃ av vv : Fn d, av 0 (hroot d) = 1 ∧
          InGaugeLA P (tabs P Dp n s) (gaugeExp C n s) av ∧
          InGaugeLA P (tabs P Dp n s) (gaugeExp C n s) vv ∧
          LevelApprox (P.toTree hd) (P.tableFactor tab) av vv s := by
  exact RQ1N.ua_to_da_Tq hd hHYPM hAH


/-- `ua_to_da_Tq` concludes `UADATConclq` (its conclusion is `UADATConclq`, unfolded). -/
theorem ua_to_da_Tq_concl {d : ℕ} (hd : 2 ≤ d) (hHYPM : HYPM d hd) (hAH : ApproxHypTq d hd) :
    UADATConclq d hd :=
  ua_to_da_Tq hd hHYPM hAH

end CritFPTAS

namespace CritFPTAS.AH

open Finset

/-! ## Nodes C1–C5: the M1/M2 producers, primed -/

/-- **C1 (node). A1 `approxHypT_of_family`, primed** (`proof/readout.md:133–135`, "Thus the
approximation hypothesis follows from (V8) and (B25)"; target `proof/algorithm.md:35`):
`approxHypT_of_family` (`AHAssembly.lean:167`) with the clause `Fintype.card V ≤ n` in both family
clauses and `ApproxHypTq` as conclusion.  Proof: verbatim copy. -/
theorem approxHypTq_of_family (d : ℕ) (hd : 2 ≤ d)
    (h : ∃ rb₀ : ℕ, ∀ rb : ℕ, rb₀ ≤ rb → ∃ bexp₀ : ℕ, ∀ bexp : ℕ, bexp₀ ≤ bexp →
      ∃ (C₀ a CJ : ℝ) (tab : ∀ {V : Type} [Fintype V] [DecidableEq V],
          DirectedProblem V d → (V → ℚ) → ℕ → ℕ → ℝ → PublicTable V d),
        0 ≤ C₀ ∧ 0 < a ∧ 0 ≤ CJ ∧
        (∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (Dp : V → ℚ)
          (n t : ℕ) (s : ℝ), 0 < s → s < 1 / 2 → P.S.card ≤ n → Fintype.card V ≤ n →
          P.DampSandwich (fun v => (Dp v : ℝ)) n →
          TabRes C₀ a CJ n s (tab P Dp n t s)) ∧
        ∀ D₀ : ℝ, ∃ C₁ : ℝ, 0 ≤ C₁ ∧
          ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (Dp : V → ℚ)
            (n t : ℕ) (s : ℝ), 0 < s → s < 1 / 2 → P.S.card ≤ n → Fintype.card V ≤ n →
            P.DampSandwich (fun v => (Dp v : ℝ)) n →
            ∃ (ι : Type) (_ : Fintype ι) (γ : ι → ℝ) (F : ι → Fn d),
              (∑ i, |γ i| ≤ gaugeExp C₀ n s) ∧
              (P.toTree hd).levelNormSq (fun tt w =>
                  (P.toTree hd).exactA (P.dampStep (fun v => (Dp v : ℝ)) rb bexp) tt w -
                    ∑ i, γ i * F i tt w) t ≤ (s / 2) ^ 2 ∧
              ∀ i, ∃ f : Fn d, InGaugeT P (tab P Dp n t s) (gaugeExp C₁ n s) f ∧
                (P.toTree hd).levelNormSq (fun tt w => f tt w - F i tt w) t ≤
                  Real.exp (-D₀ * scaleL n s) ^ 2) :
    ApproxHypTq d hd := by
  exact RQ1N.approxHypTq_of_family d hd h

/-- **C2 (node). The S5 assembly at one window, primed** (`readout.md:133–135`; APPROXHYP design
§1.2 S5): `approxHypT_of_v8At` (`AHM1.lean:146`) from `V8StmtAtq` and `CoefReadq` to
`ApproxHypTq`.  May assume C1.  Proof: verbatim copy. -/
theorem approxHypTq_of_v8Atq (d : ℕ) (hd : 2 ≤ d) {m : ℕ} (Qd : Quadrature d m) (R : ℕ)
    (hV8 : V8StmtAtq d hd Qd R) (hCR : CoefReadq d hd Qd R) : ApproxHypTq d hd := by
  exact RQ1N.approxHypTq_of_v8Atq d hd Qd R hV8 hCR

open Classical in
/-- **C3 (node). V-ASM step 1, the mask, primed** (`pivots.md:113`; V4 F2: "from (V9), at every
larger damping, the mask threshold `T = C_T L` … gives `‖(1 − M_T) UA‖_{L²(μ_t)} ≤ s/4`"):
`mask_step` (`AHVasm.lean:158`) with the clause in the (V9) body and in the conclusion.  Proof:
verbatim copy. -/
theorem mask_stepq {d : ℕ} (hd : 2 ≤ d) (hV9 : ∃ (c C : ℝ) (rb bexp : ℕ), 0 < c ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (Dp : V → ℚ) (n : ℕ),
      P.S.card ≤ n → Fintype.card V ≤ n → P.DampSandwich (fun v => (Dp v : ℝ)) n → ∀ t : ℕ,
        ∑ w : Word d t, (if P.live w then mass d t *
            ((P.toTree hd).exactA (P.dampStep (fun v => (Dp v : ℝ)) rb bexp) t w) ^ 2 *
              Real.exp (c * biasCharge P t w) else 0) ≤ (2 * (n : ℝ) + 2) ^ C) :
    ∃ (rb₀ bexp₀ : ℕ) (CT : ℝ), 0 ≤ CT ∧ ∀ rb bexp : ℕ, rb₀ ≤ rb → bexp₀ ≤ bexp →
      ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (Dp : V → ℚ)
        (n t : ℕ) (s : ℝ), 0 < s → s < 1 / 2 → P.S.card ≤ n → Fintype.card V ≤ n →
        P.DampSandwich (fun v => (Dp v : ℝ)) n →
        (P.toTree hd).levelNormSq (fun tt w => (1 - maskV P n (CT * scaleL n s) tt w) *
          (P.toTree hd).exactA (P.dampStep (fun v => (Dp v : ℝ)) rb bexp) tt w) t ≤
          (s / 4) ^ 2 := by
  exact RQ1N.mask_stepq hd hV9

open MvPolynomial in
/-- **C4 (node). V-ASM (V8T), primed** (`pivots.md:115–123`; "(V8) is FORMAL-COND on (I2), (V6),
(V9)"): `v_asm_core` (`AHM1Asm.lean:531`) with the clause in the (I2), mask and (V6) hypotheses
and in the conclusion.  Proof: verbatim copy. -/
theorem v_asm_coreq (d : ℕ) (hd : 2 ≤ d) {m : ℕ} (Qd : Quadrature d m) (c C₂ : ℝ) (rb2 bexp2 : ℕ)
    (hc : 0 < c)
    (hI : ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (Dp : V → ℚ) (n : ℕ),
      P.S.card ≤ n → Fintype.card V ≤ n → P.DampSandwich (fun v => (Dp v : ℝ)) n → ∀ t : ℕ,
        (∀ x y : ℂ, x ∈ InterpLog.tube c → ‖y‖ ≤ c →
          augLiveSum P Qd (fun t w ρ =>
              ‖evalC2 x y (Hpoly P Qd (fun v => (Dp v : ℝ)) rb2 bexp2 t w ρ)‖ ^ 2) t ≤
            ((2 * (n : ℝ) + 2) ^ C₂) ^ 2) ∧
        (∀ y : ℂ, ‖y‖ ≤ 1 + c →
          augLiveSum P Qd (fun t w ρ =>
              ‖evalC2 1 y (Hpoly P Qd (fun v => (Dp v : ℝ)) rb2 bexp2 t w ρ)‖ ^ 2) t ≤
            ((2 * (n : ℝ) + 2) ^ C₂) ^ 2))
    (rbm bexpm : ℕ) (CT : ℝ) (hCT : 0 ≤ CT)
    (hmask : ∀ rb bexp : ℕ, rbm ≤ rb → bexpm ≤ bexp →
      ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (Dp : V → ℚ)
        (n t : ℕ) (s : ℝ), 0 < s → s < 1 / 2 → P.S.card ≤ n → Fintype.card V ≤ n →
        P.DampSandwich (fun v => (Dp v : ℝ)) n →
        (P.toTree hd).levelNormSq (fun tt w => (1 - maskV P n (CT * scaleL n s) tt w) *
          (P.toTree hd).exactA (P.dampStep (fun v => (Dp v : ℝ)) rb bexp) tt w) t ≤
          (s / 4) ^ 2)
    (cZ CZ : ℝ) (hcZ : 0 < cZ) (R : ℕ) (τ Cδ CΦ : ℝ) (rf : ℕ) (hτ : 0 < τ)
    (h6 : ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (Dp : V → ℚ) (n : ℕ),
      P.S.card ≤ n → Fintype.card V ≤ n → P.DampSandwich (fun v => (Dp v : ℝ)) n →
      ∃ Φ Z : AugFn d m, (∀ t w ρ, 0 ≤ Φ t w ρ ∧ 0 ≤ Z t w ρ) ∧
        (∀ t : ℕ, augLiveSum P Qd (fun t w ρ => Φ t w ρ ^ 16) t ≤ (2 * (n : ℝ) + 2) ^ CΦ) ∧
        (∀ t : ℕ, augLiveSum P Qd (fun t w ρ => Real.exp (cZ * Z t w ρ)) t ≤
          (2 * (n : ℝ) + 2) ^ CZ) ∧
        ∀ (t : ℕ) (w : Word d t) (ρ : Fin t → Fin m), P.live w →
          ∀ ζ x y : ℂ, (∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 ∧ ‖ζ - (r : ℂ)‖ < τ) → ‖x‖ < τ → ‖y‖ < τ →
            ‖evalC3 ζ x y (Cpoly P Qd R t w ρ)‖ ≤
              Φ t w ρ * Real.exp (cZ / 4 * (Z t w ρ + biasCharge P t w) +
                Cδ * (1 + P.dampCharge (fun v => (Dp v : ℝ)) rf t w))) :
    ∃ rb₀ : ℕ, ∀ rb : ℕ, rb₀ ≤ rb → ∃ bexp₀ : ℕ, ∀ bexp : ℕ, bexp₀ ≤ bexp →
      ∃ (CT Cd Cγ : ℝ), 0 ≤ CT ∧ 0 ≤ Cd ∧ 0 ≤ Cγ ∧
        ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (Dp : V → ℚ)
          (n t : ℕ) (s : ℝ), 0 < s → s < 1 / 2 → P.S.card ≤ n → Fintype.card V ≤ n →
          P.DampSandwich (fun v => (Dp v : ℝ)) n →
          ∃ γ : ℕ × ℕ × ℕ → ℝ,
            (∑ α ∈ vaDegBox ⌊Cd * scaleL n s⌋₊, |γ α| ≤ gaugeExp Cγ n s) ∧
            (P.toTree hd).levelNormSq (fun tt w =>
                (P.toTree hd).exactA (P.dampStep (fun v => (Dp v : ℝ)) rb bexp) tt w -
                  ∑ α ∈ vaDegBox ⌊Cd * scaleL n s⌋₊,
                    γ α * (maskV P n (CT * scaleL n s) tt w * cstar d *
                      P.dampU (fun v => (Dp v : ℝ)) rb bexp tt w *
                      condAvg Qd (fun t w ρ => AddMonoidAlgebra.coeff (Cpoly P Qd R t w ρ) (monoIdx α)) tt w)) t
              ≤ s ^ 2 := by
  exact RQ1N.v_asm_coreq d hd Qd c C₂ rb2 bexp2 hc hI rbm bexpm CT hCT hmask cZ CZ hcZ R τ Cδ CΦ rf hτ h6

/-- **C5 (node). M2: the readout gives `CoefRead`, primed** (`readout.md:135`, "Thus the
approximation hypothesis follows from (V8) and (B25)"; `combination.md:120–126`):
`coefRead_of_readout` (`ahm2bFinal.lean:614`) from `ReadoutHypq` to `CoefReadq`; `phiRead` and
`k2_cutoff` are reused unchanged.  Proof: verbatim copy. -/
theorem coefReadq_of_readoutq (d : ℕ) (hd : 2 ≤ d) {m : ℕ} (Qd : Quadrature d m) (R : ℕ)
    (h : ReadoutHypq d hd Qd R) : CoefReadq d hd Qd R := by
  exact RQ1N.coefReadq_of_readoutq d hd Qd R h

/-! ## Targets TA–TC: M1 and M2 in primed form -/

/-- **TA. V-ASM, primed** (`AHV8.v_asm_at`, `AHV8.lean:187`; `pivots.md:115–123`: "Given (I2),
(V9) and the rate `cZ > 0` and constant `CZ` of the charge `Z`, there is a `δ > 0` … such that (V6)
at `δ` with **any** window `R` gives (V8) at that same window `R`"), from the primed (I2), (V9),
(V6).  From C3, C4 (the frozen proof of `v_asm_at`, re-routed). -/
theorem v_asm_atq (d : ℕ) (hd : 2 ≤ d) {m : ℕ} (Qd : Quadrature d m) (hI2 : I2Hypq d Qd)
    (hV9 : V9Hypq d hd) (cZ CZ : ℝ) (hcZ : 0 < cZ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ R : ℕ, V6Atq d Qd cZ CZ δ R → V8StmtAtq d hd Qd R := by
  refine ⟨cZ / 4, by positivity, fun R hR => ?_⟩
  obtain ⟨c, C, rb2, bexp2, hc, hI⟩ := hI2
  obtain ⟨rbm, bexpm, CT, hCT, hmask⟩ := mask_stepq hd hV9
  obtain ⟨τ, Cδ, CΦ, rf, hτ, h6⟩ := hR
  exact v_asm_coreq d hd Qd c C rb2 bexp2 hc hI rbm bexpm CT hCT hmask cZ CZ hcZ R τ Cδ CΦ rf hτ h6

/-- **TB (target). M1, exact source form, primed** (`m1_approxHypT_paired`, `AHM1.lean:283`; the M1
ledger statement): `ApproxHypTq` from the primed (I2), (V9) and the paired primed (V6) +
`CoefRead`.  From TA, C2. -/
theorem m1_approxHypTq_paired (d : ℕ) (hd : 2 ≤ d) {m : ℕ} (Qd : Quadrature d m)
    (hI2 : I2Hypq d Qd) (hV9 : V9Hypq d hd) (hV6R : V6CoefReadq d hd Qd) : ApproxHypTq d hd := by
  obtain ⟨cZ, CZ, hcZ, h⟩ := hV6R
  obtain ⟨δ, hδ, hasm⟩ := v_asm_atq d hd Qd hI2 hV9 cZ CZ hcZ
  obtain ⟨R, hR6, hRC⟩ := h δ hδ
  exact approxHypTq_of_v8Atq d hd Qd R (hasm R hR6) hRC

/-- **TC (target). Composition of M2 with M1, primed** (`approxHypT_of_m2`, `ahm2bFinal.lean:768`):
the primed (I2), (V9) and the paired primed (V6) + readout hypothesis give `ApproxHypTq`.  From TB,
C5. -/
theorem approxHypTq_of_m2q (d : ℕ) (hd : 2 ≤ d) {m : ℕ} (Qd : Quadrature d m)
    (hI2 : I2Hypq d Qd) (hV9 : V9Hypq d hd) (hV6R : V6ReadoutHypq d hd Qd) : ApproxHypTq d hd := by
  obtain ⟨cZ, CZ, hcZ, h⟩ := hV6R
  refine m1_approxHypTq_paired d hd Qd hI2 hV9 ⟨cZ, CZ, hcZ, fun δ hδ => ?_⟩
  obtain ⟨R, hR6, hRR⟩ := h δ hδ
  exact ⟨R, hR6, coefReadq_of_readoutq d hd Qd R hRR⟩

end CritFPTAS.AH

namespace CritFPTAS

open Finset

/-! ## Targets TD–TF: the accuracy chain from `UADATBodyV` -/

section TargetsV

variable {d : ℕ}

/-- **TD. Accuracy of the v2 estimator from `UADATBodyV`** (`algorithmT_accuracy`, `AlgTBridge.lean:345`, with `UADATBody` → `UADATBodyV`; algorithm.md §2 Proposition, accuracy part). From A1. -/
theorem algorithmT_accuracyV (hd : 2 ≤ d) {r : ℕ} (tab : LocalTable d r) {K C a CJ : ℝ}
    (tabsF : TableCon d) (hB : UADATBodyV hd tab K C a CJ tabsF) :
    ∃ c : AlgConsts, 1 ≤ c.Kop ∧ 1 ≤ c.Kb ∧ C ≤ (c.Cg : ℝ) ∧ ∀ (compress : CompressProcT d)
      (linOracle : LinOracleProcT d) (contactInt : ContactIntProcT d) (dampP : DampProcT d),
      CompressSpecT hd compress → LinOracleSpecT linOracle → ContactIntSpecT hd tab contactInt →
      DampSpecT dampP →
      ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
        (nbl : V → List V) (hnbl : ∀ v u, u ∈ nbl v ↔ G.Adj v u) (hnodup : ∀ v, (nbl v).Nodup)
        (hdeg : ∀ v, (nbl v).length ≤ d + 1) (order : List V), (∀ v, v ∈ order) → order.Nodup →
        ∀ ε : ℚ, 0 < ε → ε ≤ 1 →
        |((fptasEstT c tabsF dampP compress linOracle contactInt G nbl hnbl hnodup hdeg order ε :
            ℚ) : ℝ) / Z G (lamc d) Finset.univ - 1| ≤ ε := by
  obtain ⟨c, hc1, hc2, hc3, hc⟩ := algorithmT_accuracy_rawV hd tab tabsF hB
  refine ⟨c, hc1, hc2, hc3, ?_⟩
  intro compress linOracle contactInt dampP hC hL hI hD V _ _ G _ nbl hnbl hnodup hdeg order hord
    hnd ε hε hε1
  have h0 := epsRound_pos hε
  have h1 := epsRound_le hε
  have h := hc compress linOracle contactInt dampP hC hL hI hD G nbl hnbl hnodup hdeg order hord
    hnd (epsRound ε) h0 (h1.trans hε1)
  have h1' : ((epsRound ε : ℚ) : ℝ) ≤ (ε : ℝ) := by exact_mod_cast h1
  exact h.trans h1'

/-- **TE. Accuracy from `UADATConclq`** (`algorithmT_accuracy_of_concl`, `AlgTBridge.lean:369`, primed). From TD and `uadatBodyV_of_uadatBodyq`. -/
theorem algorithmT_accuracy_of_conclq (hd : 2 ≤ d) (h : UADATConclq d hd) :
    ∃ (r : ℕ) (tab : LocalTable d r) (tabsF : TableCon d) (c : AlgConsts),
      ∀ (compress : CompressProcT d) (linOracle : LinOracleProcT d)
        (contactInt : ContactIntProcT d) (dampP : DampProcT d),
      CompressSpecT hd compress → LinOracleSpecT linOracle → ContactIntSpecT hd tab contactInt →
      DampSpecT dampP →
      ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
        (nbl : V → List V) (hnbl : ∀ v u, u ∈ nbl v ↔ G.Adj v u) (hnodup : ∀ v, (nbl v).Nodup)
        (hdeg : ∀ v, (nbl v).length ≤ d + 1) (order : List V), (∀ v, v ∈ order) → order.Nodup →
        ∀ ε : ℚ, 0 < ε → ε ≤ 1 →
        |((fptasEstT c tabsF dampP compress linOracle contactInt G nbl hnbl hnodup hdeg order ε :
            ℚ) : ℝ) / Z G (lamc d) Finset.univ - 1| ≤ ε := by
  obtain ⟨r, tab, K, C, a, CJ, tabsF, hB⟩ := (uadatConclq_iff hd).1 h
  obtain ⟨c, -, -, -, hc⟩ := algorithmT_accuracyV hd tab tabsF (uadatBodyV_of_uadatBodyq hB)
  exact ⟨r, tab, tabsF, c, hc⟩

/-- **TF. Conditional FPTAS statement for the v2 procedure layer from `UADATBodyV`** (`fptasT_of_specs`, `AlgTCost.lean:291`; accuracy and `RunPolyBoundT`). From TD, A2. -/
theorem fptasT_of_specsV (hd : 2 ≤ d) {r : ℕ} (tab : LocalTable d r) {K C a CJ : ℝ}
    (tabsF : TableCon d) (hB : UADATBodyV hd tab K C a CJ tabsF) :
    ∃ c : AlgConsts, ∀ (compress : CompressProcT d) (linOracle : LinOracleProcT d)
      (contactInt : ContactIntProcT d) (dampP : DampProcT d),
      CompressSpecT hd compress → LinOracleSpecT linOracle → ContactIntSpecT hd tab contactInt →
      DampSpecT dampP →
      (∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
        (nbl : V → List V) (hnbl : ∀ v u, u ∈ nbl v ↔ G.Adj v u) (hnodup : ∀ v, (nbl v).Nodup)
        (hdeg : ∀ v, (nbl v).length ≤ d + 1) (order : List V), (∀ v, v ∈ order) → order.Nodup →
        ∀ ε : ℚ, 0 < ε → ε ≤ 1 →
        |((fptasEstT c tabsF dampP compress linOracle contactInt G nbl hnbl hnodup hdeg order ε :
            ℚ) : ℝ) / Z G (lamc d) Finset.univ - 1| ≤ ε) ∧
      ∃ D : ℕ, RunPolyBoundT c tabsF compress linOracle contactInt D := by
  obtain ⟨c, hK, hKb, hCg, hacc⟩ := algorithmT_accuracyV hd tab tabsF hB
  refine ⟨c, fun compress linOracle contactInt dampP hC hL hI hD => ⟨?_, ?_⟩⟩
  · exact hacc compress linOracle contactInt dampP hC hL hI hD
  · exact run_size_polyTV hd tab tabsF hB hC hL hI c hK hKb hCg

end TargetsV

/-! ## Targets TG–TI: the Proposition from `ApproxHypTq` and from the primed M1/M2 inputs -/

/-- **TG. algorithm.md §2 Proposition — accuracy part, conditional form, primed** (`proposition_accuracy_of_approxHypT`, `Proposition.lean:54`, with `ApproxHypTq`): "The approximation hypothesis implies a deterministic FPTAS for \(Z\) at \(\lambda\) on the graphs of maximum degree at most \(\Delta\)". From B1, `hypm`, TE. The conclusion is verbatim that of the frozen theorem. -/
theorem proposition_accuracy_of_approxHypTq {d : ℕ} (hd : 2 ≤ d) (hAH : ApproxHypTq d hd) :
    ∃ (r : ℕ) (tab : LocalTable d r) (tabsF : TableCon d) (c : AlgConsts),
      ∀ (compress : CompressProcT d) (linOracle : LinOracleProcT d)
        (contactInt : ContactIntProcT d) (dampP : DampProcT d),
      CompressSpecT hd compress → LinOracleSpecT linOracle → ContactIntSpecT hd tab contactInt →
      DampSpecT dampP →
      ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
        (nbl : V → List V) (hnbl : ∀ v u, u ∈ nbl v ↔ G.Adj v u) (hnodup : ∀ v, (nbl v).Nodup)
        (hdeg : ∀ v, (nbl v).length ≤ d + 1) (order : List V), (∀ v, v ∈ order) → order.Nodup →
        ∀ ε : ℚ, 0 < ε → ε ≤ 1 →
        |((fptasEstT c tabsF dampP compress linOracle contactInt G nbl hnbl hnodup hdeg order ε :
            ℚ) : ℝ) / Z G (lamc d) Finset.univ - 1| ≤ ε :=
  algorithmT_accuracy_of_conclq hd (ua_to_da_Tq hd (hypm hd) hAH)

/-- **TH1. The Proposition with the damping and linear-oracle specifications discharged, primed** (`proposition_accuracy_of_approxHypT_lo`, `PropositionLO.lean:31`). From TG. -/
theorem proposition_accuracy_of_approxHypTq_lo {d : ℕ} (hd : 2 ≤ d) (hAH : ApproxHypTq d hd) :
    ∃ (r : ℕ) (tab : LocalTable d r) (tabsF : TableCon d) (c : AlgConsts),
      ∀ (compress : CompressProcT d) (contactInt : ContactIntProcT d),
      CompressSpecT hd compress → ContactIntSpecT hd tab contactInt →
      ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
        (nbl : V → List V) (hnbl : ∀ v u, u ∈ nbl v ↔ G.Adj v u) (hnodup : ∀ v, (nbl v).Nodup)
        (hdeg : ∀ v, (nbl v).length ≤ d + 1) (order : List V), (∀ v, v ∈ order) → order.Nodup →
        ∀ ε : ℚ, 0 < ε → ε ≤ 1 →
        |((fptasEstT c tabsF (dampRound (d := d)) compress (LOT.linOracleMin (d := d)) contactInt
            G nbl hnbl hnodup hdeg order ε : ℚ) : ℝ) / Z G (lamc d) Finset.univ - 1| ≤ ε := by
  obtain ⟨r, tab, tabsF, c, h⟩ := proposition_accuracy_of_approxHypTq hd hAH
  exact ⟨r, tab, tabsF, c, fun compress contactInt hC hCI =>
    h compress LOT.linOracleMin contactInt dampRound hC LOT.linOracleSpecT_linOracleMin hCI
      (dampSpecT_dampRound hd)⟩

/-- **TH2. The Proposition with three of the four specifications discharged, primed** (`proposition_accuracy_of_approxHypT_compress`, `PropositionCI.lean:27`). From TH1, `I4.exists_contactIntSpecT`. -/
theorem proposition_accuracy_of_approxHypTq_compress {d : ℕ} (hd : 2 ≤ d) (hAH : ApproxHypTq d hd) :
    ∃ (r : ℕ) (tab : LocalTable d r) (tabsF : TableCon d) (c : AlgConsts)
      (contactInt : ContactIntProcT d),
      ∀ (compress : CompressProcT d), CompressSpecT hd compress →
      ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
        (nbl : V → List V) (hnbl : ∀ v u, u ∈ nbl v ↔ G.Adj v u) (hnodup : ∀ v, (nbl v).Nodup)
        (hdeg : ∀ v, (nbl v).length ≤ d + 1) (order : List V), (∀ v, v ∈ order) → order.Nodup →
        ∀ ε : ℚ, 0 < ε → ε ≤ 1 →
        |((fptasEstT c tabsF (dampRound (d := d)) compress (LOT.linOracleMin (d := d)) contactInt
            G nbl hnbl hnodup hdeg order ε : ℚ) : ℝ) / Z G (lamc d) Finset.univ - 1| ≤ ε := by
  obtain ⟨r, tab, tabsF, c, h⟩ := proposition_accuracy_of_approxHypTq_lo hd hAH
  obtain ⟨ci, hci⟩ := I4.exists_contactIntSpecT hd tab
  exact ⟨r, tab, tabsF, c, ci, fun compress hC => h compress ci hC hci⟩

/-- **TH3 (target). The Proposition with all four procedure specifications discharged, from `ApproxHypTq`** (`proposition_accuracy_of_approxHypT_all`, `PropositionAll.lean:37`): the only remaining hypothesis is the primed approximation hypothesis `ApproxHypTq`, and the conclusion is verbatim that of `proposition_accuracy_of_approxHypT_all` (checked in `RQ1-design.md` §5 by `Expr` equality). From TH2, `I5.exists_compressSpecT`. -/
theorem proposition_accuracy_of_approxHypTq_all {d : ℕ} (hd : 2 ≤ d) (hAH : ApproxHypTq d hd) :
    ∃ (r : ℕ) (tab : LocalTable d r) (tabsF : TableCon d) (c : AlgConsts)
      (contactInt : ContactIntProcT d) (compress : CompressProcT d),
      ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
        (nbl : V → List V) (hnbl : ∀ v u, u ∈ nbl v ↔ G.Adj v u) (hnodup : ∀ v, (nbl v).Nodup)
        (hdeg : ∀ v, (nbl v).length ≤ d + 1) (order : List V), (∀ v, v ∈ order) → order.Nodup →
        ∀ ε : ℚ, 0 < ε → ε ≤ 1 →
        |((fptasEstT c tabsF (dampRound (d := d)) compress (LOT.linOracleMin (d := d)) contactInt
            G nbl hnbl hnodup hdeg order ε : ℚ) : ℝ) / Z G (lamc d) Finset.univ - 1| ≤ ε := by
  obtain ⟨r, tab, tabsF, c, ci, h⟩ := proposition_accuracy_of_approxHypTq_compress hd hAH
  obtain ⟨cmp, hcmp⟩ := I5.exists_compressSpecT hd
  exact ⟨r, tab, tabsF, c, ci, cmp, h cmp hcmp⟩

/-- **TI1 (target). Accuracy from the three named analytic inputs of M1, primed** (`proposition_accuracy_of_m1`, `PropositionM1.lean:34`): (I2), (V9), (V6)+`CoefRead`, each with the clause `Fintype.card V ≤ n`. From TH3, `AH.m1_approxHypTq_paired`. -/
theorem proposition_accuracy_of_m1q {d : ℕ} (hd : 2 ≤ d) {m : ℕ} (Qd : AH.Quadrature d m)
    (hI2 : AH.I2Hypq d Qd) (hV9 : AH.V9Hypq d hd) (hV6R : AH.V6CoefReadq d hd Qd) :
    ∃ (r : ℕ) (tab : LocalTable d r) (tabsF : TableCon d) (c : AlgConsts)
      (contactInt : ContactIntProcT d) (compress : CompressProcT d),
      ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
        (nbl : V → List V) (hnbl : ∀ v u, u ∈ nbl v ↔ G.Adj v u) (hnodup : ∀ v, (nbl v).Nodup)
        (hdeg : ∀ v, (nbl v).length ≤ d + 1) (order : List V), (∀ v, v ∈ order) → order.Nodup →
        ∀ ε : ℚ, 0 < ε → ε ≤ 1 →
        |((fptasEstT c tabsF (dampRound (d := d)) compress (LOT.linOracleMin (d := d)) contactInt
            G nbl hnbl hnodup hdeg order ε : ℚ) : ℝ) / Z G (lamc d) Finset.univ - 1| ≤ ε :=
  proposition_accuracy_of_approxHypTq_all hd (AH.m1_approxHypTq_paired d hd Qd hI2 hV9 hV6R)

/-- **TI2 (target). Accuracy from (I2), (V9) and (V6) + the readout hypothesis of M2, primed** (`proposition_accuracy_of_m2`, `PropositionM2.lean:28`). From TH3, `AH.approxHypTq_of_m2q`. -/
theorem proposition_accuracy_of_m2q {d : ℕ} (hd : 2 ≤ d) {m : ℕ} (Qd : AH.Quadrature d m)
    (hI2 : AH.I2Hypq d Qd) (hV9 : AH.V9Hypq d hd) (hV6R : AH.V6ReadoutHypq d hd Qd) :
    ∃ (r : ℕ) (tab : LocalTable d r) (tabsF : TableCon d) (c : AlgConsts)
      (contactInt : ContactIntProcT d) (compress : CompressProcT d),
      ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
        (nbl : V → List V) (hnbl : ∀ v u, u ∈ nbl v ↔ G.Adj v u) (hnodup : ∀ v, (nbl v).Nodup)
        (hdeg : ∀ v, (nbl v).length ≤ d + 1) (order : List V), (∀ v, v ∈ order) → order.Nodup →
        ∀ ε : ℚ, 0 < ε → ε ≤ 1 →
        |((fptasEstT c tabsF (dampRound (d := d)) compress (LOT.linOracleMin (d := d)) contactInt
            G nbl hnbl hnodup hdeg order ε : ℚ) : ℝ) / Z G (lamc d) Finset.univ - 1| ≤ ε :=
  proposition_accuracy_of_approxHypTq_all hd (AH.approxHypTq_of_m2q d hd Qd hI2 hV9 hV6R)

/-! ## Targets TJ–TK: the SPEC-V3 forms -/

section TargetsV3

variable {d : ℕ}

open SpecV3

/-- **TJ1. Accuracy of the v2 estimator under the V3 specifications, from `UADATBodyV`** (`algorithmT_accuracy_v3`, `SpecV3Prop.lean:361`; COMPUTABLE-SIMPLIFIED.md §3 Step 1). From TD, A3 and the frozen patch lemmas N2–N4. -/
theorem algorithmT_accuracy_v3V (hd : 2 ≤ d) {r : ℕ} (tab : LocalTable d r) {K C a CJ : ℝ}
    (tabsF : TableCon d) (hB : UADATBodyV hd tab K C a CJ tabsF) :
    ∃ c : AlgConsts, 1 ≤ c.Kop ∧ 1 ≤ c.Kb ∧ C ≤ (c.Cg : ℝ) ∧ ∀ (compress : CompressProcT d)
      (linOracle : LinOracleProcT d) (contactInt : ContactIntProcT d) (dampP : DampProcT d),
      CompressSpecTAt hd a CJ ⌊C⌋₊ compress → LinOracleSpecCCP linOracle →
      ContactIntSpecTAt hd tab a CJ ⌊C⌋₊ contactInt → DampSpecT dampP →
      ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
        (nbl : V → List V) (hnbl : ∀ v u, u ∈ nbl v ↔ G.Adj v u) (hnodup : ∀ v, (nbl v).Nodup)
        (hdeg : ∀ v, (nbl v).length ≤ d + 1) (order : List V), (∀ v, v ∈ order) → order.Nodup →
        ∀ ε : ℚ, 0 < ε → ε ≤ 1 →
        |((fptasEstT c tabsF dampP compress linOracle contactInt G nbl hnbl hnodup hdeg order ε :
            ℚ) : ℝ) / Z G (lamc d) Finset.univ - 1| ≤ ε := by
  obtain ⟨c, hK, hKb, hCg, hacc⟩ := algorithmT_accuracyV hd tab tabsF hB
  refine ⟨c, hK, hKb, hCg, ?_⟩
  intro cp lo ci dampP hcp hlo hci hD V _ _ G _ nbl hnbl hnodup hdeg order hord hnd ε hε hε1
  obtain ⟨cpF, hcpF⟩ := I5.exists_compressSpecT hd
  obtain ⟨ciF, hciF⟩ := I4.exists_contactIntSpecT hd tab
  have hloF := LOT.linOracleSpecT_linOracleMin (d := d)
  have h := hacc (patchCP cp cpF a CJ ⌊C⌋₊) (patchLO lo LOT.linOracleMin)
    (patchCI ci ciF a CJ ⌊C⌋₊) dampP (compressSpecT_patchCP hd hcp hcpF)
    (linOracleSpecT_patchLO hlo hloF) (contactIntSpecT_patchCI hd tab hci hciF) hD G nbl hnbl
    hnodup hdeg order hord hnd ε hε hε1
  rwa [fptasEstT_patch_eqV hd tab tabsF hB c hK hKb hcp hcpF hlo hloF hci hD G nbl hnbl hnodup hdeg
    order ε hε] at h

/-- **TJ2. Accuracy and polynomial sizes under the V3 specifications, from `UADATBodyV`** (`fptasT_of_specs_v3`, `SpecV3Prop.lean:388`). From TJ1, A2, A4. -/
theorem fptasT_of_specs_v3V (hd : 2 ≤ d) {r : ℕ} (tab : LocalTable d r) {K C a CJ : ℝ}
    (tabsF : TableCon d) (hB : UADATBodyV hd tab K C a CJ tabsF) :
    ∃ c : AlgConsts, ∀ (compress : CompressProcT d) (linOracle : LinOracleProcT d)
      (contactInt : ContactIntProcT d) (dampP : DampProcT d),
      CompressSpecTAt hd a CJ ⌊C⌋₊ compress → LinOracleSpecCCP linOracle →
      ContactIntSpecTAt hd tab a CJ ⌊C⌋₊ contactInt → DampSpecT dampP →
      (∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
        (nbl : V → List V) (hnbl : ∀ v u, u ∈ nbl v ↔ G.Adj v u) (hnodup : ∀ v, (nbl v).Nodup)
        (hdeg : ∀ v, (nbl v).length ≤ d + 1) (order : List V), (∀ v, v ∈ order) → order.Nodup →
        ∀ ε : ℚ, 0 < ε → ε ≤ 1 →
        |((fptasEstT c tabsF dampP compress linOracle contactInt G nbl hnbl hnodup hdeg order ε :
            ℚ) : ℝ) / Z G (lamc d) Finset.univ - 1| ≤ ε) ∧
      ∃ D : ℕ, RunPolyBoundT c tabsF compress linOracle contactInt D := by
  obtain ⟨c, hK, hKb, hCg, hacc⟩ := algorithmT_accuracy_v3V hd tab tabsF hB
  refine ⟨c, fun cp lo ci dampP hcp hlo hci hD => ⟨hacc cp lo ci dampP hcp hlo hci hD, ?_⟩⟩
  obtain ⟨cpF, hcpF⟩ := I5.exists_compressSpecT hd
  obtain ⟨ciF, hciF⟩ := I4.exists_contactIntSpecT hd tab
  have hloF := LOT.linOracleSpecT_linOracleMin (d := d)
  obtain ⟨D, hD'⟩ := run_size_polyTV hd tab tabsF hB (compressSpecT_patchCP hd hcp hcpF)
    (linOracleSpecT_patchLO hlo hloF) (contactIntSpecT_patchCI (ciF := ciF) hd tab hci hciF) c hK
    hKb hCg
  exact ⟨D, runPolyBoundT_patchV hd tab tabsF hB c hK hKb hcp hcpF hlo hloF hci hD'⟩

/-- **TJ3 (target). algorithm.md §2 Proposition — accuracy part, V3 specifications, primed** (`proposition_accuracy_v3`, `SpecV3Prop.lean:415`; COMPUTABLE-SIMPLIFIED.md §3 Step 1): the only analytic hypothesis is `ApproxHypTq`. From B1, `hypm`, TJ1. -/
theorem proposition_accuracy_v3q (hd : 2 ≤ d) (hAH : ApproxHypTq d hd) :
    ∃ (r : ℕ) (tab : LocalTable d r) (tabsF : TableCon d) (c : AlgConsts) (a CJ : ℝ) (k₀ : ℕ),
      0 < a ∧ 0 ≤ CJ ∧
      ∀ (compress : CompressProcT d) (linOracle : LinOracleProcT d)
        (contactInt : ContactIntProcT d) (dampP : DampProcT d),
      CompressSpecTAt hd a CJ k₀ compress → LinOracleSpecCCP linOracle →
      ContactIntSpecTAt hd tab a CJ k₀ contactInt → DampSpecT dampP →
      ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
        (nbl : V → List V) (hnbl : ∀ v u, u ∈ nbl v ↔ G.Adj v u) (hnodup : ∀ v, (nbl v).Nodup)
        (hdeg : ∀ v, (nbl v).length ≤ d + 1) (order : List V), (∀ v, v ∈ order) → order.Nodup →
        ∀ ε : ℚ, 0 < ε → ε ≤ 1 →
        |((fptasEstT c tabsF dampP compress linOracle contactInt G nbl hnbl hnodup hdeg order ε :
            ℚ) : ℝ) / Z G (lamc d) Finset.univ - 1| ≤ ε := by
  obtain ⟨r, tab, K, C, a, CJ, tabsF, hB⟩ :=
    (uadatConclq_iff hd).1 (ua_to_da_Tq hd (hypm hd) hAH : UADATConclq d hd)
  obtain ⟨c, -, -, -, hc⟩ := algorithmT_accuracy_v3V hd tab tabsF (uadatBodyV_of_uadatBodyq hB)
  exact ⟨r, tab, tabsF, c, a, CJ, ⌊C⌋₊, hB.2.2.1, hB.2.2.2.1, hc⟩

/-- **TJ4. The V3 Proposition with polynomial sizes, primed** (`proposition_fptasT_v3`, `SpecV3Prop.lean:434`). From B1, `hypm`, TJ2. -/
theorem proposition_fptasT_v3q (hd : 2 ≤ d) (hAH : ApproxHypTq d hd) :
    ∃ (r : ℕ) (tab : LocalTable d r) (tabsF : TableCon d) (c : AlgConsts) (a CJ : ℝ) (k₀ : ℕ),
      0 < a ∧ 0 ≤ CJ ∧
      ∀ (compress : CompressProcT d) (linOracle : LinOracleProcT d)
        (contactInt : ContactIntProcT d) (dampP : DampProcT d),
      CompressSpecTAt hd a CJ k₀ compress → LinOracleSpecCCP linOracle →
      ContactIntSpecTAt hd tab a CJ k₀ contactInt → DampSpecT dampP →
      (∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
        (nbl : V → List V) (hnbl : ∀ v u, u ∈ nbl v ↔ G.Adj v u) (hnodup : ∀ v, (nbl v).Nodup)
        (hdeg : ∀ v, (nbl v).length ≤ d + 1) (order : List V), (∀ v, v ∈ order) → order.Nodup →
        ∀ ε : ℚ, 0 < ε → ε ≤ 1 →
        |((fptasEstT c tabsF dampP compress linOracle contactInt G nbl hnbl hnodup hdeg order ε :
            ℚ) : ℝ) / Z G (lamc d) Finset.univ - 1| ≤ ε) ∧
      ∃ D : ℕ, RunPolyBoundT c tabsF compress linOracle contactInt D := by
  obtain ⟨r, tab, K, C, a, CJ, tabsF, hB⟩ :=
    (uadatConclq_iff hd).1 (ua_to_da_Tq hd (hypm hd) hAH : UADATConclq d hd)
  obtain ⟨c, hc⟩ := fptasT_of_specs_v3V hd tab tabsF (uadatBodyV_of_uadatBodyq hB)
  exact ⟨r, tab, tabsF, c, a, CJ, ⌊C⌋₊, hB.2.2.1, hB.2.2.2.1, hc⟩

/-- **TJ5. The V3 Proposition for precision families, primed** (`proposition_accuracy_v3_prec`, `SpecV3Prop.lean:462`; COMPUTABLE-SIMPLIFIED.md §1.1(A): "'∃ concrete `fptasAlg`' becomes '∃ `p : Prec`, the concrete `fptasAlg p` is an FPTAS'"). From TJ3. -/
theorem proposition_accuracy_v3_precq (hd : 2 ≤ d) (hAH : ApproxHypTq d hd) :
    ∃ (r : ℕ) (tab : LocalTable d r) (tabsF : TableCon d) (c : AlgConsts),
      ∀ (compressF : Prec → CompressProcT d) (linOracle : LinOracleProcT d)
        (contactF : Prec → ContactIntProcT d) (dampP : DampProcT d),
      PrecFamSpecV3 hd tab compressF contactF → LinOracleSpecCCP linOracle → DampSpecT dampP →
      ∃ p : Prec,
      ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
        (nbl : V → List V) (hnbl : ∀ v u, u ∈ nbl v ↔ G.Adj v u) (hnodup : ∀ v, (nbl v).Nodup)
        (hdeg : ∀ v, (nbl v).length ≤ d + 1) (order : List V), (∀ v, v ∈ order) → order.Nodup →
        ∀ ε : ℚ, 0 < ε → ε ≤ 1 →
        |((fptasEstT c tabsF dampP (compressF p) linOracle (contactF p) G nbl hnbl hnodup hdeg
            order ε : ℚ) : ℝ) / Z G (lamc d) Finset.univ - 1| ≤ ε := by
  obtain ⟨r, tab, tabsF, c, a, CJ, k₀, ha, hCJ, h⟩ := proposition_accuracy_v3q hd hAH
  refine ⟨r, tab, tabsF, c, fun compressF lo contactF dampP hF hlo hD => ?_⟩
  obtain ⟨p, hcp, hci⟩ := hF.exists_prec a CJ k₀ ha hCJ
  exact ⟨p, h (compressF p) lo (contactF p) dampP hcp hlo hci hD⟩

/-- **TJ6. The Step 8 shape, primed** (`proposition_accuracy_v3_step8`, `SpecV3Prop.lean:483`; COMPUTABLE-SIMPLIFIED.md §3 Step 8). From TJ5. -/
theorem proposition_accuracy_v3_step8q (hd : 2 ≤ d) (hAH : ApproxHypTq d hd)
    (compressQ : Prec → CompressProcT d) (lmoPerc : LinOracleProcT d)
    (contactQ : ∀ {r : ℕ}, LocalTable d r → Prec → ContactIntProcT d) (dampQ : DampProcT d)
    (hF : ∀ {r : ℕ} (tab : LocalTable d r), PrecFamSpecV3 hd tab compressQ (contactQ tab))
    (hlo : LinOracleSpecCCP lmoPerc) (hD : DampSpecT dampQ) :
    ∃ (r : ℕ) (tab : LocalTable d r) (tabsF : TableCon d) (c : AlgConsts) (p : Prec),
      ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
        (nbl : V → List V) (hnbl : ∀ v u, u ∈ nbl v ↔ G.Adj v u) (hnodup : ∀ v, (nbl v).Nodup)
        (hdeg : ∀ v, (nbl v).length ≤ d + 1) (order : List V), (∀ v, v ∈ order) → order.Nodup →
        ∀ ε : ℚ, 0 < ε → ε ≤ 1 →
        |((fptasEstT c tabsF dampQ (compressQ p) lmoPerc (contactQ tab p) G nbl hnbl hnodup hdeg
            order ε : ℚ) : ℝ) / Z G (lamc d) Finset.univ - 1| ≤ ε := by
  obtain ⟨r, tab, tabsF, c, h⟩ := proposition_accuracy_v3_precq hd hAH
  obtain ⟨p, hp⟩ := h compressQ lmoPerc (contactQ tab) dampQ (hF tab) hlo hD
  exact ⟨r, tab, tabsF, c, p, hp⟩

/-- **TJ7. The V3 Proposition from the three named analytic inputs of M1, primed** (`proposition_accuracy_v3_of_m1`, `SpecV3Prop.lean:501`). From TJ3, `AH.m1_approxHypTq_paired`. -/
theorem proposition_accuracy_v3_of_m1q (hd : 2 ≤ d) {m : ℕ} (Qd : AH.Quadrature d m)
    (hI2 : AH.I2Hypq d Qd) (hV9 : AH.V9Hypq d hd) (hV6R : AH.V6CoefReadq d hd Qd) :
    ∃ (r : ℕ) (tab : LocalTable d r) (tabsF : TableCon d) (c : AlgConsts) (a CJ : ℝ) (k₀ : ℕ),
      0 < a ∧ 0 ≤ CJ ∧
      ∀ (compress : CompressProcT d) (linOracle : LinOracleProcT d)
        (contactInt : ContactIntProcT d) (dampP : DampProcT d),
      CompressSpecTAt hd a CJ k₀ compress → LinOracleSpecCCP linOracle →
      ContactIntSpecTAt hd tab a CJ k₀ contactInt → DampSpecT dampP →
      ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
        (nbl : V → List V) (hnbl : ∀ v u, u ∈ nbl v ↔ G.Adj v u) (hnodup : ∀ v, (nbl v).Nodup)
        (hdeg : ∀ v, (nbl v).length ≤ d + 1) (order : List V), (∀ v, v ∈ order) → order.Nodup →
        ∀ ε : ℚ, 0 < ε → ε ≤ 1 →
        |((fptasEstT c tabsF dampP compress linOracle contactInt G nbl hnbl hnodup hdeg order ε :
            ℚ) : ℝ) / Z G (lamc d) Finset.univ - 1| ≤ ε :=
  proposition_accuracy_v3q hd (AH.m1_approxHypTq_paired d hd Qd hI2 hV9 hV6R)

/-- **TJ8. The V3 Proposition from (I2), (V9) and (V6) + the readout hypothesis of M2, primed** (new; the M2 analogue of `proposition_accuracy_v3_of_m1`). From TJ3, `AH.approxHypTq_of_m2q`. -/
theorem proposition_accuracy_v3_of_m2q (hd : 2 ≤ d) {m : ℕ} (Qd : AH.Quadrature d m)
    (hI2 : AH.I2Hypq d Qd) (hV9 : AH.V9Hypq d hd) (hV6R : AH.V6ReadoutHypq d hd Qd) :
    ∃ (r : ℕ) (tab : LocalTable d r) (tabsF : TableCon d) (c : AlgConsts) (a CJ : ℝ) (k₀ : ℕ),
      0 < a ∧ 0 ≤ CJ ∧
      ∀ (compress : CompressProcT d) (linOracle : LinOracleProcT d)
        (contactInt : ContactIntProcT d) (dampP : DampProcT d),
      CompressSpecTAt hd a CJ k₀ compress → LinOracleSpecCCP linOracle →
      ContactIntSpecTAt hd tab a CJ k₀ contactInt → DampSpecT dampP →
      ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
        (nbl : V → List V) (hnbl : ∀ v u, u ∈ nbl v ↔ G.Adj v u) (hnodup : ∀ v, (nbl v).Nodup)
        (hdeg : ∀ v, (nbl v).length ≤ d + 1) (order : List V), (∀ v, v ∈ order) → order.Nodup →
        ∀ ε : ℚ, 0 < ε → ε ≤ 1 →
        |((fptasEstT c tabsF dampP compress linOracle contactInt G nbl hnbl hnodup hdeg order ε :
            ℚ) : ℝ) / Z G (lamc d) Finset.univ - 1| ≤ ε :=
  proposition_accuracy_v3q hd (AH.approxHypTq_of_m2q d hd Qd hI2 hV9 hV6R)

/-- **TK1 (target). The V3 Proposition with polynomial sizes and polynomial endpoints, primed** (`proposition_fptasT_v3_endpoint`, `specv3Final.lean:98`; statement review v1, P1: "This is the piece MS-A consumes"). From B1, `hypm`, TJ1, A2, A4, A5 (the proof of the frozen node `SpecV3N.proposition_fptasT_v3_endpoint`, re-routed). -/
theorem proposition_fptasT_v3_endpointq (hd : 2 ≤ d) (hAH : ApproxHypTq d hd) :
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
    (uadatConclq_iff hd).1 (ua_to_da_Tq hd (hypm hd) hAH : UADATConclq d hd)
  have hBV := uadatBodyV_of_uadatBodyq hB
  obtain ⟨c, hK, hKb, hCg, hacc⟩ := algorithmT_accuracy_v3V hd tab tabsF hBV
  refine ⟨r, tab, tabsF, c, a, CJ, ⌊C⌋₊, hB.2.2.1, hB.2.2.2.1,
    fun cp lo ci dampP hcp hlo hci hE hD => ⟨hacc cp lo ci dampP hcp hlo hci hD, ?_,
      SpecV3.runEndpointBoundT_v3V hd tab tabsF hBV hcp hlo hci hE c hK hKb hCg⟩⟩
  obtain ⟨cpF, hcpF⟩ := I5.exists_compressSpecT hd
  obtain ⟨ciF, hciF⟩ := I4.exists_contactIntSpecT hd tab
  have hloF := LOT.linOracleSpecT_linOracleMin (d := d)
  obtain ⟨D, hD'⟩ := run_size_polyTV hd tab tabsF hBV (compressSpecT_patchCP hd hcp hcpF)
    (linOracleSpecT_patchLO hlo hloF) (contactIntSpecT_patchCI (ciF := ciF) hd tab hci hciF) c hK
    hKb hCg
  exact ⟨D, runPolyBoundT_patchV hd tab tabsF hBV c hK hKb hcp hcpF hlo hloF hci hD'⟩

/-- **TK2 (target). The precision-family form with endpoints, primed** (`proposition_fptasT_v3_prec_endpoint`, `specv3Final.lean:123`). From TK1 and `PrecFamSpecV3E.exists_prec` (the proof of the frozen node `SpecV3N.proposition_fptasT_v3_prec_endpoint_proof`). -/
theorem proposition_fptasT_v3_prec_endpointq (hd : 2 ≤ d) (hAH : ApproxHypTq d hd) :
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
  obtain ⟨r, tab, tabsF, c, a, CJ, k₀, ha, hCJ, h⟩ := proposition_fptasT_v3_endpointq hd hAH
  refine ⟨r, tab, tabsF, c, fun compressF lo contactF dampP hF hlo hD => ?_⟩
  obtain ⟨p, hcp, hci, hE⟩ := hF.exists_prec a CJ k₀ ha hCJ
  exact ⟨p, h (compressF p) lo (contactF p) dampP hcp hlo hci hE hD⟩

end TargetsV3

end CritFPTAS
