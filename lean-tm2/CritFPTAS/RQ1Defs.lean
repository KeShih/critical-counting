import CritFPTAS.AlgTBridge
import CritFPTAS.ApproxHyp
import CritFPTAS.AHM1
import CritFPTAS.ahm2bDefs

/-!
# R-Q1 (obligation `rq1`): the primed hypotheses with the clause `Fintype.card V ≤ n`

Design, reuse list, DAG and frozen hashes: `formalization/reports/RQ1-design.md`.

## Why

B-side risk probe round 2, track A5, finding V4 (`reports/simplify/probe2/A5-VERDICT.md` §4.5;
`PROBE2-SYNTHESIS.md` §2.4 and §4.2 M2-3): "(Q1) is formal in `card V`, but `ApproxHyp(T)` and
`ReadoutHyp` bound only `S.card ≤ n`"; "Add `Fintype.card V ≤ n` to `ApproxHyp`, `ApproxHypT` and
`ReadoutHyp`. This weakens the hypotheses, so the top statement is unaffected as long as every
consumer instantiates n ≥ card V"; "the clause `Fintype.card V ≤ n` must be added to `ApproxHyp`,
`ApproxHypT`, `ReadoutHyp` **and `UADATConcl`**. The chain ends at n = card V, so **the top-level
statement (over graphs) is unchanged**."

Source sentence for `n` (`proof/algorithm.md:7`): "A directed problem consists of an induced graph
\(G\) on at most \(n\) vertices and a vertex of degree at most \(d\)"; the algorithm runs every
directed problem of the input graph with `n` its number of vertices (`AlgTBridge.zhatFamT`:
`(Fintype.card V)`).

## Contents (definitions and elementary bridges; no `sorry`)

Every primed definition is the frozen one with the single clause `Fintype.card V ≤ n →` inserted
immediately after `P.S.card ≤ n →` (and nothing else changed).  Every bridge proves frozen ⇒ primed
(the primed hypothesis is weaker).

| primed | frozen (file) | bridge |
|---|---|---|
| `ApproxHypq` | `ApproxHyp` (`ApproxHyp.lean`) | `approxHypq_of_approxHyp` |
| `ApproxHypTq` | `ApproxHypT` (`PublicTable.lean`) | `approxHypTq_of_approxHypT` |
| `UADATBodyq`, `UADATConclq` | `UADATBody`, `UADATConcl` (`AlgTBridge.lean`) | `uadatBodyq_of_uadatBody`, `uadatConclq_of_uadatConcl` |
| `AH.I2Hypq`, `AH.V6Atq`, `AH.V9Hypq`, `AH.V8StmtAtq` | `AH.I2Hyp`, `AH.V6At`, `AH.V9Hyp`, `AH.V8StmtAt` (`AHV8.lean`) | `AH.i2Hypq_of_i2Hyp`, `AH.v6Atq_of_v6At`, `AH.v9Hypq_of_v9Hyp`, `AH.v8StmtAtq_of_v8StmtAt` |
| `AH.CoefReadq`, `AH.V6CoefReadq` | `AH.CoefRead`, `AH.V6CoefRead` (`AHM1.lean`) | `AH.coefReadq_of_coefRead`, `AH.v6CoefReadq_of_v6CoefRead` |
| `AH.ReadoutHypq`, `AH.V6ReadoutHypq` | `AH.ReadoutHyp`, `AH.V6ReadoutHyp` (`ahm2bDefs.lean`) | `AH.readoutHypq_of_readoutHyp`, `AH.v6ReadoutHypq_of_v6ReadoutHyp` |

`V6CoefReadq` and `V6ReadoutHypq` pair the primed (V6) `V6Atq` with the primed readout interface.

**`UADATBodyV`** (not a source hypothesis; a consumer interface): the body of `UA-DA-T`'s
conclusion **at the single instance `n := Fintype.card V`**, the only instance any consumer of
`UADATBody` uses (the body is applied at `AlgTBridge.lean:286`, `AlgTCost.lean:241`,
`SpecV3Prop.lean:266, 301`, `specv3N_runEndpointBoundT_v3.lean:114`, each time after
`set n := Fintype.card V`).  Both `UADATBody` and `UADATBodyq` imply it
(`uadatBodyV_of_uadatBody`, `uadatBodyV_of_uadatBodyq`); the re-derived consumers
(`RQ1Nodes.lean`, nodes A1–A5) take only `UADATBodyV`, which states "every consumer sets
`n := Fintype.card V`" as a Lean fact.

## Remaining hypotheses (P16 rule 6)

None here: this file only defines predicates and proves implications between them.  The primed
predicates are hypotheses of the targets of `RQ1Nodes.lean`; each is weaker than its frozen
counterpart (bridges above), hence never stronger than the source, and none mentions the
partition function, so none implies the accuracy conclusion.
-/

namespace CritFPTAS

open Finset

/-! ## `ApproxHyp` (the clean predicate) -/

/-- **APPROX-HYP, primed** (`proof/algorithm.md` §2, "In every directed problem and for each `t`
and `s` as above, `UA` has an approximation … of gauge `exp(O_d(L))` and error at most `s` in
`L²(μ_t)`"; `algorithm.md:7`, "an induced graph `G` on at most `n` vertices").  `ApproxHyp` with
the clause `Fintype.card V ≤ n` (A5 V4, R-Q1). -/
def ApproxHypq (d : ℕ) (hd : 2 ≤ d) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (Dp : V → ℝ) (rb bexp : ℕ)
      (n t : ℕ) (s : ℝ), 0 < s → s < 1 / 2 → P.S.card ≤ n → Fintype.card V ≤ n →
      ∃ fa : Fn d, InGauge P (gaugeExp C n s) fa ∧
        (P.toTree hd).levelNormSq
          (fun tt w => fa tt w - (P.toTree hd).exactA (P.dampStep Dp rb bexp) tt w) t ≤ s ^ 2

/-- `ApproxHyp ⇒ ApproxHypq` (the primed predicate is weaker). -/
theorem approxHypq_of_approxHyp {d : ℕ} (hd : 2 ≤ d) (h : ApproxHyp d hd) : ApproxHypq d hd := by
  obtain ⟨C, hC, h⟩ := h
  exact ⟨C, hC, fun V _ _ P Dp rb bexp n t s hs hs2 hn _ => h V P Dp rb bexp n t s hs hs2 hn⟩

/-! ## `ApproxHypT` (public tables) -/

/-- **APPROX-HYP on public tables, primed** (`proof/algorithm.md` §2, "Approximation hypothesis.
Take the local factors `U` in scale §6. In every directed problem and for each `t` and `s` as above,
`UA` has an approximation on such a public table of gauge `exp(O_d(L))` and error at most `s` in
`L²(μ_t)`. The table algorithm and bounds must be uniform in the graph and in `t`";
`algorithm.md:7`, "an induced graph `G` on at most `n` vertices").  `ApproxHypT`
(`PublicTable.lean:204`) verbatim, with the clause `Fintype.card V ≤ n` after `P.S.card ≤ n`
(A5 V4, R-Q1).  The known gap P17 of `ApproxHypT` (table constructibility) is inherited
unchanged. -/
def ApproxHypTq (d : ℕ) (hd : 2 ≤ d) : Prop :=
  ∃ rb₀ : ℕ, ∀ rb : ℕ, rb₀ ≤ rb → ∃ bexp₀ : ℕ, ∀ bexp : ℕ, bexp₀ ≤ bexp →
    ∃ (C a CJ : ℝ) (tab : ∀ {V : Type} [Fintype V] [DecidableEq V],
        DirectedProblem V d → (V → ℚ) → ℕ → ℕ → ℝ → PublicTable V d),
      0 ≤ C ∧ 0 < a ∧ 0 ≤ CJ ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (Dp : V → ℚ)
        (n t : ℕ) (s : ℝ), 0 < s → s < 1 / 2 → P.S.card ≤ n → Fintype.card V ≤ n →
        P.DampSandwich (fun v => (Dp v : ℝ)) n →
        ((tab P Dp n t s).k ≤ C ∧
          (tab P Dp n t s).TupleLenLE ⌊C * scaleL n s⌋₊ ∧
          (tab P Dp n t s).SuppCardLE ⌊gaugeExp C n s⌋₊ ∧
          (tab P Dp n t s).LawBitsLE ⌊gaugeExp C n s⌋₊ ∧
          (∃ J : V → V → ℝ, RowColBounded J CJ ∧ (tab P Dp n t s).A2 a J)) ∧
        ∃ fa : Fn d, InGaugeT P (tab P Dp n t s) (gaugeExp C n s) fa ∧
          (P.toTree hd).levelNormSq
            (fun tt w => fa tt w -
              (P.toTree hd).exactA (P.dampStep (fun v => (Dp v : ℝ)) rb bexp) tt w) t ≤ s ^ 2

/-- **T1. `ApproxHypT ⇒ ApproxHypTq`** (the primed hypothesis is weaker: same constants and the
same table construction, at fewer instances). -/
theorem approxHypTq_of_approxHypT {d : ℕ} (hd : 2 ≤ d) (h : ApproxHypT d hd) :
    ApproxHypTq d hd := by
  obtain ⟨rb₀, h⟩ := h
  refine ⟨rb₀, fun rb hrb => ?_⟩
  obtain ⟨bexp₀, h⟩ := h rb hrb
  refine ⟨bexp₀, fun bexp hbexp => ?_⟩
  obtain ⟨C, a, CJ, tab, hC, ha, hCJ, h⟩ := h bexp hbexp
  exact ⟨C, a, CJ, tab, hC, ha, hCJ,
    fun V _ _ P Dp n t s hs hs2 hn _ hD => h V P Dp n t s hs hs2 hn hD⟩

/-! ## The conclusion of UA-DA-T -/

/-- The body of the conclusion of UA-DA-T, primed: `UADATBody` (`AlgTBridge.lean:57`) verbatim with
the clause `Fintype.card V ≤ n` after `P.S.card ≤ n` (R-Q1, PROBE2-SYNTHESIS §2.4: "the clause
`Fintype.card V ≤ n` must be added to … **`UADATConcl`**"). -/
def UADATBodyq {d : ℕ} (hd : 2 ≤ d) {r : ℕ} (tab : LocalTable d r) (K C a CJ : ℝ)
    (tabs : TableCon d) : Prop :=
  1 ≤ K ∧ 0 ≤ C ∧ 0 < a ∧ 0 ≤ CJ ∧
    (∀ (V : Type) [DecidableEq V] (P : DirectedProblem V d),
      MomentBound (P.toTree hd) K (P.tableFactor tab)) ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (Dp : V → ℚ)
      (n : ℕ) (s : ℝ), 0 < s → s < 1 / 2 → P.S.card ≤ n → Fintype.card V ≤ n →
      P.DampSandwich (fun v => (Dp v : ℝ)) n →
      (∀ t, TableRes C a CJ n s (tabs P Dp n s t)) ∧
      ∃ av vv : Fn d, av 0 (hroot d) = 1 ∧
        InGaugeL P (tabs P Dp n s) (gaugeExp C n s) av ∧
        InGaugeL P (tabs P Dp n s) (gaugeExp C n s) vv ∧
        LevelApprox (P.toTree hd) (P.tableFactor tab) av vv s

/-- **The conclusion of UA-DA-T, primed** (`proof/algorithm.md` §3): `UADATConcl`
(`AlgTBridge.lean:73`) verbatim with the clause `Fintype.card V ≤ n` after `P.S.card ≤ n`. -/
def UADATConclq (d : ℕ) (hd : 2 ≤ d) : Prop :=
  ∃ (r : ℕ) (tab : LocalTable d r) (K C a CJ : ℝ)
    (tabs : ∀ {V : Type} [Fintype V] [DecidableEq V],
      DirectedProblem V d → (V → ℚ) → ℕ → ℝ → ℕ → PublicTable V d),
    1 ≤ K ∧ 0 ≤ C ∧ 0 < a ∧ 0 ≤ CJ ∧
    (∀ (V : Type) [DecidableEq V] (P : DirectedProblem V d),
      MomentBound (P.toTree hd) K (P.tableFactor tab)) ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (Dp : V → ℚ)
      (n : ℕ) (s : ℝ), 0 < s → s < 1 / 2 → P.S.card ≤ n → Fintype.card V ≤ n →
      P.DampSandwich (fun v => (Dp v : ℝ)) n →
      (∀ t, TableRes C a CJ n s (tabs P Dp n s t)) ∧
      ∃ av vv : Fn d, av 0 (hroot d) = 1 ∧
        InGaugeL P (tabs P Dp n s) (gaugeExp C n s) av ∧
        InGaugeL P (tabs P Dp n s) (gaugeExp C n s) vv ∧
        LevelApprox (P.toTree hd) (P.tableFactor tab) av vv s

/-- `UADATConclq` is the existential closure of `UADATBodyq`. -/
theorem uadatConclq_iff {d : ℕ} (hd : 2 ≤ d) :
    UADATConclq d hd ↔ ∃ (r : ℕ) (tab : LocalTable d r) (K C a CJ : ℝ) (tabs : TableCon d),
      UADATBodyq hd tab K C a CJ tabs := Iff.rfl

/-- `UADATBody ⇒ UADATBodyq`. -/
theorem uadatBodyq_of_uadatBody {d : ℕ} {hd : 2 ≤ d} {r : ℕ} {tab : LocalTable d r}
    {K C a CJ : ℝ} {tabs : TableCon d} (h : UADATBody hd tab K C a CJ tabs) :
    UADATBodyq hd tab K C a CJ tabs := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨h1, h2, h3, h4, h5, fun V _ _ P Dp n s hs hs2 hn _ hD => h6 V P Dp n s hs hs2 hn hD⟩

/-- `UADATConcl ⇒ UADATConclq`. -/
theorem uadatConclq_of_uadatConcl {d : ℕ} (hd : 2 ≤ d) (h : UADATConcl d hd) :
    UADATConclq d hd := by
  obtain ⟨r, tab, K, C, a, CJ, tabs, h⟩ := (uadatConcl_iff hd).1 h
  exact (uadatConclq_iff hd).2 ⟨r, tab, K, C, a, CJ, tabs, uadatBodyq_of_uadatBody h⟩

/-- **The consumers' instance of the UA-DA-T body: `n := Fintype.card V`.**  The body
`UADATBody`/`UADATBodyq` at the single instance `n = Fintype.card V` (so `P.S.card ≤ n` and
`Fintype.card V ≤ n` hold automatically and are dropped).  Every consumer of `UADATBody` in the
root instantiates exactly this (applications at `AlgTBridge.lean:286`, `AlgTCost.lean:241`,
`SpecV3Prop.lean:266, 301`, `specv3N_runEndpointBoundT_v3.lean:114`, each after
`set n := Fintype.card V`; PROBE2-SYNTHESIS §2.4: "Both of those set `n := Fintype.card V`").
Not a source hypothesis: an interface, implied by both bodies (`uadatBodyV_of_uadatBody`,
`uadatBodyV_of_uadatBodyq`). -/
def UADATBodyV {d : ℕ} (hd : 2 ≤ d) {r : ℕ} (tab : LocalTable d r) (K C a CJ : ℝ)
    (tabs : TableCon d) : Prop :=
  1 ≤ K ∧ 0 ≤ C ∧ 0 < a ∧ 0 ≤ CJ ∧
    (∀ (V : Type) [DecidableEq V] (P : DirectedProblem V d),
      MomentBound (P.toTree hd) K (P.tableFactor tab)) ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (Dp : V → ℚ) (s : ℝ),
      0 < s → s < 1 / 2 → P.DampSandwich (fun v => (Dp v : ℝ)) (Fintype.card V) →
      (∀ t, TableRes C a CJ (Fintype.card V) s (tabs P Dp (Fintype.card V) s t)) ∧
      ∃ av vv : Fn d, av 0 (hroot d) = 1 ∧
        InGaugeL P (tabs P Dp (Fintype.card V) s) (gaugeExp C (Fintype.card V) s) av ∧
        InGaugeL P (tabs P Dp (Fintype.card V) s) (gaugeExp C (Fintype.card V) s) vv ∧
        LevelApprox (P.toTree hd) (P.tableFactor tab) av vv s

/-- `UADATBodyq ⇒ UADATBodyV` (instantiate `n := Fintype.card V`; `P.S.card ≤ Fintype.card V` is
`Finset.card_le_univ`). -/
theorem uadatBodyV_of_uadatBodyq {d : ℕ} {hd : 2 ≤ d} {r : ℕ} {tab : LocalTable d r}
    {K C a CJ : ℝ} {tabs : TableCon d} (h : UADATBodyq hd tab K C a CJ tabs) :
    UADATBodyV hd tab K C a CJ tabs := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨h1, h2, h3, h4, h5, fun V _ _ P Dp s hs hs2 hD =>
    h6 V P Dp (Fintype.card V) s hs hs2 (Finset.card_le_univ _) le_rfl hD⟩

/-- `UADATBody ⇒ UADATBodyV`. -/
theorem uadatBodyV_of_uadatBody {d : ℕ} {hd : 2 ≤ d} {r : ℕ} {tab : LocalTable d r}
    {K C a CJ : ℝ} {tabs : TableCon d} (h : UADATBody hd tab K C a CJ tabs) :
    UADATBodyV hd tab K C a CJ tabs :=
  uadatBodyV_of_uadatBodyq (uadatBodyq_of_uadatBody h)

end CritFPTAS

namespace CritFPTAS.AH

open Finset

/-! ## The M1 inputs (I2), (V6), (V9) and the derived (V8), primed -/

section Hyp

variable {m : ℕ}

/-- **(I2), primed** (`interpolation.md:24–29`: "for suitable fixed damping and fixed `c > 0`, in
every directed problem on at most `n` vertices … `‖H(x,w)‖_{2,live,π} ≤ (2n+2)^C`").  `I2Hyp`
(`AHV8.lean:92`) verbatim with the clause `Fintype.card V ≤ n` after `P.S.card ≤ n`. -/
def I2Hypq (d : ℕ) (Qd : Quadrature d m) : Prop :=
  ∃ (c C : ℝ) (rb bexp : ℕ), 0 < c ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (Dp : V → ℚ) (n : ℕ),
      P.S.card ≤ n → Fintype.card V ≤ n → P.DampSandwich (fun v => (Dp v : ℝ)) n → ∀ t : ℕ,
        (∀ x y : ℂ, x ∈ InterpLog.tube c → ‖y‖ ≤ c →
          augLiveSum P Qd (fun t w ρ =>
              ‖evalC2 x y (Hpoly P Qd (fun v => (Dp v : ℝ)) rb bexp t w ρ)‖ ^ 2) t ≤
            ((2 * (n : ℝ) + 2) ^ C) ^ 2) ∧
        (∀ y : ℂ, ‖y‖ ≤ 1 + c →
          augLiveSum P Qd (fun t w ρ =>
              ‖evalC2 1 y (Hpoly P Qd (fun v => (Dp v : ℝ)) rb bexp t w ρ)‖ ^ 2) t ≤
            ((2 * (n : ℝ) + 2) ^ C) ^ 2)

/-- **(V6) at one `δ` and window `R`, primed** (`pivots.md:50–57` with (R5)): `V6At`
(`AHV8.lean:111`) verbatim with the clause `Fintype.card V ≤ n` after `P.S.card ≤ n`. -/
def V6Atq (d : ℕ) (Qd : Quadrature d m) (cZ CZ δ : ℝ) (R : ℕ) : Prop :=
  ∃ (τ Cδ CΦ : ℝ) (rf : ℕ), 0 < τ ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (Dp : V → ℚ) (n : ℕ),
      P.S.card ≤ n → Fintype.card V ≤ n → P.DampSandwich (fun v => (Dp v : ℝ)) n →
      ∃ Φ Z : AugFn d m, (∀ t w ρ, 0 ≤ Φ t w ρ ∧ 0 ≤ Z t w ρ) ∧
        (∀ t : ℕ, augLiveSum P Qd (fun t w ρ => Φ t w ρ ^ 16) t ≤ (2 * (n : ℝ) + 2) ^ CΦ) ∧
        (∀ t : ℕ, augLiveSum P Qd (fun t w ρ => Real.exp (cZ * Z t w ρ)) t ≤
          (2 * (n : ℝ) + 2) ^ CZ) ∧
        ∀ (t : ℕ) (w : Word d t) (ρ : Fin t → Fin m), P.live w →
          ∀ ζ x y : ℂ, (∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 ∧ ‖ζ - (r : ℂ)‖ < τ) → ‖x‖ < τ → ‖y‖ < τ →
            ‖evalC3 ζ x y (Cpoly P Qd R t w ρ)‖ ≤
              Φ t w ρ * Real.exp (δ * (Z t w ρ + biasCharge P t w) +
                Cδ * (1 + P.dampCharge (fun v => (Dp v : ℝ)) rf t w))

open Classical in
/-- **(V9), primed** (`pivots.md:113`, `static.md`: "`E_live (UA)² e^{c𝒴} ≤ (2n+2)^C`"): `V9Hyp`
(`AHV8.lean:134`) verbatim with the clause `Fintype.card V ≤ n` after `P.S.card ≤ n`. -/
def V9Hypq (d : ℕ) (hd : 2 ≤ d) : Prop :=
  ∃ (c C : ℝ) (rb bexp : ℕ), 0 < c ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (Dp : V → ℚ) (n : ℕ),
      P.S.card ≤ n → Fintype.card V ≤ n → P.DampSandwich (fun v => (Dp v : ℝ)) n → ∀ t : ℕ,
        ∑ w : Word d t, (if P.live w then mass d t *
            ((P.toTree hd).exactA (P.dampStep (fun v => (Dp v : ℝ)) rb bexp) t w) ^ 2 *
              Real.exp (c * biasCharge P t w) else 0) ≤ (2 * (n : ℝ) + 2) ^ C

theorem i2Hypq_of_i2Hyp (d : ℕ) (Qd : Quadrature d m) (h : I2Hyp d Qd) : I2Hypq d Qd := by
  obtain ⟨c, C, rb, bexp, hc, h⟩ := h
  exact ⟨c, C, rb, bexp, hc, fun V _ _ P Dp n hn _ hD => h V P Dp n hn hD⟩

theorem v6Atq_of_v6At (d : ℕ) (Qd : Quadrature d m) (cZ CZ δ : ℝ) (R : ℕ)
    (h : V6At d Qd cZ CZ δ R) : V6Atq d Qd cZ CZ δ R := by
  obtain ⟨τ, Cδ, CΦ, rf, hτ, h⟩ := h
  exact ⟨τ, Cδ, CΦ, rf, hτ, fun V _ _ P Dp n hn _ hD => h V P Dp n hn hD⟩

theorem v9Hypq_of_v9Hyp (d : ℕ) (hd : 2 ≤ d) (h : V9Hyp d hd) : V9Hypq d hd := by
  obtain ⟨c, C, rb, bexp, hc, h⟩ := h
  exact ⟨c, C, rb, bexp, hc, fun V _ _ P Dp n hn _ hD => h V P Dp n hn hD⟩

end Hyp

/-- **(V8) at the window `R`, primed** (`pivots.md:104–111`): `V8StmtAt` (`AHV8.lean:168`) verbatim
with the clause `Fintype.card V ≤ n` after `P.S.card ≤ n`.  Derived, not an input: it is the
conclusion of the primed V-ASM (`v_asm_atq`, `RQ1Nodes.lean`) and the hypothesis of the primed S5
assembly (`approxHypTq_of_v8Atq`). -/
def V8StmtAtq (d : ℕ) (hd : 2 ≤ d) {m : ℕ} (Qd : Quadrature d m) (R : ℕ) : Prop :=
  ∃ rb₀ : ℕ, ∀ rb : ℕ, rb₀ ≤ rb → ∃ bexp₀ : ℕ, ∀ bexp : ℕ, bexp₀ ≤ bexp →
    ∃ (CT Cd Cγ : ℝ), 0 ≤ CT ∧ 0 ≤ Cd ∧ 0 ≤ Cγ ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (Dp : V → ℚ)
        (n t : ℕ) (s : ℝ), 0 < s → s < 1 / 2 → P.S.card ≤ n → Fintype.card V ≤ n →
        P.DampSandwich (fun v => (Dp v : ℝ)) n →
        ∃ γ : ℕ × ℕ × ℕ → ℝ,
          (∑ α ∈ degBox ⌊Cd * scaleL n s⌋₊, |γ α| ≤ gaugeExp Cγ n s) ∧
          (P.toTree hd).levelNormSq (fun tt w =>
              (P.toTree hd).exactA (P.dampStep (fun v => (Dp v : ℝ)) rb bexp) tt w -
                ∑ α ∈ degBox ⌊Cd * scaleL n s⌋₊,
                  γ α * coefFn P Qd R (fun v => (Dp v : ℝ)) rb bexp n (CT * scaleL n s) α tt w) t
            ≤ s ^ 2

theorem v8StmtAtq_of_v8StmtAt (d : ℕ) (hd : 2 ≤ d) {m : ℕ} (Qd : Quadrature d m) (R : ℕ)
    (h : V8StmtAt d hd Qd R) : V8StmtAtq d hd Qd R := by
  obtain ⟨rb₀, h⟩ := h
  refine ⟨rb₀, fun rb hrb => ?_⟩
  obtain ⟨bexp₀, h⟩ := h rb hrb
  refine ⟨bexp₀, fun bexp hbexp => ?_⟩
  obtain ⟨CT, Cd, Cγ, h1, h2, h3, h⟩ := h bexp hbexp
  exact ⟨CT, Cd, Cγ, h1, h2, h3, fun V _ _ P Dp n t s hs hs2 hn _ hD => h V P Dp n t s hs hs2 hn hD⟩

/-! ## The readout interfaces, primed -/

/-- **COEFREAD, primed** (design §2.2; S2 + S3 + S4; `readout.md:3`, "We prove that the finite
coefficients retained in combination satisfy the approximation hypothesis of the algorithm"):
`CoefRead` (`AHM1.lean:90`) verbatim with the clause `Fintype.card V ≤ n` after `P.S.card ≤ n`.
This is the interface that the M2 readout line (`ahm2v2`, `ReadoutHyp_v2` with the clause) should
target (INTERFACE-PENDING, `RQ1-design.md` §6). -/
def CoefReadq (d : ℕ) (hd : 2 ≤ d) {m : ℕ} (Qd : Quadrature d m) (R : ℕ) : Prop :=
  ∃ rb₀ : ℕ, ∀ rb : ℕ, rb₀ ≤ rb → ∃ bexp₀ : ℕ, ∀ bexp : ℕ, bexp₀ ≤ bexp →
  ∀ (CT Cd D₀ : ℝ),
    ∃ (κ c : ℚ) (B : ℕ) (aA2 CH CQ : ℝ) (r₁ : ℕ) (C₁ : ℝ),
      (0 < κ ∧ κ < 1) ∧ (0 < c ∧ c * ((d : ℚ) + 1) * κ ≤ (d : ℚ) * (1 - κ)) ∧ 0 < aA2 ∧
      (κ : ℝ) * Real.exp aA2 < 1 ∧ ((d : ℝ) + 2) ^ 2 * Real.exp aA2 < B ∧ 0 ≤ C₁ ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (Dp : V → ℚ)
        (n t : ℕ) (s : ℝ), 0 < s → s < 1 / 2 → P.S.card ≤ n → Fintype.card V ≤ n →
        P.DampSandwich (fun v => (Dp v : ℝ)) n →
        ∀ T : ℝ, 0 ≤ T → T ≤ CT * scaleL n s →
        ∀ α : ℕ × ℕ × ℕ, ((α.1 + α.2.1 + α.2.2 : ℕ) : ℝ) ≤ Cd * scaleL n s →
          ∃ f : Fn d,
            InGaugeT P (readTable P (cutL CH n s) κ c B (cutL CQ n s) r₁) (gaugeExp C₁ n s) f ∧
            (P.toTree hd).levelNormSq (fun tt w =>
                f tt w - coefFn P Qd R (fun v => (Dp v : ℝ)) rb bexp n T α tt w) t ≤
              Real.exp (-D₀ * scaleL n s) ^ 2

theorem coefReadq_of_coefRead (d : ℕ) (hd : 2 ≤ d) {m : ℕ} (Qd : Quadrature d m) (R : ℕ)
    (h : CoefRead d hd Qd R) : CoefReadq d hd Qd R := by
  obtain ⟨rb₀, h⟩ := h
  refine ⟨rb₀, fun rb hrb => ?_⟩
  obtain ⟨bexp₀, h⟩ := h rb hrb
  refine ⟨bexp₀, fun bexp hbexp CT Cd D₀ => ?_⟩
  obtain ⟨κ, c, B, aA2, CH, CQ, r₁, C₁, h1, h2, h3, h4, h5, h6, h⟩ := h bexp hbexp CT Cd D₀
  exact ⟨κ, c, B, aA2, CH, CQ, r₁, C₁, h1, h2, h3, h4, h5, h6,
    fun V _ _ P Dp n t s hs hs2 hn _ hD => h V P Dp n t s hs hs2 hn hD⟩

/-- **The paired input of M1, primed** (`pivots.md:50`, "we can choose `R`"): for the charge
constants of (V6), at every `δ > 0` some window `R` satisfies the primed (V6) **and** the primed
`CoefRead` at that window.  `V6CoefRead` (`AHM1.lean:278`) with `V6At`, `CoefRead` primed. -/
def V6CoefReadq (d : ℕ) (hd : 2 ≤ d) {m : ℕ} (Qd : Quadrature d m) : Prop :=
  ∃ (cZ CZ : ℝ), 0 < cZ ∧ ∀ δ : ℝ, 0 < δ → ∃ R : ℕ, V6Atq d Qd cZ CZ δ R ∧ CoefReadq d hd Qd R

theorem v6CoefReadq_of_v6CoefRead (d : ℕ) (hd : 2 ≤ d) {m : ℕ} (Qd : Quadrature d m)
    (h : V6CoefRead d hd Qd) : V6CoefReadq d hd Qd := by
  obtain ⟨cZ, CZ, hcZ, h⟩ := h
  refine ⟨cZ, CZ, hcZ, fun δ hδ => ?_⟩
  obtain ⟨R, h6, hR⟩ := h δ hδ
  exact ⟨R, v6Atq_of_v6At d Qd cZ CZ δ R h6, coefReadq_of_coefRead d hd Qd R hR⟩

/-- **The readout hypothesis family, primed** (`readout.md`; quantifier order of `CoefRead` and of
V3 §4): `ReadoutHyp` (`ahm2bDefs.lean:122`) verbatim with the clause `Fintype.card V ≤ n` after
`P.S.card ≤ n` (A5 V4: "(Q1) is formal in `card V`, but … `ReadoutHyp` bound[s] only
`S.card ≤ n`"; R-Q1).  Only the `card V` repair R-Q1; the R-M2 repair of `RDHyps` (A5 V1) is the
parallel line `ahm2v2` (INTERFACE-PENDING, `RQ1-design.md` §6). -/
def ReadoutHypq (d : ℕ) (hd : 2 ≤ d) {m : ℕ} (Qd : Quadrature d m) (R : ℕ) : Prop :=
  ∃ rb₀ : ℕ, ∀ rb : ℕ, rb₀ ≤ rb → ∃ bexp₀ : ℕ, ∀ bexp : ℕ, bexp₀ ≤ bexp →
  ∀ ε : ℝ, 0 < ε →
  ∃ K : RDConst, K.Ok ∧
  ∀ (ξ : ℝ) (κ c : ℚ) (B : ℕ) (CH CQ Ccap : ℝ) (r₁ : ℕ),
    ReadoutAdm d K rb ξ κ c B CH CQ Ccap r₁ →
  ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (Dp : V → ℚ) (n t : ℕ)
    (s T : ℝ), 0 < s → s < 1 / 2 → P.S.card ≤ n → Fintype.card V ≤ n →
    P.DampSandwich (fun v => (Dp v : ℝ)) n → 0 ≤ T →
    ∃ 𝓜 : RDModel P Qd t (cutL CH n s) (cutL CQ n s) r₁ κ c B,
      RDHyps hd 𝓜 K ε ξ Ccap (fun v => (Dp v : ℝ)) rb bexp n s T R

theorem readoutHypq_of_readoutHyp (d : ℕ) (hd : 2 ≤ d) {m : ℕ} (Qd : Quadrature d m) (R : ℕ)
    (h : ReadoutHyp d hd Qd R) : ReadoutHypq d hd Qd R := by
  obtain ⟨rb₀, h⟩ := h
  refine ⟨rb₀, fun rb hrb => ?_⟩
  obtain ⟨bexp₀, h⟩ := h rb hrb
  refine ⟨bexp₀, fun bexp hbexp ε hε => ?_⟩
  obtain ⟨K, hK, h⟩ := h bexp hbexp ε hε
  exact ⟨K, hK, fun ξ κ c B CH CQ Ccap r₁ hadm V _ _ P Dp n t s T hs hs2 hn _ hD hT =>
    h ξ κ c B CH CQ Ccap r₁ hadm V P Dp n t s T hs hs2 hn hD hT⟩

/-- **The paired form of the M2 hypothesis, primed**: `V6ReadoutHyp` (`ahm2bDefs.lean:202`) with
`V6At`, `ReadoutHyp` primed. -/
def V6ReadoutHypq (d : ℕ) (hd : 2 ≤ d) {m : ℕ} (Qd : Quadrature d m) : Prop :=
  ∃ (cZ CZ : ℝ), 0 < cZ ∧ ∀ δ : ℝ, 0 < δ → ∃ R : ℕ, V6Atq d Qd cZ CZ δ R ∧ ReadoutHypq d hd Qd R

theorem v6ReadoutHypq_of_v6ReadoutHyp (d : ℕ) (hd : 2 ≤ d) {m : ℕ} (Qd : Quadrature d m)
    (h : V6ReadoutHyp d hd Qd) : V6ReadoutHypq d hd Qd := by
  obtain ⟨cZ, CZ, hcZ, h⟩ := h
  refine ⟨cZ, CZ, hcZ, fun δ hδ => ?_⟩
  obtain ⟨R, h6, hR⟩ := h δ hδ
  exact ⟨R, v6Atq_of_v6At d Qd cZ CZ δ R h6, readoutHypq_of_readoutHyp d hd Qd R hR⟩

end CritFPTAS.AH
