import CritFPTAS.SpecV3Endpoint
import CritFPTAS.SpecV3Prop

/-!
# SPEC-V3 node E1: the endpoint bound on the V3 run (`runEndpointBoundT_v3`)

Frozen statement: `lean/CritFPTAS/SpecV3Nodes.lean:49` (`CritFPTAS.SpecV3.runEndpointBoundT_v3`,
skeleton sha256 `373316238f5eb6f2510127000dd7ebade6e3532c5ab0c8eb4e9ca6d30c1c1e19`); design, plan and
prover log: `formalization/reports/SPECV3-design.md` §11.3–§11.7.  This node assumes no other node
(`may_assume = []`); it imports only the sorry-free modules `SpecV3Endpoint`, `SpecV3Prop` (and,
through them, `SpecV3Defs` and the root), never `SpecV3Nodes`.

## Proof (all reused, no new infrastructure)

1. **Iterate sizes.** The four lines of `fptasT_of_specs_v3`: the patched procedures meet the frozen
   v2 specs (`compressSpecT_patchCP`, `linOracleSpecT_patchLO`, `contactIntSpecT_patchCI`, with the
   fallbacks `I5.exists_compressSpecT`, `LOT.linOracleSpecT_linOracleMin`,
   `I4.exists_contactIntSpecT`), so the frozen `run_size_polyT` applies, and `runPolyBoundT_patch`
   transfers its bound to the V3 run: `RunPolyBoundT … D0`, whose iterate clause bounds
   `(runT … j).1.size + (runT … j).2.size ≤ (n + N + 2)^D0`.
2. **Per-problem setup**, copied from `run_size_polyT` (`TabConst.of_tableRes`,
   `tabBound_of_tableRes`, `AlgConsts.tabW_le`, `AlgConsts.gamma_pos_le`).
3. **Goodness** of every iterate: `SpecV3.repIterT_good_v3` (N18).
4. **The endpoint clause** `ContactEndpointAt` at `x := scalePairL R (runT … j)`, `ρ := ⌈|R|⌉₊`
   (argument pattern of N5 `linPairT_patch_eq`: `LRep.adm_scale`, `GoodPairL.gauge_scale_le`) gives
   the bound `X ^ C_E` with
   `X ≤ n + W' + (n + N + 2)^D0 (1 + sizeQ R) + ⌈R⌉ + n + n + ⌈1/ηL⌉ + 2` (`LRep.size_scale_le`).
5. **Polynomial calculus** of `AlgCost` (`PolyQ.add/mul/pow/le_pow`, `PolyQ.natN`,
   `AlgConsts.poly_R`, `AlgConsts.poly_ceil`, `AlgConsts.poly_etaLTInv`,
   `AlgConsts.poly_sizeQ_R`), as in `run_size_polyT`; `(n + N + 2)^D0` is `PolyQ` by definition
   (`runEndpointBoundT_v3_polyX`).
6. **Monotonicity** of `EndpointLE` in the bound (`runEndpointBoundT_v3_endpointLE_mono`,
   `pow_le_pow_left₀`).

## Hypotheses

Exactly those of the frozen statement (no additional hypothesis).
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS

open Finset
open CriticalCounting.Ising.Cost (sizeQ)

namespace SpecV3N

open SpecV3

variable {d : ℕ}

/-- **Monotonicity of the endpoint bound** in the bound `B` (`B ≥ 0`). -/
theorem runEndpointBoundT_v3_endpointLE_mono {V : Type*} {o : ObjRepT V d} {B B' : ℝ}
    (h : o.EndpointLE B) (hB : 0 ≤ B) (hBB : B ≤ B') : o.EndpointLE B' :=
  ⟨h.1.trans (pow_le_pow_left₀ hB hBB 2), h.2.trans (pow_le_pow_left₀ hB hBB 2)⟩

/-- `(n + N + 2)^D` is a polynomially bounded quantity (straight from the definition of `PolyQ`). -/
theorem runEndpointBoundT_v3_polyX (D : ℕ) : PolyQ (fun n N => ((n : ℚ) + N + 2) ^ D) :=
  ⟨1, D, zero_le_one, fun n N _ => ⟨by positivity, by simp⟩⟩

/-- **E1. The endpoint bound on the V3 run** — the frozen statement
`CritFPTAS.SpecV3.runEndpointBoundT_v3` (`SpecV3Nodes.lean:49`), verbatim (COMPUTABLE-SIMPLIFIED.md
§1.2 status table: "on the run, `c(o) ≤ poly` (via `a5_term_decomp`, `Σ|σ| ≤ C₁(ρ+1)`, and CIT-N
endpoints) [SKETCH], cost layer"; statement review v1, P1: "a run-level theorem in the style of
`RunPolyBoundT` stating that under `ContactEndpointAt` every oracle input on the V3 run has
`c(o) ≤ (n+N+2)^D`"). -/
theorem runEndpointBoundT_v3_proof (hd : 2 ≤ d) {r : ℕ} (tab : LocalTable d r) {K C a CJ : ℝ}
    (tabsF : TableCon d) (hB : UADATBody hd tab K C a CJ tabsF) {compress : CompressProcT d}
    {linOracle : LinOracleProcT d} {contactInt : ContactIntProcT d}
    (hcp : CompressSpecTAt hd a CJ ⌊C⌋₊ compress) (hlo : LinOracleSpecCCP linOracle)
    (hci : ContactIntSpecTAt hd tab a CJ ⌊C⌋₊ contactInt)
    (hE : ContactEndpointAt a CJ ⌊C⌋₊ contactInt) (c : AlgConsts) (hK : 1 ≤ c.Kop)
    (hKb : 1 ≤ c.Kb) (hCg : C ≤ (c.Cg : ℝ)) :
    ∃ D : ℕ, RunEndpointBoundT c tabsF compress linOracle contactInt D := by
  -- (1) polynomial iterate sizes on the V3 run (the four lines of `fptasT_of_specs_v3`)
  obtain ⟨D0, hP⟩ : ∃ D0 : ℕ, RunPolyBoundT c tabsF compress linOracle contactInt D0 := by
    obtain ⟨cpF, hcpF⟩ := I5.exists_compressSpecT hd
    obtain ⟨ciF, hciF⟩ := I4.exists_contactIntSpecT hd tab
    have hloF := LOT.linOracleSpecT_linOracleMin (d := d)
    obtain ⟨D, hD'⟩ := run_size_polyT hd tab tabsF hB (compressSpecT_patchCP hd hcp hcpF)
      (linOracleSpecT_patchLO hlo hloF) (contactIntSpecT_patchCI (ciF := ciF) hd tab hci hciF) c
      hK hKb hCg
    exact ⟨D, runPolyBoundT_patch hd tab tabsF hB c hK hKb hcp hcpF hlo hloF hci hD'⟩
  obtain ⟨CE, hCE⟩ := hE
  obtain ⟨-, hC0, ha, hCJ, -, hU⟩ := hB
  set Kn := ⌊C⌋₊
  -- (5) the polynomial ingredients (as in `run_size_polyT`)
  have pR := c.poly_R hd hKb
  have pW : PolyQ (fun n N => (⌈c.R d n (epsN N) ^ Kn * c.R d n (epsN N) ^ (Kn * qEff d) +
      c.R d n (epsN N)⌉₊ : ℚ)) :=
    AlgConsts.poly_ceil (((pR.pow Kn).mul (pR.pow (Kn * qEff d))).add pR)
  have pRc := AlgConsts.poly_ceil pR
  have pL := AlgConsts.poly_ceil (c.poly_etaLTInv hd hKb)
  have pSR := c.poly_sizeQ_R (d := d)
  have two : PolyQ (fun _ _ => (2 : ℚ)) := PolyQ.const (by norm_num)
  have one : PolyQ (fun _ _ => (1 : ℚ)) := PolyQ.const zero_le_one
  have pX := ((((((PolyQ.natN.add pW).add ((runEndpointBoundT_v3_polyX D0).mul
    (one.add pSR))).add pRc).add PolyQ.natN).add PolyQ.natN).add pL).add two
  obtain ⟨D, hD⟩ := (pX.pow CE).le_pow
  refine ⟨D, ?_⟩
  intro V _ _ P Dp N hN hDp j
  -- (2) the per-problem setup (copied from `run_size_polyT`)
  set n := Fintype.card V
  have hε := epsN_pos hN
  set s : ℚ := c.s d n (epsN N)
  have hs0 : (0 : ℝ) < s := by exact_mod_cast c.s_pos n hd hKb hε
  have hs2 : (s : ℝ) < 1 / 2 := by
    have h14 : ((s : ℚ) : ℝ) ≤ ((1 / 4 : ℚ) : ℝ) := Rat.cast_le.2 (c.s_le n)
    norm_num at h14
    linarith
  set tabs := tabsF P Dp n (s : ℝ)
  have hPn : P.S.card ≤ n := Finset.card_le_univ _
  obtain ⟨hres, -⟩ := hU V P Dp n s hs0 hs2 hPn hDp
  have htc : ∀ t, TabConst a CJ Kn (tabs t) := fun t => TabConst.of_tableRes (hres t)
  set Ns := ⌊gaugeExp C n s⌋₊
  set mm := ⌊C * scaleL n s⌋₊
  have htab : ∀ t, TabBound (tabs t) Kn Ns mm Ns := fun t => tabBound_of_tableRes (hres t)
  set W := tabW d Kn Ns mm Ns
  set W' := ⌈c.R d n (epsN N) ^ Kn * c.R d n (epsN N) ^ (Kn * qEff d) + c.R d n (epsN N)⌉₊
  have hWW : W ≤ W' := by
    have h := c.tabW_le hd hKb hε hC0 hCg (n := n)
    have h' : (W : ℚ) ≤ (W' : ℚ) := h.trans (Nat.le_ceil _)
    exact_mod_cast h'
  obtain ⟨hγ0, hγ1⟩ := c.gamma_pos_le hd hKb hK (n := n) hN
  have hηL := c.etaLT_pos hd hKb (n := n) hN
  have hηC := c.etaCT_pos hd hKb hK (n := n) hN
  have hRpos : 0 < c.R d n (epsN N) := by have := c.one_le_R n hd hKb hε; linarith
  -- (3) every iterate of the V3 run is good
  have hgood : GoodPairL (runT c tabsF compress linOracle contactInt V P Dp N j) :=
    SpecV3.repIterT_good_v3 hd tab ha hCJ hcp hlo hci V P tabs htc n (c.R d n (epsN N)) hγ0.le
      hγ1 hηL hηC j
  set p := runT c tabsF compress linOracle contactInt V P Dp N j
  set R := c.R d n (epsN N)
  have hp : p.1.size + p.2.size ≤ (n + N + 2) ^ D0 := ((hP V P Dp N hN hDp).2 j).1
  have hxS : (scalePairL R p).1.size + (scalePairL R p).2.size ≤
      (n + N + 2) ^ D0 * (1 + sizeQ R) := by
    have h1 := LRep.size_scale_le R p.1
    have h2 := LRep.size_scale_le R p.2
    have h3 := Nat.mul_le_mul_right (1 + sizeQ R) hp
    simp only [scalePairL]
    nlinarith
  -- (4) the endpoint clause at the run's arguments
  intro t
  obtain ⟨e1, e2⟩ := hCE V P tabs n (scalePairL R p) t (c.etaLT d n (epsN N)) ⌈|R|⌉₊ hηL htc
    (LRep.adm_scale _ hgood.1.adm) (LRep.adm_scale _ hgood.2.adm) (hgood.gauge_scale_le R) Kn Ns
    mm Ns htab
  rw [abs_of_pos hRpos] at e1 e2
  have hXle : n + W + (scalePairL R p).1.size + (scalePairL R p).2.size + ⌈R⌉₊ + n + (t : ℕ) +
      ⌈(c.etaLT d n (epsN N))⁻¹⌉₊ + 2 ≤
      n + W' + (n + N + 2) ^ D0 * (1 + sizeQ R) + ⌈R⌉₊ + n + n +
        ⌈(c.etaLT d n (epsN N))⁻¹⌉₊ + 2 := by
    have := t.2
    omega
  have hfin : (n + W + (scalePairL R p).1.size + (scalePairL R p).2.size + ⌈R⌉₊ + n + (t : ℕ) +
      ⌈(c.etaLT d n (epsN N))⁻¹⌉₊ + 2) ^ CE ≤ (n + N + 2) ^ D := by
    refine (Nat.pow_le_pow_left hXle CE).trans ?_
    have h' : (((n + W' + (n + N + 2) ^ D0 * (1 + sizeQ R) + ⌈R⌉₊ + n + n +
        ⌈(c.etaLT d n (epsN N))⁻¹⌉₊ + 2) ^ CE : ℕ) : ℚ) ≤ (((n + N + 2) ^ D : ℕ) : ℚ) := by
      push_cast
      exact hD n N hN
    exact_mod_cast h'
  have hfinR : (((n + W + (scalePairL R p).1.size + (scalePairL R p).2.size + ⌈R⌉₊ + n +
      (t : ℕ) + ⌈(c.etaLT d n (epsN N))⁻¹⌉₊ + 2) ^ CE : ℕ) : ℝ) ≤ (((n + N + 2) ^ D : ℕ) : ℝ) :=
    Nat.cast_le.2 hfin
  exact ⟨runEndpointBoundT_v3_endpointLE_mono e1 (Nat.cast_nonneg _) hfinR,
    runEndpointBoundT_v3_endpointLE_mono e2 (Nat.cast_nonneg _) hfinR⟩

/-- The node theorem under the name of the assembly convention (`SPECV3-design.md` §11.5:
`SpecV3.runEndpointBoundT_v3 … := SpecV3N.runEndpointBoundT_v3 hd tab tabsF hB hcp hlo hci hE c hK
hKb hCg`); identical to `runEndpointBoundT_v3_proof`. -/
theorem runEndpointBoundT_v3 (hd : 2 ≤ d) {r : ℕ} (tab : LocalTable d r) {K C a CJ : ℝ}
    (tabsF : TableCon d) (hB : UADATBody hd tab K C a CJ tabsF) {compress : CompressProcT d}
    {linOracle : LinOracleProcT d} {contactInt : ContactIntProcT d}
    (hcp : CompressSpecTAt hd a CJ ⌊C⌋₊ compress) (hlo : LinOracleSpecCCP linOracle)
    (hci : ContactIntSpecTAt hd tab a CJ ⌊C⌋₊ contactInt)
    (hE : ContactEndpointAt a CJ ⌊C⌋₊ contactInt) (c : AlgConsts) (hK : 1 ≤ c.Kop)
    (hKb : 1 ≤ c.Kb) (hCg : C ≤ (c.Cg : ℝ)) :
    ∃ D : ℕ, RunEndpointBoundT c tabsF compress linOracle contactInt D :=
  runEndpointBoundT_v3_proof hd tab tabsF hB hcp hlo hci hE c hK hKb hCg

end SpecV3N

end CritFPTAS
