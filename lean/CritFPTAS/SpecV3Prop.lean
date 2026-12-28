import CritFPTAS.SpecV3Defs
import CritFPTAS.PropositionM1

/-!
# SPEC-V3, part 2: `proposition_accuracy_v3` (accuracy from `ApproxHypT` and the four V3 specs)

Design and frozen hashes: `formalization/reports/SPECV3-design.md`.
Source: `reports/simplify/COMPUTABLE-SIMPLIFIED.md` §3 Step 1:

    theorem proposition_accuracy_v3 (hAH : ApproxHypT d hd) :
      ∃ r tab tabsF c (a CJ : ℝ) (k₀ : ℕ), 0 < a ∧ 0 ≤ CJ ∧
        ∀ cp lo ci dampP, CompressSpecTAt hd a CJ k₀ cp → LinOracleSpecCCP lo →
          ContactIntSpecTAt hd tab a CJ k₀ ci → DampSpecT dampP → (accuracy, as now)

## How the frozen chain is generalized (judgment call J1 of the design report)

The synthesis asks to generalize the ~12 chain theorems by a predicate `Good` on objectives (old
chain: `Good := True`).  Here the generalization is obtained **without re-proving the chain**, by
patching (reuse first, LOCAL_WORKFLOW §4a):

* `patchLO lo loF` answers with `lo` on `LayerCCP` objectives (`Good := LayerCCP`) and with a
  fallback `loF` elsewhere; `patchCP`/`patchCI` answer with the V3 procedure on tables with the
  run's constants `(a, CJ, k₀)` and with a fallback elsewhere.  With the proved fallbacks
  `LOT.linOracleMin`, `I4.exists_contactIntSpecT`, `I5.exists_compressSpecT`, the patched
  procedures meet the **frozen** v2 specs (`linOracleSpecT_patchLO`, `compressSpecT_patchCP`,
  `contactIntSpecT_patchCI`).
* On the run the patched and the V3 procedures agree (`repIterT_patch_eq`,
  `fptasEstT_patch_eq`): every table of the run has the constants `(a, CJ, ⌊C⌋)` of `UADATBody`,
  every iterate is good (`repIterT_good`, frozen), so every contact output met by the oracle is
  `LayerCCP` (the CCP clause of `ContactIntSpecTAt`).
* Hence the frozen `algorithmT_accuracy` and `run_size_polyT`, applied to the patched procedures,
  give `algorithmT_accuracy_v3` and `fptasT_of_specs_v3`, and `proposition_accuracy_v3` follows as
  `proposition_accuracyT` does.  The patched procedures appear only inside proofs; every statement
  is about the V3 procedures themselves.

## Targets

* `algorithmT_accuracy_v3` — from `UADATBody hd tab K C a CJ tabsF`: constants `c` such that every
  quadruple meeting the V3 specs **at `(a, CJ, ⌊C⌋₊)`** has relative error `≤ ε`.
* `fptasT_of_specs_v3` — the same with the polynomial step-count and size bound `RunPolyBoundT`.
* **`proposition_accuracy_v3`** — the §3 Step 1 statement (only analytic hypothesis `ApproxHypT`).
* `proposition_fptasT_v3` — the same with `RunPolyBoundT`.
* `proposition_accuracy_v3_prec` — precision families (`PrecFamSpecV3`): some precision `p` works.
* `proposition_accuracy_v3_step8` — the same for table-indexed families (the Step 8 shape; review
  v1, P6).
* `proposition_accuracy_v3_of_m1` — composed with M1 (`AH.m1_approxHypT_paired`).
* `SpecV3.repIterT_good_v3` — every iterate of the V3 run is good (review v1, P3; for the cost
  layer).

## What this is NOT

* No procedure here is computable and no running time is claimed; the V3 specs are hypotheses
  about arbitrary functions.  Satisfiability of the V3 specs (P16) is `SpecV3NonVac.lean`.
* `ApproxHypT` is assumed (M1 reduces it to `I2Hyp`, `V9Hyp`, `V6CoefRead`).
* Scope as in `Proposition.lean`.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS

open Finset
open scoped RealInnerProductSpace

namespace SpecV3

variable {d : ℕ}

/-! ## The patched procedures (proof devices) -/

open Classical in
/-- The oracle `lo` on `LayerCCP` objectives, the fallback `loF` elsewhere. -/
noncomputable def patchLO (lo loF : LinOracleProcT d) : LinOracleProcT d :=
  fun V _ _ o t η => if o.LayerCCP t then lo V o t η else loF V o t η

open Classical in
/-- The compression `cp` on tables with the constants `(a, CJ, k₀)`, the fallback elsewhere. -/
noncomputable def patchCP (cp cpF : CompressProcT d) (a CJ : ℝ) (k₀ : ℕ) : CompressProcT d :=
  fun V _ _ P 𝔗 t m η => if TabConst a CJ k₀ 𝔗 then cp V P 𝔗 t m η else cpF V P 𝔗 t m η

open Classical in
/-- The contact integrator `ci` on table families with the constants `(a, CJ, k₀)`, the fallback
elsewhere. -/
noncomputable def patchCI (ci ciF : ContactIntProcT d) (a CJ : ℝ) (k₀ : ℕ) : ContactIntProcT d :=
  fun V _ _ P tabs Lv x t η =>
    if ∀ t', TabConst a CJ k₀ (tabs t') then ci V P tabs Lv x t η else ciF V P tabs Lv x t η

/-! ## Equations of the patched procedures -/

theorem patchLO_of {lo loF : LinOracleProcT d} {V : Type} [Fintype V] [DecidableEq V]
    {o : ObjRepT V d} {t : ℕ} (η : ℚ) (h : o.LayerCCP t) : patchLO lo loF V o t η = lo V o t η := by
  unfold patchLO; exact if_pos h

theorem patchLO_of_not {lo loF : LinOracleProcT d} {V : Type} [Fintype V] [DecidableEq V]
    {o : ObjRepT V d} {t : ℕ} (η : ℚ) (h : ¬ o.LayerCCP t) :
    patchLO lo loF V o t η = loF V o t η := by
  unfold patchLO; exact if_neg h

theorem patchCP_of {cp cpF : CompressProcT d} {a CJ : ℝ} {k₀ : ℕ} {V : Type} [Fintype V]
    [DecidableEq V] {P : DirectedProblem V d} {𝔗 : PublicTable V d} {t : ℕ} {m : MixRepT V d}
    {η : ℚ} (h : TabConst a CJ k₀ 𝔗) : patchCP cp cpF a CJ k₀ V P 𝔗 t m η = cp V P 𝔗 t m η := by
  unfold patchCP; exact if_pos h

theorem patchCP_of_not {cp cpF : CompressProcT d} {a CJ : ℝ} {k₀ : ℕ} {V : Type} [Fintype V]
    [DecidableEq V] {P : DirectedProblem V d} {𝔗 : PublicTable V d} {t : ℕ} {m : MixRepT V d}
    {η : ℚ} (h : ¬ TabConst a CJ k₀ 𝔗) :
    patchCP cp cpF a CJ k₀ V P 𝔗 t m η = cpF V P 𝔗 t m η := by
  unfold patchCP; exact if_neg h

theorem patchCI_of {ci ciF : ContactIntProcT d} {a CJ : ℝ} {k₀ : ℕ} {V : Type} [Fintype V]
    [DecidableEq V] {P : DirectedProblem V d} {tabs : ℕ → PublicTable V d} {Lv : ℕ}
    {x : LPair V d Lv} {t : ℕ} {η : ℚ} (h : ∀ t', TabConst a CJ k₀ (tabs t')) :
    patchCI ci ciF a CJ k₀ V P tabs Lv x t η = ci V P tabs Lv x t η := by
  unfold patchCI; exact if_pos h

theorem patchCI_of_not {ci ciF : ContactIntProcT d} {a CJ : ℝ} {k₀ : ℕ} {V : Type} [Fintype V]
    [DecidableEq V] {P : DirectedProblem V d} {tabs : ℕ → PublicTable V d} {Lv : ℕ}
    {x : LPair V d Lv} {t : ℕ} {η : ℚ} (h : ¬ ∀ t', TabConst a CJ k₀ (tabs t')) :
    patchCI ci ciF a CJ k₀ V P tabs Lv x t η = ciF V P tabs Lv x t η := by
  unfold patchCI; exact if_neg h

/-! ## N2–N4: the patched procedures meet the frozen v2 specs -/

/-- **N2.** -/
theorem linOracleSpecT_patchLO {lo loF : LinOracleProcT d} (hlo : LinOracleSpecCCP lo)
    (hF : LinOracleSpecT loF) : LinOracleSpecT (patchLO lo loF) := by
  obtain ⟨C1, h1⟩ := hlo
  obtain ⟨C2, h2⟩ := hF
  refine ⟨max C1 C2, fun V _ _ o t η hη => ?_⟩
  have hX : 0 < o.size + t + ⌈η⁻¹⌉₊ + 2 := by omega
  by_cases hc : o.LayerCCP t
  · rw [patchLO_of η hc]
    obtain ⟨ha, hg, hacc, hs⟩ := h1 V o t η hη
    exact ⟨ha, hg, hacc hc, hs.trans (Nat.pow_le_pow_right hX (le_max_left _ _))⟩
  · rw [patchLO_of_not η hc]
    obtain ⟨ha, hg, hacc, hs⟩ := h2 V o t η hη
    exact ⟨ha, hg, hacc, hs.trans (Nat.pow_le_pow_right hX (le_max_right _ _))⟩

/-- **N3.** -/
theorem compressSpecT_patchCP (hd : 2 ≤ d) {cp cpF : CompressProcT d} {a CJ : ℝ} {k₀ : ℕ}
    (hcp : CompressSpecTAt hd a CJ k₀ cp) (hF : CompressSpecT hd cpF) :
    CompressSpecT hd (patchCP cp cpF a CJ k₀) := by
  intro a' CJ' k₀' ha' hCJ'
  obtain ⟨C1, h1⟩ := hcp
  obtain ⟨C2, h2⟩ := hF a' CJ' k₀' ha' hCJ'
  refine ⟨max C1 C2, fun V _ _ P 𝔗 t m η hη htc hm hg => ?_⟩
  by_cases hc : TabConst a CJ k₀ 𝔗
  · rw [patchCP_of hc]
    obtain ⟨ha1, hg1, hs1, he1⟩ := h1 V P 𝔗 t m η hη hc hm hg
    exact ⟨ha1, hg1, fun K Ns mm B hTB => (hs1 K Ns mm B hTB).trans
      (Nat.pow_le_pow_right (by omega) (le_max_left _ _)), he1⟩
  · rw [patchCP_of_not hc]
    obtain ⟨ha1, hg1, hs1, he1⟩ := h2 V P 𝔗 t m η hη htc hm hg
    exact ⟨ha1, hg1, fun K Ns mm B hTB => (hs1 K Ns mm B hTB).trans
      (Nat.pow_le_pow_right (by omega) (le_max_right _ _)), he1⟩

/-- **N4.** -/
theorem contactIntSpecT_patchCI (hd : 2 ≤ d) {rt : ℕ} (tab : LocalTable d rt)
    {ci ciF : ContactIntProcT d} {a CJ : ℝ} {k₀ : ℕ} (hci : ContactIntSpecTAt hd tab a CJ k₀ ci)
    (hF : ContactIntSpecT hd tab ciF) : ContactIntSpecT hd tab (patchCI ci ciF a CJ k₀) := by
  intro a' CJ' k₀' ha' hCJ'
  obtain ⟨C1, h1⟩ := hci
  obtain ⟨C2, h2⟩ := hF a' CJ' k₀' ha' hCJ'
  refine ⟨max C1 C2, fun V _ _ P tabs Lv x t η ρ hη htc hx1 hx2 hg => ?_⟩
  by_cases hc : ∀ t', TabConst a CJ k₀ (tabs t')
  · rw [patchCI_of hc]
    obtain ⟨⟨hacc, hs⟩, -⟩ := h1 V P tabs Lv x t η ρ hη hc hx1 hx2 hg
    exact ⟨hacc, fun K Ns mm B hTB => (hs K Ns mm B hTB).trans
      (Nat.pow_le_pow_right (by omega) (le_max_left _ _))⟩
  · rw [patchCI_of_not hc]
    obtain ⟨hacc, hs⟩ := h2 V P tabs Lv x t η ρ hη htc hx1 hx2 hg
    exact ⟨hacc, fun K Ns mm B hTB => (hs K Ns mm B hTB).trans
      (Nat.pow_le_pow_right (by omega) (le_max_right _ _))⟩

/-! ## N5–N8: on the run, the patched procedures are the V3 procedures -/

/-- **N5.** At a good state, on tables with the constants, the oracle step of the patched
procedures is that of the V3 procedures (every contact output is `LayerCCP`). -/
theorem linPairT_patch_eq (hd : 2 ≤ d) {rt : ℕ} (tab : LocalTable d rt)
    {ci ciF : ContactIntProcT d} {lo loF : LinOracleProcT d} {a CJ : ℝ} {k₀ : ℕ}
    (hci : ContactIntSpecTAt hd tab a CJ k₀ ci) (V : Type) [Fintype V] [DecidableEq V]
    (P : DirectedProblem V d) (tabs : ℕ → PublicTable V d) (htc : ∀ t, TabConst a CJ k₀ (tabs t))
    {Lv : ℕ} (R ηL : ℚ) (hηL : 0 < ηL) (p : LPair V d Lv) (hp : GoodPairL p) :
    linPairT (patchCI ci ciF a CJ k₀) (patchLO lo loF) V P tabs (scalePairL R p) ηL =
      linPairT ci lo V P tabs (scalePairL R p) ηL := by
  obtain ⟨C, hC⟩ := hci
  have hccp : ∀ t : Fin Lv, (ci V P tabs Lv (scalePairL R p) t ηL).1.LayerCCP t ∧
      (ci V P tabs Lv (scalePairL R p) t ηL).2.LayerCCP t := fun t =>
    (hC V P tabs Lv (scalePairL R p) t ηL ⌈|R|⌉₊ hηL htc (LRep.adm_scale _ hp.1.adm)
      (LRep.adm_scale _ hp.2.adm) (hp.gauge_scale_le R)).2
  refine Prod.ext (funext fun t => ?_) (funext fun t => ?_)
  · show patchLO lo loF V (patchCI ci ciF a CJ k₀ V P tabs Lv (scalePairL R p) t ηL).1 t ηL =
      lo V (ci V P tabs Lv (scalePairL R p) t ηL).1 t ηL
    rw [patchCI_of htc, patchLO_of ηL (hccp t).1]
  · show patchLO lo loF V (patchCI ci ciF a CJ k₀ V P tabs Lv (scalePairL R p) t ηL).2 t ηL =
      lo V (ci V P tabs Lv (scalePairL R p) t ηL).2 t ηL
    rw [patchCI_of htc, patchLO_of ηL (hccp t).2]

/-- **N6.** The representation run of the patched procedures is that of the V3 procedures, on
tables with the constants. -/
theorem repIterT_patch_eq (hd : 2 ≤ d) {rt : ℕ} (tab : LocalTable d rt)
    {cp cpF : CompressProcT d} {lo loF : LinOracleProcT d} {ci ciF : ContactIntProcT d}
    {a CJ : ℝ} {k₀ : ℕ} (ha : 0 < a) (hCJ : 0 ≤ CJ) (hcp : CompressSpecTAt hd a CJ k₀ cp)
    (hcpF : CompressSpecT hd cpF) (hlo : LinOracleSpecCCP lo) (hloF : LinOracleSpecT loF)
    (hci : ContactIntSpecTAt hd tab a CJ k₀ ci) (V : Type) [Fintype V] [DecidableEq V]
    (P : DirectedProblem V d) (tabs : ℕ → PublicTable V d) (htc : ∀ t, TabConst a CJ k₀ (tabs t))
    (Lv : ℕ) (R : ℚ) {γ ηL ηC : ℚ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hηL : 0 < ηL) (hηC : 0 < ηC) :
    ∀ j, repIterT (patchCP cp cpF a CJ k₀) (patchLO lo loF) (patchCI ci ciF a CJ k₀) V P tabs Lv
        R γ ηL ηC j = repIterT cp lo ci V P tabs Lv R γ ηL ηC j := by
  have hgood := repIterT_good (contactInt := patchCI ci ciF a CJ k₀) hd
    (compressSpecT_patchCP hd hcp hcpF) (linOracleSpecT_patchLO hlo hloF) V P tabs ha hCJ htc Lv R
    hγ0 hγ1 hηL hηC
  have hcp' : ∀ (t : ℕ) (m : MixRepT V d) (η : ℚ),
      patchCP cp cpF a CJ k₀ V P (tabs t) t m η = cp V P (tabs t) t m η :=
    fun t m η => patchCP_of (htc t)
  intro j
  induction j with
  | zero => rfl
  | succ j ih =>
    show repStepT (patchCP cp cpF a CJ k₀) (patchLO lo loF) (patchCI ci ciF a CJ k₀) V P tabs R γ
        ηL ηC (repIterT (patchCP cp cpF a CJ k₀) (patchLO lo loF) (patchCI ci ciF a CJ k₀) V P
          tabs Lv R γ ηL ηC j) =
      repStepT cp lo ci V P tabs R γ ηL ηC (repIterT cp lo ci V P tabs Lv R γ ηL ηC j)
    rw [← ih]
    unfold repStepT
    rw [linPairT_patch_eq hd tab hci V P tabs htc R ηL hηL _ (hgood j)]
    simp only [compressPairT, hcp']

/-- **N7.** The estimator of the patched procedures is that of the V3 procedures (every table of
the run has the constants `(a, CJ, ⌊C⌋₊)` of `UADATBody`). -/
theorem fptasEstT_patch_eq (hd : 2 ≤ d) {r : ℕ} (tab : LocalTable d r) {K C a CJ : ℝ}
    (tabsF : TableCon d) (hB : UADATBody hd tab K C a CJ tabsF) (c : AlgConsts) (hK : 1 ≤ c.Kop)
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
  obtain ⟨-, -, ha, hCJ, -, hU⟩ := hB
  obtain ⟨CD, hD'⟩ := hD
  have hN : 1 ≤ ⌈ε⁻¹⌉₊ := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (inv_pos.2 hε)).ne'
  have hε' : 0 < epsRound ε := epsRound_pos hε
  set n := Fintype.card V with hn
  have hγ : 0 < c.gamma d n (epsRound ε) ∧ c.gamma d n (epsRound ε) ≤ 1 :=
    c.gamma_pos_le hd hKb hK (n := n) hN
  have hηL : 0 < c.etaLT d n (epsRound ε) := c.etaLT_pos hd hKb (n := n) hN
  have hηC : 0 < c.etaCT d n (epsRound ε) := c.etaCT_pos hd hKb hK (n := n) hN
  have hs0 : (0 : ℝ) < ((c.s d n (epsRound ε) : ℚ) : ℝ) := by
    exact_mod_cast c.s_pos n hd hKb hε'
  have hs2 : ((c.s d n (epsRound ε) : ℚ) : ℝ) < 1 / 2 := by
    have h14 : ((c.s d n (epsRound ε) : ℚ) : ℝ) ≤ ((1 / 4 : ℚ) : ℝ) := Rat.cast_le.2 (c.s_le n)
    norm_num at h14
    linarith
  have key : ∀ (P : DirectedProblem V d),
      repZhatT c tabsF dampP (patchCP cp cpF a CJ ⌊C⌋₊) (patchLO lo loF)
        (patchCI ci ciF a CJ ⌊C⌋₊) V P n (epsRound ε) =
      repZhatT c tabsF dampP cp lo ci V P n (epsRound ε) := by
    intro P
    have hPn : P.S.card ≤ n := Finset.card_le_univ _
    have hDp := (hD' V P n hPn).1
    obtain ⟨hres, -⟩ := hU V P (dampP V P n) n (c.s d n (epsRound ε)) hs0 hs2 hPn hDp
    have htc : ∀ t, TabConst a CJ ⌊C⌋₊ (tabsF P (dampP V P n) n (c.s d n (epsRound ε) : ℝ) t) :=
      fun t => TabConst.of_tableRes (hres t)
    unfold repZhatT
    rw [repIterT_patch_eq hd tab ha hCJ hcp hcpF hlo hloF hci V P _ htc n _ hγ.1.le hγ.2 hηL hηC]
  unfold fptasEstT zhatFamT
  congr 1
  funext T u
  split_ifs with h
  · exact key _
  · rfl

/-- **N8.** The polynomial bound of the patched run transfers to the V3 run. -/
theorem runPolyBoundT_patch (hd : 2 ≤ d) {r : ℕ} (tab : LocalTable d r) {K C a CJ : ℝ}
    (tabsF : TableCon d) (hB : UADATBody hd tab K C a CJ tabsF) (c : AlgConsts) (hK : 1 ≤ c.Kop)
    (hKb : 1 ≤ c.Kb) {cp cpF : CompressProcT d} {lo loF : LinOracleProcT d}
    {ci ciF : ContactIntProcT d}
    (hcp : CompressSpecTAt hd a CJ ⌊C⌋₊ cp) (hcpF : CompressSpecT hd cpF)
    (hlo : LinOracleSpecCCP lo) (hloF : LinOracleSpecT loF)
    (hci : ContactIntSpecTAt hd tab a CJ ⌊C⌋₊ ci) {D : ℕ}
    (h : RunPolyBoundT c tabsF (patchCP cp cpF a CJ ⌊C⌋₊) (patchLO lo loF)
      (patchCI ci ciF a CJ ⌊C⌋₊) D) :
    RunPolyBoundT c tabsF cp lo ci D := by
  obtain ⟨-, -, ha, hCJ, -, hU⟩ := hB
  intro V _ _ P Dp N hN hDp
  obtain ⟨hsteps, hj⟩ := h V P Dp N hN hDp
  refine ⟨hsteps, fun j => ?_⟩
  set n := Fintype.card V with hn
  have hε := epsN_pos hN
  have hs0 : (0 : ℝ) < ((c.s d n (epsN N) : ℚ) : ℝ) := by exact_mod_cast c.s_pos n hd hKb hε
  have hs2 : ((c.s d n (epsN N) : ℚ) : ℝ) < 1 / 2 := by
    have h14 : ((c.s d n (epsN N) : ℚ) : ℝ) ≤ ((1 / 4 : ℚ) : ℝ) := Rat.cast_le.2 (c.s_le n)
    norm_num at h14
    linarith
  have hPn : P.S.card ≤ n := Finset.card_le_univ _
  obtain ⟨hres, -⟩ := hU V P Dp n (c.s d n (epsN N)) hs0 hs2 hPn hDp
  have htc : ∀ t, TabConst a CJ ⌊C⌋₊ (tabsF P Dp n (c.s d n (epsN N) : ℝ) t) :=
    fun t => TabConst.of_tableRes (hres t)
  obtain ⟨hγ0, hγ1⟩ := c.gamma_pos_le hd hKb hK (n := n) hN
  have hηL := c.etaLT_pos hd hKb (n := n) hN
  have hηC := c.etaCT_pos hd hKb hK (n := n) hN
  have hrun : ∀ j, runT c tabsF (patchCP cp cpF a CJ ⌊C⌋₊) (patchLO lo loF)
      (patchCI ci ciF a CJ ⌊C⌋₊) V P Dp N j = runT c tabsF cp lo ci V P Dp N j :=
    repIterT_patch_eq hd tab ha hCJ hcp hcpF hlo hloF hci V P _ htc n _ hγ0.le hγ1 hηL hηC
  have hgood : GoodPairL (runT c tabsF cp lo ci V P Dp N j) := by
    rw [← hrun j]
    exact repIterT_good (contactInt := patchCI ci ciF a CJ ⌊C⌋₊) hd
      (compressSpecT_patchCP hd hcp hcpF) (linOracleSpecT_patchLO hlo hloF) V P _ ha hCJ htc n _
      hγ0.le hγ1 hηL hηC j
  obtain ⟨h1, h2⟩ := hj j
  rw [hrun j] at h1 h2
  refine ⟨h1, fun t => ?_⟩
  obtain ⟨h3, h4⟩ := h2 t
  rw [patchCI_of htc] at h3
  rw [linPairT_patch_eq hd tab hci V P _ htc _ _ hηL _ hgood] at h4
  exact ⟨h3, h4⟩

/-- **N18 (statement review v1, P3). Every iterate of the V3 run is good** (the V3 form of the
frozen `repIterT_good`; the cost layer needs it to apply the per-call hypotheses of `contactQ` and
`lmoPerc`: admissibility, gauge `≤ ⌈|R|⌉` after `scalePairL R`).  From N6 and `repIterT_good`
applied to the patched procedures (proof by the statement reviewer, `scratch/specv3rev`). -/
theorem repIterT_good_v3 (hd : 2 ≤ d) {rt : ℕ} (tab : LocalTable d rt)
    {cp : CompressProcT d} {lo : LinOracleProcT d} {ci : ContactIntProcT d}
    {a CJ : ℝ} {k₀ : ℕ} (ha : 0 < a) (hCJ : 0 ≤ CJ) (hcp : CompressSpecTAt hd a CJ k₀ cp)
    (hlo : LinOracleSpecCCP lo) (hci : ContactIntSpecTAt hd tab a CJ k₀ ci)
    (V : Type) [Fintype V] [DecidableEq V]
    (P : DirectedProblem V d) (tabs : ℕ → PublicTable V d) (htc : ∀ t, TabConst a CJ k₀ (tabs t))
    (Lv : ℕ) (R : ℚ) {γ ηL ηC : ℚ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hηL : 0 < ηL) (hηC : 0 < ηC) :
    ∀ j, GoodPairL (repIterT cp lo ci V P tabs Lv R γ ηL ηC j) := by
  obtain ⟨cpF, hcpF⟩ := I5.exists_compressSpecT hd
  obtain ⟨ciF, -⟩ := I4.exists_contactIntSpecT hd tab
  intro j
  rw [← repIterT_patch_eq (ciF := ciF) hd tab ha hCJ hcp hcpF hlo LOT.linOracleSpecT_linOracleMin
    hci V P tabs htc Lv R hγ0 hγ1 hηL hηC j]
  exact repIterT_good hd (compressSpecT_patchCP hd hcp hcpF)
    (linOracleSpecT_patchLO hlo LOT.linOracleSpecT_linOracleMin) V P tabs ha hCJ htc Lv R hγ0 hγ1
    hηL hηC j

end SpecV3

open SpecV3

/-! ## Targets -/

section Targets

variable {d : ℕ}

/-- **Accuracy of the v2 estimator under the V3 specifications** (COMPUTABLE-SIMPLIFIED.md §3
Step 1: "Generalize the chain by a predicate `Good` on objectives … Expose `(a, CJ, ⌊C⌋₊)` from
`UADATBody`").  From the body of `ua_to_da_T`'s conclusion there are natural constants `c` such
that for every quadruple of procedures meeting `CompressSpecTAt`, `LinOracleSpecCCP`,
`ContactIntSpecTAt` at the run's table constants `(a, CJ, ⌊C⌋₊)` and `DampSpecT`, on every graph of
maximum degree `≤ d + 1`, every complete duplicate-free order and every rational `ε ∈ (0, 1]`,
`|fptasEstT / Z − 1| ≤ ε`. -/
theorem algorithmT_accuracy_v3 (hd : 2 ≤ d) {r : ℕ} (tab : LocalTable d r) {K C a CJ : ℝ}
    (tabsF : TableCon d) (hB : UADATBody hd tab K C a CJ tabsF) :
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
  obtain ⟨c, hK, hKb, hCg, hacc⟩ := algorithmT_accuracy hd tab tabsF hB
  refine ⟨c, hK, hKb, hCg, ?_⟩
  intro cp lo ci dampP hcp hlo hci hD V _ _ G _ nbl hnbl hnodup hdeg order hord hnd ε hε hε1
  obtain ⟨cpF, hcpF⟩ := I5.exists_compressSpecT hd
  obtain ⟨ciF, hciF⟩ := I4.exists_contactIntSpecT hd tab
  have hloF := LOT.linOracleSpecT_linOracleMin (d := d)
  have h := hacc (patchCP cp cpF a CJ ⌊C⌋₊) (patchLO lo LOT.linOracleMin)
    (patchCI ci ciF a CJ ⌊C⌋₊) dampP (compressSpecT_patchCP hd hcp hcpF)
    (linOracleSpecT_patchLO hlo hloF) (contactIntSpecT_patchCI hd tab hci hciF) hD G nbl hnbl
    hnodup hdeg order hord hnd ε hε hε1
  rwa [fptasEstT_patch_eq hd tab tabsF hB c hK hKb hcp hcpF hlo hloF hci hD G nbl hnbl hnodup hdeg
    order ε hε] at h

/-- **Accuracy and polynomial sizes under the V3 specifications** (the V3 form of
`fptasT_of_specs`, AlgTCost). -/
theorem fptasT_of_specs_v3 (hd : 2 ≤ d) {r : ℕ} (tab : LocalTable d r) {K C a CJ : ℝ}
    (tabsF : TableCon d) (hB : UADATBody hd tab K C a CJ tabsF) :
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
  obtain ⟨c, hK, hKb, hCg, hacc⟩ := algorithmT_accuracy_v3 hd tab tabsF hB
  refine ⟨c, fun cp lo ci dampP hcp hlo hci hD => ⟨hacc cp lo ci dampP hcp hlo hci hD, ?_⟩⟩
  obtain ⟨cpF, hcpF⟩ := I5.exists_compressSpecT hd
  obtain ⟨ciF, hciF⟩ := I4.exists_contactIntSpecT hd tab
  have hloF := LOT.linOracleSpecT_linOracleMin (d := d)
  obtain ⟨D, hD'⟩ := run_size_polyT hd tab tabsF hB (compressSpecT_patchCP hd hcp hcpF)
    (linOracleSpecT_patchLO hlo hloF) (contactIntSpecT_patchCI (ciF := ciF) hd tab hci hciF) c hK
    hKb hCg
  exact ⟨D, runPolyBoundT_patch hd tab tabsF hB c hK hKb hcp hcpF hlo hloF hci hD'⟩

/-- **algorithm.md §2 Proposition — accuracy part, V3 specifications** (COMPUTABLE-SIMPLIFIED.md
§3 Step 1, `proposition_accuracy_v3`).  The only analytic hypothesis is `ApproxHypT`; the table
constants `(a, CJ, k₀)` are exposed before the procedures (decision Q1), and the procedures are
required to meet the V3 specs only at these constants. -/
theorem proposition_accuracy_v3 (hd : 2 ≤ d) (hAH : ApproxHypT d hd) :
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
    (uadatConcl_iff hd).1 (ua_to_da_T hd (hypm hd) hAH : UADATConcl d hd)
  obtain ⟨c, -, -, -, hc⟩ := algorithmT_accuracy_v3 hd tab tabsF hB
  exact ⟨r, tab, tabsF, c, a, CJ, ⌊C⌋₊, hB.2.2.1, hB.2.2.2.1, hc⟩

/-- **The V3 Proposition with polynomial sizes** (accuracy and `RunPolyBoundT`). -/
theorem proposition_fptasT_v3 (hd : 2 ≤ d) (hAH : ApproxHypT d hd) :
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
    (uadatConcl_iff hd).1 (ua_to_da_T hd (hypm hd) hAH : UADATConcl d hd)
  obtain ⟨c, hc⟩ := fptasT_of_specs_v3 hd tab tabsF hB
  exact ⟨r, tab, tabsF, c, a, CJ, ⌊C⌋₊, hB.2.2.1, hB.2.2.2.1, hc⟩

/-- **The V3 Proposition for precision families** (COMPUTABLE-SIMPLIFIED.md §1.1(A): "'∃ concrete
`fptasAlg`' becomes '∃ `p : Prec`, the concrete `fptasAlg p` is an FPTAS'"; §3 Step 8).  For
families meeting `PrecFamSpecV3`, some precision `p` (chosen after the table constants) gives
relative error `≤ ε`.

The local table `tab` is existential, so a concrete contact family that depends on the table must
be indexed by it, `contactQ : LocalTable d r → Prec → ContactIntProcT d`, and instantiated at the
`tab` of this theorem; `proposition_accuracy_v3_step8` below is this composition (statement review
v1, P6). -/
theorem proposition_accuracy_v3_prec (hd : 2 ≤ d) (hAH : ApproxHypT d hd) :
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
  obtain ⟨r, tab, tabsF, c, a, CJ, k₀, ha, hCJ, h⟩ := proposition_accuracy_v3 hd hAH
  refine ⟨r, tab, tabsF, c, fun compressF lo contactF dampP hF hlo hD => ?_⟩
  obtain ⟨p, hcp, hci⟩ := hF.exists_prec a CJ k₀ ha hCJ
  exact ⟨p, h (compressF p) lo (contactF p) dampP hcp hlo hci hD⟩

/-- **The Step 8 shape** (COMPUTABLE-SIMPLIFIED.md §3 Step 8; statement review v1, P6): table-indexed
procedure families (`contactQ` may depend on the local table, which `proposition_accuracy_v3_prec`
chooses existentially) that meet `PrecFamSpecV3` at every table compose with T3 into one statement
about the concrete procedures (proof by the statement reviewer, `scratch/specv3rev`, `step8_shape`). -/
theorem proposition_accuracy_v3_step8 (hd : 2 ≤ d) (hAH : ApproxHypT d hd)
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
  obtain ⟨r, tab, tabsF, c, h⟩ := proposition_accuracy_v3_prec hd hAH
  obtain ⟨p, hp⟩ := h compressQ lmoPerc (contactQ tab) dampQ (hF tab) hlo hD
  exact ⟨r, tab, tabsF, c, p, hp⟩

/-- **The V3 Proposition from the three named analytic inputs of M1** (as
`proposition_accuracy_of_m1`, PropositionM1). -/
theorem proposition_accuracy_v3_of_m1 (hd : 2 ≤ d) {m : ℕ} (Qd : AH.Quadrature d m)
    (hI2 : AH.I2Hyp d Qd) (hV9 : AH.V9Hyp d hd) (hV6R : AH.V6CoefRead d hd Qd) :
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
  proposition_accuracy_v3 hd (AH.m1_approxHypT_paired d hd Qd hI2 hV9 hV6R)

end Targets

end CritFPTAS
