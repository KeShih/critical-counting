import CritFPTAS.RQ1Defs
import CritFPTAS.specv3N_runEndpointBoundT_v3

/-!
# R-Q1 node proofs: A1–A5 (consumers of the UA-DA-T body at `n := Fintype.card V`)

Frozen statements: `lean/CritFPTAS/RQ1Nodes.lean` (skeleton; sha256 in `RQ1-design.md` §4).
Each theorem below is the frozen node statement verbatim, in namespace `CritFPTAS.RQ1N`, proved by
a **verbatim copy of the frozen root proof** it is named after, with only the asserted edits
listed in `RQ1-design.md` §3 (generator `scratch/rq1/gen/nodes.py`, every edit count asserted).
This file imports only sorry-free modules (`RQ1Defs` and the root).

Copied from: `AlgTBridge.algorithmT_accuracy_raw` (A1), `AlgTCost.run_size_polyT` (A2),
`SpecV3.fptasEstT_patch_eq` (A3), `SpecV3.runPolyBoundT_patch` (A4),
`SpecV3N.runEndpointBoundT_v3_proof` (A5, which uses A2 and A4 from this file).
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS.RQ1N

open Finset
open scoped RealInnerProductSpace
open CriticalCounting.Ising.Cost (sizeQ)
open SpecV3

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
  obtain ⟨hK1, hC0, ha, hCJ, hMB, hU⟩ := hB
  obtain ⟨Cf, hCf, hfit⟩ := hypfit_of_near_minimizer hd hK1
  obtain ⟨Kop, hKop, hopAll⟩ := exists_opBound hd hK1
  refine ⟨⟨⌈Kop⌉₊, ⌈C⌉₊, ⌈Cf⌉₊, ⌈K⌉₊⟩, ?_, ?_, Nat.le_ceil _, ?_⟩
  · have : (1 : ℝ) ≤ (⌈Kop⌉₊ : ℝ) := hKop.trans (Nat.le_ceil _)
    exact_mod_cast this
  · have : (1 : ℝ) ≤ (⌈K⌉₊ : ℝ) := hK1.trans (Nat.le_ceil _)
    exact_mod_cast this
  intro compress linOracle contactInt dampP hC hL hI hD V _ _ G _ nbl hnbl hnodup hdeg order hord
    hnd ε hε hε1
  set c : AlgConsts := ⟨⌈Kop⌉₊, ⌈C⌉₊, ⌈Cf⌉₊, ⌈K⌉₊⟩ with hc
  set n := Fintype.card V with hn
  -- constants
  have hKq : Kop ≤ (c.Kop : ℝ) := Nat.le_ceil _
  have hKq1 : (1 : ℝ) ≤ c.Kop := hKop.trans hKq
  have hCgq : C ≤ (c.Cg : ℝ) := Nat.le_ceil _
  have hCfq : Cf ≤ (c.Cf : ℝ) := Nat.le_ceil _
  have hKbq : K ≤ (c.Kb : ℝ) := Nat.le_ceil _
  have hKbq1 : (1 : ℝ) ≤ c.Kb := hK1.trans hKbq
  have hKb1 : 1 ≤ c.Kb := by exact_mod_cast hKbq1
  -- parameters
  set R := c.R d n ε with hRdef
  set δ := c.delta d n ε with hδdef
  set s := c.s d n ε with hsdef
  set η := c.eta d n ε with hηdef
  have hR1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast c.one_le_R n hd hKb1 hε
  have hR0 : (0 : ℚ) < R := by have := c.one_le_R n hd hKb1 hε; linarith
  have hδ0 : (0 : ℝ) < δ := by exact_mod_cast c.delta_pos n hd hKb1 hε
  have hδ1 : (δ : ℝ) ≤ 1 := by exact_mod_cast c.delta_le_one (d := d) n (ε := ε)
  have hs0 : (0 : ℝ) < s := by exact_mod_cast c.s_pos n hd hKb1 hε
  have hs2 : (s : ℝ) < 1 / 2 := by
    have h14 : ((s : ℚ) : ℝ) ≤ ((1 / 4 : ℚ) : ℝ) := Rat.cast_le.2 (c.s_le n)
    norm_num at h14
    linarith
  have hη0 : (0 : ℝ) < η := by exact_mod_cast c.eta_pos n hd hKb1 hε
  set B : ℝ := fwBound n (R : ℝ) (c.Kop : ℝ) with hBdef
  have hB1 : 1 ≤ B := one_le_fwBound hR1 hKq1
  have hBcast : ((c.B d n ε : ℚ) : ℝ) = B := by
    simp [AlgConsts.B, hBdef, fwBound, hRdef]
  have hγ : ((c.gamma d n ε : ℚ) : ℝ) = fwGamma (δ : ℝ) (c.Kop : ℝ) B := by
    rw [← hBcast]; simp [AlgConsts.gamma, fwGamma, hδdef]
  have hγ0 : 0 < fwGamma (δ : ℝ) (c.Kop : ℝ) B := by unfold fwGamma; positivity
  have hn1 : (0 : ℚ) < (n : ℚ) + 1 := by positivity
  have hηL : 0 < c.etaLT d n ε := by
    have : (0 : ℚ) < δ := by exact_mod_cast hδ0
    unfold AlgConsts.etaLT; rw [← hδdef, ← hRdef]; positivity
  have hηLle : ((c.etaLT d n ε : ℚ) : ℝ) ≤ (δ : ℝ) / (48 * (R : ℝ) * ((n : ℝ) + 1)) := by
    simp [AlgConsts.etaLT, hδdef, hRdef]
  have hξ0 : 0 < fwXi (δ : ℝ) (c.Kop : ℝ) B := by unfold fwXi fwGamma; positivity
  have hηCcast : ((c.etaCT d n ε : ℚ) : ℝ) =
      fwXi (δ : ℝ) (c.Kop : ℝ) B / (2 * (R : ℝ) * ((n : ℝ) + 1)) := by
    rw [← hBcast]
    simp [AlgConsts.etaCT, AlgConsts.xi, AlgConsts.gamma, fwXi, fwGamma, hδdef, hRdef]
  have hηC : 0 < c.etaCT d n ε := by
    have : (0 : ℝ) < ((c.etaCT d n ε : ℚ) : ℝ) := by rw [hηCcast]; positivity
    exact_mod_cast this
  have hsteps : Real.log (8 * B ^ 2 / (5 * (δ : ℝ))) / fwGamma (δ : ℝ) (c.Kop : ℝ) B ≤
      (c.steps d n ε : ℝ) := by
    have hx : 0 < 8 * B ^ 2 / (5 * (δ : ℝ)) := by positivity
    have hlog : Real.log (8 * B ^ 2 / (5 * (δ : ℝ))) ≤ 8 * B ^ 2 / (5 * (δ : ℝ)) := by
      have := Real.log_le_sub_one_of_pos hx; linarith
    have hq : ((8 * c.B d n ε ^ 2 / (5 * c.delta d n ε) / c.gamma d n ε : ℚ) : ℝ) ≤
        (c.steps d n ε : ℝ) := by
      have := Nat.le_ceil (8 * c.B d n ε ^ 2 / (5 * c.delta d n ε) / c.gamma d n ε)
      exact_mod_cast this
    have hqe : ((8 * c.B d n ε ^ 2 / (5 * c.delta d n ε) / c.gamma d n ε : ℚ) : ℝ) =
        8 * B ^ 2 / (5 * (δ : ℝ)) / fwGamma (δ : ℝ) (c.Kop : ℝ) B := by
      rw [← hγ, ← hBcast]; push_cast; rfl
    calc Real.log (8 * B ^ 2 / (5 * (δ : ℝ))) / fwGamma (δ : ℝ) (c.Kop : ℝ) B
        ≤ 8 * B ^ 2 / (5 * (δ : ℝ)) / fwGamma (δ : ℝ) (c.Kop : ℝ) B :=
          div_le_div_of_nonneg_right hlog hγ0.le
      _ ≤ _ := by rw [← hqe]; exact hq
  -- the fitting radius
  set ρ' := Real.sqrt (2 * (c.Cf : ℝ) * n * (s : ℝ) ^ 2 + (δ : ℝ)) with hρ'
  have hρ'2 : ρ' ^ 2 = 2 * (c.Cf : ℝ) * n * (s : ℝ) ^ 2 + (δ : ℝ) :=
    Real.sq_sqrt (by positivity)
  have hρ'0 : 0 ≤ ρ' := Real.sqrt_nonneg _
  have hρη : ρ' ≤ η := by
    have h := c.fit_le_eta_sq n hd hKb1 hε
    have : ρ' ^ 2 ≤ (η : ℝ) ^ 2 := by rw [hρ'2]; exact h
    exact (pow_le_pow_iff_left₀ hρ'0 hη0.le two_ne_zero).1 this
  -- reduce to the real estimator
  have hcast : ((zEstQ (lamcQ d) nbl (zhatFamT c tabsF dampP compress linOracle contactInt G nbl
      hnbl hnodup hdeg ε) Finset.univ order : ℚ) : ℝ) =
      zEst (lamc d) nbl
        (fun T u => ((zhatFamT c tabsF dampP compress linOracle contactInt G nbl hnbl hnodup hdeg
          ε T u : ℚ) : ℝ)) Finset.univ order := by
    rw [zEstQ_cast, lamcQ_cast]
  rw [hcast]
  refine conditional_counting_loss_order hd hKbq1 G nbl hnbl hnodup hdeg _ hρ'0
    (by exact_mod_cast hε) (by exact_mod_cast hε1) ?_ ?_ order hord hnd
  · intro T u hu hdir
    set P := DirectedProblem.ofLists G nbl hnbl hnodup hdeg T u hu hdir with hP
    set b := P.tableFactor tab
    have hPn : P.S.card ≤ n := Finset.card_le_univ _
    have hn0 : 0 < n := lt_of_lt_of_le (card_S_pos P) hPn
    have hb : ∀ t w ℓ, K⁻¹ ≤ b t w ℓ := (hMB V P).1
    have hopK : ∀ x : LState d, (P.toTree hd).loss b x.1 x.2 ≤
        (c.Kop : ℝ) ^ 2 * (P.toTree hd).liveNormSq x := by
      intro x
      have h1 := hopAll P.S.card (P.toTree hd) b hb x
      have h2 : Kop ^ 2 ≤ (c.Kop : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) hKq 2
      have h3 := (P.toTree hd).liveNormSq_nonneg x
      nlinarith
    -- the damping vector and the level tables
    set Dp := dampP V P n with hDpdef
    have hDp : P.DampSandwich (fun v => (Dp v : ℝ)) n := (hD.choose_spec V P n hPn).1
    set tabs := tabsF P Dp n (s : ℝ) with htabs
    obtain ⟨hres, av, vv, hav, hga, hgv, hLA⟩ := hU V P Dp s hs0 hs2 hDp
    have htc : ∀ t, TabConst a CJ ⌊C⌋₊ (tabs t) := fun t => TabConst.of_tableRes (hres t)
    obtain ⟨hdiam, hbd⟩ := feasT_fwBound hd P tabs n b hR1 hKq1 hPn hopK
    -- the run is a near-minimizer over `feasT`
    have hnear := repRunT_near_minimizer hd tab hC hL hI V P tabs hPn ha hCJ htc hR0 hKq1 hB1 hδ0
      hδ1 hγ
      hopK hdiam hbd hηL hηLle hηC (le_of_eq hηCcast) (c.steps d n ε) hsteps
    -- the truncated UA→DA reference
    have hgR := c.gaugeExp_le_R n hd hKb1 hε hCgq
    have hR0' : (0 : ℝ) ≤ gaugeExp C n s := (Real.exp_pos _).le
    have hz : (truncL n av, truncL n vv) ∈ feasT P tabs n (R : ℝ) :=
      ⟨(hga.truncL hR0' n).mono hgR, (hgv.truncL hR0' n).mono hgR, vanishFrom_truncL n av,
        vanishFrom_truncL n vv⟩
    set out := (R : ℝ) • evalPairL P tabs (repIterT compress linOracle contactInt V P tabs n R
      (c.gamma d n ε) (c.etaLT d n ε) (c.etaCT d n ε) (c.steps d n ε)) with hout
    have hout' := hnear _ hz
    have hroot1 : truncL n av 0 (hroot d) = 1 := by simp [truncL, hn0, hav]
    have hrefl : (P.toTree hd).fitLoss b (truncL n av, truncL n vv) =
        (P.toTree hd).loss b (truncL n av) (truncL n vv) := by
      simp only [DeletionTree.fitLoss, pinRoot_of_root (x := (truncL n av, truncL n vv)) hroot1]
    rw [hrefl] at hout'
    have hfl := hfit P.S.card (P.toTree hd) b hb (truncL n av) (truncL n vv) (pinRoot out).1
      (pinRoot out).2 s δ hs0.le (hLA.truncL hPn) hout'
    have hMBq : MomentBound (P.toTree hd) (c.Kb : ℝ) b := by
      obtain ⟨hb1, hb2⟩ := hMB V P
      refine ⟨fun t w ℓ => le_trans (inv_anti₀ (by linarith) hKbq) (hb1 t w ℓ), fun t ht => ?_⟩
      exact (hb2 t ht).trans (pow_le_pow_left₀ (by linarith) hKbq 2)
    refine ⟨b, (pinRoot out).1, (pinRoot out).2, hMBq, pinRoot_root _, ?_, ?_⟩
    · rw [hρ'2]
      have hcard : (P.S.card : ℝ) ≤ n := by exact_mod_cast hPn
      have h1 : 2 * Cf * P.S.card * (s : ℝ) ^ 2 ≤ 2 * (c.Cf : ℝ) * n * (s : ℝ) ^ 2 :=
        fit_mono_aux hCfq hCf hcard
      linarith only [h1, hfl]
    · have hz' : zhatFamT c tabsF dampP compress linOracle contactInt G nbl hnbl hnodup hdeg ε T u =
          repZhatT c tabsF dampP compress linOracle contactInt V P n ε := by
        simp only [zhatFamT, dif_pos (show u ∈ T ∧ (T.filter (G.Adj u)).card ≤ d from ⟨hu, hdir⟩)]
        rfl
      rw [hz', repZhatT]
      simp only [pinRoot, hout, evalPairL, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
        LRep.eval_root, Rat.cast_mul]
      rfl
  · calc lamc d * (d + 1) * (n : ℝ) * ((qd d)⁻¹ ^ d * Real.sqrt (d + 1) * (c.Kb : ℝ) *
          Real.sqrt n * ρ')
        ≤ (c.M d n : ℝ) * ρ' := c.multiplier_le n hd hKb1 hρ'0
      _ ≤ (c.M d n : ℝ) * η := by
          have : (0 : ℝ) ≤ c.M d n := by exact_mod_cast (c.M_pos n hd hKb1).le
          exact mul_le_mul_of_nonneg_left hρη this
      _ = (ε : ℝ) / 2 := by
          have hM0 : (0 : ℝ) < c.M d n := by exact_mod_cast c.M_pos n hd hKb1
          simp only [hηdef, AlgConsts.eta]
          push_cast
          field_simp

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
  obtain ⟨-, hC0, ha, hCJ, -, hU⟩ := hB
  obtain ⟨C0, hS⟩ := repRunT_sizes hd tab hC hL hI a CJ ⌊C⌋₊ ha hCJ
  set Kn := ⌊C⌋₊
  -- the polynomial ingredients
  have pR := c.poly_R hd hKb
  have pW : PolyQ (fun n N => (⌈c.R d n (epsN N) ^ Kn * c.R d n (epsN N) ^ (Kn * qEff d) +
      c.R d n (epsN N)⌉₊ : ℚ)) :=
    AlgConsts.poly_ceil (((pR.pow Kn).mul (pR.pow (Kn * qEff d))).add pR)
  have pRc := AlgConsts.poly_ceil pR
  have pC := AlgConsts.poly_ceil (c.poly_etaCTInv hd hKb)
  have pL := AlgConsts.poly_ceil (c.poly_etaLTInv hd hKb)
  have pSR := c.poly_sizeQ_R (d := d)
  have two : PolyQ (fun _ _ => (2 : ℚ)) := PolyQ.const (by norm_num)
  have one : PolyQ (fun _ _ => (1 : ℚ)) := PolyQ.const zero_le_one
  have pS := (PolyQ.natN.smul (show (0 : ℚ) ≤ 2 by norm_num)).mul
    ((((PolyQ.natN.add pW).add PolyQ.natN).add pC |>.add two).pow C0)
  have pO := (((((PolyQ.natN.add pW).add (pS.mul (one.add pSR))).add pRc).add
    (PolyQ.natN.smul (show (0 : ℚ) ≤ 2 by norm_num))).add pL |>.add two).pow C0
  have pLin := ((((pO.add PolyQ.natN).add pL).add two).pow C0).smul (show (0 : ℚ) ≤ 2 by norm_num)
  obtain ⟨D1, h1⟩ := (c.poly_steps hd hKb hK).le_pow
  obtain ⟨D2, h2⟩ := pS.le_pow
  obtain ⟨D3, h3⟩ := pO.le_pow
  obtain ⟨D4, h4⟩ := pLin.le_pow
  refine ⟨max (max D1 D2) (max D3 D4), ?_⟩
  intro V _ _ P Dp N hN hDp
  set n := Fintype.card V
  set D := max (max D1 D2) (max D3 D4)
  have hX : (1 : ℚ) ≤ (n : ℚ) + N + 2 := PolyQ.one_le_X n N
  have up : ∀ {D' : ℕ}, D' ≤ D → ((n : ℚ) + N + 2) ^ D' ≤ ((n : ℚ) + N + 2) ^ D :=
    fun h => pow_le_pow_right₀ hX h
  have cast : ∀ m : ℕ, (m : ℚ) ≤ ((n : ℚ) + N + 2) ^ D → m ≤ (n + N + 2) ^ D := fun m h => by
    exact_mod_cast h
  have hε := epsN_pos hN
  -- the tables and their bounds
  set s : ℚ := c.s d n (epsN N)
  have hs0 : (0 : ℝ) < s := by exact_mod_cast c.s_pos n hd hKb hε
  have hs2 : (s : ℝ) < 1 / 2 := by
    have h14 : ((s : ℚ) : ℝ) ≤ ((1 / 4 : ℚ) : ℝ) := Rat.cast_le.2 (c.s_le n)
    norm_num at h14
    linarith
  set tabs := tabsF P Dp n (s : ℝ)
  obtain ⟨hres, -⟩ := hU V P Dp s hs0 hs2 hDp
  have htc : ∀ t, TabConst a CJ ⌊C⌋₊ (tabs t) := fun t => TabConst.of_tableRes (hres t)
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
  set cC := ⌈(c.etaCT d n (epsN N))⁻¹⌉₊
  set cL := ⌈(c.etaLT d n (epsN N))⁻¹⌉₊
  set sR := sizeQ (c.R d n (epsN N))
  have hRpos : 0 < c.R d n (epsN N) := by have := c.one_le_R n hd hKb hε; linarith
  set rc := ⌈c.R d n (epsN N)⌉₊
  refine ⟨cast _ ((h1 n N hN).trans (up (by omega))), fun j => ?_⟩
  obtain ⟨s1, s2⟩ := hS V P tabs htc n Kn Ns mm Ns htab (c.R d n (epsN N)) (c.gamma d n (epsN N))
    (c.etaLT d n (epsN N)) (c.etaCT d n (epsN N)) hγ0.le hγ1 (c.etaLT_pos hd hKb hN)
    (c.etaCT_pos hd hKb hK hN) j
  simp only [abs_of_pos hRpos] at s2
  -- monotonicity in the table parameter
  have mS : 2 * n * (n + W + n + cC + 2) ^ C0 ≤ 2 * n * (n + W' + n + cC + 2) ^ C0 := by
    gcongr
  have mO : (n + W + 2 * n * (n + W + n + cC + 2) ^ C0 * (1 + sR) + rc + 2 * n + cL + 2) ^ C0 ≤
      (n + W' + 2 * n * (n + W' + n + cC + 2) ^ C0 * (1 + sR) + rc + 2 * n + cL + 2) ^ C0 := by
    gcongr
  -- the polynomial bounds
  have eS : ((2 * n * (n + W' + n + cC + 2) ^ C0 : ℕ) : ℚ) ≤ ((n : ℚ) + N + 2) ^ D := by
    push_cast; exact (h2 n N hN).trans (up (by omega))
  have eO : (((n + W' + 2 * n * (n + W' + n + cC + 2) ^ C0 * (1 + sR) + rc + 2 * n + cL + 2) ^
      C0 : ℕ) : ℚ) ≤ ((n : ℚ) + N + 2) ^ D := by
    push_cast; exact (h3 n N hN).trans (up (by omega))
  have eLin : ((2 * ((n + W' + 2 * n * (n + W' + n + cC + 2) ^ C0 * (1 + sR) + rc + 2 * n + cL +
      2) ^ C0 + n + cL + 2) ^ C0 : ℕ) : ℚ) ≤ ((n : ℚ) + N + 2) ^ D := by
    push_cast; exact (h4 n N hN).trans (up (by omega))
  refine ⟨cast _ ((Nat.cast_le.2 (s1.trans (by simpa [mul_comm, mul_assoc] using mS))).trans eS),
    fun t => ?_⟩
  obtain ⟨o1, o2⟩ := s2 t
  refine ⟨cast _ ((Nat.cast_le.2 (o1.trans mO)).trans eO), cast _ ((Nat.cast_le.2 (o2.trans ?_)).trans eLin)⟩
  gcongr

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
    obtain ⟨hres, -⟩ := hU V P (dampP V P n) (c.s d n (epsRound ε)) hs0 hs2 hDp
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
  obtain ⟨hres, -⟩ := hU V P Dp (c.s d n (epsN N)) hs0 hs2 hDp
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
  -- (1) polynomial iterate sizes on the V3 run (the four lines of `fptasT_of_specs_v3`)
  obtain ⟨D0, hP⟩ : ∃ D0 : ℕ, RunPolyBoundT c tabsF compress linOracle contactInt D0 := by
    obtain ⟨cpF, hcpF⟩ := I5.exists_compressSpecT hd
    obtain ⟨ciF, hciF⟩ := I4.exists_contactIntSpecT hd tab
    have hloF := LOT.linOracleSpecT_linOracleMin (d := d)
    obtain ⟨D, hD'⟩ := run_size_polyTV hd tab tabsF hB (compressSpecT_patchCP hd hcp hcpF)
      (linOracleSpecT_patchLO hlo hloF) (contactIntSpecT_patchCI (ciF := ciF) hd tab hci hciF) c
      hK hKb hCg
    exact ⟨D, runPolyBoundT_patchV hd tab tabsF hB c hK hKb hcp hcpF hlo hloF hci hD'⟩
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
  have pX := ((((((PolyQ.natN.add pW).add ((SpecV3N.runEndpointBoundT_v3_polyX D0).mul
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
  obtain ⟨hres, -⟩ := hU V P Dp s hs0 hs2 hDp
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
  exact ⟨SpecV3N.runEndpointBoundT_v3_endpointLE_mono e1 (Nat.cast_nonneg _) hfinR,
    SpecV3N.runEndpointBoundT_v3_endpointLE_mono e2 (Nat.cast_nonneg _) hfinR⟩

end CritFPTAS.RQ1N
