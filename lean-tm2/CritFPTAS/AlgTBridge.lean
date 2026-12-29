import CritFPTAS.AlgTRun
import CritFPTAS.AlgBridge

/-!
# Algorithm layer v2, part 4: the rational estimator on public tables, and its accuracy

## The hypothesis: the conclusion of `ua_to_da_T`, verbatim

* `TableCon d` — the type of a per-level table construction, as in `ua_to_da_T`.
* `UADATBody hd tab K C a CJ tabs` — the body of `ua_to_da_T`'s conclusion for given data.
* **`UADATConcl d hd`** — `∃ r tab K C a CJ tabs, …`: **exactly** the conclusion of
  `UADAT.ua_to_da_T` (checked by the `example` below, which elaborates `ua_to_da_T hd h₁ h₂` at type
  `UADATConcl d hd`; the `example` adds no declaration).  It contains HYP-M's `MomentBound`.

## The estimator (a fixed definition; rational parameters)

* `AlgConsts.etaLT/etaCT` — the oracle and compression accuracies `δ/(48R(n+1))`, `ξ/(2R(n+1))`
  (the per-level budget is split over the `n` levels).
* `repZhatT c tabsF dampP compress linOracle contactInt V P n ε` — compute `D⁺ := dampP V P n`, the
  level tables `tabs := tabsF P D⁺ n s` at the algorithm's level accuracy `s = c.s d n ε`, run
  `repIterT` with `Lv = n` levels for `c.steps` steps, return `R ·` the rational root value of the
  second component.
* `fptasEstT` — `zEstQ` along the elimination order at the rounded accuracy `epsRound ε`.

The estimator's non-data ingredients are the four procedures (universally quantified, specified by
`CompressSpecT`, `LinOracleSpecT`, `ContactIntSpecT`, `DampSpecT`) and the table construction
`tabsF` supplied by the hypothesis (whose running time is the known gap of P17).  It is
`noncomputable` only because `tabsF` takes the level accuracy as a real number.

## Accuracy (proved, sorry-free)

* `algorithmT_accuracy_raw`, **`algorithmT_accuracy`** — from `UADATBody` there are natural
  constants `c` such that for **every** quadruple of procedures meeting the four specs, on every
  graph of maximum degree `≤ d+1`, every complete duplicate-free order and every rational
  `ε ∈ (0,1]`: `|fptasEstT / Z − 1| ≤ ε`.
* `algorithmT_accuracy_of_concl` — the same from `UADATConcl`.
* **`proposition_accuracyT`** — the conditional form of algorithm.md §2's Proposition (accuracy
  part): `HYPM ∧ ApproxHypT ∧ (ua_to_da_T, as a hypothesis) ∧ specs ⇒ accuracy`.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS

open Finset
open scoped RealInnerProductSpace
open CriticalCounting.Ising.Cost (sizeQ)

/-! ## The hypothesis -/

/-- The type of a per-level table construction, as in `ua_to_da_T`. -/
abbrev TableCon (d : ℕ) : Type 1 :=
  ∀ {V : Type} [Fintype V] [DecidableEq V], DirectedProblem V d → (V → ℚ) → ℕ → ℝ → ℕ →
    PublicTable V d

/-- The body of the conclusion of `ua_to_da_T`, for given data. -/
def UADATBody {d : ℕ} (hd : 2 ≤ d) {r : ℕ} (tab : LocalTable d r) (K C a CJ : ℝ)
    (tabs : TableCon d) : Prop :=
  1 ≤ K ∧ 0 ≤ C ∧ 0 < a ∧ 0 ≤ CJ ∧
    (∀ (V : Type) [DecidableEq V] (P : DirectedProblem V d),
      MomentBound (P.toTree hd) K (P.tableFactor tab)) ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (Dp : V → ℚ)
      (n : ℕ) (s : ℝ), 0 < s → s < 1 / 2 → P.S.card ≤ n →
      P.DampSandwich (fun v => (Dp v : ℝ)) n →
      (∀ t, TableRes C a CJ n s (tabs P Dp n s t)) ∧
      ∃ av vv : Fn d, av 0 (hroot d) = 1 ∧
        InGaugeL P (tabs P Dp n s) (gaugeExp C n s) av ∧
        InGaugeL P (tabs P Dp n s) (gaugeExp C n s) vv ∧
        LevelApprox (P.toTree hd) (P.tableFactor tab) av vv s

/-- **The conclusion of `ua_to_da_T`, verbatim** (UA-DA-T, algorithm.md §3), as a hypothesis
predicate. -/
def UADATConcl (d : ℕ) (hd : 2 ≤ d) : Prop :=
  ∃ (r : ℕ) (tab : LocalTable d r) (K C a CJ : ℝ)
    (tabs : ∀ {V : Type} [Fintype V] [DecidableEq V],
      DirectedProblem V d → (V → ℚ) → ℕ → ℝ → ℕ → PublicTable V d),
    1 ≤ K ∧ 0 ≤ C ∧ 0 < a ∧ 0 ≤ CJ ∧
    (∀ (V : Type) [DecidableEq V] (P : DirectedProblem V d),
      MomentBound (P.toTree hd) K (P.tableFactor tab)) ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (Dp : V → ℚ)
      (n : ℕ) (s : ℝ), 0 < s → s < 1 / 2 → P.S.card ≤ n →
      P.DampSandwich (fun v => (Dp v : ℝ)) n →
      (∀ t, TableRes C a CJ n s (tabs P Dp n s t)) ∧
      ∃ av vv : Fn d, av 0 (hroot d) = 1 ∧
        InGaugeL P (tabs P Dp n s) (gaugeExp C n s) av ∧
        InGaugeL P (tabs P Dp n s) (gaugeExp C n s) vv ∧
        LevelApprox (P.toTree hd) (P.tableFactor tab) av vv s

/-- `UADATConcl` is the existential closure of `UADATBody`. -/
theorem uadatConcl_iff {d : ℕ} (hd : 2 ≤ d) :
    UADATConcl d hd ↔ ∃ (r : ℕ) (tab : LocalTable d r) (K C a CJ : ℝ) (tabs : TableCon d),
      UADATBody hd tab K C a CJ tabs := Iff.rfl

/-- **`UADATConcl` matches `ua_to_da_T`'s conclusion exactly** (this `example` elaborates the
stated node at type `UADATConcl`; it adds no declaration and is not used anywhere). -/
example {d : ℕ} (hd : 2 ≤ d) (h₁ : HYPM d hd) (h₂ : ApproxHypT d hd) : UADATConcl d hd :=
  ua_to_da_T hd h₁ h₂

/-! ## Parameters and the estimator -/

namespace AlgConsts

variable (c : AlgConsts) (d n : ℕ) (ε : ℚ)

/-- Contact/oracle accuracy `δ/(48R(n+1))`. -/
def etaLT : ℚ := c.delta d n ε / (48 * c.R d n ε * ((n : ℚ) + 1))

/-- Compression accuracy `ξ/(2R(n+1))`. -/
def etaCT : ℚ := c.xi d n ε / (2 * c.R d n ε * ((n : ℚ) + 1))

end AlgConsts

section Estimator

variable {d : ℕ}

/-- **The directed-vacancy estimate on public tables**: `D⁺` from `dampP`, the level tables from
`tabsF` at level accuracy `s`, `n` levels, `R ·` the rational root value of the second component
after `steps` steps. -/
noncomputable def repZhatT (c : AlgConsts) (tabsF : TableCon d) (dampP : DampProcT d)
    (compress : CompressProcT d) (linOracle : LinOracleProcT d) (contactInt : ContactIntProcT d)
    (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (n : ℕ) (ε : ℚ) : ℚ :=
  c.R d n ε * (repIterT compress linOracle contactInt V P
    (tabsF P (dampP V P n) n (c.s d n ε : ℝ)) n (c.R d n ε) (c.gamma d n ε) (c.etaLT d n ε)
    (c.etaCT d n ε) (c.steps d n ε)).2.rootVal

/-- The estimate on every directed problem of a graph (`0` off directed problems). -/
noncomputable def zhatFamT (c : AlgConsts) (tabsF : TableCon d) (dampP : DampProcT d)
    (compress : CompressProcT d) (linOracle : LinOracleProcT d) (contactInt : ContactIntProcT d)
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (nbl : V → List V) (hnbl : ∀ v u, u ∈ nbl v ↔ G.Adj v u) (hnodup : ∀ v, (nbl v).Nodup)
    (hdeg : ∀ v, (nbl v).length ≤ d + 1) (ε : ℚ) : Finset V → V → ℚ :=
  fun T u =>
    if h : u ∈ T ∧ (T.filter (G.Adj u)).card ≤ d then
      repZhatT c tabsF dampP compress linOracle contactInt V
        (DirectedProblem.ofLists G nbl hnbl hnodup hdeg T u h.1 h.2) (Fintype.card V) ε
    else 0

/-- **The final rational estimate of `Z`** on public tables, along the order `order`, at accuracy
`epsRound ε`. -/
noncomputable def fptasEstT (c : AlgConsts) (tabsF : TableCon d) (dampP : DampProcT d)
    (compress : CompressProcT d) (linOracle : LinOracleProcT d) (contactInt : ContactIntProcT d)
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (nbl : V → List V) (hnbl : ∀ v u, u ∈ nbl v ↔ G.Adj v u) (hnodup : ∀ v, (nbl v).Nodup)
    (hdeg : ∀ v, (nbl v).length ≤ d + 1) (order : List V) (ε : ℚ) : ℚ :=
  zEstQ (lamcQ d) nbl
    (zhatFamT c tabsF dampP compress linOracle contactInt G nbl hnbl hnodup hdeg (epsRound ε))
    Finset.univ order

end Estimator

/-! ## Accuracy -/

section Accuracy

variable {d : ℕ}

/-- Monotonicity of the fitting budget `2 Cf N s²`. -/
theorem fit_mono_aux {Cf cCf N n s : ℝ} (hCf : Cf ≤ cCf) (h0 : 0 ≤ Cf) (hN : N ≤ n)
    (hN0 : 0 ≤ N := by positivity) : 2 * Cf * N * s ^ 2 ≤ 2 * cCf * n * s ^ 2 := by
  have : Cf * N ≤ cCf * n := mul_le_mul hCf hN hN0 (h0.trans hCf)
  nlinarith [sq_nonneg s]

set_option maxHeartbeats 1000000 in
/-- The accuracy theorem at the raw accuracy `ε`; see `algorithmT_accuracy`. -/
theorem algorithmT_accuracy_raw (hd : 2 ≤ d) {r : ℕ} (tab : LocalTable d r) {K C a CJ : ℝ}
    (tabsF : TableCon d) (hB : UADATBody hd tab K C a CJ tabsF) :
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
    obtain ⟨hres, av, vv, hav, hga, hgv, hLA⟩ := hU V P Dp n s hs0 hs2 hPn hDp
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

/-- **Accuracy of the v2 estimator.**  From the body of `ua_to_da_T`'s conclusion (HYP-M table
`tab`, `MomentBound`, per-level tables `tabsF` with references of gauge `e^{C L}`) there are natural
constants `c` such that for **every** quadruple of procedures meeting `CompressSpecT`,
`LinOracleSpecT`, `ContactIntSpecT`, `DampSpecT`, on every graph of maximum degree `≤ d + 1`,
every complete duplicate-free elimination order and every rational `ε ∈ (0, 1]`,
`|fptasEstT / Z − 1| ≤ ε`. -/
theorem algorithmT_accuracy (hd : 2 ≤ d) {r : ℕ} (tab : LocalTable d r) {K C a CJ : ℝ}
    (tabsF : TableCon d) (hB : UADATBody hd tab K C a CJ tabsF) :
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
  obtain ⟨c, hc1, hc2, hc3, hc⟩ := algorithmT_accuracy_raw hd tab tabsF hB
  refine ⟨c, hc1, hc2, hc3, ?_⟩
  intro compress linOracle contactInt dampP hC hL hI hD V _ _ G _ nbl hnbl hnodup hdeg order hord
    hnd ε hε hε1
  have h0 := epsRound_pos hε
  have h1 := epsRound_le hε
  have h := hc compress linOracle contactInt dampP hC hL hI hD G nbl hnbl hnodup hdeg order hord
    hnd (epsRound ε) h0 (h1.trans hε1)
  have h1' : ((epsRound ε : ℚ) : ℝ) ≤ (ε : ℝ) := by exact_mod_cast h1
  exact h.trans h1'

/-- **Accuracy from `UADATConcl`** (the conclusion of `ua_to_da_T` as a hypothesis). -/
theorem algorithmT_accuracy_of_concl (hd : 2 ≤ d) (h : UADATConcl d hd) :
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
  obtain ⟨r, tab, K, C, a, CJ, tabsF, hB⟩ := (uadatConcl_iff hd).1 h
  obtain ⟨c, -, -, -, hc⟩ := algorithmT_accuracy hd tab tabsF hB
  exact ⟨r, tab, tabsF, c, hc⟩

/-- **algorithm.md §2, Proposition — accuracy part, conditional form.**  HYP-M, the approximation
hypothesis on public tables (`ApproxHypT`) and the node UA-DA-T (`ua_to_da_T`, taken here as a
hypothesis) give a table construction and constants such that every quadruple of procedures meeting
the four specs yields a rational estimate with relative error `≤ ε`. -/
theorem proposition_accuracyT (hd : 2 ≤ d) (hUADAT : HYPM d hd → ApproxHypT d hd → UADATConcl d hd)
    (hHYPM : HYPM d hd) (hAH : ApproxHypT d hd) :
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
  algorithmT_accuracy_of_concl hd (hUADAT hHYPM hAH)

end Accuracy

end CritFPTAS
