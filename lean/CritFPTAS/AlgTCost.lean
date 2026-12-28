import CritFPTAS.AlgTBridge
import CritFPTAS.AlgCost

/-!
# Algorithm layer v2, part 7: the step count and every representation size are polynomial

`AlgTRun.repRunT_sizes` bounds every representation built by the run in terms of `n`, the number
of levels, the table size parameter `tabW`, `⌈1/ηC⌉`, `⌈1/ηL⌉` and `sizeQ R`.  Here the tables are
those of the hypothesis (`UADATBody`: every level table satisfies `TableRes C a CJ n s`) at the
algorithm's level accuracy `s = c.s d n (1/N)`, and all these quantities are shown polynomial in
`n + N` with v1's `PolyQ` calculus (`AlgCost`):

* `tabBound_of_tableRes` — `TableRes` gives `TabBound` with `K = ⌊C⌋`, `Ns = B = ⌊e^{C L}⌋`,
  `mm = ⌊C L⌋`;
* `tabW_le` — `tabW ≤ R^K · R^{K q} + R` with the rational gauge radius `R = ((2n+2)/s)^{Cg}`
  (`C ≤ Cg`): the support bound is `e^{CL} ≤ R`, and `q^{K⌊CL⌋} ≤ R^{Kq}` because
  `log q ≤ q` — this is where the source's "tuples of length `O_d(L)`" make the effective alphabet
  polynomial;
* `poly_etaLTInv`, `poly_etaCTInv` — the v2 accuracies are polynomial;
* **`run_size_polyT`** — one exponent `D` (after the constants, before every input) bounding the
  step count and, at every step and every level, the iterate, the contact objectives and the oracle
  outputs by `(n + N + 2)^D`;
* **`fptasT_of_specs`** — accuracy (`algorithmT_accuracy`) and these polynomial bounds together, for
  one choice of constants and every quadruple of procedures meeting the specs.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS

open Finset
open CriticalCounting.Ising.Cost (sizeQ)

section Tables

variable {V : Type*} [DecidableEq V] [Fintype V] {d : ℕ}

/-- The resource clauses of the hypothesis give explicit table bounds. -/
theorem tabBound_of_tableRes {C a CJ : ℝ} {n : ℕ} {s : ℝ} {𝔗 : PublicTable V d}
    (h : TableRes C a CJ n s 𝔗) :
    TabBound 𝔗 ⌊C⌋₊ ⌊gaugeExp C n s⌋₊ ⌊C * scaleL n s⌋₊ ⌊gaugeExp C n s⌋₊ :=
  ⟨Nat.le_floor h.1, h.2.2.1, h.2.1, h.2.2.2.1⟩

end Tables

namespace AlgConsts

variable (c : AlgConsts) {d : ℕ}

theorem qEff_pos (d : ℕ) : 1 ≤ qEff d := by unfold qEff; omega

/-- `(R : ℝ) = exp(Cg · scaleL n s)`. -/
theorem R_eq_exp (hd : 2 ≤ d) (hKb : 1 ≤ c.Kb) {n : ℕ} {ε : ℚ} (hε : 0 < ε) :
    ((c.R d n ε : ℚ) : ℝ) = Real.exp ((c.Cg : ℝ) * scaleL n (c.s d n ε)) := by
  have hs : (0 : ℝ) < c.s d n ε := by exact_mod_cast c.s_pos n hd hKb hε
  have hb : (0 : ℝ) < (2 * (n : ℝ) + 2) / (c.s d n ε : ℝ) := by positivity
  unfold scaleL
  rw [Real.exp_nat_mul, Real.exp_log hb]
  simp [AlgConsts.R]

/-- **The effective-outcome factor is polynomial**: `q^{K ⌊C L⌋} ≤ R^{K q}` for `C ≤ Cg`. -/
theorem qpow_le (hd : 2 ≤ d) (hKb : 1 ≤ c.Kb) {n : ℕ} {ε : ℚ} (hε : 0 < ε) {C : ℝ}
    (hC0 : 0 ≤ C) (hCg : C ≤ c.Cg) (K q : ℕ) (hq : 1 ≤ q) :
    ((q : ℝ)) ^ (K * ⌊C * scaleL n (c.s d n ε)⌋₊) ≤ ((c.R d n ε : ℚ) : ℝ) ^ (K * q) := by
  set L := scaleL n (c.s d n ε) with hL
  have hL0 : 0 ≤ L := by
    have hb : (1 : ℝ) ≤ ((2 * (n : ℚ) + 2) / c.s d n ε : ℚ) := by
      exact_mod_cast c.one_le_base n hd hKb hε
    rw [hL, scaleL]
    apply Real.log_nonneg
    simpa using hb
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hlogq : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast hq)
  have hlogq' : Real.log q ≤ q := by
    have := Real.log_le_sub_one_of_pos hq0; linarith
  have hm : (⌊C * L⌋₊ : ℝ) ≤ c.Cg * L :=
    (Nat.floor_le (mul_nonneg hC0 hL0)).trans (mul_le_mul_of_nonneg_right hCg hL0)
  rw [c.R_eq_exp hd hKb hε, ← Real.exp_nat_mul, ← hL]
  rw [show (q : ℝ) = Real.exp (Real.log q) from (Real.exp_log hq0).symm, ← Real.exp_nat_mul]
  apply Real.exp_le_exp.2
  push_cast
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hCg0 : (0 : ℝ) ≤ c.Cg := Nat.cast_nonneg _
  calc (K : ℝ) * (⌊C * L⌋₊ : ℝ) * Real.log q ≤ K * (c.Cg * L) * Real.log q := by
        gcongr
    _ ≤ K * (c.Cg * L) * q := by
        apply mul_le_mul_of_nonneg_left hlogq'; positivity
    _ = K * q * (c.Cg * L) := by ring

/-- **The table size parameter of the hypothesis' tables is polynomial**:
`tabW ≤ R^K R^{K q} + R` with `K = ⌊C⌋`. -/
theorem tabW_le (hd : 2 ≤ d) (hKb : 1 ≤ c.Kb) {n : ℕ} {ε : ℚ} (hε : 0 < ε) {C : ℝ}
    (hC0 : 0 ≤ C) (hCg : C ≤ c.Cg) :
    ((tabW d ⌊C⌋₊ ⌊gaugeExp C n (c.s d n ε)⌋₊ ⌊C * scaleL n (c.s d n ε)⌋₊
        ⌊gaugeExp C n (c.s d n ε)⌋₊ : ℕ) : ℚ) ≤
      c.R d n ε ^ ⌊C⌋₊ * c.R d n ε ^ (⌊C⌋₊ * qEff d) + c.R d n ε := by
  have hg := c.gaugeExp_le_R n hd hKb hε hCg
  have hNs : ((⌊gaugeExp C n (c.s d n ε)⌋₊ : ℕ) : ℝ) ≤ ((c.R d n ε : ℚ) : ℝ) :=
    (Nat.floor_le (Real.exp_pos _).le).trans hg
  have hqp := c.qpow_le hd hKb (n := n) hε hC0 hCg ⌊C⌋₊ (qEff d) (qEff_pos d)
  have hR1 : (1 : ℝ) ≤ ((c.R d n ε : ℚ) : ℝ) := by exact_mod_cast c.one_le_R n hd hKb hε
  have hreal : ((tabW d ⌊C⌋₊ ⌊gaugeExp C n (c.s d n ε)⌋₊ ⌊C * scaleL n (c.s d n ε)⌋₊
      ⌊gaugeExp C n (c.s d n ε)⌋₊ : ℕ) : ℝ) ≤
      ((c.R d n ε : ℚ) : ℝ) ^ ⌊C⌋₊ * ((c.R d n ε : ℚ) : ℝ) ^ (⌊C⌋₊ * qEff d) +
        ((c.R d n ε : ℚ) : ℝ) := by
    unfold tabW
    push_cast
    gcongr
  exact_mod_cast hreal

theorem etaLT_eq (n : ℕ) (ε : ℚ) : (c.etaLT d n ε)⁻¹ = ((n : ℚ) + 1) * (c.etaL d n ε)⁻¹ := by
  unfold etaLT etaL
  rw [← div_div, inv_div, inv_div, div_div_eq_mul_div, mul_div_assoc]

theorem etaCT_eq (n : ℕ) (ε : ℚ) : (c.etaCT d n ε)⁻¹ = ((n : ℚ) + 1) * (c.etaC d n ε)⁻¹ := by
  unfold etaCT etaC
  rw [← div_div, inv_div, inv_div, div_div_eq_mul_div, mul_div_assoc]

theorem poly_etaLTInv (hd : 2 ≤ d) (hKb : 1 ≤ c.Kb) :
    PolyQ (fun n N => (c.etaLT d n (epsN N))⁻¹) :=
  (PolyQ.nsucc.mul (c.poly_etaLInv hd hKb)).congr fun n N _ => c.etaLT_eq n _

theorem poly_etaCTInv (hd : 2 ≤ d) (hKb : 1 ≤ c.Kb) :
    PolyQ (fun n N => (c.etaCT d n (epsN N))⁻¹) :=
  (PolyQ.nsucc.mul (c.poly_etaCInv hd hKb)).congr fun n N _ => c.etaCT_eq n _

theorem etaLT_pos (hd : 2 ≤ d) (hKb : 1 ≤ c.Kb) {n N : ℕ} (hN : 1 ≤ N) :
    0 < c.etaLT d n (epsN N) := by
  have h := c.etaL_pos hd hKb (n := n) hN
  have : (c.etaLT d n (epsN N))⁻¹ = ((n : ℚ) + 1) * (c.etaL d n (epsN N))⁻¹ := c.etaLT_eq n _
  have h2 : 0 < (c.etaLT d n (epsN N))⁻¹ := by rw [this]; positivity
  exact inv_pos.1 h2

theorem etaCT_pos (hd : 2 ≤ d) (hKb : 1 ≤ c.Kb) (hK : 1 ≤ c.Kop) {n N : ℕ} (hN : 1 ≤ N) :
    0 < c.etaCT d n (epsN N) := by
  have h := c.etaC_pos hd hKb hK (n := n) hN
  have : (c.etaCT d n (epsN N))⁻¹ = ((n : ℚ) + 1) * (c.etaC d n (epsN N))⁻¹ := c.etaCT_eq n _
  have h2 : 0 < (c.etaCT d n (epsN N))⁻¹ := by rw [this]; positivity
  exact inv_pos.1 h2

end AlgConsts

section Run

variable {d : ℕ}

/-- The run of the estimator on a problem with damping vector `Dp` at accuracy `1/N`. -/
noncomputable def runT (c : AlgConsts) (tabsF : TableCon d) (compress : CompressProcT d)
    (linOracle : LinOracleProcT d) (contactInt : ContactIntProcT d) (V : Type) [Fintype V]
    [DecidableEq V] (P : DirectedProblem V d) (Dp : V → ℚ) (N : ℕ) :
    ℕ → LPair V d (Fintype.card V) :=
  repIterT compress linOracle contactInt V P
    (tabsF P Dp (Fintype.card V) (c.s d (Fintype.card V) (epsN N) : ℝ)) (Fintype.card V)
    (c.R d (Fintype.card V) (epsN N)) (c.gamma d (Fintype.card V) (epsN N))
    (c.etaLT d (Fintype.card V) (epsN N)) (c.etaCT d (Fintype.card V) (epsN N))

/-- **The polynomial bound for one exponent `D`**: on every problem, every damping vector in the
sandwich and every `N ≥ 1` (accuracy `1/N`), the step count is `≤ (n + N + 2)^D`, and at every step
`j` the iterate, and at every level the contact objectives and the oracle outputs, have size
`≤ (n + N + 2)^D`. -/
def RunPolyBoundT (c : AlgConsts) (tabsF : TableCon d) (compress : CompressProcT d)
    (linOracle : LinOracleProcT d) (contactInt : ContactIntProcT d) (D : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (Dp : V → ℚ) (N : ℕ),
    1 ≤ N → P.DampSandwich (fun v => (Dp v : ℝ)) (Fintype.card V) →
    c.steps d (Fintype.card V) (epsN N) ≤ (Fintype.card V + N + 2) ^ D ∧
    ∀ j : ℕ,
      (runT c tabsF compress linOracle contactInt V P Dp N j).1.size +
          (runT c tabsF compress linOracle contactInt V P Dp N j).2.size ≤
        (Fintype.card V + N + 2) ^ D ∧
      ∀ t : Fin (Fintype.card V),
        (contactInt V P (tabsF P Dp (Fintype.card V) (c.s d (Fintype.card V) (epsN N) : ℝ))
            (Fintype.card V) (scalePairL (c.R d (Fintype.card V) (epsN N))
              (runT c tabsF compress linOracle contactInt V P Dp N j)) t
            (c.etaLT d (Fintype.card V) (epsN N))).1.size +
          (contactInt V P (tabsF P Dp (Fintype.card V) (c.s d (Fintype.card V) (epsN N) : ℝ))
            (Fintype.card V) (scalePairL (c.R d (Fintype.card V) (epsN N))
              (runT c tabsF compress linOracle contactInt V P Dp N j)) t
            (c.etaLT d (Fintype.card V) (epsN N))).2.size ≤ (Fintype.card V + N + 2) ^ D ∧
        ((linPairT contactInt linOracle V P
            (tabsF P Dp (Fintype.card V) (c.s d (Fintype.card V) (epsN N) : ℝ))
            (scalePairL (c.R d (Fintype.card V) (epsN N))
              (runT c tabsF compress linOracle contactInt V P Dp N j))
            (c.etaLT d (Fintype.card V) (epsN N))).1 t).size +
          ((linPairT contactInt linOracle V P
            (tabsF P Dp (Fintype.card V) (c.s d (Fintype.card V) (epsN N) : ℝ))
            (scalePairL (c.R d (Fintype.card V) (epsN N))
              (runT c tabsF compress linOracle contactInt V P Dp N j))
            (c.etaLT d (Fintype.card V) (epsN N))).2 t).size ≤ (Fintype.card V + N + 2) ^ D

/-- **Every representation built by the v2 run, and the number of steps, is polynomial in
`n + N`.** -/
theorem run_size_polyT (hd : 2 ≤ d) {r : ℕ} (tab : LocalTable d r) {K C a CJ : ℝ}
    (tabsF : TableCon d) (hB : UADATBody hd tab K C a CJ tabsF) {compress : CompressProcT d}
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
  have hPn : P.S.card ≤ n := Finset.card_le_univ _
  obtain ⟨hres, -⟩ := hU V P Dp n s hs0 hs2 hPn hDp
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

/-- **Conditional FPTAS statement for the v2 procedure layer.**  From the body of `ua_to_da_T`'s
conclusion there are natural constants `c` such that for **every** quadruple of procedures meeting
`CompressSpecT`, `LinOracleSpecT`, `ContactIntSpecT`, `DampSpecT`: (accuracy) `fptasEstT` has
relative error `≤ ε` on every graph of maximum degree `≤ d+1`, every complete duplicate-free order
and every rational `ε ∈ (0,1]`; (size) one exponent `D` bounds the step count and every
representation built, at every step and level, by `(n + N + 2)^D` at accuracy `1/N`
(`fptasEstT` runs at `N = ⌈1/ε⌉`, `epsRound_eq`). -/
theorem fptasT_of_specs (hd : 2 ≤ d) {r : ℕ} (tab : LocalTable d r) {K C a CJ : ℝ}
    (tabsF : TableCon d) (hB : UADATBody hd tab K C a CJ tabsF) :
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
  obtain ⟨c, hK, hKb, hCg, hacc⟩ := algorithmT_accuracy hd tab tabsF hB
  refine ⟨c, fun compress linOracle contactInt dampP hC hL hI hD => ⟨?_, ?_⟩⟩
  · exact hacc compress linOracle contactInt dampP hC hL hI hD
  · exact run_size_polyT hd tab tabsF hB hC hL hI c hK hKb hCg

end Run

end CritFPTAS
