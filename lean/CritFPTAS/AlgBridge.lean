import CritFPTAS.AlgRun
import CritFPTAS.AlgRat

/-!
# Milestone A, layer 4: the rational estimator built from the procedures, and its accuracy

Design: `formalization/reports/ALG-DESIGN.md` §2 (ORACLE-BRIDGE, ALG-COMPUTABLE).  Revised after the
non-vacuity review of 2026-12-22.

## The estimator (a fixed definition, rational throughout)

Given four natural constants `c : AlgConsts` (operator bound `Kop`, gauge exponent `Cg`, fitting
constant `Cf`, moment constant `Kb`), a graph with neighbour lists, and a rational accuracy `ε`:

* `AlgConsts.eta/delta/s/R/B/gamma/xi/etaL/etaC/steps` — the parameters of algorithm.md §§4–5 as
  **rational** numbers: `η = ε/(2M)` with a rational upper bound `M` of the error multiplier
  (`λ_c` is rational, `√x ≤ x` for `x ≥ 1`), `δ = min 1 (η²/2)`, `s = min (1/4) (η/(2(Cf(n+1)+1)))`,
  `R = ((2n+2)/s)^Cg` (`= gaugeExp Cg n s` for natural `Cg`), `B = 3(n+1)RK`, `γ = δ/(8K²B²)`,
  `ξ = γδ/(16BK)`, contact/oracle accuracy `δ/(48R)`, compression accuracy `ξ/(2R)`, and the step
  count `⌈(8B²/(5δ))/γ⌉` (`≥ γ⁻¹ log(8B²/(5δ))`).
* `repZhat` — on a directed problem, `R ·` the root value of the second component of the
  representation-level run (`CritFPTAS.AlgRun.repIter`) after `steps` steps: a rational number.
* `zhatFam` — `repZhat` on every directed problem `ofLists G … T u` of the graph.
* `zEstQ` — the estimator of `Z` (Counting.lean's `zEst`) over `ℚ` with `λ_c = lamcQ d`;
  `zEstQ_cast`: it is `zEst (lamc d)` of the cast answers.
* **`fptasEst`** — the final rational estimate along an elimination order `order : List V` (part
  of the input; the accuracy theorem asks it to list every vertex once), run at the rounded
  accuracy `epsRound ε = 1/⌈1/ε⌉ ≤ ε`, so that every parameter depends on `ε` only through
  `⌈1/ε⌉` (`CritFPTAS.AlgCost.run_size_poly`: every representation built and the number of steps are
  polynomial in `n + ⌈1/ε⌉`).
* `conditional_counting_loss_order`: `conditional_counting_loss` (Main.lean) along such an order
  (same proof, via `relative_error_of_oracle`).

The estimator contains **no classical choice** of representations, no fallback branch and no real
parameter: its only non-data ingredients are the three procedures, which are universally quantified.
`fptasEst` compiles as a computable Lean definition (the problems `DirectedProblem.ofLists` are
the existing, computable ones).

## Accuracy (proved, sorry-free)

* `UADAAt hd tab ρ Cg` — the **fixed-radius** UA-DA conclusion: in every directed problem and at
  every level `s`, reference predictions `(a, v)` with `a(∅) = 1` in the **radius-`ρ`** gauge ball of
  radius `e^{Cg·L}` that are a level-`s` approximation of `(DA, DAz)`.  `uadaAt_inGauge`: it implies
  the all-radius conclusion of `ua_to_da` (it is a strengthening).
* **`algorithm_accuracy_of_specs`**: from `MomentBound` and `UADAAt` (the hypotheses of
  `algorithm_fitting_of_uada`, at a fixed radius) there are natural constants `c` such that for
  **every** outcome alphabet and objective radius and **every** triple of procedures meeting
  `CompressSpec`, `LinOracleSpec`, `ContactIntSpec`, on every graph of maximum degree `≤ d+1` and
  every duplicate-free elimination order listing all vertices and every rational `ε ∈ (0, 1]`,
  `|fptasEst / Z − 1| ≤ ε`.
* `algorithm_accuracy_raw`: the same at an unrounded accuracy (used by the above).
* `algorithm_accuracy_of_fixedRadius`: the same from the packaged hypothesis `FixedRadiusUADA`.

## Precise gap to the existing nodes

The learner (`Learner.lean`) and `ua_to_da` (`UADA.lean`) use the all-radius ball (`InGauge`, whose
readings carry `∃ r`).  A radius-`ρ` oracle is specified against the radius-`ρ` ball only
(`AlgVac.optAt_lt_optAll` shows the two optima differ), so the learner runs on `feasKAt` and this
file needs the fixed-radius `UADAAt`.  `ua_to_da` (stated, `sorry`) gives only the
all-radius version, and its input `ApproxHyp` also quantifies the radius per reading (it may depend
on the instance), which is weaker than the source's fixed-radius public tables.  The missing node is
a fixed-radius `ApproxHyp`/`ua_to_da` producing `FixedRadiusUADA`; nothing else is assumed here.
-/

namespace CritFPTAS

open Finset
open scoped RealInnerProductSpace
open CriticalCounting.Ising.Cost (sizeQ)

/-! ## Rational parameters -/

/-- The natural constants of the algorithm. -/
structure AlgConsts where
  /-- operator bound of the residual map -/
  Kop : ℕ
  /-- gauge exponent -/
  Cg : ℕ
  /-- fitting constant -/
  Cf : ℕ
  /-- moment constant -/
  Kb : ℕ

/-- `q_d = (d-1)/d` as a rational. -/
def qdQ (d : ℕ) : ℚ := ((d : ℚ) - 1) / d

theorem qdQ_cast (d : ℕ) : ((qdQ d : ℚ) : ℝ) = qd d := by
  simp [qdQ, qd]

namespace AlgConsts

variable (c : AlgConsts) (d n : ℕ) (ε : ℚ)

/-- A rational upper bound of the error multiplier `λ(d+1)(n+1) q^{-d} √(d+1) Kb √(n+1)`. -/
def M : ℚ := lamcQ d * (d + 1) * (n + 1) * ((qdQ d)⁻¹ ^ d * (d + 1) * c.Kb * (n + 1))

/-- Root-error budget `η = ε/(2M)`. -/
def eta : ℚ := ε / (2 * c.M d n)

/-- Target gap `δ = min 1 (η²/2)`. -/
def delta : ℚ := min 1 (c.eta d n ε ^ 2 / 2)

/-- Level accuracy `s = min (1/4) (η/(2(Cf(n+1)+1)))`. -/
def s : ℚ := min (1 / 4) (c.eta d n ε / (2 * (c.Cf * (n + 1) + 1)))

/-- Gauge radius `R = ((2n+2)/s)^Cg` (`= gaugeExp Cg n s`). -/
def R : ℚ := ((2 * n + 2) / c.s d n ε) ^ c.Cg

/-- `B = 3(n+1) R K` (`fwBound`). -/
def B : ℚ := 3 * (n + 1) * c.R d n ε * c.Kop

/-- Step size `γ = δ/(8K²B²)` (`fwGamma`). -/
def gamma : ℚ := c.delta d n ε / (8 * c.Kop ^ 2 * c.B d n ε ^ 2)

/-- Compression accuracy `ξ = γδ/(16BK)` (`fwXi`). -/
def xi : ℚ := c.gamma d n ε * c.delta d n ε / (16 * c.B d n ε * c.Kop)

/-- Contact/oracle accuracy `δ/(48R)`. -/
def etaL : ℚ := c.delta d n ε / (48 * c.R d n ε)

/-- Compression accuracy of the procedure `ξ/(2R)`. -/
def etaC : ℚ := c.xi d n ε / (2 * c.R d n ε)

/-- Step count `⌈(8B²/(5δ))/γ⌉`. -/
def steps : ℕ := ⌈8 * c.B d n ε ^ 2 / (5 * c.delta d n ε) / c.gamma d n ε⌉₊

end AlgConsts

/-! ## The estimator -/

section Estimator

variable {d ρ k ρo : ℕ}

/-- **The directed-vacancy estimate** on a directed problem: `R ·` (root value of the second
component of the representation-level run after `steps` steps), with the rational parameters of
`c` for graph size `n` and accuracy `ε`. -/
def repZhat (c : AlgConsts) (compress : CompressProc d ρ k) (linOracle : LinOracleProc d ρ k ρo)
    (contactInt : ContactIntProc d ρ k ρo) (V : Type) [Fintype V] [DecidableEq V]
    (P : DirectedProblem V d) (n : ℕ) (ε : ℚ) : ℚ :=
  c.R d n ε * (repIter compress linOracle contactInt V P (c.R d n ε) (c.gamma d n ε)
    (c.etaL d n ε) (c.etaC d n ε) (c.steps d n ε)).2.rootVal

/-- The estimate on every directed problem `(T, u)` of a graph (`0` off directed problems; the
counting step only queries directed problems). -/
def zhatFam (c : AlgConsts) (compress : CompressProc d ρ k) (linOracle : LinOracleProc d ρ k ρo)
    (contactInt : ContactIntProc d ρ k ρo) {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (nbl : V → List V)
    (hnbl : ∀ v u, u ∈ nbl v ↔ G.Adj v u) (hnodup : ∀ v, (nbl v).Nodup)
    (hdeg : ∀ v, (nbl v).length ≤ d + 1) (ε : ℚ) : Finset V → V → ℚ :=
  fun T u =>
    if h : u ∈ T ∧ (T.filter (G.Adj u)).card ≤ d then
      repZhat c compress linOracle contactInt V
        (DirectedProblem.ofLists G nbl hnbl hnodup hdeg T u h.1 h.2) (Fintype.card V) ε
    else 0

variable {V : Type*} [DecidableEq V]

/-- Clip to `[0,1]` over `ℚ`. -/
def clip01Q (x : ℚ) : ℚ := max 0 (min 1 x)

/-- `seqEst` over `ℚ`. -/
def seqEstQ (zhat : Finset V → V → ℚ) : Finset V → List V → ℚ
  | _, [] => 1
  | T, u :: l => (if u ∈ T then clip01Q (zhat T u) else 1) * seqEstQ zhat (T.erase u) l

/-- `zEst` over `ℚ`. -/
def zEstQ (lam : ℚ) (nbl : V → List V) (zhat : Finset V → V → ℚ) : Finset V → List V → ℚ
  | _, [] => 1
  | S, v :: l => (if v ∈ S then 1 + lam * seqEstQ zhat (S.erase v) (nbl v) else 1) *
      zEstQ lam nbl zhat (S.erase v) l

theorem clip01Q_cast (x : ℚ) : ((clip01Q x : ℚ) : ℝ) = clip01 (x : ℝ) := by
  simp [clip01Q, clip01]

theorem seqEstQ_cast (zhat : Finset V → V → ℚ) (T : Finset V) (l : List V) :
    ((seqEstQ zhat T l : ℚ) : ℝ) = seqEst (fun T u => (zhat T u : ℝ)) T l := by
  induction l generalizing T with
  | nil => simp [seqEstQ, seqEst]
  | cons u l ih =>
    simp only [seqEstQ, seqEst, Rat.cast_mul, ih]
    congr 1
    split_ifs
    · exact clip01Q_cast _
    · simp

/-- The rational estimator is the real estimator `zEst` of the cast answers. -/
theorem zEstQ_cast (lam : ℚ) (nbl : V → List V) (zhat : Finset V → V → ℚ) (S : Finset V)
    (l : List V) :
    ((zEstQ lam nbl zhat S l : ℚ) : ℝ) = zEst (lam : ℝ) nbl (fun T u => (zhat T u : ℝ)) S l := by
  induction l generalizing S with
  | nil => simp [zEstQ, zEst]
  | cons v l ih =>
    simp only [zEstQ, zEst, Rat.cast_mul, ih]
    congr 1
    split_ifs
    · push_cast
      rw [seqEstQ_cast]
    · simp

end Estimator

/-- The accuracy actually used: `1/⌈1/ε⌉ ≤ ε`, so that every parameter (and its bit length) depends
on `ε` only through `⌈1/ε⌉` (see `CritFPTAS.AlgCost`). -/
def epsRound (ε : ℚ) : ℚ := ((⌈ε⁻¹⌉₊ : ℕ) : ℚ)⁻¹

theorem epsRound_pos {ε : ℚ} (hε : 0 < ε) : 0 < epsRound ε := by
  unfold epsRound
  have : 0 < ⌈ε⁻¹⌉₊ := Nat.ceil_pos.2 (inv_pos.2 hε)
  positivity

theorem epsRound_le {ε : ℚ} (hε : 0 < ε) : epsRound ε ≤ ε := by
  unfold epsRound
  have h := Nat.le_ceil ε⁻¹
  rw [inv_le_comm₀ (by exact_mod_cast Nat.ceil_pos.2 (inv_pos.2 hε)) hε]
  exact h

/-- **The final rational estimate of `Z`**, built from the three procedures, along the elimination
order `order` (a list of the vertices, part of the input), run at accuracy `epsRound ε`. -/
def fptasEst {d ρ k ρo : ℕ} (c : AlgConsts) (compress : CompressProc d ρ k)
    (linOracle : LinOracleProc d ρ k ρo) (contactInt : ContactIntProc d ρ k ρo) {V : Type}
    [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (nbl : V → List V)
    (hnbl : ∀ v u, u ∈ nbl v ↔ G.Adj v u) (hnodup : ∀ v, (nbl v).Nodup)
    (hdeg : ∀ v, (nbl v).length ≤ d + 1) (order : List V) (ε : ℚ) : ℚ :=
  zEstQ (lamcQ d) nbl (zhatFam c compress linOracle contactInt G nbl hnbl hnodup hdeg (epsRound ε))
    Finset.univ order

/-! ## The fixed-radius UA-DA hypothesis -/

section UADA

variable {d : ℕ}

/-- **Fixed-radius UA-DA** (the conclusion of `ua_to_da` with the radius-`ρ` ball in place of the
all-radius ball): in every directed problem and at every level `s ∈ (0, 1/2)`, reference
predictions `(a, v)`, `a(∅) = 1`, both of radius-`ρ` gauge `e^{Cg·L}`, form a level-`s`
approximation of `(DA, DAz)` for the table factor of `tab`. -/
def UADAAt (hd : 2 ≤ d) {rt : ℕ} (tab : LocalTable d rt) (ρ : ℕ) (Cg : ℝ) : Prop :=
  ∀ (V : Type) [DecidableEq V] (P : DirectedProblem V d) (n : ℕ) (s : ℝ),
    0 < s → s < 1 / 2 → P.S.card ≤ n →
    ∃ a v : Fn d, a 0 (hroot d) = 1 ∧
      InGaugeAt P ρ (gaugeExp Cg n s) a ∧ InGaugeAt P ρ (gaugeExp Cg n s) v ∧
      LevelApprox (P.toTree hd) (P.tableFactor tab) a v s

/-- `UADAAt` implies the all-radius UA-DA conclusion consumed by `algorithm_fitting_of_uada` (it
is a strengthening). -/
theorem uadaAt_inGauge (hd : 2 ≤ d) {rt : ℕ} {tab : LocalTable d rt} {ρ : ℕ} {Cg : ℝ}
    (h : UADAAt hd tab ρ Cg) :
    ∀ (V : Type) [DecidableEq V] (P : DirectedProblem V d) (n : ℕ) (s : ℝ),
      0 < s → s < 1 / 2 → P.S.card ≤ n →
      ∃ a v : Fn d, a 0 (hroot d) = 1 ∧
        InGauge P (gaugeExp Cg n s) a ∧ InGauge P (gaugeExp Cg n s) v ∧
        LevelApprox (P.toTree hd) (P.tableFactor tab) a v s := by
  intro V _ P n s hs hs2 hn
  obtain ⟨a, v, ha, hga, hgv, hLA⟩ := h V P n s hs hs2 hn
  exact ⟨a, v, ha, hga.inGauge, hgv.inGauge, hLA⟩

/-- The packaged fixed-radius UA-DA node: the conclusion of `ua_to_da` at one fixed radius `ρ`. -/
def FixedRadiusUADA (d : ℕ) (hd : 2 ≤ d) : Prop :=
  ∃ (ρ rt : ℕ) (tab : LocalTable d rt) (Kb Cg : ℝ), 1 ≤ Kb ∧ 0 ≤ Cg ∧
    (∀ (V : Type) [DecidableEq V] (P : DirectedProblem V d),
      MomentBound (P.toTree hd) Kb (P.tableFactor tab)) ∧
    UADAAt hd tab ρ Cg

end UADA

/-! ## Arithmetic of the parameters -/

section Params

variable (c : AlgConsts) {d : ℕ} (n : ℕ) {ε : ℚ}

theorem qdQ_pos (hd : 2 ≤ d) : 0 < qdQ d := by
  have : (0 : ℝ) < qdQ d := by rw [qdQ_cast]; exact qd_pos hd
  exact_mod_cast this

theorem lamcQ_pos (hd : 2 ≤ d) : 0 < lamcQ d := by
  have : (0 : ℝ) < lamcQ d := by rw [lamcQ_cast]; exact lamc_pos hd
  exact_mod_cast this

theorem AlgConsts.M_pos (hd : 2 ≤ d) (hKb : 1 ≤ c.Kb) : 0 < c.M d n := by
  have h1 := qdQ_pos hd
  have h2 := lamcQ_pos hd
  have h3 : (0 : ℚ) < c.Kb := by exact_mod_cast hKb
  unfold AlgConsts.M
  positivity

theorem AlgConsts.eta_pos (hd : 2 ≤ d) (hKb : 1 ≤ c.Kb) (hε : 0 < ε) : 0 < c.eta d n ε := by
  have := c.M_pos n hd hKb
  unfold AlgConsts.eta
  positivity

theorem AlgConsts.delta_pos (hd : 2 ≤ d) (hKb : 1 ≤ c.Kb) (hε : 0 < ε) : 0 < c.delta d n ε := by
  have := c.eta_pos n hd hKb hε
  unfold AlgConsts.delta
  exact lt_min one_pos (by positivity)

theorem AlgConsts.delta_le_one : c.delta d n ε ≤ 1 := min_le_left _ _

theorem AlgConsts.s_pos (hd : 2 ≤ d) (hKb : 1 ≤ c.Kb) (hε : 0 < ε) : 0 < c.s d n ε := by
  have := c.eta_pos n hd hKb hε
  unfold AlgConsts.s
  exact lt_min (by norm_num) (by positivity)

theorem AlgConsts.s_le : c.s d n ε ≤ 1 / 4 := min_le_left _ _

theorem AlgConsts.one_le_base (hd : 2 ≤ d) (hKb : 1 ≤ c.Kb) (hε : 0 < ε) :
    1 ≤ (2 * (n : ℚ) + 2) / c.s d n ε := by
  have hs := c.s_pos n hd hKb hε
  have hs4 := c.s_le (d := d) n (ε := ε)
  rw [le_div_iff₀ hs]
  have : (0 : ℚ) ≤ n := Nat.cast_nonneg n
  linarith

theorem AlgConsts.one_le_R (hd : 2 ≤ d) (hKb : 1 ≤ c.Kb) (hε : 0 < ε) : 1 ≤ c.R d n ε :=
  one_le_pow₀ (c.one_le_base n hd hKb hε)

/-- The rational gauge radius dominates `gaugeExp Cg n s` for `Cg ≤ c.Cg`. -/
theorem AlgConsts.gaugeExp_le_R (hd : 2 ≤ d) (hKb : 1 ≤ c.Kb) (hε : 0 < ε) {Cg : ℝ}
    (hCg : Cg ≤ c.Cg) : gaugeExp Cg n (c.s d n ε) ≤ (c.R d n ε : ℝ) := by
  have hb : (1 : ℝ) ≤ ((2 * (n : ℚ) + 2) / c.s d n ε : ℚ) := by
    exact_mod_cast c.one_le_base n hd hKb hε
  have hs : (0 : ℝ) < c.s d n ε := by exact_mod_cast c.s_pos n hd hKb hε
  have hbase : (2 * (n : ℝ) + 2) / (c.s d n ε : ℝ) = (((2 * (n : ℚ) + 2) / c.s d n ε : ℚ) : ℝ) := by
    push_cast; ring
  unfold gaugeExp scaleL
  rw [hbase]
  have hlog : 0 ≤ Real.log (((2 * (n : ℚ) + 2) / c.s d n ε : ℚ) : ℝ) := Real.log_nonneg hb
  calc Real.exp (Cg * Real.log (((2 * (n : ℚ) + 2) / c.s d n ε : ℚ) : ℝ))
      ≤ Real.exp ((c.Cg : ℝ) * Real.log (((2 * (n : ℚ) + 2) / c.s d n ε : ℚ) : ℝ)) :=
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hCg hlog)
    _ = (((2 * (n : ℚ) + 2) / c.s d n ε : ℚ) : ℝ) ^ c.Cg := by
        rw [Real.exp_nat_mul, Real.exp_log (by linarith)]
    _ = (c.R d n ε : ℝ) := by simp [AlgConsts.R]

/-- `ρ ≤ η` arithmetic: `2 Cf n s² + δ ≤ η²`. -/
theorem AlgConsts.fit_le_eta_sq (hd : 2 ≤ d) (hKb : 1 ≤ c.Kb) (hε : 0 < ε) :
    2 * (c.Cf : ℝ) * n * (c.s d n ε : ℝ) ^ 2 + (c.delta d n ε : ℝ) ≤ (c.eta d n ε : ℝ) ^ 2 := by
  have hη : (0 : ℝ) < c.eta d n ε := by exact_mod_cast c.eta_pos n hd hKb hε
  have hs0 : (0 : ℝ) < c.s d n ε := by exact_mod_cast c.s_pos n hd hKb hε
  set A : ℝ := (c.Cf : ℝ) * ((n : ℝ) + 1) + 1 with hA
  have hCf0 : (0 : ℝ) ≤ c.Cf := Nat.cast_nonneg _
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hA1 : 1 ≤ A := by have : 0 ≤ (c.Cf : ℝ) * ((n : ℝ) + 1) := by positivity
                         linarith
  have hsle : (c.s d n ε : ℝ) ≤ (c.eta d n ε : ℝ) / (2 * A) := by
    have : c.s d n ε ≤ c.eta d n ε / (2 * (c.Cf * (n + 1) + 1)) := min_le_right _ _
    have h' : ((c.s d n ε : ℚ) : ℝ) ≤ ((c.eta d n ε / (2 * (c.Cf * (n + 1) + 1)) : ℚ) : ℝ) := by
      exact_mod_cast this
    simpa [hA] using h'
  have hδle : (c.delta d n ε : ℝ) ≤ (c.eta d n ε : ℝ) ^ 2 / 2 := by
    have : c.delta d n ε ≤ c.eta d n ε ^ 2 / 2 := min_le_right _ _
    exact_mod_cast this
  have h1 : (c.s d n ε : ℝ) ^ 2 ≤ ((c.eta d n ε : ℝ) / (2 * A)) ^ 2 := pow_le_pow_left₀ hs0.le hsle 2
  have h2 : (c.Cf : ℝ) * n ≤ A ^ 2 := by nlinarith
  have h3 : 2 * (c.Cf : ℝ) * n * ((c.eta d n ε : ℝ) / (2 * A)) ^ 2 =
      ((c.Cf : ℝ) * n) * ((c.eta d n ε : ℝ) ^ 2 / (2 * A ^ 2)) := by
    field_simp
  have h4 : ((c.Cf : ℝ) * n) * ((c.eta d n ε : ℝ) ^ 2 / (2 * A ^ 2)) ≤
      A ^ 2 * ((c.eta d n ε : ℝ) ^ 2 / (2 * A ^ 2)) :=
    mul_le_mul_of_nonneg_right h2 (by positivity)
  have h5 : A ^ 2 * ((c.eta d n ε : ℝ) ^ 2 / (2 * A ^ 2)) = (c.eta d n ε : ℝ) ^ 2 / 2 := by
    field_simp
  have h6 : 2 * (c.Cf : ℝ) * n * (c.s d n ε : ℝ) ^ 2 ≤
      2 * (c.Cf : ℝ) * n * ((c.eta d n ε : ℝ) / (2 * A)) ^ 2 :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  linarith

/-- The error multiplier of `conditional_counting_loss` is at most the rational `M`. -/
theorem AlgConsts.multiplier_le (hd : 2 ≤ d) (hKb : 1 ≤ c.Kb) {ρ' : ℝ} (hρ : 0 ≤ ρ') :
    lamc d * (d + 1) * n * ((qd d)⁻¹ ^ d * Real.sqrt (d + 1) * (c.Kb : ℝ) * Real.sqrt n * ρ') ≤
      (c.M d n : ℝ) * ρ' := by
  have hq := qd_pos hd
  have hl := lamc_pos hd
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hK0 : (0 : ℝ) ≤ c.Kb := Nat.cast_nonneg _
  have hsd : Real.sqrt ((d : ℝ) + 1) ≤ (d : ℝ) + 1 := by
    rw [Real.sqrt_le_left (by positivity)]
    have : (1 : ℝ) ≤ (d : ℝ) + 1 := by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
    nlinarith
  have hsn : Real.sqrt (n : ℝ) ≤ (n : ℝ) + 1 := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  have hM : (c.M d n : ℝ) = lamc d * (d + 1) * (n + 1) * ((qd d)⁻¹ ^ d * (d + 1) * c.Kb * (n + 1)) := by
    simp [AlgConsts.M, lamcQ_cast, qdQ_cast]
  rw [hM]
  have hqi : 0 ≤ (qd d)⁻¹ ^ d := by positivity
  calc lamc d * (d + 1) * n * ((qd d)⁻¹ ^ d * Real.sqrt (d + 1) * (c.Kb : ℝ) * Real.sqrt n * ρ')
      ≤ lamc d * (d + 1) * (n + 1) * ((qd d)⁻¹ ^ d * (d + 1) * (c.Kb : ℝ) * (n + 1) * ρ') := by
        gcongr
        linarith
    _ = lamc d * (d + 1) * (n + 1) * ((qd d)⁻¹ ^ d * (d + 1) * c.Kb * (n + 1)) * ρ' := by ring

end Params

/-! ## Accuracy -/

section Accuracy

variable {d : ℕ}

/-- `conditional_counting_loss` (Main.lean) along an arbitrary duplicate-free elimination order
covering the vertices (same proof, with `relative_error_of_oracle` at the list `order`). -/
theorem conditional_counting_loss_order (hd : 2 ≤ d) {K : ℝ} (hK : 1 ≤ K)
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (nbl : V → List V) (hnbl : ∀ v u, u ∈ nbl v ↔ G.Adj v u) (hnodup : ∀ v, (nbl v).Nodup)
    (hdeg : ∀ v, (nbl v).length ≤ d + 1) (zhat : Finset V → V → ℝ) {ρ ε : ℝ}
    (hρ : 0 ≤ ρ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hfit : ∀ (T : Finset V) (u : V) (hu : u ∈ T) (hdir : (T.filter (G.Adj u)).card ≤ d),
      ∃ (b : Factor d) (a v : Fn d),
        MomentBound ((DirectedProblem.ofLists G nbl hnbl hnodup hdeg T u hu hdir).toTree hd) K b ∧
        a 0 (hroot d) = 1 ∧
        ((DirectedProblem.ofLists G nbl hnbl hnodup hdeg T u hu hdir).toTree hd).loss b a v ≤ ρ ^ 2 ∧
        v 0 (hroot d) = zhat T u)
    (hsmall : lamc d * (d + 1) * Fintype.card V *
        ((qd d)⁻¹ ^ d * Real.sqrt (d + 1) * K * Real.sqrt (Fintype.card V) * ρ) ≤ ε / 2)
    (order : List V) (hord : ∀ v, v ∈ order) (hnd : order.Nodup) :
    |zEst (lamc d) nbl zhat Finset.univ order / Z G (lamc d) Finset.univ - 1| ≤ ε := by
  have hq := qd_pos hd
  have hKpos : 0 < K := by linarith
  set τ := (qd d)⁻¹ ^ d * Real.sqrt (d + 1) * K * Real.sqrt (Fintype.card V) * ρ with hτdef
  have hτ : 0 ≤ τ := by positivity
  have horacle : ∀ T u, u ∈ T → (T.filter (G.Adj u)).card + 1 ≤ d + 1 →
      |zhat T u - vac G (lamc d) T u| ≤ τ := by
    intro T u hu hdir'
    have hdir : (T.filter (G.Adj u)).card ≤ d := by omega
    obtain ⟨b, a, v, hM, ha, hloss, hv⟩ := hfit T u hu hdir
    set P := DirectedProblem.ofLists G nbl hnbl hnodup hdeg T u hu hdir
    have h := root_error_of_loss hd (P.toTree hd) hK b hM a v ha hρ hloss
    rw [DirectedProblem.toTree_z_root, hv] at h
    have hcard : (P.S.card : ℝ) ≤ Fintype.card V := by exact_mod_cast Finset.card_le_univ _
    calc |zhat T u - vac G (lamc d) T u|
        ≤ (qd d)⁻¹ ^ d * Real.sqrt (d + 1) * K * Real.sqrt (P.S.card) * ρ := h
      _ ≤ τ := by
        rw [hτdef]
        gcongr
  have hlen : (order.length : ℝ) ≤ Fintype.card V := by exact_mod_cast hnd.length_le_card
  refine relative_error_of_oracle (lamc_pos hd).le nbl hnbl (Δ := d + 1) hdeg zhat hτ hε hε1
    horacle Finset.univ order (fun v _ => List.mem_toFinset.2 (hord v)) ?_
  have hl := (lamc_pos hd).le
  have h1 : lamc d * ((d + 1 : ℕ) : ℝ) * (order.length : ℝ) * τ ≤
      lamc d * ((d + 1 : ℕ) : ℝ) * (Fintype.card V : ℝ) * τ := by
    gcongr
  push_cast at h1 ⊢
  linarith [hsmall]

/-- The accuracy theorem at the raw accuracy `ε` (no rounding); see `algorithm_accuracy_of_specs`. -/
theorem algorithm_accuracy_raw (hd : 2 ≤ d) {ρ rt : ℕ} (tab : LocalTable d rt)
    {Kb Cg : ℝ} (hKb : 1 ≤ Kb)
    (hMB : ∀ (V : Type) [DecidableEq V] (P : DirectedProblem V d),
      MomentBound (P.toTree hd) Kb (P.tableFactor tab))
    (hUADA : UADAAt hd tab ρ Cg) :
    ∃ c : AlgConsts, 1 ≤ c.Kop ∧ 1 ≤ c.Kb ∧ ∀ {k ρo : ℕ} (compress : CompressProc d ρ k)
      (linOracle : LinOracleProc d ρ k ρo) (contactInt : ContactIntProc d ρ k ρo),
      CompressSpec hd compress → LinOracleSpec linOracle → ContactIntSpec hd tab contactInt →
      ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
        (nbl : V → List V) (hnbl : ∀ v u, u ∈ nbl v ↔ G.Adj v u) (hnodup : ∀ v, (nbl v).Nodup)
        (hdeg : ∀ v, (nbl v).length ≤ d + 1) (order : List V), (∀ v, v ∈ order) → order.Nodup →
        ∀ ε : ℚ, 0 < ε → ε ≤ 1 →
        |((zEstQ (lamcQ d) nbl (zhatFam c compress linOracle contactInt G nbl hnbl hnodup hdeg ε)
            Finset.univ order : ℚ) : ℝ) / Z G (lamc d) Finset.univ - 1| ≤ ε := by
  obtain ⟨Cf, hCf, hfit⟩ := hypfit_of_near_minimizer hd hKb
  obtain ⟨Kop, hKop, hopAll⟩ := exists_opBound hd hKb
  refine ⟨⟨⌈Kop⌉₊, ⌈Cg⌉₊, ⌈Cf⌉₊, ⌈Kb⌉₊⟩, ?_, ?_, ?_⟩
  · have : (1 : ℝ) ≤ (⌈Kop⌉₊ : ℝ) := hKop.trans (Nat.le_ceil _)
    exact_mod_cast this
  · have : (1 : ℝ) ≤ (⌈Kb⌉₊ : ℝ) := hKb.trans (Nat.le_ceil _)
    exact_mod_cast this
  intro k ρo compress linOracle contactInt hC hL hI V _ _ G _ nbl hnbl hnodup hdeg order hord hnd ε
    hε hε1
  set c : AlgConsts := ⟨⌈Kop⌉₊, ⌈Cg⌉₊, ⌈Cf⌉₊, ⌈Kb⌉₊⟩ with hc
  set n := Fintype.card V with hn
  -- constants
  have hKq : Kop ≤ (c.Kop : ℝ) := Nat.le_ceil _
  have hKq1 : (1 : ℝ) ≤ c.Kop := hKop.trans hKq
  have hCgq : Cg ≤ (c.Cg : ℝ) := Nat.le_ceil _
  have hCfq : Cf ≤ (c.Cf : ℝ) := Nat.le_ceil _
  have hKbq : Kb ≤ (c.Kb : ℝ) := Nat.le_ceil _
  have hKbq1 : (1 : ℝ) ≤ c.Kb := hKb.trans hKbq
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
  have hηL : 0 < c.etaL d n ε := by
    have : (0 : ℚ) < δ := by exact_mod_cast hδ0
    unfold AlgConsts.etaL; rw [← hδdef, ← hRdef]; positivity
  have hηLle : ((c.etaL d n ε : ℚ) : ℝ) ≤ (δ : ℝ) / (48 * (R : ℝ)) := by
    simp [AlgConsts.etaL, hδdef, hRdef]
  have hξ0 : 0 < fwXi (δ : ℝ) (c.Kop : ℝ) B := by unfold fwXi fwGamma; positivity
  have hηCcast : ((c.etaC d n ε : ℚ) : ℝ) = fwXi (δ : ℝ) (c.Kop : ℝ) B / (2 * (R : ℝ)) := by
    rw [← hBcast]; simp [AlgConsts.etaC, AlgConsts.xi, AlgConsts.gamma, fwXi, fwGamma, hδdef, hRdef]
  have hηC : 0 < c.etaC d n ε := by
    have : (0 : ℝ) < ((c.etaC d n ε : ℚ) : ℝ) := by rw [hηCcast]; positivity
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
  have hcast : ((zEstQ (lamcQ d) nbl (zhatFam c compress linOracle contactInt G nbl hnbl hnodup hdeg
      ε) Finset.univ order : ℚ) : ℝ) =
      zEst (lamc d) nbl
        (fun T u => ((zhatFam c compress linOracle contactInt G nbl hnbl hnodup hdeg ε T u : ℚ) : ℝ))
        Finset.univ order := by
    rw [zEstQ_cast, lamcQ_cast]
  rw [hcast]
  have hKbq0 : (1 : ℝ) ≤ (c.Kb : ℝ) := hKbq1
  refine conditional_counting_loss_order hd hKbq0 G nbl hnbl hnodup hdeg _ hρ'0
    (by exact_mod_cast hε) (by exact_mod_cast hε1) ?_ ?_ order hord hnd
  · intro T u hu hdir
    set P := DirectedProblem.ofLists G nbl hnbl hnodup hdeg T u hu hdir with hP
    set b := P.tableFactor tab
    have hPn : P.S.card ≤ n := Finset.card_le_univ _
    have hb : ∀ t w ℓ, Kb⁻¹ ≤ b t w ℓ := (hMB V P).1
    have hopK : ∀ x : LState d, (P.toTree hd).loss b x.1 x.2 ≤
        (c.Kop : ℝ) ^ 2 * (P.toTree hd).liveNormSq x := by
      intro x
      have h1 := hopAll P.S.card (P.toTree hd) b hb x
      have h2 : Kop ^ 2 ≤ (c.Kop : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) hKq 2
      have h3 := (P.toTree hd).liveNormSq_nonneg x
      nlinarith
    obtain ⟨hdiam, hbd⟩ := feasKAt_fwBound hd P b ρ hR1 hKq1 hPn hopK
    -- the run is a near-minimizer over the radius-`ρ` ball
    have hnear := repRun_near_minimizer hd tab hC hL hI V P hR0 hKq1 hB1 hδ0 hδ1 hγ hopK hdiam hbd
      hηL hηLle hηC (le_of_eq hηCcast) (c.steps d n ε) hsteps
    -- the fixed-radius reference
    obtain ⟨a₀, v₀, ha₀, hga, hgv, hLA⟩ := hUADA V P n s hs0 hs2 hPn
    have hgR := c.gaugeExp_le_R n hd hKb1 hε hCgq
    have hz : (a₀, v₀) ∈ feasKAt P ρ (R : ℝ) := ⟨hga.mono hgR, hgv.mono hgR⟩
    set out := (R : ℝ) • evalPair P (repIter compress linOracle contactInt V P R (c.gamma d n ε)
      (c.etaL d n ε) (c.etaC d n ε) (c.steps d n ε)) with hout
    have hout' := hnear _ hz
    have hrefl : (P.toTree hd).fitLoss b (a₀, v₀) = (P.toTree hd).loss b a₀ v₀ := by
      simp only [DeletionTree.fitLoss, pinRoot_of_root (x := (a₀, v₀)) ha₀]
    rw [hrefl] at hout'
    have hfl := hfit P.S.card (P.toTree hd) b hb a₀ v₀ (pinRoot out).1 (pinRoot out).2 s δ hs0.le
      hLA hout'
    -- the moment bound with the rounded constant
    have hMBq : MomentBound (P.toTree hd) (c.Kb : ℝ) b := by
      obtain ⟨hb1, hb2⟩ := hMB V P
      refine ⟨fun t w ℓ => le_trans (inv_anti₀ (by linarith) hKbq) (hb1 t w ℓ), fun t ht => ?_⟩
      exact (hb2 t ht).trans (pow_le_pow_left₀ (by linarith) hKbq 2)
    refine ⟨b, (pinRoot out).1, (pinRoot out).2, hMBq, pinRoot_root _, ?_, ?_⟩
    · rw [hρ'2]
      have hcard : (P.S.card : ℝ) ≤ n := by exact_mod_cast hPn
      have h1 : 2 * Cf * P.S.card * (s : ℝ) ^ 2 ≤ 2 * (c.Cf : ℝ) * n * (s : ℝ) ^ 2 := by
        have : Cf * P.S.card ≤ (c.Cf : ℝ) * n :=
          mul_le_mul hCfq hcard (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        nlinarith [sq_nonneg (s : ℝ)]
      linarith
    · -- the root value of the output is the rational estimate
      have hz' : zhatFam c compress linOracle contactInt G nbl hnbl hnodup hdeg ε T u =
          repZhat c compress linOracle contactInt V P n ε := by
        simp only [zhatFam, dif_pos (show u ∈ T ∧ (T.filter (G.Adj u)).card ≤ d from ⟨hu, hdir⟩)]
        rfl
      rw [hz', repZhat]
      simp only [pinRoot, hout, evalPair, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
        MixRep.eval_root, Rat.cast_mul]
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

/-- **ALG accuracy for the rational estimator built from the procedures.**  From `MomentBound`
(constant `Kb`) and the fixed-radius UA-DA conclusion `UADAAt` (radius `ρ`, gauge exponent `Cg`)
there are natural constants `c` such that for every outcome alphabet `Fin (k+1)`, objective radius
`ρo` and **every** triple of procedures meeting `CompressSpec`, `LinOracleSpec`, `ContactIntSpec`,
on every graph of maximum degree `≤ d + 1`, every duplicate-free elimination order listing all
vertices and every rational `ε ∈ (0, 1]`, the rational estimate `fptasEst` has relative error
`≤ ε`. -/
theorem algorithm_accuracy_of_specs (hd : 2 ≤ d) {ρ rt : ℕ} (tab : LocalTable d rt)
    {Kb Cg : ℝ} (hKb : 1 ≤ Kb)
    (hMB : ∀ (V : Type) [DecidableEq V] (P : DirectedProblem V d),
      MomentBound (P.toTree hd) Kb (P.tableFactor tab))
    (hUADA : UADAAt hd tab ρ Cg) :
    ∃ c : AlgConsts, 1 ≤ c.Kop ∧ 1 ≤ c.Kb ∧ ∀ {k ρo : ℕ} (compress : CompressProc d ρ k)
      (linOracle : LinOracleProc d ρ k ρo) (contactInt : ContactIntProc d ρ k ρo),
      CompressSpec hd compress → LinOracleSpec linOracle → ContactIntSpec hd tab contactInt →
      ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
        (nbl : V → List V) (hnbl : ∀ v u, u ∈ nbl v ↔ G.Adj v u) (hnodup : ∀ v, (nbl v).Nodup)
        (hdeg : ∀ v, (nbl v).length ≤ d + 1) (order : List V), (∀ v, v ∈ order) → order.Nodup →
        ∀ ε : ℚ, 0 < ε → ε ≤ 1 →
        |((fptasEst c compress linOracle contactInt G nbl hnbl hnodup hdeg order ε : ℚ) : ℝ) /
            Z G (lamc d) Finset.univ - 1| ≤ ε := by
  obtain ⟨c, hc1, hc2, hc⟩ := algorithm_accuracy_raw hd tab hKb hMB hUADA
  refine ⟨c, hc1, hc2, ?_⟩
  intro k ρo compress linOracle contactInt hC hL hI V _ _ G _ nbl hnbl hnodup hdeg order hord hnd ε
    hε hε1
  have h0 := epsRound_pos hε
  have h1 := epsRound_le hε
  have h := hc compress linOracle contactInt hC hL hI G nbl hnbl hnodup hdeg order hord hnd
    (epsRound ε) h0 (h1.trans hε1)
  have h1' : ((epsRound ε : ℚ) : ℝ) ≤ (ε : ℝ) := by exact_mod_cast h1
  exact h.trans h1'

/-- **ALG accuracy from the packaged fixed-radius UA-DA node.** -/
theorem algorithm_accuracy_of_fixedRadius (hd : 2 ≤ d) (h : FixedRadiusUADA d hd) :
    ∃ (ρ rt : ℕ) (tab : LocalTable d rt) (c : AlgConsts), 1 ≤ c.Kop ∧ 1 ≤ c.Kb ∧
      ∀ {k ρo : ℕ} (compress : CompressProc d ρ k)
      (linOracle : LinOracleProc d ρ k ρo) (contactInt : ContactIntProc d ρ k ρo),
      CompressSpec hd compress → LinOracleSpec linOracle → ContactIntSpec hd tab contactInt →
      ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
        (nbl : V → List V) (hnbl : ∀ v u, u ∈ nbl v ↔ G.Adj v u) (hnodup : ∀ v, (nbl v).Nodup)
        (hdeg : ∀ v, (nbl v).length ≤ d + 1) (order : List V), (∀ v, v ∈ order) → order.Nodup →
        ∀ ε : ℚ, 0 < ε → ε ≤ 1 →
        |((fptasEst c compress linOracle contactInt G nbl hnbl hnodup hdeg order ε : ℚ) : ℝ) /
            Z G (lamc d) Finset.univ - 1| ≤ ε := by
  obtain ⟨ρ, rt, tab, Kb, Cg, hKb, -, hMB, hU⟩ := h
  obtain ⟨c, hc1, hc2, hc⟩ := algorithm_accuracy_of_specs hd tab hKb hMB hU
  exact ⟨ρ, rt, tab, c, hc1, hc2, hc⟩

end Accuracy

end CritFPTAS
