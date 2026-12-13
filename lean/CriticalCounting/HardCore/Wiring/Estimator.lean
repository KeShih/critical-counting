import CriticalCounting.HardCore.Wiring.Steps
import CriticalCounting.HardCore.Seeds.Root
import CriticalCounting.HardCore.Product.Normalize
import CriticalCounting.HardCore.Residual

/-!
# The angle estimator of §2 and its accuracy at every residual root (deliverable (a))

Paper, §2 ("Finite measures"): "Split by the live-slot pattern `b`. ... On each piece list all
current base tests, all next base tests pulled to live slots, and their formal pair products. ...
we can produce finite positive subprobabilities `ν_{t,b}` on actual records, matching the Gram of
this list under `µ_{t,b}` entrywise within `e^{−AS}`" and ("Backward regression") "Starting at
`p̂_H = 0`, evaluate the response `r_t = F(C(q̂))` on the records at time `t` ... Regress `r_t` on
current base tests by squared error under `ν_t` plus `τ` times squared Euclidean coefficient norm,
obtaining `p̂_t`. Take `τ = e^{−C₁S}` ... Since `a_H = 0`, the deterministic initial prediction has
error `O((H + 1)δ^{1/4})`."

## The estimator `estimatorA supp C n ε` (a `Residual.Oracle d`)

On a directed root `s` of a graph `Hg` with ports `Q`:

1. horizon `H = n + 1`, precision `L = Lc d n ε`, coarse order `h = ⌈L^C⌉`, coefficient bound
   `B = coefB` (explicit), fine precision `L′ = L + log(B √d)`, fine order `h′ = ⌈L′^C⌉`, test
   order `hT = max h h′`, ridge `τ = (η/(4HB))²`, Gram tolerance `εG`, per-pattern tolerance
   `εp = εG/(2·2^d)` (`η = ε/(2(n+1)(d+1))`);
2. records `Q.SRecAll s H` (seed records), tests `recTest` (the indicators `D_t(hT)`);
3. at every time `t < H` the empirical measure `ν_t = guardedMerge (ν_{t,b})_b εp` of the pieces
   `ν_{t,b} = supp … t b` supplied for the live-slot patterns `b` (`empNu`);
4. backward ridge regression from `ĉ_H = 0` with exact responses `F(C(q̂))` (`δr = 0`), a ridge
   minimiser chosen classically (`ridgeMin`, `coefAt`);
5. output: the prediction `p̂_0` at the single root record `seedRootRecord`.

## Hypotheses (named Props)

* `ForecastAt d C`: the conclusion of `ForecastTheorem` for the neighbourhood `Uread d`, the bound
  `Bread d` and `K0 = 0` (obtained from `ForecastTheorem` by `forecastAt_of_forecastTheorem`).
* `GramPieces supp`: the supplied pieces are nonnegative and match the Gram matrix of the step
  list (`1`, current tests, pulled next tests, and their formal pair products) under the live law
  restricted to the pattern, entrywise within the requested tolerance (§2 "Finite measures"; the
  exact form a constructing lane must deliver). It is satisfiable (`gramPieces_exact`, the
  exact-information supplier); its content in the paper is the efficient construction.

## Main result

* `estimatorA_accurate`: under `ForecastAt d C` and `GramPieces supp`, at every good root with
  `s.S = univ` of a graph with at most `n` vertices and injective ports,
  `|estimatorA … − hcAngle| ≤ ε/(2(n+1)(d+1))`.

## Deviations

* Rounding of responses is exact (`δr = 0`); real-number ridge minimisers are chosen classically.
* The empirical measure of a time `t ≥ H` (never used) is set to `0`.
* No running time is claimed (the explicit `coefB` and `εG` are not the paper's polynomial
  sizes).
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CriticalCounting.Wiring

open Finset Complex CriticalCounting.Nonlinear CriticalCounting.Product CriticalCounting.Seeds

/-! ### Live-slot patterns and the step list -/

section Patterns

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} (P : PortNumbering G d) (s : HState V d)

/-- The live-slot pattern of a record. -/
def recPattern {H : ℕ} (ω : P.SRecAll s H) : Fin d → Bool := fun k => P.liveK s ω.1 ω.2.1 k

/-- The live law at time `t` restricted to the pattern `b` (`µ_{t,b}`). -/
def patMu (H t : ℕ) (b : Fin d → Bool) (ω : P.SRecAll s H) : ℝ :=
  if recPattern P s ω = b then P.seedMu s H t ω else 0

lemma sum_patMu (H t : ℕ) (ω : P.SRecAll s H) : ∑ b, patMu P s H t b ω = P.seedMu s H t ω := by
  unfold patMu
  rw [Finset.sum_ite_eq]
  simp

lemma patMu_nonneg (H t : ℕ) (b : Fin d → Bool) (ω : P.SRecAll s H) : 0 ≤ patMu P s H t b ω := by
  unfold patMu
  split_ifs
  · exact P.seedMu_nonneg_reset s t ω
  · exact le_rfl

/-- The list of the step: `1`, current tests, pulled next tests, and formal pair products. -/
abbrev stepPsi (H hT : ℕ) :=
  pairList (stepList (P.seedPull s H) (recTest P s (H := H) (hT := hT)) (recTest P s))

lemma abs_stepPsi_le (H hT : ℕ) (A) (ω : P.SRecAll s H) : |stepPsi P s H hT A ω| ≤ 1 := by
  have h1 := abs_stepList_le (P.seedPull s H) (recTest P s (H := H) (hT := hT)) (recTest P s)
    (abs_recTest_le P s) (abs_recTest_le P s)
  rcases A with A | ⟨A, A'⟩
  · exact h1 A ω
  · show |stepList _ _ _ A ω * stepList _ _ _ A' ω| ≤ 1
    rw [abs_mul]
    exact (mul_le_mul (h1 A ω) (h1 A' ω) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

end Patterns

/-! ### Piece suppliers and the Gram hypothesis -/

/-- A supplier of empirical pieces: for an instance (graph, ports, root), a horizon `H`, a test
order `hT`, a tolerance `ε`, a time `t` and a live-slot pattern `b`, a weight on the seed
records. -/
abbrev PieceSupplier (d : ℕ) : Type 1 :=
  ∀ (W : Type) [Fintype W] [DecidableEq W] (Hg : SimpleGraph W) [DecidableRel Hg.Adj]
    (Q : PortNumbering Hg d) (s : HState W d) (H : ℕ),
    ℕ → ℝ → ℕ → (Fin d → Bool) → Q.SRecAll s H → ℝ

/-- **The Gram hypothesis** (§2 "Finite measures", exact form): at every good root with
`s.S = univ` of a graph with injective ports, for every horizon, test order, tolerance `ε > 0`,
time `t < H` and pattern `b`, the supplied piece is nonnegative and matches the Gram matrix of the
step list under `µ_{t,b}` entrywise within `ε`. -/
def GramPieces {d : ℕ} (supp : PieceSupplier d) : Prop :=
  ∀ (W : Type) [Fintype W] [DecidableEq W] (Hg : SimpleGraph W) [DecidableRel Hg.Adj]
    (Q : PortNumbering Hg d) (s : HState W d), Q.PortInj → Q.Good s → s.S = univ →
    ∀ (H hT : ℕ) (ε : ℝ), 0 < ε → ∀ t < H, ∀ b : Fin d → Bool,
      (∀ ω, 0 ≤ supp W Hg Q s H hT ε t b ω) ∧
      ∀ A A', |gram (patMu Q s H t b) (stepPsi Q s H hT) A A'
        - gram (supp W Hg Q s H hT ε t b) (stepPsi Q s H hT) A A'| ≤ ε

/-- The exact-information supplier (exponentially large in general; a consistency check). -/
def exactSupplier (d : ℕ) : PieceSupplier d :=
  fun _ _ _ _ _ Q s H _ _ t b => patMu Q s H t b

/-- `GramPieces` is satisfiable. -/
theorem gramPieces_exact (d : ℕ) : GramPieces (exactSupplier d) := by
  intro W _ _ Hg _ Q s _ _ _ H _ _ hε t _ b
  refine ⟨fun ω => patMu_nonneg Q s H t b ω, fun A A' => ?_⟩
  simp only [exactSupplier, sub_self, abs_zero]
  exact hε.le

/-- **The forecast estimate at the fixed neighbourhood** (the conclusion of `ForecastTheorem`
for `U = Uread d`, `B = Bread d`, `K0 = 0`, with the exponent `C`). -/
def ForecastAt (d : ℕ) (C : ℝ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : PortNumbering G d) (s : HState V d), P.PortInj → P.Good s →
    (univ \ s.S).card ≤ 0 + 1 →
    ∀ L : ℝ, 2 + Real.log (2 * (Fintype.card V : ℝ) + 3) ≤ L →
      P.ForecastEstimate s L ⌈L ^ C⌉₊ (Uread d) (Bread d)

theorem forecastAt_of_forecastTheorem (hF : ForecastTheorem) {d : ℕ} (hd : 2 ≤ d) :
    ∃ C : ℝ, ForecastAt d C :=
  hF d hd (Uread d) (Bread d) 0 (isOpen_Uread hd) fun y hy => real_mem_Uread hd y hy

/-! ### Backward ridge regression -/

section Ridge

variable {Ω ι : Type*} [Fintype Ω] [Fintype ι]

open Classical in
/-- A ridge minimiser (chosen classically; `0` if none exists). -/
def ridgeMin (ν : Ω → ℝ) (φ : ι → Ω → ℝ) (τ : ℝ) (r : Ω → ℝ) : ι → ℝ :=
  if h : ∃ c : ι → ℝ, ∀ c', ridgeObj ν φ τ r c ≤ ridgeObj ν φ τ r c' then h.choose else 0

lemma ridgeMin_spec {ν : Ω → ℝ} (hν : ∀ ω, 0 ≤ ν ω) (φ : ι → Ω → ℝ) {τ : ℝ} (hτ : 0 < τ)
    (r : Ω → ℝ) (c' : ι → ℝ) : ridgeObj ν φ τ r (ridgeMin ν φ τ r) ≤ ridgeObj ν φ τ r c' := by
  have hex := exists_ridge_minimizer ν hν φ hτ r
  unfold ridgeMin
  rw [dif_pos hex]
  exact hex.choose_spec c'

/-- The backward recursion: `k` steps before the horizon. -/
def backCoef (d : ℕ) (ν : ℕ → Ω → ℝ) (pull : Ω → Fin d → Option Ω) (φ : ι → Ω → ℝ) (τ : ℝ)
    (H : ℕ) : ℕ → ι → ℝ
  | 0 => 0
  | k + 1 => ridgeMin (ν (H - (k + 1))) φ τ (response d pull (fit φ (backCoef d ν pull φ τ H k)))

/-- The coefficients `ĉ_t` of the run (`ĉ_H = 0`). -/
def coefAt (d : ℕ) (ν : ℕ → Ω → ℝ) (pull : Ω → Fin d → Option Ω) (φ : ι → Ω → ℝ) (τ : ℝ)
    (H t : ℕ) : ι → ℝ :=
  backCoef d ν pull φ τ H (H - t)

lemma coefAt_H (d : ℕ) (ν : ℕ → Ω → ℝ) (pull : Ω → Fin d → Option Ω) (φ : ι → Ω → ℝ)
    (τ : ℝ) (H : ℕ) : coefAt d ν pull φ τ H H = 0 := by
  simp [coefAt, backCoef]

lemma coefAt_lt (d : ℕ) (ν : ℕ → Ω → ℝ) (pull : Ω → Fin d → Option Ω) (φ : ι → Ω → ℝ)
    (τ : ℝ) {H t : ℕ} (ht : t < H) :
    coefAt d ν pull φ τ H t
      = ridgeMin (ν t) φ τ (response d pull (fit φ (coefAt d ν pull φ τ H (t + 1)))) := by
  unfold coefAt
  have e : H - t = (H - (t + 1)) + 1 := by omega
  rw [e, backCoef]
  have e2 : H - (H - (t + 1) + 1) = t := by omega
  rw [e2]

end Ridge

/-! ### Parameters -/

/-- The per-call target accuracy `η = ε / (2(n + 1)(d + 1))`. -/
def etaT (d n : ℕ) (ε : ℝ) : ℝ := ε / (2 * ((n : ℝ) + 1) * ((d : ℝ) + 1))

/-- `X = 4(n + 1)(κ_d + 1)/η`. -/
def Xc (d n : ℕ) (ε : ℝ) : ℝ := 4 * ((n : ℝ) + 1) * (kappaConst d + 1) / etaT d n ε

/-- The precision `L = max(2 + log(2n + 3), 4 log X)` (so `δ = e^{−L}`, `δ^{1/4} ≤ 1/X`). -/
def Lc (d n : ℕ) (ε : ℝ) : ℝ := max (2 + Real.log (2 * (n : ℝ) + 3)) (4 * Real.log (Xc d n ε))

/-- The coarse order `h = ⌈L^C⌉`. -/
def hc (C : ℝ) (d n : ℕ) (ε : ℝ) : ℕ := ⌈Lc d n ε ^ C⌉₊

section Instance

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} (P : PortNumbering G d) (s : HState V d)

/-- The fine precision `L′ = L + log(B √d)` (so `B √d δ′ = δ`). -/
def Lf (C : ℝ) (n : ℕ) (ε : ℝ) : ℝ :=
  Lc d n ε + Real.log (coefB P s (n + 1) (hc C d n ε) * Real.sqrt d)

/-- The fine order `h′ = ⌈L′^C⌉`. -/
def hf (C : ℝ) (n : ℕ) (ε : ℝ) : ℕ := ⌈Lf P s C n ε ^ C⌉₊

/-- The test order `hT = max(h, h′)`. -/
def hTP (C : ℝ) (n : ℕ) (ε : ℝ) : ℕ := max (hc C d n ε) (hf P s C n ε)

/-- The ridge penalty `τ = (η / (4(n + 1)B))²`. -/
def tauP (C : ℝ) (n : ℕ) (ε : ℝ) : ℝ :=
  (etaT d n ε / (4 * ((n : ℝ) + 1) * coefB P s (n + 1) (hc C d n ε))) ^ 2

/-- The `ℓ¹` bound `Bdiff` of the regression run. -/
def BdP (C : ℝ) (n : ℕ) (ε : ℝ) : ℝ :=
  Real.sqrt (Fintype.card (RIdx P s (n + 1) (hTP P s C n ε)))
      * ((2 + 0) * Real.sqrt (1 / tauP P s C n ε)) + coefB P s (n + 1) (hc C d n ε)

/-- `√εG = min(η / (8(n + 1)Bdiff), δ / (B + B′)²)`. -/
def eP (C : ℝ) (n : ℕ) (ε : ℝ) : ℝ :=
  min (etaT d n ε / (8 * ((n : ℝ) + 1) * BdP P s C n ε))
    (Real.exp (-Lc d n ε)
      / (coefB P s (n + 1) (hc C d n ε) + coefB P s (n + 1) (hf P s C n ε)) ^ 2)

/-- The Gram tolerance `εG`. -/
def εGP (C : ℝ) (n : ℕ) (ε : ℝ) : ℝ := eP P s C n ε ^ 2

/-- The per-pattern tolerance `εp = εG / (2 · 2^d)`. -/
def εpP (C : ℝ) (n : ℕ) (ε : ℝ) : ℝ := εGP P s C n ε / (2 * (2 : ℝ) ^ d)

/-- The merged empirical measure at time `t` (`ν_t`; zero for `t ≥ H`). -/
def empNu (supp : PieceSupplier d) (C : ℝ) (n : ℕ) (ε : ℝ) (t : ℕ) :
    P.SRecAll s (n + 1) → ℝ :=
  if t < n + 1 then
    guardedMerge (fun b => supp V G P s (n + 1) (hTP P s C n ε) (εpP P s C n ε) t b)
      (εpP P s C n ε)
  else fun _ => 0

/-- The coefficients of the run. -/
def coefRun (supp : PieceSupplier d) (C : ℝ) (n : ℕ) (ε : ℝ) :
    ℕ → RIdx P s (n + 1) (hTP P s C n ε) → ℝ :=
  coefAt d (empNu P s supp C n ε) (P.seedPull s (n + 1)) (recTest P s) (tauP P s C n ε) (n + 1)

end Instance

/-- **The estimator** (deliverable (a)): the root prediction `p̂_0` of the backward ridge
regression on seed records. -/
def estimatorA {d : ℕ} (supp : PieceSupplier d) (C : ℝ) (n : ℕ) (ε : ℝ) : Residual.Oracle d :=
  fun _ _ _ _ _ Q s => fit (recTest Q s) (coefRun Q s supp C n ε 0) (Q.seedRootRecord s (n + 1))

/-! ### Arithmetic of the parameters -/

lemma sqrt_exp (a : ℝ) : Real.sqrt (Real.exp a) = Real.exp (a / 2) := by
  rw [show Real.exp a = Real.exp (a / 2) * Real.exp (a / 2) by rw [← Real.exp_add]; ring_nf,
    Real.sqrt_mul_self (Real.exp_pos _).le]

lemma kappaConst_nonneg (d : ℕ) : 0 ≤ kappaConst d := by
  unfold kappaConst; positivity

lemma etaT_pos {d n : ℕ} {ε : ℝ} (hε : 0 < ε) : 0 < etaT d n ε := by
  unfold etaT; positivity

lemma Lc_ge (d n : ℕ) (ε : ℝ) : 2 + Real.log (2 * (n : ℝ) + 3) ≤ Lc d n ε := le_max_left _ _

lemma Lc_nonneg (d n : ℕ) (ε : ℝ) : 0 ≤ Lc d n ε := by
  have h := Lc_ge d n ε
  have : 0 ≤ Real.log (2 * (n : ℝ) + 3) := Real.log_nonneg (by have := n.cast_nonneg (α := ℝ); linarith)
  linarith

/-- `δ^{1/4} · 4(n + 1)(κ_d + 1) ≤ η`. -/
lemma root4_delta_le {d n : ℕ} {ε : ℝ} (hε : 0 < ε) :
    Real.sqrt (Real.sqrt (Real.exp (-Lc d n ε))) * (4 * ((n : ℝ) + 1) * (kappaConst d + 1))
      ≤ etaT d n ε := by
  have hη := etaT_pos (d := d) (n := n) hε
  have hK : 0 < 4 * ((n : ℝ) + 1) * (kappaConst d + 1) := by
    have := kappaConst_nonneg d; positivity
  have hX : 0 < Xc d n ε := by unfold Xc; positivity
  rw [sqrt_exp, sqrt_exp]
  have hL : 4 * Real.log (Xc d n ε) ≤ Lc d n ε := le_max_right _ _
  have h1 : Real.exp (-Lc d n ε / 2 / 2) ≤ Real.exp (-Real.log (Xc d n ε)) :=
    Real.exp_le_exp.mpr (by linarith)
  rw [Real.exp_neg, Real.exp_log hX] at h1
  have hk1 : 0 < kappaConst d + 1 := by have := kappaConst_nonneg d; linarith
  have h2 : (Xc d n ε)⁻¹ * (4 * ((n : ℝ) + 1) * (kappaConst d + 1)) = etaT d n ε := by
    unfold Xc
    rw [inv_div]
    field_simp
  calc Real.exp (-Lc d n ε / 2 / 2) * (4 * ((n : ℝ) + 1) * (kappaConst d + 1))
      ≤ (Xc d n ε)⁻¹ * (4 * ((n : ℝ) + 1) * (kappaConst d + 1)) :=
        mul_le_mul_of_nonneg_right h1 hK.le
    _ = etaT d n ε := h2

/-- The final budget: `N η_run + δ ≤ η`. -/
lemma budget_arith {N κC η δ B Bd τ e κ : ℝ} (hN : 1 ≤ N) (hκC : 0 ≤ κC)
    (hK1 : Real.sqrt (Real.sqrt δ) * (4 * N * (κC + 1)) ≤ η) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hτ : Real.sqrt τ * B * N ≤ η / 4) (he : N * (2 * Bd * e) ≤ η / 4)
    (hκ : κ ≤ κC * Real.sqrt (Real.sqrt δ)) :
    N * (2 * Bd * e + Real.sqrt τ * B + 0 * Real.sqrt 1 + κ) + δ ≤ η := by
  set r := Real.sqrt (Real.sqrt δ) with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hs1 : Real.sqrt δ ≤ 1 := Real.sqrt_le_one.mpr hδ1
  have hδs : δ ≤ Real.sqrt δ := by
    have h := Real.mul_self_sqrt hδ0
    have := mul_le_mul_of_nonneg_left hs1 (Real.sqrt_nonneg δ)
    linarith
  have hsr : Real.sqrt δ ≤ r := by
    have h : r * r = Real.sqrt δ := Real.mul_self_sqrt (Real.sqrt_nonneg δ)
    have hr1 : r ≤ 1 := Real.sqrt_le_one.mpr hs1
    nlinarith
  have hδr : δ ≤ r := hδs.trans hsr
  have h4 : 4 * r ≤ η := by
    have : 4 ≤ 4 * N * (κC + 1) := by nlinarith
    nlinarith
  have hNκ : N * κ ≤ η / 4 := by
    have h1 : N * κ ≤ N * (κC * r) := mul_le_mul_of_nonneg_left hκ (by linarith)
    have h2 : 4 * (N * (κC * r)) ≤ r * (4 * N * (κC + 1)) := by nlinarith
    linarith
  have e1 : N * (2 * Bd * e + Real.sqrt τ * B + 0 * Real.sqrt 1 + κ)
      = N * (2 * Bd * e) + Real.sqrt τ * B * N + N * κ := by ring
  rw [e1]
  linarith

/-! ### Accuracy at every residual root -/

/-- **Accuracy of the estimator** at every good root with `s.S = univ` of a graph with at most
`n` vertices and injective ports, under the forecast estimate (`ForecastAt d C`) and the Gram
hypothesis (`GramPieces supp`): the error is at most `η = ε / (2(n + 1)(d + 1))`. -/
theorem estimatorA_accurate {d : ℕ} (hd : 2 ≤ d) (supp : PieceSupplier d) (hG : GramPieces supp)
    {C : ℝ} (hFC : ForecastAt d C) {n : ℕ} {ε : ℝ} (hε : 0 < ε)
    (W : Type) [Fintype W] [DecidableEq W] (Hg : SimpleGraph W) [DecidableRel Hg.Adj]
    (Q : PortNumbering Hg d) (s : HState W d) (hcard : Fintype.card W ≤ n)
    (hinj : Q.PortInj) (hs : Q.Good s) (hS : s.S = univ) :
    |estimatorA supp C n ε W Hg Q s - hcAngle Hg (lamC d) s.S s.x| ≤ etaT d n ε := by
  have hη := etaT_pos (d := d) (n := n) hε
  have hd1 : 1 ≤ d := by omega
  -- coefficient bounds and precisions
  have hB1 : 1 ≤ coefB Q s (n + 1) (hc C d n ε) := one_le_coefB Q s _ _
  have hB'1 : 1 ≤ coefB Q s (n + 1) (hf Q s C n ε) := one_le_coefB Q s _ _
  have hsd : 1 ≤ Real.sqrt d := Real.one_le_sqrt.mpr (by exact_mod_cast hd1)
  have hBsd : 1 ≤ coefB Q s (n + 1) (hc C d n ε) * Real.sqrt d :=
    one_le_mul_of_one_le_of_one_le hB1 hsd
  have hLL' : Lc d n ε ≤ Lf Q s C n ε := by
    unfold Lf; linarith [Real.log_nonneg hBsd]
  have hLmin : 2 + Real.log (2 * (Fintype.card W : ℝ) + 3) ≤ Lc d n ε := by
    refine le_trans ?_ (Lc_ge d n ε)
    have h1 : (Fintype.card W : ℝ) ≤ n := by exact_mod_cast hcard
    have h2 := Real.log_le_log (by positivity)
      (show 2 * (Fintype.card W : ℝ) + 3 ≤ 2 * n + 3 by linarith)
    linarith
  have hS1 : (univ \ s.S).card ≤ 0 + 1 := by simp [hS]
  -- the forecast estimate at the coarse and the fine precision
  have hFE : Q.ForecastEstimate s (Lc d n ε) (hc C d n ε) (Uread d) (Bread d) :=
    hFC W Hg Q s hinj hs hS1 _ hLmin
  have hFE' : Q.ForecastEstimate s (Lf Q s C n ε) (hf Q s C n ε) (Uread d) (Bread d) :=
    hFC W Hg Q s hinj hs hS1 _ (hLmin.trans hLL')
  -- positivity of the parameters
  have hBpos : 0 < coefB Q s (n + 1) (hc C d n ε) := by linarith
  have hτpos : 0 < tauP Q s C n ε := by
    unfold tauP
    exact pow_pos (div_pos hη (mul_pos (by positivity) hBpos)) 2
  have hBd1 : 1 ≤ BdP Q s C n ε := by
    unfold BdP
    have : 0 ≤ Real.sqrt (Fintype.card (RIdx Q s (n + 1) (hTP Q s C n ε)))
        * ((2 + 0) * Real.sqrt (1 / tauP Q s C n ε)) := by positivity
    linarith
  have he_pos : 0 < eP Q s C n ε := by
    unfold eP
    refine lt_min (div_pos hη (mul_pos (by positivity) (by linarith))) ?_
    exact div_pos (Real.exp_pos _) (pow_pos (by linarith) 2)
  have hεp : 0 < εpP Q s C n ε := by
    unfold εpP εGP
    exact div_pos (pow_pos he_pos 2) (by positivity)
  -- the merged empirical measures
  have hmerge : ∀ t < n + 1,
      (∀ ω, 0 ≤ empNu Q s supp C n ε t ω) ∧ (∑ ω, empNu Q s supp C n ε t ω ≤ 1) ∧
      ∀ A A', |gram (Q.seedMu s (n + 1) t) (stepPsi Q s (n + 1) (hTP Q s C n ε)) A A'
        - gram (empNu Q s supp C n ε t) (stepPsi Q s (n + 1) (hTP Q s C n ε)) A A'|
          ≤ εGP Q s C n ε := by
    intro t ht
    have hp := hG W Hg Q s hinj hs hS (n + 1) (hTP Q s C n ε) (εpP Q s C n ε) hεp t ht
    have hm : ∑ ω, ∑ b, patMu Q s (n + 1) t b ω ≤ 1 := by
      simp_rw [sum_patMu]; exact sum_seedMu_le_one Q s hd1 _ _
    have hgm := guardedMerge_correct (fun b => patMu Q s (n + 1) t b)
      (fun b => supp W Hg Q s (n + 1) (hTP Q s C n ε) (εpP Q s C n ε) t b)
      (stepPsi Q s (n + 1) (hTP Q s C n ε)) (fun b ω => patMu_nonneg Q s _ t b ω)
      (fun b ω => (hp b).1 ω) hm (abs_stepPsi_le Q s _ _) (Sum.inl none) (fun ω => rfl)
      hεp.le (fun b i j => (hp b).2 i j)
    have hsum : (fun ω => ∑ b, patMu Q s (n + 1) t b ω) = Q.seedMu s (n + 1) t :=
      funext (sum_patMu Q s _ t)
    have hbud : 2 * ((Fintype.card (Fin d → Bool) : ℝ) * εpP Q s C n ε) = εGP Q s C n ε :=
      pattern_budget d _
    rw [hsum, hbud] at hgm
    have hE : empNu Q s supp C n ε t = guardedMerge
        (fun b => supp W Hg Q s (n + 1) (hTP Q s C n ε) (εpP Q s C n ε) t b) (εpP Q s C n ε) := by
      unfold empNu; rw [if_pos ht]
    rw [hE]
    exact hgm
  have hν0 : ∀ t ω, 0 ≤ empNu Q s supp C n ε t ω := by
    intro t ω
    by_cases ht : t < n + 1
    · exact (hmerge t ht).1 ω
    · unfold empNu; rw [if_neg ht]
  have hν1 : ∀ t, ∑ ω, empNu Q s supp C n ε t ω ≤ 1 := by
    intro t
    by_cases ht : t < n + 1
    · exact (hmerge t ht).2.1
    · unfold empNu; rw [if_neg ht]; simp
  -- the step inputs at every time
  have inputs : ∀ t < n + 1, StepInputs d (Q.seedMu s (n + 1) t)
      (Q.seedTarget s (n + 1) (t + 1)) (empNu Q s supp C n ε t) (Q.seedPull s (n + 1))
      (recTest Q s) (recTest Q s) (cF Q s (hc C d n ε) (hTP Q s C n ε) (n + 1) t)
      (cF Q s (hc C d n ε) (hTP Q s C n ε) (n + 1) (t + 1))
      (Real.exp (-Lc d n ε)) (Real.exp (-Lf Q s C n ε)) (coefB Q s (n + 1) (hc C d n ε))
      (coefB Q s (n + 1) (hf Q s C n ε)) (εGP Q s C n ε) 1 1 :=
    fun t ht => stepOfForecast Q s hd hinj hs (le_max_left _ _) (le_max_right _ _) hFE hFE' t ht
      _ (hmerge t ht).2.2 (hmerge t ht).2.1
  have hBF : ∀ t, ∑ a, |cF Q s (hc C d n ε) (hTP Q s C n ε) (n + 1) t a|
      ≤ coefB Q s (n + 1) (hc C d n ε) :=
    fun t => sum_abs_liftC Q s _ (by linarith) (fun t' => sum_abs_cY_le Q s hd hs _ _ t') t
  have hmin : ∀ t < n + 1, ∀ c : RIdx Q s (n + 1) (hTP Q s C n ε) → ℝ,
      ridgeObj (empNu Q s supp C n ε t) (recTest Q s)
      (tauP Q s C n ε)
      (response d (Q.seedPull s (n + 1)) (fit (recTest Q s) (coefRun Q s supp C n ε (t + 1))))
      (coefRun Q s supp C n ε t)
      ≤ ridgeObj (empNu Q s supp C n ε t) (recTest Q s) (tauP Q s C n ε)
      (response d (Q.seedPull s (n + 1)) (fit (recTest Q s) (coefRun Q s supp C n ε (t + 1))))
      c := by
    intro t ht c
    unfold coefRun
    rw [coefAt_lt d _ _ _ _ ht]
    exact ridgeMin_spec (hν0 t) _ hτpos _ c
  -- the regression run
  let R := Q.regressionOfSeedTargets s (H := n + 1) hd hinj (empNu Q s supp C n ε) hν0
    (fun _ => recTest Q s) (fun _ _ _ _ _ _ => rfl)
    (cF Q s (hc C d n ε) (hTP Q s C n ε) (n + 1)) (coefRun Q s supp C n ε)
    (fun t => response d (Q.seedPull s (n + 1))
      (fit (recTest Q s) (coefRun Q s supp C n ε (t + 1))))
    (Real.exp (-Lc d n ε)) (Real.exp (-Lf Q s C n ε)) (coefB Q s (n + 1) (hc C d n ε))
    (coefB Q s (n + 1) (hf Q s C n ε)) (εGP Q s C n ε) 1 1 (tauP Q s C n ε) 0
    hν1 hBF hτpos (coefAt_H _ _ _ _ _ _) (fun t _ ω => by rw [sub_self, abs_zero]) hmin inputs
  -- the root error
  have hcardS : s.S.card ≤ n + 1 := by
    rw [hS, card_univ]; omega
  have hF0 : wnorm (R.μ 0) (fun ω => R.pF 0 ω - Q.Yseed Hg s (lamC d) (n + 1) ω)
      ≤ Real.exp (-Lc d n ε) :=
    forecastY_rec Q s hFE (le_max_left _ _) hd1 0 (Nat.zero_le _)
  have hroot := Q.seedRootEvalError hd hs hcardS R rfl rfl le_rfl hF0 (fun _ _ _ _ => rfl)
  have hout : estimatorA supp C n ε W Hg Q s = R.phat 0 (Q.seedRootRecord s (n + 1)) := rfl
  rw [hout]
  refine hroot.trans ?_
  -- the budget
  have heta : R.eta = 2 * BdP Q s C n ε * Real.sqrt (εGP Q s C n ε)
      + Real.sqrt (tauP Q s C n ε) * coefB Q s (n + 1) (hc C d n ε) + 0 * Real.sqrt 1
      + kappaStep d 1 1 (Real.exp (-Lc d n ε)) (Real.exp (-Lf Q s C n ε))
        (coefB Q s (n + 1) (hc C d n ε)) (coefB Q s (n + 1) (hf Q s C n ε)) (εGP Q s C n ε) :=
    rfl
  have hsqe : Real.sqrt (εGP Q s C n ε) = eP Q s C n ε := by
    unfold εGP; exact Real.sqrt_sq he_pos.le
  have hδ1 : Real.exp (-Lc d n ε) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith [Lc_nonneg d n ε])
  have hδ' : Real.exp (-Lf Q s C n ε)
      = Real.exp (-Lc d n ε) / (coefB Q s (n + 1) (hc C d n ε) * Real.sqrt d) := by
    unfold Lf
    rw [neg_add, Real.exp_add, Real.exp_neg (Real.log _), Real.exp_log (by linarith),
      div_eq_mul_inv]
  have hfine : coefB Q s (n + 1) (hc C d n ε) * Real.sqrt d * Real.exp (-Lf Q s C n ε)
      ≤ Real.exp (-Lc d n ε) := by
    rw [hδ']
    have hpos : 0 < coefB Q s (n + 1) (hc C d n ε) * Real.sqrt d := by linarith
    rw [mul_div_cancel₀ _ hpos.ne']
  have hgram : (coefB Q s (n + 1) (hc C d n ε) + coefB Q s (n + 1) (hf Q s C n ε)) ^ 2
      * Real.sqrt (εGP Q s C n ε) ≤ Real.exp (-Lc d n ε) := by
    rw [hsqe]
    have hle : eP Q s C n ε ≤ Real.exp (-Lc d n ε)
        / (coefB Q s (n + 1) (hc C d n ε) + coefB Q s (n + 1) (hf Q s C n ε)) ^ 2 :=
      min_le_right _ _
    have hp2 : 0 < (coefB Q s (n + 1) (hc C d n ε) + coefB Q s (n + 1) (hf Q s C n ε)) ^ 2 :=
      pow_pos (by linarith) 2
    rw [le_div_iff₀ hp2] at hle
    linarith
  have hκ := kappaStep_le hd (Real.exp_pos _).le hδ1 (Real.exp_pos _).le hB1 (by linarith)
    hfine hgram le_rfl le_rfl
  have hτ : Real.sqrt (tauP Q s C n ε) * coefB Q s (n + 1) (hc C d n ε) * ((n : ℝ) + 1)
      ≤ etaT d n ε / 4 := by
    have hsq : Real.sqrt (tauP Q s C n ε)
        = etaT d n ε / (4 * ((n : ℝ) + 1) * coefB Q s (n + 1) (hc C d n ε)) := by
      unfold tauP
      exact Real.sqrt_sq (div_pos hη (mul_pos (by positivity) hBpos)).le
    rw [hsq]
    apply le_of_eq
    field_simp
  have he : ((n : ℝ) + 1) * (2 * BdP Q s C n ε * eP Q s C n ε) ≤ etaT d n ε / 4 := by
    have hle : eP Q s C n ε ≤ etaT d n ε / (8 * ((n : ℝ) + 1) * BdP Q s C n ε) :=
      min_le_left _ _
    have hp : 0 < 8 * ((n : ℝ) + 1) * BdP Q s C n ε := mul_pos (by positivity) (by linarith)
    rw [le_div_iff₀ hp] at hle
    nlinarith
  have hfin := budget_arith (N := (n : ℝ) + 1) (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])
    (kappaConst_nonneg d) (root4_delta_le hε) (Real.exp_pos _).le hδ1 hτ he hκ
  rw [heta, hsqe]
  push_cast
  linarith

end CriticalCounting.Wiring
