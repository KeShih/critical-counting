import CriticalCounting.Walks.HardCore.Sample
import CriticalCounting.Walks.HardCore.Accept
import CriticalCounting.Walks.HardCore.ArithEval
import CriticalCounting.Walks.Solve
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Walks/HardCore/AlgLevel: one level of a directed query (fit, check, shortcuts)

Paper: *Critical Ising and hard-core counting by compressing walks* (December 2026), §3.1 and
§3.3:

> Given finite positive samples `ν_t` of live histories of total mass at most one, fit the angles
> backwards from `Ŷ_H = 0`. On each history of `ν_t` apply `F` to the pulls of `Ŷ_{t+1}` and round
> within `τ` to obtain `r_t`. Set `Ŷ_t = cᵀΦ_t`, `c = argmin_b {‖bᵀΦ_t − r_t‖²_{2,ν_t} +
> 2^{-2h}‖b‖²_2}`. (3.4) … With `K` the matrix in (3.6) on the sample and `W` its positive diagonal
> weight matrix, solve `(K + 2^{-2h} W^{-1}) b = r_t`. Then `Ŷ_t(P) = ∑_{P'} b_{P'} B_h(m(P, P'))`
> by the normal equations. An empty sample gives zero.
>
> At each level of every directed query take `p = Ŷ_t` and let `q_i` be the pulls of `Ŷ_{t+1}`.
> With `c'` the coefficients of all unknowns in (3.8), compute
> `σ² = min_{c'} {∑_{i,j} ‖E_{i,j}‖²_{2,ν_t} + 2^{-2l}‖c'‖²_2}`. (3.10) … This is one more positive
> definite linear solve. Each coefficient vector can be restricted to the span of the sample
> feature vectors … using span coefficients `b` gives sample values `Kb` and squared norm `bᵀKb`.
> Dependent directions may be dropped. Accept the trial if at every check
> `2(d+1)τ + 10(d+1)J²(σ + τ) ≤ θ`. (3.11)
>
> **Two shortcuts.** If no prefix law was changed in constructing `ν_t`, then `ν_t = µ_t`. In that
> case one may replace (3.11) by `‖Ŷ_t − r_t‖_{2,ν_t} + τ ≤ θ`. … On any empty sample … Predict
> zero and skip the check.

## The computation (`levelStep` = HC-sample's sample + `levelOn`, computable over `ℚ`)

Given the predictor `pn` of depth `t + 1` (a list of sample points with kernel coefficients;
`predVal` evaluates `∑_k b_k B_h(m(w, P_k))`, with `m` computed by HC-sample's `agreeC`):

1. `(out, unchanged) = sample P st t l H M` (HC-sample).
2. Empty sample: predictor `[]` (zero), level passes (empty shortcut).
3. Otherwise: pulls `q_k = (pull_i Ŷ_{t+1})(P_k)` (`pullQ`), responses `r_k = evalF d τ q_k`
   (HC-check's rational `F` within `τ`), kernel `K^h`, solve `(K^h + 2^{-2h}W^{-1}) b = r` with
   the exact solver `Solve.solveV` (HC-solve), sample predictions `p = K^h b`, predictor
   `[(P_k, b_k)]`.
4. Unchanged sample: accept iff `exactAcceptQ τ θ (∑_k W_k (p_k − r_k)²)`.
5. Changed sample: `x_k = (q_k, p_k)`; the auxiliaries in span form `β_{ij}` are the solution of
   the normal equations of the quadratic objective (3.10) (`checkMat`, `checkRhs`,
   `checkSolV`, `betaOf`); `σ² = objQ(β)` is the objective (3.10) at these auxiliaries evaluated
   exactly; accept iff `acceptQ d m τ θ σ²`.

## Main result

`levelStep_sound`: under `PortInj P`, `2 ≤ d`, `t ≤ H`, `t ≤ |V| + 1`, `τ > 0` and the sample
size condition `M ≥ (H+2)² J₀/ζ²` (`ζ > 0`), if `levelStep` returns a predictor `pr` then
* (prediction) `pr` is a cylinder combination of order `≤ h` with coefficient sum
  `≤ A_h = 3·2^h·D_h` (`fit_pred_ok` + positive definiteness of the fit system,
  `fitMat_posDef`, so that `Solve.solve` returns the exact solution, `Solve.solve_posDef`);
* (check) `LevelPass` holds at depth `t` for `p = Ŷ_t`, `pn = Ŷ_{t+1}` — whatever `pn` is.

For soundness, the check auxiliaries `β` may be arbitrary: `σ²` is the objective evaluated
exactly at the auxiliaries actually used (`objQ_cast`: it is the real objective `checkObj` at
`auxKer β`, via `checkObj_auxKer`).  That `β` is a minimiser (so that the computed `σ²` is the
paper's minimum) is needed only for completeness; it is proved in `BridgeCheck.lean`
(`checkObj_auxKer_le`) and `BridgeChain.lean` (`objQ_le_checkObj`).

## Deviations

* The fit solve is exact (`Solve.solve` on a positive definite system); no verification step.
* `σ²` is the objective at the computed `β`, not a formally proved minimum (see above).
* The auxiliary block `(0, 0)` (the constant `u_{0,0} = b₀`) is kept as a dummy unknown with
  zero rows and columns in the normal equations; HC-solve's zero-pivot rule sets it to `0`.
* The pulls `q_k` are computed once per level and shared by the responses and the check.
* Every array read more than once (sample, pulls, responses, kernels, solutions, the matrix of
  the normal equations) is stored in a `Vector` bound by `let` (`tab1`, `tab2`,
  `Solve.solveV`); statements use the function forms (`Solve.solve`, `kerMat`), equal by
  `tab1_get`, `tab2_get`, `solveV_get`.
-/

set_option linter.unusedSectionVars false

namespace CriticalCounting.Walks.HardCore.Alg

open Finset CriticalCounting Matrix

/-- The parameters of one trial: prediction order `h`, check order `l`, series order `m`
(`J = 2m + 1`), depth bound `H`, list size `M`, rounding tolerance `τ`, level tolerance `θ`, the
dyadic constant `b₀`. -/
structure Par where
  h : ℕ
  l : ℕ
  m : ℕ
  H : ℕ
  M : ℕ
  τ : ℚ
  θ : ℚ
  b0 : ℚ

/-! ### Tables

Executable code stores every array that is read more than once in a `Vector` bound by `let` (a
top-level definition returning a function would be eta-expanded by the compiler and recompute its
table at every access). -/

/-- Tabulate a vector. -/
def tab1 {α : Type*} {n : ℕ} (f : Fin n → α) : Vector α n := Vector.ofFn f

/-- Tabulate a two-index array. -/
def tab2 {α : Type*} {n m : ℕ} (f : Fin n → Fin m → α) : Vector (Vector α m) n :=
  Vector.ofFn fun i => Vector.ofFn (f i)

@[simp] theorem tab1_get {α : Type*} {n : ℕ} (f : Fin n → α) (i : Fin n) : (tab1 f)[i] = f i := by
  simp [tab1]

@[simp] theorem tab2_get {α : Type*} {n m : ℕ} (f : Fin n → Fin m → α) (i : Fin n) (j : Fin m) :
    (tab2 f)[i][j] = f i j := by
  simp [tab2]

@[simp] theorem solveV_get {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (y : Fin n → ℚ) (i : Fin n) :
    (Solve.solveV n A y)[i] = Solve.solve n A y i := rfl

/-! ### The check objective (3.10) over `ℚ`, in span form -/

section CheckQ

variable {d N : ℕ}

/-- `u_{i,j}` at sample point `k` with span coefficients `β` (`Kl` the order-`l` kernel on the
sample): `u_{0,0} = b₀`, `u_{i,J} = 1_{i = last}`, otherwise `(K β_{ij})_k`. -/
def uQ (J : ℕ) (b0 : ℚ) (Kl : Fin N → Fin N → ℚ) (β : Fin (d + 1) → ℕ → Fin N → ℚ) (k : Fin N)
    (i : Fin (d + 1)) (j : ℕ) : ℚ :=
  if j = 0 then (if (i : ℕ) = 0 then b0 else ∑ k', β i 0 k' * Kl k k')
  else if j = J then (if i = Fin.last d then 1 else 0)
  else ∑ k', β i j k' * Kl k k'

/-- The residual `E_{i,j}` of (3.8) at sample point `k` (`x k = (q_1, …, q_d, p)` there). -/
def EQ (J : ℕ) (b0 : ℚ) (Kl : Fin N → Fin N → ℚ) (x : Fin N → Fin (d + 1) → ℚ)
    (β : Fin (d + 1) → ℕ → Fin N → ℚ) (k : Fin N) (i : Fin (d + 1)) (j : ℕ) : ℚ :=
  uQ J b0 Kl β k i j - x k i / ((j : ℚ) + 1) * uQ J b0 Kl β k i (j + 1) -
    if (i : ℕ) < d then
      (if Even j then (if h : (i : ℕ) + 1 < d + 1 then uQ J b0 Kl β k ⟨(i : ℕ) + 1, h⟩ 0 else 0)
        else 0)
    else (if Even j then 0 else 1)

/-- **The objective (3.10) at span coefficients `β`**:
`∑_{i,j} ∑_k W_k E_{ij}(P_k)² + 2^{-2l} ∑_{(i,j) ≠ (0,0)} β_{ij}ᵀ K β_{ij}`. -/
def objQ (J l : ℕ) (b0 : ℚ) (W : Fin N → ℚ) (Kl : Fin N → Fin N → ℚ)
    (x : Fin N → Fin (d + 1) → ℚ) (β : Fin (d + 1) → ℕ → Fin N → ℚ) : ℚ :=
  ∑ i : Fin (d + 1), ∑ j ∈ range J, ∑ k, W k * EQ J b0 Kl x β k i j ^ 2
    + (2⁻¹ : ℚ) ^ (2 * l) * ∑ i : Fin (d + 1), ∑ j ∈ range J,
        (if j = 0 ∧ (i : ℕ) = 0 then 0 else ∑ k, ∑ k', β i j k * β i j k' * Kl k k')

/-- Coefficient of the unknown block `(i', j')` in `E_{i,j}` at a sample point with
`x = (q_1, …, q_d, p)` (the sample value of block `(i', j')` is `(K β_{i'j'})_k`). -/
def coefB (J : ℕ) (x : Fin (d + 1) → ℚ) (i : Fin (d + 1)) (j : ℕ) (i' : Fin (d + 1)) (j' : ℕ) :
    ℚ :=
  (if i' = i ∧ j' = j ∧ ¬(j = 0 ∧ (i : ℕ) = 0) then 1 else 0)
  + (if i' = i ∧ j' = j + 1 ∧ j + 1 < J then -(x i / ((j : ℚ) + 1)) else 0)
  + (if (i : ℕ) < d ∧ Even j ∧ (i' : ℕ) = (i : ℕ) + 1 ∧ j' = 0 then -1 else 0)

/-- The constant part of `E_{i,j}` at a sample point. -/
def constB (J : ℕ) (b0 : ℚ) (x : Fin (d + 1) → ℚ) (i : Fin (d + 1)) (j : ℕ) : ℚ :=
  (if j = 0 ∧ (i : ℕ) = 0 then b0 else 0)
  + (if j + 1 = J ∧ i = Fin.last d then -(x i / ((j : ℚ) + 1)) else 0)
  - (if (i : ℕ) < d then 0 else if Even j then 0 else 1)

/-- Unknown index `v ↦ (i, j, k)` (block `(i, j)`, sample point `k`). -/
def blkI {J : ℕ} (v : Fin ((d + 1) * (J * N))) : Fin (d + 1) := (finProdFinEquiv.symm v).1

def blkJ {J : ℕ} (v : Fin ((d + 1) * (J * N))) : Fin J :=
  (finProdFinEquiv.symm (finProdFinEquiv.symm v).2).1

def blkK {J : ℕ} (v : Fin ((d + 1) * (J * N))) : Fin N :=
  (finProdFinEquiv.symm (finProdFinEquiv.symm v).2).2

/-- Design entry: the coefficient of unknown `v` in `E_{i,j}(P_k)`. -/
def checkX (J : ℕ) (Kl : Fin N → Fin N → ℚ) (x : Fin N → Fin (d + 1) → ℚ) (k : Fin N)
    (i : Fin (d + 1)) (j : Fin J) (v : Fin ((d + 1) * (J * N))) : ℚ :=
  coefB J (x k) i j (blkI v) (blkJ v) * Kl k (blkK v)

/-- The matrix of the normal equations of (3.10). -/
def checkMat (J l : ℕ) (W : Fin N → ℚ) (Kl : Fin N → Fin N → ℚ) (x : Fin N → Fin (d + 1) → ℚ) :
    Matrix (Fin ((d + 1) * (J * N))) (Fin ((d + 1) * (J * N))) ℚ := fun v v' =>
  ∑ k, ∑ i : Fin (d + 1), ∑ j : Fin J, W k * (checkX J Kl x k i j v * checkX J Kl x k i j v')
  + (2⁻¹ : ℚ) ^ (2 * l) *
    (if blkI v = blkI v' ∧ blkJ v = blkJ v' ∧ ¬((blkJ v : ℕ) = 0 ∧ (blkI v : ℕ) = 0)
      then Kl (blkK v) (blkK v') else 0)

/-- The right-hand side of the normal equations of (3.10). -/
def checkRhs (J : ℕ) (b0 : ℚ) (W : Fin N → ℚ) (Kl : Fin N → Fin N → ℚ)
    (x : Fin N → Fin (d + 1) → ℚ) : Fin ((d + 1) * (J * N)) → ℚ := fun v =>
  -∑ k, ∑ i : Fin (d + 1), ∑ j : Fin J, W k * (constB J b0 (x k) i j * checkX J Kl x k i j v)

/-- The span coefficients of the auxiliaries, flattened: one exact solve of the normal equations
(matrix and right-hand side tabulated first). -/
def checkSolV (J l : ℕ) (b0 : ℚ) (W : Fin N → ℚ) (Kl : Fin N → Fin N → ℚ)
    (x : Fin N → Fin (d + 1) → ℚ) : Vector ℚ ((d + 1) * (J * N)) :=
  let MV := tab2 (checkMat J l W Kl x)
  let yV := tab1 (checkRhs J b0 W Kl x)
  Solve.solveV _ (fun v v' => MV[v][v']) (fun v => yV[v])

/-- The span coefficients `β_{ijk}` read off the flattened solution (`0` for `j ≥ J`). -/
def betaOf (J : ℕ) (βV : Vector ℚ ((d + 1) * (J * N))) : Fin (d + 1) → ℕ → Fin N → ℚ :=
  fun i j k => if hj : j < J then βV[finProdFinEquiv (i, finProdFinEquiv (⟨j, hj⟩, k))] else 0

end CheckQ

/-! ### One level -/

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} (P : PortNumbering G d) (st : HState V d)

/-- A predictor at depth `t`: sample points with kernel coefficients. -/
abbrev Pred (d t : ℕ) := List (Word d t × ℚ)

/-- The predictor's value `∑_k b_k B_h(m(w, P_k))` (3.6). -/
def predVal (h : ℕ) {t : ℕ} (pr : Pred d t) (w : Word d t) : ℚ :=
  (pr.map fun q => q.2 * (Bker h (Sample.agreeC P st w q.1) : ℚ)).sum

/-- The pull of the depth-`(t+1)` predictor through slot `i` (`0` for a failed slot). -/
def pullQ (h : ℕ) {t : ℕ} (pn : Pred d (t + 1)) (w : Word d t) (i : Fin d) : ℚ :=
  if (Sample.runC P st (t + 1) (Fin.snoc w i)).isSome then predVal P st h pn (Fin.snoc w i) else 0

/-- The kernel matrix `B_h(m(P_k, P_{k'}))` on the sample points. -/
def kerMat (h : ℕ) {t N : ℕ} (pts : Fin N → Word d t) : Fin N → Fin N → ℚ :=
  fun k k' => (Bker h (Sample.agreeC P st (pts k) (pts k')) : ℚ)

/-- The fit system `K + 2^{-2h} W^{-1}`. -/
def fitMat {N : ℕ} (K : Fin N → Fin N → ℚ) (W : Fin N → ℚ) (h : ℕ) :
    Matrix (Fin N) (Fin N) ℚ :=
  fun k k' => K k k' + if k = k' then (2⁻¹ : ℚ) ^ (2 * h) / W k else 0

/-- `x = (q_1, …, q_d, p)` at every sample point. -/
def xOf {N : ℕ} (q : Fin N → Fin d → ℚ) (p : Fin N → ℚ) (k : Fin N) (i : Fin (d + 1)) : ℚ :=
  if hi : (i : ℕ) < d then q k ⟨i, hi⟩ else p k

/-- The squared loss `∑_k W_k (p_k − r_k)²` of the exact-sample shortcut. -/
def lossQ {N : ℕ} (W p r : Fin N → ℚ) : ℚ := ∑ k, W k * (p k - r k) ^ 2

/-- **One level on a given sample** `out` (with the flag `unchanged` of HC-sample): fit at order
`h`, check at order `l`, both shortcuts.  `none` means that the trial is rejected. -/
def levelOn (pp : Par) {t : ℕ} (out : List (Word d t × ℚ)) (unchanged : Bool)
    (pn : Pred d (t + 1)) : Option (Pred d t) :=
  if out.isEmpty then some [] else
  let outV := tab1 fun k : Fin out.length => out[k]
  let pts : Fin out.length → Word d t := fun k => outV[k].1
  let W : Fin out.length → ℚ := fun k => outV[k].2
  let qV := tab2 fun k i => pullQ P st pp.h pn (pts k) i
  let q : Fin out.length → Fin d → ℚ := fun k i => qV[k][i]
  let rV := tab1 fun k => Arith.evalF d pp.τ (q k)
  let r : Fin out.length → ℚ := fun k => rV[k]
  let KhV := tab2 (kerMat P st pp.h pts)
  let Kh : Fin out.length → Fin out.length → ℚ := fun k k' => KhV[k][k']
  let bV := Solve.solveV out.length (fitMat Kh W pp.h) r
  let b : Fin out.length → ℚ := fun k => bV[k]
  let pV := tab1 fun k => ∑ k', Kh k k' * b k'
  let p : Fin out.length → ℚ := fun k => pV[k]
  let pr : Pred d t := List.ofFn fun k => (pts k, b k)
  if unchanged then
    (if exactAcceptQ pp.τ pp.θ (lossQ W p r) then some pr else none)
  else
    let KlV := tab2 (kerMat P st pp.l pts)
    let Kl : Fin out.length → Fin out.length → ℚ := fun k k' => KlV[k][k']
    let x := xOf q p
    let β := betaOf (2 * pp.m + 1) (checkSolV (2 * pp.m + 1) pp.l pp.b0 W Kl x)
    if acceptQ d pp.m pp.τ pp.θ (objQ (2 * pp.m + 1) pp.l pp.b0 W Kl x β) then some pr else none

/-- **One level** of a directed query at depth `t`: draw the sample `ν_t` (HC-sample) and run
`levelOn` on it. -/
def levelStep (pp : Par) (t : ℕ) (pn : Pred d (t + 1)) : Option (Pred d t) :=
  let smp := Sample.sample P st t pp.l pp.H pp.M
  levelOn P st pp smp.1 smp.2 pn

/-! ### Casts and the bridges to the real-valued statements -/


lemma predVal_nil (h : ℕ) {t : ℕ} (w : Word d t) : predVal P st h ([] : Pred d t) w = 0 := by
  simp [predVal]

lemma predVal_ofFn (h : ℕ) {t N : ℕ} (pts : Fin N → Word d t) (b : Fin N → ℚ) (w : Word d t) :
    predVal P st h (List.ofFn fun k => (pts k, b k)) w
      = ∑ k, b k * (Bker h (Sample.agreeC P st w (pts k)) : ℚ) := by
  unfold predVal
  rw [List.map_ofFn, List.sum_ofFn]
  rfl

lemma predVal_ofFn_cast (hP : PortInj P) (h : ℕ) {t N : ℕ} (pts : Fin N → Word d t)
    (b : Fin N → ℚ) (w : Word d t) :
    ((predVal P st h (List.ofFn fun k => (pts k, b k)) w : ℚ) : ℝ)
      = ∑ k, (b k : ℝ) * (Bker h #(agree P st w (pts k)) : ℝ) := by
  rw [predVal_ofFn]
  push_cast
  simp_rw [Sample.agreeC_eq P hP]

lemma pullQ_cast (hP : PortInj P) (h : ℕ) {t : ℕ} (pn : Pred d (t + 1)) (w : Word d t) (i : Fin d) :
    ((pullQ P st h pn w i : ℚ) : ℝ) = Hist.pull P st i (fun w' => (predVal P st h pn w' : ℝ)) w := by
  unfold pullQ Hist.pull
  rw [Sample.runC_eq P hP]
  split_ifs <;> simp

lemma kerMat_cast (hP : PortInj P) (h : ℕ) {t N : ℕ} (pts : Fin N → Word d t) (k k' : Fin N) :
    ((kerMat P st h pts k k' : ℚ) : ℝ) = (Bker h #(agree P st (pts k) (pts k')) : ℝ) := by
  simp [kerMat, Sample.agreeC_eq P hP]

lemma kerMat_cast_kerG (hP : PortInj P) (h : ℕ) {t N : ℕ} (pts : Fin N → Word d t)
    (k k' : Fin N) :
    ((kerMat P st h pts k k' : ℚ) : ℝ) = kerG (cylFeat P st t h) (pts k) (pts k') := by
  rw [kerMat_cast P st hP, kerG_cyl]

/-- The fit system is positive definite (the kernel is a Gram matrix, the ridge term is
positive). -/
theorem fitMat_posDef (hP : PortInj P) (h : ℕ) {t N : ℕ} (pts : Fin N → Word d t) (W : Fin N → ℚ)
    (hW : ∀ k, 0 < W k) (x : Fin N → ℚ) (hx : x ≠ 0) :
    0 < x ⬝ᵥ (fitMat (kerMat P st h pts) W h *ᵥ x) := by
  set K := kerMat P st h pts
  have e : x ⬝ᵥ (fitMat K W h *ᵥ x)
      = ∑ k, ∑ k', x k * x k' * K k k' + ∑ k, (2⁻¹ : ℚ) ^ (2 * h) / W k * x k ^ 2 := by
    simp only [dotProduct, mulVec, fitMat, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true, mul_add, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun k' _ => by ring
    · exact Finset.sum_congr rfl fun k _ => by ring
  rw [e]
  have h1 : 0 ≤ ∑ k, ∑ k', x k * x k' * K k k' := by
    have hR : (0 : ℝ) ≤ ((∑ k, ∑ k', x k * x k' * K k k' : ℚ) : ℝ) := by
      push_cast
      simp_rw [K, kerMat_cast_kerG P st hP]
      rw [← l2sq_coefOf]
      exact Finset.sum_nonneg fun j _ => sq_nonneg _
    exact_mod_cast hR
  have h2 : 0 < ∑ k, (2⁻¹ : ℚ) ^ (2 * h) / W k * x k ^ 2 := by
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hx
    refine Finset.sum_pos' (fun k _ => by have := hW k; positivity) ⟨k, Finset.mem_univ _, ?_⟩
    exact mul_pos (div_pos (by positivity) (hW k))
      (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hk)))
  linarith

/-- **The fit is an admissible prediction**: for positive weights of total mass `≤ 1` and
responses in `[−3, 3]`, the exact solution of the fit system gives a cylinder combination of order
`≤ h` with coefficient sum `≤ A_h`. -/
theorem fit_ok (hP : PortInj P) (h : ℕ) {t : ℕ} (ht : t ≤ Fintype.card V + 1)
    (out : List (Word d t × ℚ)) (hpos : ∀ p ∈ out, 0 < p.2)
    (hmass : ∑ w, Sample.wfun out w ≤ 1) (r : Fin out.length → ℚ) (hr : ∀ k, |(r k : ℝ)| ≤ 3) :
    ∃ α : Pat V d t → ℝ, OrderLE h α ∧ l1 α ≤ Acoef d (Fintype.card V) h ∧
      ∀ w, ((predVal P st h (List.ofFn fun k : Fin out.length =>
        (out[k].1, Solve.solve out.length (fitMat (kerMat P st h fun k => out[k].1)
          (fun k => out[k].2) h) r k)) w : ℚ) : ℝ) = linCyl P st α w := by
  set pts : Fin out.length → Word d t := fun k => out[k].1 with hpts
  set W : Fin out.length → ℚ := fun k => out[k].2 with hW'
  set b := Solve.solve out.length (fitMat (kerMat P st h pts) W h) r with hb
  have hW : ∀ k, 0 < W k := fun k => hpos _ (List.getElem_mem _)
  have hsol : fitMat (kerMat P st h pts) W h *ᵥ b = r :=
    Solve.solve_posDef _ (fitMat_posDef P st hP h pts W hW) r
  have hW1 : ∑ k, (W k : ℝ) ≤ 1 := by
    have e := Sample.sum_wfun out (fun _ => (1 : ℝ))
    simp only [mul_one] at e
    rw [e, ← Fin.sum_univ_fun_getElem] at hmass
    exact hmass
  have hKS : KernelSolves (cylFeat P st t h) pts (fun k => (W k : ℝ)) (fun k => (r k : ℝ))
      ((2 : ℝ)⁻¹ ^ (2 * h)) (fun k => (b k : ℝ)) := by
    intro k
    have hk := congrFun hsol k
    simp only [mulVec, dotProduct, fitMat, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true] at hk
    have hk' := congrArg (fun z : ℚ => (z : ℝ)) hk
    simp only [Rat.cast_add, Rat.cast_sum, Rat.cast_mul, Rat.cast_div, Rat.cast_pow, Rat.cast_inv,
      Rat.cast_ofNat] at hk'
    simp_rw [kerMat_cast_kerG P st hP] at hk'
    exact hk'
  obtain ⟨α, hα, hαA, hαw⟩ := fit_pred_ok P st ht pts (fun k => by exact_mod_cast hW k) hW1
    hr hKS
  refine ⟨α, hα, hαA, fun w => ?_⟩
  rw [predVal_ofFn_cast P st hP, ← hαw w]

/-- The span-form residual is the real residual `E^K_{ij}` of `Accept.lean` at the sample
point. -/
lemma uQ_cast {N : ℕ} {t : ℕ} (J l : ℕ) (b0 : ℚ) (pts : Fin N → Word d t)
    (Kl : Fin N → Fin N → ℚ)
    (hK : ∀ k k', (Kl k k' : ℝ) = (Bker l #(agree P st (pts k) (pts k')) : ℝ))
    (β : Fin (d + 1) → ℕ → Fin N → ℚ) (k : Fin N) (i : Fin (d + 1)) (j : ℕ) :
    ((uQ J b0 Kl β k i j : ℚ) : ℝ)
      = auxUK P st J l (b0 : ℝ) pts (fun i j k => (β i j k : ℝ)) i j (pts k) := by
  unfold uQ auxUK kerSum
  split_ifs <;> push_cast <;> simp [hK]

lemma EQ_cast {N : ℕ} {t : ℕ} (J l : ℕ) (b0 : ℚ) (pts : Fin N → Word d t)
    (Kl : Fin N → Fin N → ℚ)
    (hK : ∀ k k', (Kl k k' : ℝ) = (Bker l #(agree P st (pts k) (pts k')) : ℝ))
    (x : Fin N → Fin (d + 1) → ℚ) (pR : Word d t → ℝ) (pnR : Word d (t + 1) → ℝ)
    (hx : ∀ k i, (x k i : ℝ) = xVec P st pR pnR i (pts k))
    (β : Fin (d + 1) → ℕ → Fin N → ℚ) (k : Fin N) (i : Fin (d + 1)) (j : ℕ) :
    ((EQ J b0 Kl x β k i j : ℚ) : ℝ)
      = resEK P st J l (b0 : ℝ) pR pnR pts (fun i j k => (β i j k : ℝ)) i j (pts k) := by
  unfold EQ resEK rowRes
  push_cast
  rw [uQ_cast P st J l b0 pts Kl hK, uQ_cast P st J l b0 pts Kl hK, hx]
  split_ifs <;> simp [uQ_cast P st J l b0 pts Kl hK]

/-- **The computed `σ²` is the objective (3.10)** at the kernel-form auxiliaries `auxKer β`, for a
sample given as a list `out` (points `P_k`, weights `W_k`). -/
theorem objQ_cast {t : ℕ} (J l : ℕ) (b0 : ℚ) (out : List (Word d t × ℚ))
    (Kl : Fin out.length → Fin out.length → ℚ)
    (hK : ∀ k k', (Kl k k' : ℝ) = (Bker l #(agree P st out[k].1 out[k'].1) : ℝ))
    (x : Fin out.length → Fin (d + 1) → ℚ) (pR : Word d t → ℝ) (pnR : Word d (t + 1) → ℝ)
    (hx : ∀ k i, (x k i : ℝ) = xVec P st pR pnR i out[k].1)
    (β : Fin (d + 1) → ℕ → Fin out.length → ℚ) (hν : ∀ w, 0 ≤ Sample.wfun out w) :
    ((objQ J l b0 (fun k => out[k].2) Kl x β : ℚ) : ℝ)
      = checkObj P st J l (b0 : ℝ) pR pnR (Sample.wfun out)
          (auxKer P st l (fun k => out[k].1) (fun i j k => (β i j k : ℝ))) := by
  rw [checkObj_auxKer P st hν]
  unfold objQ
  push_cast
  congr 1
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Sample.sum_wfun, ← Fin.sum_univ_fun_getElem]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [EQ_cast P st J l b0 (fun k => out[k].1) Kl hK x pR pnR hx]
    rfl
  · congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · simp
    · unfold kerQuad
      push_cast
      simp_rw [hK]

/-! ### Soundness of one level -/

/-- **Soundness of one level on a sample.**  If `levelOn` returns `pr` on a sample `out` with
positive weights, total mass `≤ 1`, the moment matching property and `ν = µ_t` when the flag is
set, then `pr` is an admissible prediction (order `≤ h`, coefficient sum `≤ A_h`) and the level
passes (`LevelPass`: full check (3.11), exact-sample shortcut or empty-sample shortcut) for
`p = Ŷ_t = pr`, `pn = Ŷ_{t+1}`. -/
theorem levelOn_sound (hP : PortInj P) (hd : 2 ≤ d) (pp : Par) {t : ℕ}
    (ht : t ≤ Fintype.card V + 1) (hτ : 0 < pp.τ) {ζ : ℝ}
    (out : List (Word d t × ℚ)) (flag : Bool)
    (hMM : MomentMatch P st t pp.l (Hist.mu P st t) (Sample.wfun out) ζ)
    (hpos : ∀ p ∈ out, 0 < p.2 ∧ (P.runF st t p.1).isSome = true)
    (hν0 : ∀ w, 0 ≤ Sample.wfun out w) (hmass : ∑ w, Sample.wfun out w ≤ 1)
    (hexact : flag = true → Sample.wfun out = Hist.mu P st t)
    (pn : Pred d (t + 1)) (pr : Pred d t) (hstep : levelOn P st pp out flag pn = some pr) :
    (∃ α : Pat V d t → ℝ, OrderLE pp.h α ∧ l1 α ≤ Acoef d (Fintype.card V) pp.h ∧
      ∀ w, ((predVal P st pp.h pr w : ℚ) : ℝ) = linCyl P st α w) ∧
    LevelPass P st pp.l pp.m pp.τ ζ pp.b0 pp.θ t (fun w => (predVal P st pp.h pr w : ℝ))
      (fun w => (predVal P st pp.h pn w : ℝ)) := by
  unfold levelOn at hstep
  simp only [tab1_get, tab2_get, solveV_get] at hstep
  by_cases h0 : out.isEmpty = true
  · -- empty sample
    rw [if_pos h0] at hstep
    cases hstep
    have hnil : out = [] := List.isEmpty_iff.mp h0
    refine ⟨?_, ?_⟩
    · obtain ⟨α, hα, hαA, hαw⟩ := zero_pred_ok P st (t := t) (h := pp.h)
        (Acoef d (Fintype.card V) pp.h) (by linarith [three_le_Acoef d (Fintype.card V) pp.h])
      exact ⟨α, hα, hαA, fun w => by rw [predVal_nil, ← hαw w]; simp⟩
    · refine LevelPass.empty (Sample.wfun out) (fun w => ?_) hMM (fun w => ?_)
      · rw [hnil]; simp [Sample.wfun]
      · simp [predVal_nil]
  rw [if_neg h0] at hstep
  -- the common fit data
  set pts : Fin out.length → Word d t := fun k => out[k].1 with hpts
  set W : Fin out.length → ℚ := fun k => out[k].2 with hW
  set q : Fin out.length → Fin d → ℚ := fun k i => pullQ P st pp.h pn (pts k) i with hq
  set r : Fin out.length → ℚ := fun k => Arith.evalF d pp.τ (q k) with hr
  set Kh := kerMat P st pp.h pts with hKh
  set b := Solve.solve out.length (fitMat Kh W pp.h) r with hb
  set p : Fin out.length → ℚ := fun k => ∑ k', Kh k k' * b k' with hp
  set pr' : Pred d t := List.ofFn fun k => (pts k, b k) with hpr'
  have hposW : ∀ p ∈ out, 0 < p.2 := fun p hp => (hpos p hp).1
  have hr3 : ∀ k, |(r k : ℝ)| ≤ 3 := by
    intro k
    obtain ⟨h0, h2⟩ := Arith.evalFQ_mem (Arith.lamQ d) pp.τ (q k)
    have h0' : (0 : ℝ) ≤ r k := by exact_mod_cast h0
    have h2' : (r k : ℝ) ≤ 2 := by exact_mod_cast h2
    rw [abs_of_nonneg h0']; linarith
  have hfit := fit_ok P st hP pp.h ht out hposW hmass r hr3
  -- predictions at the sample points
  have hpk : ∀ k, ((predVal P st pp.h pr' (pts k) : ℚ) : ℝ) = (p k : ℝ) := by
    intro k
    rw [hpr', predVal_ofFn P st]
    simp only [hp, hKh, kerMat]
    congr 1
    exact Finset.sum_congr rfl fun k' _ => mul_comm _ _
  have hpull : ∀ (w : Word d t) i, ((pullQ P st pp.h pn w i : ℚ) : ℝ)
      = Hist.pull P st i (fun w' => (predVal P st pp.h pn w' : ℝ)) w :=
    fun w i => pullQ_cast P st hP pp.h pn w i
  by_cases hu : flag = true
  · -- exact-sample shortcut
    rw [if_pos hu] at hstep
    by_cases hacc : exactAcceptQ pp.τ pp.θ (lossQ W p r) = true
    · rw [if_pos hacc] at hstep
      rw [← (Option.some.inj hstep : pr' = pr)]
      refine ⟨hfit, ?_⟩
      refine LevelPass.exact_of_exactAcceptQ P st (Sample.wfun out)
        (fun w => (Arith.evalF d pp.τ (fun i => pullQ P st pp.h pn w i) : ℝ)) (lossQ W p r)
        (fun w => congrFun (hexact hu) w) (fun w _ => ?_) ?_ ?_ hacc
      · have := Arith.abs_evalF_sub_angF_le hd hτ (fun i => pullQ P st pp.h pn w i)
        simp only [hpull] at this
        exact this
      · unfold lossQ
        exact Finset.sum_nonneg fun k _ =>
          mul_nonneg (hposW _ (List.getElem_mem _)).le (sq_nonneg _)
      · rw [Sample.sum_wfun, ← Fin.sum_univ_fun_getElem]
        unfold lossQ
        push_cast
        refine Finset.sum_congr rfl fun k _ => ?_
        have h1 : ((predVal P st pp.h pr' out[(k : ℕ)].1 : ℚ) : ℝ) = (p k : ℝ) := hpk k
        rw [h1]
        rfl
    · rw [if_neg hacc] at hstep; cases hstep
  · -- full check
    rw [if_neg hu] at hstep
    set Kl := kerMat P st pp.l pts with hKl
    set x := xOf q p with hx
    set β := betaOf (2 * pp.m + 1) (checkSolV (2 * pp.m + 1) pp.l pp.b0 W Kl x) with hβ
    by_cases hacc : acceptQ d pp.m pp.τ pp.θ (objQ (2 * pp.m + 1) pp.l pp.b0 W Kl x β) = true
    · rw [if_pos hacc] at hstep
      rw [← (Option.some.inj hstep : pr' = pr)]
      refine ⟨hfit, ?_⟩
      have hK : ∀ k k', (Kl k k' : ℝ) = (Bker pp.l #(agree P st out[k].1 out[k'].1) : ℝ) :=
        fun k k' => kerMat_cast P st hP pp.l pts k k'
      have hxR : ∀ k i, (x k i : ℝ) = xVec P st (fun w => (predVal P st pp.h pr' w : ℝ))
          (fun w => (predVal P st pp.h pn w : ℝ)) i out[k].1 := by
        intro k i
        simp only [hx, xOf, xVec]
        split_ifs with hi
        · rw [hq]; exact hpull _ _
        · exact (hpk k).symm
      have hcast := objQ_cast P st (2 * pp.m + 1) pp.l pp.b0 out Kl hK x
        (fun w => (predVal P st pp.h pr' w : ℝ)) (fun w => (predVal P st pp.h pn w : ℝ)) hxR β hν0
      have hσ : 0 ≤ objQ (2 * pp.m + 1) pp.l pp.b0 W Kl x β := by
        have h1 : (0 : ℝ) ≤ ((objQ (2 * pp.m + 1) pp.l pp.b0 W Kl x β : ℚ) : ℝ) := by
          rw [hcast]
          unfold checkObj
          have := auxPen_nonneg (2 * pp.m + 1)
            (auxKer P st pp.l (fun k => out[k].1) (fun i j k => (β i j k : ℝ)))
          refine add_nonneg (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
            sq_nonneg _) (mul_nonneg (by positivity) this)
        exact_mod_cast h1
      refine LevelPass.full_of_acceptQ (l := pp.l) (m := pp.m) (τ := pp.τ) (θ := pp.θ) P st
        (Sample.wfun out) (auxKer P st pp.l (fun k => out[k].1) (fun i j k => (β i j k : ℝ)))
        (objQ (2 * pp.m + 1) pp.l pp.b0 W Kl x β) hν0 hMM
        (orderLE_auxKer P st pp.l _ _) hσ ?_ ?_
      · rw [← hcast]
      · exact hacc
    · rw [if_neg hacc] at hstep; cases hstep

/-- **Soundness of one level** (with HC-sample's sample): under `PortInj P`, `2 ≤ d`, `t ≤ H`,
`t ≤ |V| + 1`, `τ > 0` and `M ≥ (H+2)² J₀/ζ²` (`ζ > 0`), if `levelStep` returns `pr` then `pr` is
an admissible prediction and the level passes, for any `pn`. -/
theorem levelStep_sound (hP : PortInj P) (hd : 2 ≤ d) (pp : Par) {t : ℕ} (htH : t ≤ pp.H)
    (ht : t ≤ Fintype.card V + 1) (hτ : 0 < pp.τ) {ζ : ℝ} (hζ : 0 < ζ)
    (hM : ((pp.H : ℝ) + 2) ^ 2 * (Sample.J0 d (4 * pp.l) pp.H : ℝ) / ζ ^ 2 ≤ pp.M)
    (pn : Pred d (t + 1)) (pr : Pred d t) (hstep : levelStep P st pp t pn = some pr) :
    (∃ α : Pat V d t → ℝ, OrderLE pp.h α ∧ l1 α ≤ Acoef d (Fintype.card V) pp.h ∧
      ∀ w, ((predVal P st pp.h pr w : ℚ) : ℝ) = linCyl P st α w) ∧
    LevelPass P st pp.l pp.m pp.τ ζ pp.b0 pp.θ t (fun w => (predVal P st pp.h pr w : ℝ))
      (fun w => (predVal P st pp.h pn w : ℝ)) := by
  obtain ⟨hMM, hpos, hν0, -, hmass, hexact, -, -⟩ :=
    Sample.sample_spec P hP (by omega) st htH hζ hM
  exact levelOn_sound P st hP hd pp ht hτ _ _ hMM hpos hν0 hmass hexact pn pr hstep

end CriticalCounting.Walks.HardCore.Alg
