import CriticalCounting.Walks.HardCore.Fit
import CriticalCounting.Walks.HardCore.Moments
import CriticalCounting.Walks.HardCore.Check

/-!
# Walks/HardCore/Accept: acceptance of the residual test implies accuracy (one directed query)

Paper: *Critical Ising and hard-core counting by compressing walks* (December 2026), §3.3
(`paper/critical-counting-walks.tex`, "Choosing the orders by a residual test"):

> At each level of every directed query take `p = Ŷ_t` and let `q_i` be the pulls of `Ŷ_{t+1}`.
> With `c'` the coefficients of all unknowns in (3.8), compute
>   `σ² = min_{c'} { ∑_{i,j} ‖E_{i,j}‖²_{2,ν_t} + 2^{-2l} ‖c'‖²_2 }`.                    (3.10)
> ... Accept the trial if at every check
>   `2(d+1)τ + 10(d+1)J²(σ + τ) ≤ θ`.                                                   (3.11)
> ... If it passes then `σ ≤ 1`, so the coefficient sum of each auxiliary function is at most
> `2^l √D_l ≤ A_l`. Thus every `E_{i,j}` has coefficient sum at most `R` in pair products, and
> `m_{µ_t} ≤ m_{ν_t} + τ ≤ σ + τ` by (3.5).
>
> **Why acceptance is sufficient.** By (3.9) each true residual has norm at most `θ`. By (3.2) and
> (3.3) the error in true `L²` at one level is at most the next error plus `θ`. At the directed
> root the live law has one atom of mass one.
>
> **Two shortcuts.** If no prefix law was changed in constructing `ν_t`, then `ν_t = µ_t`. In that
> case one may replace (3.11) by `‖Ŷ_t − r_t‖_{2,ν_t} + τ ≤ θ`. This bounds the true residual
> directly. ... On any empty sample the constant test gives `µ_t(1) ≤ ζ`. Predict zero and skip
> the check, since the residual norm is at most `2√ζ ≤ θ`.

with the parameters of §3.3: `τ = θ²/(h+1)`, `R = 4(1+A_l)²`, `ζ = (τ/R)²`, `J = 2m + 1`.

## Formalization

* `AuxCoef V d t`: coefficient vectors (on patterns of depth `t`) of the unknowns of (3.8), indexed
  by `(i, j)`; `IsBlock J i j` (`j < J`, `(i, j) ≠ (0, 0)`) marks the actual unknowns.
  `auxU`: `u_{i,j}` (`u_{0,0} = b₀`, `u_{i,0} = b_i` the cylinder combination of block `(i, 0)`,
  `u_{i,J} = 1_{i = last}`, otherwise the combination of block `(i, j)`); `auxB k = u_{k,0}`;
  `xVec`: `x = (q_1, …, q_d, p)` with `q_i = pull_i p_{t+1}`; `resE`: `E_{i,j}` of (3.8)
  (the shared `rowRes`); `auxPen` = `‖c'‖²_2`; `checkObj` = the objective of (3.10).
* `l1_block_le` (**coefficient bound of the auxiliaries**): `2^{-2l}‖c'‖²_2 ≤ σ²` gives
  `‖c_{ij}‖₁ ≤ √#{order ≤ l} · 2^l σ` for every block.
* `isPairComb_resE` (**pair-product form**): if the predictions and all auxiliaries are test
  combinations with coefficient sum `≤ A` (`A ≥ max(1, b₀)`), each `E_{i,j}` is a combination of
  pair products of tests with coefficient sum `≤ (1 + A)² ≤ R = 4(1+A)²`.
* `fullCheck_sound`: moment matching + (3.5) + `CheckBoundSub d m τ` (the statement of (3.9) for
  subprobability weights, proved by `checkBound_sub` in `Check.lean` under `OrderOK m τ`) give `‖p − F(q)‖_{µ_t} ≤ 2(d+1)τ + 10(d+1)J²(σ + τ)`;
  `fullCheck_accept`: under (3.11) and `θ ≤ 1` this is `≤ θ` (deriving `σ ≤ 1` and the auxiliary
  coefficient bound from the objective).
* `exact_sound`, `empty_sound`: the two shortcuts.
* `LevelPass`: one level passes by the full check, the exact-sample shortcut, or the
  empty-sample shortcut; `levelPass_sound`: then the true residual is `≤ θ`.
* `err_le_of_residuals`: residuals `≤ θ` at all levels `t < H` (no live history at depth `H`)
  give `‖p_t − Y_t‖_{µ_t} ≤ (H − t) θ`, and at the root `|p_0 − Y_0| ≤ H θ`.
* `accept_accuracy` (**main theorem**) and `accept_accuracy_paper` (the paper's parameters
  `A_l = 3·2^l·D_l`, `R = 4(1+A_l)²`, `ζ = (τ/R)²`, `H = |V| + 1`): if every level passes, the
  root prediction is within `H θ` of the true angle `Y_0 = hcAngle G λ S x`.
  `trialOK_paper` builds the trial conditions from `CheckBoundSub d m τ`;
  `accept_accuracy_paper_of_orderOK` is the same theorem with (3.9) discharged by HC-check's
  `checkBound_sub` from the paper's order condition `OrderOK m τ` (no (3.9) hypothesis left);
  `trialOK_witness` exhibits a satisfiable instance of `TrialOK` (non-vacuity).
* `fit_pred_ok`: the kernel-form ridge prediction `∑_k b_k B_h(m(w, P_k))` of (3.4)/(3.6) is an
  admissible prediction (order `≤ h`, coefficient sum `≤ A_h`); `zero_pred_ok`.
* Kernel form of the check objective (bridge to the computed `σ²`): `auxKer` (auxiliaries
  `c_{ij} = ∑_k β_{ijk} Φ_l(P_k)` given by kernel weights `β` at points `P_k`), `orderLE_auxKer`,
  `linCyl_auxKer` (`u_{ij}(w) = ∑_k β_{ijk} B_l(m(w, P_k))`), `l2sq_auxKer`
  (`‖c_{ij}‖²_2 = β_{ij}ᵀ K β_{ij}`, `K_{kk'} = B_l(m(P_k, P_k'))`), `resE_auxKer`, `auxPen_auxKer`,
  and `checkObj_auxKer`: the objective (3.10) equals
  `∑_{i,j} ∑_w ν(w) E^K_{ij}(w)² + 2^{-2l} ∑_{(i,j) block} β_{ij}ᵀ K β_{ij}`, where `E^K` is the
  residual with every auxiliary replaced by its kernel sum; `sum_listWeight_mul` rewrites
  `∑_w ν(w) g(w)` for a sample given as a list of (word, weight) pairs (the shape of HC-sample's
  `wfun`) as the sum over the list.
* Executed by the algorithm (computable over `ℚ`): `sigmaLimQ`, `acceptQ` (the test (3.11) on the
  computed `σ²`: isolate `σ`, reject a negative bound, square), `exactAcceptQ` (the exact-sample
  test on the computed squared loss), `AcoefQ`, `RparQ`, `zetaParQ`, `tauParQ`, with
  `acceptQ_iff`, `exactAcceptQ_iff`, the cast lemmas, and `LevelPass.full_of_acceptQ`,
  `LevelPass.exact_of_exactAcceptQ`.

## Deviations

* Rows are zero-based (as in the shared `Walks/HardCore/Rows.lean`): row `i` is the paper's row
  `i + 1`, `b 0 = b₀`, `u i 0 = b i`.
* The minimum in (3.10) is not formalized as a minimum: the hypothesis is that the computed `σ`
  satisfies `checkObj ≤ σ²` for **some** coefficient choice `c'` (of order `≤ l`), which is what the
  computed minimiser provides.  Any upper bound works for soundness.
* (3.9) is the hypothesis `CheckBoundSub d m τ` of `Check.lean` (HC-check), i.e. the shared
  statement `CheckBound` of `Rows.lean` **plus the mass condition `∑_o ω_o ≤ 1`**; it is applied
  to `ω = µ_t`, whose mass is `≤ 1` by `Hist.sum_mu_le_one`.  **Shared-definition defect**: the
  shared `CheckBound d m τ` (no mass condition) is false for every `d ≥ 2`, `m` and `τ ≥ 0`
  (`CheckCounter.lean`: all residuals vanish, `p − F(q)` is a nonzero constant and `ω` is a large
  point mass), so it must not be used as a hypothesis; an earlier version of this file did, which
  made the theorems below vacuous.  The paper is unaffected: its `µ_t`, `ν_t` are
  subprobabilities.  `accept_accuracy_paper_of_orderOK` removes the hypothesis altogether.
* The pair-product bound is proved with the sharper `(1 + A)²` (the paper's `R = 4(1+A_l)²` is
  allowed via `(1 + A)² ≤ R`); the moment tolerance enters only through `R √ζ ≤ τ`.
* `σ ≤ 1` is derived from (3.11) under the explicit hypothesis `θ ≤ 1`.
* The empty-sample shortcut uses the global hypothesis `2√ζ ≤ θ` (true for the paper's parameters,
  see `two_sqrt_zeta_le`), not a per-level check.
* The exact shortcut assumes `ν_t = µ_t` as weight functions and rounded responses `r` with
  `|r − F(q)| ≤ τ` on the support of `ν_t`.
* Predictions are cylinder combinations of order `≤ h ≤ l` with coefficient ℓ¹-sum `≤ A`
  (in the paper `A_h ≤ A_l`; `accept_accuracy_paper` takes `A_h` for the predictions).
* `accept_accuracy_paper` assumes `0 ≤ τ ≤ 2θ` and `θ ≤ 1` instead of fixing `τ = θ²/(h+1)`
  (which satisfies both, `tau_le_theta`); `CheckBoundSub d m τ` replaces `OrderOK m τ` (the
  `_of_orderOK` variant takes `OrderOK m τ` itself).
* The predictions at depth `H` enter only through their pulls at level `H − 1`, where `µ_{H−1}`
  may still be nonzero; the paper's `Ŷ_H = 0` is admissible (`zero_pred_ok`).
* **Choice of back ports.**  The nominal process (`PortNumbering.child`/`runF` of
  `HardCore/History.lean`, hence `Hist.mu`, `Hist.dart`, `agree`, the cylinders and the kernel)
  uses `PortNumbering.backPort`, defined with `Classical.choose`.  If a vertex lists the same
  neighbour on two ports, the incoming port of a child, the slot order and so the whole process
  depend on that choice.  All theorems here hold for the process defined with whatever
  `backPort` returns, and the true angle `hcAngle` does not depend on it; but the computable
  algorithm (HC-sample's `bport`/`runC`/`agreeC`) agrees with these definitions only under
  `PortInj P` (`Sample.bport_eq`), which the final assembly must carry (or the integrator must
  replace `backPort` by a canonical computable choice).
* The kernel form of (3.10) (`checkObj_auxKer`) does not claim that the kernel-form auxiliaries
  are the minimisers; soundness needs only that the computed `σ²` bounds the objective at the
  auxiliaries actually used.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CriticalCounting.Walks.HardCore

open Finset Real CriticalCounting

/-! ### Generic helpers -/

section Generic

variable {Ω ι : Type*} [Fintype Ω] [Fintype ι] {T : ι → Ω → ℝ}

lemma IsLin.congr {A : ℝ} {f g : Ω → ℝ} (h : IsLin T A f) (e : ∀ o, f o = g o) :
    IsLin T A g := by
  obtain ⟨α, hα, hf⟩ := h; exact ⟨α, hα, fun o => (e o).symm.trans (hf o)⟩

end Generic

lemma OrderLE.mono {V : Type*} {d t h l : ℕ} {α : Pat V d t → ℝ} (hα : OrderLE h α) (hhl : h ≤ l) :
    OrderLE l α := fun c hc => hα c (lt_of_le_of_lt hhl hc)

/-! ### The unknowns and residuals of (3.8) -/

/-- Coefficient vectors of the unknowns of (3.8) at depth `t`, indexed by `(i, j)`. -/
abbrev AuxCoef (V : Type*) (d t : ℕ) := Fin (d + 1) → ℕ → Pat V d t → ℝ

/-- `(i, j)` is an unknown block: `j < J` and `(i, j) ≠ (0, 0)` (zero-based rows). -/
def IsBlock (J : ℕ) {d : ℕ} (i : Fin (d + 1)) (j : ℕ) : Prop := j < J ∧ (j = 0 → (i : ℕ) ≠ 0)

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} (P : PortNumbering G d) (s : HState V d)

/-- `u_{i,j}`: `u_{0,0} = b₀`, `u_{i,J} = 1_{i = last}`, otherwise the cylinder combination of block
`(i, j)` (for `j = 0`, `i ≠ 0` this is `b_i`). -/
def auxU (J : ℕ) (b₀ : ℝ) {t : ℕ} (c : AuxCoef V d t) (i : Fin (d + 1)) (j : ℕ) (w : Word d t) :
    ℝ :=
  if j = 0 then (if (i : ℕ) = 0 then b₀ else linCyl P s (c i 0) w)
  else if j = J then (if i = Fin.last d then 1 else 0)
  else linCyl P s (c i j) w

/-- `b_k = u_{k,0}` (`b_0 = b₀`); `0` for `k > d` (never used). -/
def auxB (J : ℕ) (b₀ : ℝ) {t : ℕ} (c : AuxCoef V d t) (k : ℕ) (w : Word d t) : ℝ :=
  if h : k < d + 1 then auxU P s J b₀ c ⟨k, h⟩ 0 w else 0

/-- `x = (q_1, …, q_d, p)` with `q_i` the pull of the next prediction `pn` through slot `i`. -/
def xVec {t : ℕ} (p : Word d t → ℝ) (pn : Word d (t + 1) → ℝ) (i : Fin (d + 1)) (w : Word d t) :
    ℝ :=
  if h : (i : ℕ) < d then Hist.pull P s ⟨i, h⟩ pn w else p w

/-- The residual `E_{i,j}` of (3.8) as a function of the history. -/
def resE (J : ℕ) (b₀ : ℝ) {t : ℕ} (p : Word d t → ℝ) (pn : Word d (t + 1) → ℝ)
    (c : AuxCoef V d t) (i : Fin (d + 1)) (j : ℕ) (w : Word d t) : ℝ :=
  rowRes d (fun k => xVec P s p pn k w) (fun k l => auxU P s J b₀ c k l w)
    (fun k => auxB P s J b₀ c k w) i j

/-- `‖c'‖²_2`: the sum of the squared coefficient norms of all unknown blocks. -/
def auxPen (J : ℕ) {t : ℕ} (c : AuxCoef V d t) : ℝ :=
  ∑ i : Fin (d + 1), ∑ j ∈ range J, if j = 0 ∧ (i : ℕ) = 0 then 0 else l2sq (c i j)

/-- The objective of (3.10): `∑_{i,j} ‖E_{i,j}‖²_{2,ν} + 2^{-2l} ‖c'‖²_2`. -/
def checkObj (J l : ℕ) (b₀ : ℝ) {t : ℕ} (p : Word d t → ℝ) (pn : Word d (t + 1) → ℝ)
    (ν : Word d t → ℝ) (c : AuxCoef V d t) : ℝ :=
  ∑ i : Fin (d + 1), ∑ j ∈ range J, l2 ν (resE P s J b₀ p pn c i j) ^ 2
    + (2⁻¹ : ℝ) ^ (2 * l) * auxPen J c

lemma xVec_last {t : ℕ} (p : Word d t → ℝ) (pn : Word d (t + 1) → ℝ) (w : Word d t) :
    xVec P s p pn (Fin.last d) w = p w := by
  simp [xVec]

lemma xVec_castSucc {t : ℕ} (p : Word d t → ℝ) (pn : Word d (t + 1) → ℝ) (i : Fin d)
    (w : Word d t) : xVec P s p pn i.castSucc w = Hist.pull P s i pn w := by
  simp [xVec, i.isLt]

lemma auxB_zero (J : ℕ) (b₀ : ℝ) {t : ℕ} (c : AuxCoef V d t) (w : Word d t) :
    auxB P s J b₀ c 0 w = b₀ := by
  simp [auxB, auxU]

lemma auxU_zero (J : ℕ) (b₀ : ℝ) {t : ℕ} (c : AuxCoef V d t) (i : Fin (d + 1)) (w : Word d t) :
    auxU P s J b₀ c i 0 w = auxB P s J b₀ c i w := by
  simp [auxB, i.isLt]

lemma auxU_J {J : ℕ} (hJ : 0 < J) (b₀ : ℝ) {t : ℕ} (c : AuxCoef V d t) (i : Fin (d + 1))
    (w : Word d t) : auxU P s J b₀ c i J w = if i = Fin.last d then 1 else 0 := by
  simp [auxU, hJ.ne']

/-! ### The objective controls residuals and coefficients -/

lemma auxPen_nonneg (J : ℕ) {t : ℕ} (c : AuxCoef V d t) : 0 ≤ auxPen J c :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split_ifs; exacts [le_rfl, l2sq_nonneg _]

lemma resSum_nonneg (J : ℕ) (b₀ : ℝ) {t : ℕ} (p : Word d t → ℝ) (pn : Word d (t + 1) → ℝ)
    (ν : Word d t → ℝ) (c : AuxCoef V d t) :
    0 ≤ ∑ i : Fin (d + 1), ∑ j ∈ range J, l2 ν (resE P s J b₀ p pn c i j) ^ 2 :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

/-- Each residual is bounded by `σ` in the empirical norm. -/
lemma l2_resE_le_of_obj {J l : ℕ} {b₀ : ℝ} {t : ℕ} {p : Word d t → ℝ}
    {pn : Word d (t + 1) → ℝ} {ν : Word d t → ℝ} {c : AuxCoef V d t} {σ : ℝ} (hσ : 0 ≤ σ)
    (hobj : checkObj P s J l b₀ p pn ν c ≤ σ ^ 2) (i : Fin (d + 1)) {j : ℕ} (hj : j < J) :
    l2 ν (resE P s J b₀ p pn c i j) ≤ σ := by
  have h1 : l2 ν (resE P s J b₀ p pn c i j) ^ 2
      ≤ ∑ i : Fin (d + 1), ∑ j ∈ range J, l2 ν (resE P s J b₀ p pn c i j) ^ 2 := by
    refine le_trans ?_ (single_le_sum (fun i _ => sum_nonneg fun j _ => sq_nonneg
      (l2 ν (resE P s J b₀ p pn c i j))) (mem_univ i))
    exact single_le_sum (fun j _ => sq_nonneg (l2 ν (resE P s J b₀ p pn c i j)))
      (mem_range.mpr hj)
  have h2 : 0 ≤ (2⁻¹ : ℝ) ^ (2 * l) * auxPen J c := mul_nonneg (by positivity) (auxPen_nonneg J c)
  have h3 : l2 ν (resE P s J b₀ p pn c i j) ^ 2 ≤ σ ^ 2 := by
    unfold checkObj at hobj; linarith
  exact (pow_le_pow_iff_left₀ (l2_nonneg _ _) hσ (by norm_num)).mp h3

/-- `2^{-2l} ‖c_{ij}‖²_2 ≤ σ²` for every unknown block. -/
lemma pen_block_le_of_obj {J l : ℕ} {b₀ : ℝ} {t : ℕ} {p : Word d t → ℝ}
    {pn : Word d (t + 1) → ℝ} {ν : Word d t → ℝ} {c : AuxCoef V d t} {σ : ℝ}
    (hobj : checkObj P s J l b₀ p pn ν c ≤ σ ^ 2) {i : Fin (d + 1)} {j : ℕ}
    (hij : IsBlock J i j) : (2⁻¹ : ℝ) ^ (2 * l) * l2sq (c i j) ≤ σ ^ 2 := by
  have hterm : ∀ i : Fin (d + 1), ∀ j ∈ range J,
      0 ≤ (if j = 0 ∧ (i : ℕ) = 0 then 0 else l2sq (c i j)) := fun i j _ => by
    split_ifs; exacts [le_rfl, l2sq_nonneg _]
  have h1 : l2sq (c i j) ≤ auxPen J c := by
    have e : l2sq (c i j) = if j = 0 ∧ (i : ℕ) = 0 then 0 else l2sq (c i j) := by
      rw [if_neg]; rintro ⟨h0, hi⟩; exact hij.2 h0 hi
    rw [e]
    refine le_trans ?_ (single_le_sum (fun i _ => sum_nonneg (hterm i)) (mem_univ i))
    exact single_le_sum (hterm i) (mem_range.mpr hij.1)
  have h2 := resSum_nonneg P s J b₀ p pn ν c
  have h3 : (2⁻¹ : ℝ) ^ (2 * l) * l2sq (c i j) ≤ (2⁻¹ : ℝ) ^ (2 * l) * auxPen J c :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  unfold checkObj at hobj
  linarith

/-- **Coefficient bound of the auxiliaries**: for an unknown block of order `≤ l`,
`‖c_{ij}‖₁ ≤ √#{order ≤ l} · 2^l σ`. -/
lemma l1_block_le {J l : ℕ} {b₀ : ℝ} {t : ℕ} {p : Word d t → ℝ}
    {pn : Word d (t + 1) → ℝ} {ν : Word d t → ℝ} {c : AuxCoef V d t} {σ : ℝ} (hσ : 0 ≤ σ)
    (hobj : checkObj P s J l b₀ p pn ν c ≤ σ ^ 2) {i : Fin (d + 1)} {j : ℕ}
    (hij : IsBlock J i j) (hc : OrderLE l (c i j)) :
    l1 (c i j) ≤ √(#{c : Pat V d t | order c ≤ l} : ℝ) * (2 ^ l * σ) := by
  have h1 := pen_block_le_of_obj P s hobj hij
  have h22 : (2 : ℝ) ^ (2 * l) * (2⁻¹ : ℝ) ^ (2 * l) = 1 := by rw [← mul_pow]; norm_num
  have h2 : l2sq (c i j) ≤ (2 ^ l * σ) ^ 2 := by
    calc l2sq (c i j) = (2 : ℝ) ^ (2 * l) * ((2⁻¹ : ℝ) ^ (2 * l) * l2sq (c i j)) := by
          rw [← mul_assoc, h22, one_mul]
      _ ≤ (2 : ℝ) ^ (2 * l) * σ ^ 2 := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (2 ^ l * σ) ^ 2 := by rw [mul_pow, ← pow_mul, mul_comm l 2]
  refine (l1_le_sqrt_card_mul_l2 (c i j) hc).trans ?_
  apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
  calc √(l2sq (c i j)) ≤ √((2 ^ l * σ) ^ 2) := sqrt_le_sqrt h2
    _ = 2 ^ l * σ := sqrt_sq (by positivity)

/-! ### Each residual is a combination of pair products of tests -/

section PairComb

variable {l : ℕ} {t : ℕ}

local notation "Tst" => testVal P s (t := t) (l := l)

lemma isLin_test_const (a : ℝ) : IsLin Tst |a| (fun _ => a) := by
  classical exact isLin_const (fun w => testVal_test0 P s (t := t) (l := l) w) a

lemma IsLin.isPairComb_test {A : ℝ} {f : Word d t → ℝ} (hf : IsLin Tst A f) :
    IsPairComb Tst A f := by
  classical exact hf.isPairComb (fun w => testVal_test0 P s (t := t) (l := l) w)

lemma isLin_auxU {J : ℕ} (hJ0 : 0 < J) {b₀ A : ℝ} (hb0 : |b₀| ≤ A) (hA1 : 1 ≤ A) {c : AuxCoef V d t}
    (hc : ∀ i j, OrderLE l (c i j)) (hcl : ∀ i j, IsBlock J i j → l1 (c i j) ≤ A)
    (i : Fin (d + 1)) {j : ℕ} (hj : j ≤ J) :
    IsLin Tst A (auxU P s J b₀ c i j) := by
  by_cases h0 : j = 0
  · subst h0
    by_cases hi : (i : ℕ) = 0
    · exact ((isLin_test_const P s b₀).mono hb0).congr fun w => by simp [auxU, hi]
    · exact ((isLin_linCyl P s (c i 0) (hc i 0)).mono
        (hcl i 0 ⟨hJ0, fun _ => hi⟩)).congr fun w => by simp [auxU, hi]
  · by_cases hJ : j = J
    · subst hJ
      by_cases hl : i = Fin.last d
      · exact ((isLin_test_const P s (1 : ℝ)).mono (by simpa using hA1)).congr fun w => by
          simp [auxU, h0, hl]
      · exact ((isLin_test_const P s (0 : ℝ)).mono (by simp; linarith)).congr fun w => by
          simp [auxU, h0, hl]
    · exact ((isLin_linCyl P s (c i j) (hc i j)).mono
        (hcl i j ⟨lt_of_le_of_ne hj hJ, fun h => absurd h h0⟩)).congr fun w => by
          simp [auxU, h0, hJ]

lemma isLin_auxB_succ {J : ℕ} (hJ0 : 0 < J) {b₀ A : ℝ} {c : AuxCoef V d t}
    (hc : ∀ i j, OrderLE l (c i j)) (hcl : ∀ i j, IsBlock J i j → l1 (c i j) ≤ A)
    {k : ℕ} (hk : k < d) : IsLin Tst A (auxB P s J b₀ c (k + 1)) := by
  have hk1 : k + 1 < d + 1 := by omega
  refine ((isLin_linCyl P s (c ⟨k + 1, hk1⟩ 0) (hc _ 0)).mono
    (hcl ⟨k + 1, hk1⟩ 0 ⟨hJ0, fun _ => by simp⟩)).congr fun w => ?_
  simp [auxB, auxU, hk1]

lemma isLin_xVec {A : ℝ} {p : Word d t → ℝ} {pn : Word d (t + 1) → ℝ} (hp : IsLin Tst A p)
    (hpn : ∀ i, IsLin Tst A (Hist.pull P s i pn)) (i : Fin (d + 1)) :
    IsLin Tst A (xVec P s p pn i) := by
  by_cases h : (i : ℕ) < d
  · exact (hpn ⟨i, h⟩).congr fun w => by simp [xVec, h]
  · exact hp.congr fun w => by simp [xVec, h]

/-- **Pair-product form of the residuals**: if the predictions and all auxiliaries are test
combinations with coefficient sum `≤ A` (`A ≥ 1`, `|b₀| ≤ A`), then every `E_{i,j}` (`j < J`) is a
combination of pair products of tests with coefficient sum `≤ (1 + A)²`. -/
theorem isPairComb_resE {J : ℕ} (hJ0 : 0 < J) {b₀ A : ℝ} (hb0 : |b₀| ≤ A) (hA1 : 1 ≤ A)
    {p : Word d t → ℝ} {pn : Word d (t + 1) → ℝ} (hp : IsLin Tst A p)
    (hpn : ∀ i, IsLin Tst A (Hist.pull P s i pn)) {c : AuxCoef V d t}
    (hc : ∀ i j, OrderLE l (c i j)) (hcl : ∀ i j, IsBlock J i j → l1 (c i j) ≤ A)
    (i : Fin (d + 1)) {j : ℕ} (hj : j < J) :
    IsPairComb Tst ((1 + A) ^ 2) (resE P s J b₀ p pn c i j) := by
  have hA0 : 0 ≤ A := by linarith
  have hu0 := isLin_auxU P s hJ0 hb0 hA1 hc hcl i hj.le
  have hu1 := isLin_auxU P s hJ0 hb0 hA1 hc hcl i (j := j + 1) hj
  have hx := isLin_xVec P s hp hpn i
  set z : Word d t → ℝ := fun w => if (i : ℕ) < d then (if Even j then auxB P s J b₀ c ((i : ℕ) + 1) w
    else 0) else (if Even j then 0 else 1) with hz_def
  have hz : IsLin Tst A z := by
    by_cases hi : (i : ℕ) < d
    · by_cases he : Even j
      · exact (isLin_auxB_succ P s hJ0 (b₀ := b₀) hc hcl hi).congr fun w => by simp [hz_def, hi, he]
      · exact ((isLin_test_const P s (0 : ℝ)).mono (by simpa using hA0)).congr fun w => by
          simp [hz_def, hi, he]
    · by_cases he : Even j
      · exact ((isLin_test_const P s (0 : ℝ)).mono (by simpa using hA0)).congr fun w => by
          simp [hz_def, hi, he]
      · exact ((isLin_test_const P s (1 : ℝ)).mono (by simpa using hA1)).congr fun w => by
          simp [hz_def, hi, he]
  have h1 := IsLin.isPairComb_test P s hu0
  have h2 := (hx.mul hu1).smul (((j : ℝ) + 1)⁻¹)
  have h3 := IsLin.isPairComb_test P s hz
  have h := (h1.sub h2).sub h3
  have hinv : |((j : ℝ) + 1)⁻¹| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ (by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)])
  have hR : A + |((j : ℝ) + 1)⁻¹| * (A * A) + A ≤ (1 + A) ^ 2 := by
    have : |((j : ℝ) + 1)⁻¹| * (A * A) ≤ 1 * (A * A) :=
      mul_le_mul_of_nonneg_right hinv (by positivity)
    nlinarith
  refine (h.mono hR).congr fun w => ?_
  simp only [resE, rowRes, hz_def]
  ring

end PairComb

/-! ### Soundness of the full check -/

/-- **Soundness of the full residual check** (§3.3): moment matching at depth `t` and order `l`,
the bound `σ` on the objective (3.10), and (3.9) for subprobabilities (`CheckBoundSub`, applied to
`µ_t`, of mass `≤ 1`) give `‖p − F(q)‖_{µ_t} ≤ 2(d+1)τ + 10(d+1)J²(σ + τ)` with `J = 2m + 1`. -/
theorem fullCheck_sound (hd : 0 < d) {m l : ℕ} {τ : ℝ} (hCB : CheckBoundSub d m τ)
    {b₀ : ℝ} (hb0 : 0 ≤ b₀) (hb0' : b₀ ≤ √(lamC d)) (hb0'' : √(lamC d) - b₀ ≤ τ)
    {A R ζ : ℝ} (hA1 : 1 ≤ A) (hAb : b₀ ≤ A) (hR : (1 + A) ^ 2 ≤ R) (hRζ : R * √ζ ≤ τ)
    {t : ℕ} {p : Word d t → ℝ} {pn : Word d (t + 1) → ℝ}
    (hp : IsLin (testVal P s (t := t) (l := l)) A p)
    (hpn : ∀ i, IsLin (testVal P s (t := t) (l := l)) A (Hist.pull P s i pn))
    {ν : Word d t → ℝ} (hν : ∀ w, 0 ≤ ν w) (hM : MomentMatch P s t l (Hist.mu P s t) ν ζ)
    {c : AuxCoef V d t} (hc : ∀ i j, OrderLE l (c i j))
    (hcl : ∀ i j, IsBlock (2 * m + 1) i j → l1 (c i j) ≤ A)
    {σ : ℝ} (hσ : 0 ≤ σ) (hobj : checkObj P s (2 * m + 1) l b₀ p pn ν c ≤ σ ^ 2) :
    l2 (Hist.mu P s t) (fun w => p w - angF (lamC d) (fun i => Hist.pull P s i pn w))
      ≤ 2 * (d + 1) * τ + 10 * (d + 1) * (2 * m + 1) ^ 2 * (σ + τ) := by
  have hJ0 : 0 < 2 * m + 1 := by omega
  have hμ := Hist.mu_nonneg P s t
  have hrows : ∀ i : Fin (d + 1), ∀ j < 2 * m + 1,
      l2 (Hist.mu P s t) (resE P s (2 * m + 1) b₀ p pn c i j) ≤ σ + τ := by
    intro i j hj
    have hpc := (isPairComb_resE P s hJ0 (by rwa [abs_of_nonneg hb0]) hA1 hp hpn hc hcl i hj).mono hR
    have htr := norm_transfer hμ hν hM hpc
    have hE := l2_resE_le_of_obj P s hσ hobj i hj
    have := (abs_le.mp htr).2
    linarith
  have h := hCB (Hist.mu P s t) hμ (Hist.sum_mu_le_one P s hd t) b₀ (σ + τ) hb0 hb0' hb0''
    (xVec P s p pn)
    (auxU P s (2 * m + 1) b₀ c) (auxB P s (2 * m + 1) b₀ c) (fun w => auxB_zero P s _ b₀ c w)
    (fun i w => auxU_zero P s _ b₀ c i w) (fun i w => auxU_J P s hJ0 b₀ c i w) hrows
  simp only [xVec_last, xVec_castSucc] at h
  exact h

/-- **Acceptance (3.11) at a full check gives a true residual `≤ θ`.**  Here `σ ≤ 1` and the
coefficient bound `‖c_{ij}‖₁ ≤ √#{order ≤ l} · 2^l ≤ A` of the auxiliaries are derived from
(3.11) and the objective bound. -/
theorem fullCheck_accept (hd : 0 < d) {m l : ℕ} {τ θ : ℝ} (hCB : CheckBoundSub d m τ) (hτ : 0 ≤ τ)
    (hθ1 : θ ≤ 1)
    {b₀ : ℝ} (hb0 : 0 ≤ b₀) (hb0' : b₀ ≤ √(lamC d)) (hb0'' : √(lamC d) - b₀ ≤ τ)
    {A R ζ : ℝ} (hA1 : 1 ≤ A) (hAb : b₀ ≤ A) (hR : (1 + A) ^ 2 ≤ R) (hRζ : R * √ζ ≤ τ)
    {t : ℕ} (hN : √(#{c : Pat V d t | order c ≤ l} : ℝ) * 2 ^ l ≤ A)
    {p : Word d t → ℝ} {pn : Word d (t + 1) → ℝ}
    (hp : IsLin (testVal P s (t := t) (l := l)) A p)
    (hpn : ∀ i, IsLin (testVal P s (t := t) (l := l)) A (Hist.pull P s i pn))
    {ν : Word d t → ℝ} (hν : ∀ w, 0 ≤ ν w) (hM : MomentMatch P s t l (Hist.mu P s t) ν ζ)
    {c : AuxCoef V d t} (hc : ∀ i j, OrderLE l (c i j))
    {σ : ℝ} (hσ : 0 ≤ σ) (hobj : checkObj P s (2 * m + 1) l b₀ p pn ν c ≤ σ ^ 2)
    (hacc : 2 * (d + 1) * τ + 10 * (d + 1) * (2 * m + 1) ^ 2 * (σ + τ) ≤ θ) :
    l2 (Hist.mu P s t) (fun w => p w - angF (lamC d) (fun i => Hist.pull P s i pn w)) ≤ θ := by
  have hσ1 : σ ≤ 1 := by
    have h1 : (1 : ℝ) ≤ 10 * (d + 1) * (2 * m + 1) ^ 2 := by
      have : (1 : ℝ) ≤ (2 * m + 1) ^ 2 := one_le_pow₀ (by linarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)])
      have : (1 : ℝ) ≤ (d + 1) := by linarith [(Nat.cast_nonneg d : (0:ℝ) ≤ d)]
      nlinarith
    have h2 : 0 ≤ 2 * (d + 1) * τ := by positivity
    nlinarith
  have hcl : ∀ i j, IsBlock (2 * m + 1) i j → l1 (c i j) ≤ A := by
    intro i j hij
    refine (l1_block_le P s hσ hobj hij (hc i j)).trans (le_trans ?_ hN)
    apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
    calc (2 : ℝ) ^ l * σ ≤ 2 ^ l * 1 := mul_le_mul_of_nonneg_left hσ1 (by positivity)
      _ = 2 ^ l := mul_one _
  exact (fullCheck_sound P s hd hCB hb0 hb0' hb0'' hA1 hAb hR hRζ hp hpn hν hM hc hcl hσ
    hobj).trans hacc

/-! ### The two shortcuts -/

/-- **Exact-sample shortcut**: if `ν_t = µ_t` and the rounded responses satisfy
`|r − F(q)| ≤ τ` on the sample, then `‖p − F(q)‖_{µ_t} ≤ ‖p − r‖_{ν_t} + τ`. -/
theorem exact_sound (hd : 2 ≤ d) {τ : ℝ} (hτ : 0 ≤ τ) {t : ℕ} {p : Word d t → ℝ}
    {pn : Word d (t + 1) → ℝ} {ν r : Word d t → ℝ} (hν : ∀ w, ν w = Hist.mu P s t w)
    (hr : ∀ w, ν w ≠ 0 → |r w - angF (lamC d) (fun i => Hist.pull P s i pn w)| ≤ τ) :
    l2 (Hist.mu P s t) (fun w => p w - angF (lamC d) (fun i => Hist.pull P s i pn w))
      ≤ l2 ν (fun w => p w - r w) + τ := by
  have hμ := Hist.mu_nonneg P s t
  have e : ν = Hist.mu P s t := funext hν
  subst e
  refine (l2_sub_le hμ p r _).trans (add_le_add le_rfl ?_)
  have h1 := l2_le_of_abs_le hμ hτ (f := fun w => r w - angF (lamC d) (fun i => Hist.pull P s i pn w))
    fun w hw => hr w hw
  have h2 : √(∑ w, Hist.mu P s t w) ≤ 1 := by
    rw [sqrt_le_one]; exact Hist.sum_mu_le_one P s (by omega) t
  calc _ ≤ τ * √(∑ w, Hist.mu P s t w) := h1
    _ ≤ τ * 1 := mul_le_mul_of_nonneg_left h2 hτ
    _ = τ := mul_one τ

/-- **Empty-sample shortcut**: if `ν_t = 0` matches the moments of `µ_t` within `ζ` (so the
constant test gives `µ_t(1) ≤ ζ`) and the prediction is zero, then
`‖p − F(q)‖_{µ_t} ≤ 2√ζ`. -/
theorem empty_sound (hd : 2 ≤ d) {l : ℕ} {ζ : ℝ} {t : ℕ} {p : Word d t → ℝ}
    {pn : Word d (t + 1) → ℝ} {ν : Word d t → ℝ} (hν : ∀ w, ν w = 0)
    (hM : MomentMatch P s t l (Hist.mu P s t) ν ζ) (hp : ∀ w, p w = 0) :
    l2 (Hist.mu P s t) (fun w => p w - angF (lamC d) (fun i => Hist.pull P s i pn w))
      ≤ 2 * √ζ := by
  have hμ := Hist.mu_nonneg P s t
  have hmass : ∑ w, Hist.mu P s t w ≤ ζ := by
    have h := mass_sub_le (e₀ := (test0 : Test V d t l)) hM
      (fun w => testVal_test0 P s (t := t) (l := l) w)
    simp only [hν, sum_const_zero, sub_zero] at h
    exact (le_abs_self _).trans h
  have h1 := l2_le_of_abs_le hμ (by norm_num : (0 : ℝ) ≤ 2)
    (f := fun w => p w - angF (lamC d) (fun i => Hist.pull P s i pn w)) fun w _ => by
      rw [hp w, zero_sub, abs_neg]
      have := angF_mem_Ico hd (fun i => Hist.pull P s i pn w)
      rw [abs_of_nonneg this.1]; exact this.2.le
  exact h1.trans (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hmass) (by norm_num))

/-! ### One level passes -/

/-- **One level passes** (§3.3): by the full residual check (3.10)–(3.11) with a moment-matching
sample `ν`, auxiliaries `c` of order `≤ l` and computed `σ`; or by the exact-sample shortcut
(`ν = µ_t`, rounded responses `r`, `‖p − r‖_ν + τ ≤ θ`); or by the empty-sample shortcut
(`ν = 0` moment-matching, prediction zero). -/
inductive LevelPass (l m : ℕ) (τ ζ b₀ θ : ℝ) (t : ℕ) (p : Word d t → ℝ)
    (pn : Word d (t + 1) → ℝ) : Prop
  | full (ν : Word d t → ℝ) (c : AuxCoef V d t) (σ : ℝ) :
      (∀ w, 0 ≤ ν w) → MomentMatch P s t l (Hist.mu P s t) ν ζ → (∀ i j, OrderLE l (c i j)) →
      0 ≤ σ → checkObj P s (2 * m + 1) l b₀ p pn ν c ≤ σ ^ 2 →
      2 * (d + 1) * τ + 10 * (d + 1) * (2 * m + 1) ^ 2 * (σ + τ) ≤ θ →
      LevelPass l m τ ζ b₀ θ t p pn
  | exact (ν r : Word d t → ℝ) :
      (∀ w, ν w = Hist.mu P s t w) →
      (∀ w, ν w ≠ 0 → |r w - angF (lamC d) (fun i => Hist.pull P s i pn w)| ≤ τ) →
      l2 ν (fun w => p w - r w) + τ ≤ θ →
      LevelPass l m τ ζ b₀ θ t p pn
  | empty (ν : Word d t → ℝ) :
      (∀ w, ν w = 0) → MomentMatch P s t l (Hist.mu P s t) ν ζ → (∀ w, p w = 0) →
      LevelPass l m τ ζ b₀ θ t p pn

/-- The global parameter conditions of a trial.  `check` is (3.9) for subprobability weights
(`CheckBoundSub`, HC-check); it holds under `OrderOK m τ` (`checkBound_sub`). -/
structure TrialOK (d m : ℕ) (τ ζ b₀ θ A R : ℝ) : Prop where
  check : CheckBoundSub d m τ
  tau_nonneg : 0 ≤ τ
  theta_le_one : θ ≤ 1
  b0_nonneg : 0 ≤ b₀
  b0_le : b₀ ≤ √(lamC d)
  b0_close : √(lamC d) - b₀ ≤ τ
  one_le_A : 1 ≤ A
  b0_le_A : b₀ ≤ A
  R_ge : (1 + A) ^ 2 ≤ R
  R_zeta : R * √ζ ≤ τ
  zeta_small : 2 * √ζ ≤ θ

/-- **A passing level has true residual `≤ θ`**, provided the predictions at depths `t` and
`t + 1` are cylinder combinations of order `≤ l` with coefficient sum `≤ A` and the auxiliary
dimension bound holds. -/
theorem levelPass_sound (hd : 2 ≤ d) {l m : ℕ} {τ ζ b₀ θ A R : ℝ}
    (hT : TrialOK d m τ ζ b₀ θ A R) {t : ℕ}
    (hN : √(#{c : Pat V d t | order c ≤ l} : ℝ) * 2 ^ l ≤ A)
    {p : Word d t → ℝ} {pn : Word d (t + 1) → ℝ}
    (hp : ∃ α : Pat V d t → ℝ, OrderLE l α ∧ l1 α ≤ A ∧ ∀ w, p w = linCyl P s α w)
    (hpn : ∃ β : Pat V d (t + 1) → ℝ, OrderLE l β ∧ l1 β ≤ A ∧ ∀ w, pn w = linCyl P s β w)
    (hpass : LevelPass P s l m τ ζ b₀ θ t p pn) :
    l2 (Hist.mu P s t) (fun w => p w - angF (lamC d) (fun i => Hist.pull P s i pn w)) ≤ θ := by
  cases hpass with
  | full ν c σ hν hM hc hσ hobj hacc =>
    obtain ⟨α, hα, hαA, hpα⟩ := hp
    obtain ⟨β, hβ, hβA, hpβ⟩ := hpn
    have hpl : IsLin (testVal P s (t := t) (l := l)) A p :=
      ((isLin_linCyl P s α hα).mono hαA).congr fun w => (hpα w).symm
    have hpnl : ∀ i, IsLin (testVal P s (t := t) (l := l)) A (Hist.pull P s i pn) := by
      intro i
      have e : pn = linCyl P s β := funext hpβ
      rw [e]
      exact (isLin_pull_linCyl P s β hβ i).mono hβA
    exact fullCheck_accept P s (by omega) hT.check hT.tau_nonneg hT.theta_le_one hT.b0_nonneg
      hT.b0_le
      hT.b0_close hT.one_le_A hT.b0_le_A hT.R_ge hT.R_zeta hN hpl hpnl hν hM hc hσ hobj hacc
  | exact ν r hν hr hacc =>
    exact (exact_sound P s hd hT.tau_nonneg hν hr).trans hacc
  | empty ν hν hM hp0 =>
    exact (empty_sound P s hd hν hM hp0).trans hT.zeta_small

/-! ### From residuals to accuracy -/

lemma Y_zero (w : Word d 0) : Hist.Y P s 0 w = hcAngle G (lamC d) s.S s.x := by
  simp [Hist.Y, PortNumbering.Yt, PortNumbering.runF, PortNumbering.stAngle]

/-- **Why acceptance is sufficient** (§3.3): if at every level `t < H` the true residual
`‖p_t − F(pull p_{t+1})‖_{µ_t}` is at most `θ`, and no history is live at depth `H ≥ |S|`, then
`‖p_t − Y_t‖_{µ_t} ≤ (H − t) θ` for all `t ≤ H`, by (3.2)–(3.3). -/
theorem err_le_of_residuals (hd : 2 ≤ d) (hs : P.Good s) {H : ℕ} (hH : s.S.card ≤ H)
    (p : (t : ℕ) → Word d t → ℝ) {θ : ℝ}
    (hres : ∀ t < H, l2 (Hist.mu P s t)
      (fun w => p t w - angF (lamC d) (fun i => Hist.pull P s i (p (t + 1)) w)) ≤ θ) :
    ∀ t ≤ H, l2 (Hist.mu P s t) (fun w => p t w - Hist.Y P s t w) ≤ ((H - t : ℕ) : ℝ) * θ := by
  have key : ∀ k t, t + k = H →
      l2 (Hist.mu P s t) (fun w => p t w - Hist.Y P s t w) ≤ (k : ℝ) * θ := by
    intro k
    induction k with
    | zero =>
      intro t ht
      simp only [add_zero] at ht
      subst ht
      rw [l2_congr (g := fun _ => 0) fun w hw =>
        absurd (Hist.mu_eq_zero_of_card_le P s hs hH w) hw, l2_zero]
      simp
    | succ k ih =>
      intro t ht
      have hμ := Hist.mu_nonneg P s t
      have hY : l2 (Hist.mu P s t) (fun w => p t w - Hist.Y P s t w)
          = l2 (Hist.mu P s t) (fun w => p t w
              - angF (lamC d) (fun i => Hist.pull P s i (Hist.Y P s (t + 1)) w)) := by
        refine l2_congr fun w hw => ?_
        have hlive : (P.runF s t w).isSome := by
          by_contra h
          exact hw ((Hist.mu_eq_zero_iff P s (by omega)).mpr (by simpa using h))
        rw [Hist.Y_eq_angF P s hd hs hlive]
      rw [hY]
      refine (l2_sub_le hμ _ (fun w => angF (lamC d) (fun i => Hist.pull P s i (p (t + 1)) w))
        _).trans ?_
      have h1 := hres t (by omega)
      have h2 := Hist.l2_angF_pull_sub_le P s hd (p (t + 1)) (Hist.Y P s (t + 1))
      have h3 := ih (t + 1) (by omega)
      push_cast
      linarith
  intro t ht
  exact key (H - t) t (by omega)

/-- At the directed root (`µ_0` is one atom of mass one): `|p_0 − Y_0| ≤ H θ`. -/
theorem root_err_of_residuals (hd : 2 ≤ d) (hs : P.Good s) {H : ℕ} (hH : s.S.card ≤ H)
    (p : (t : ℕ) → Word d t → ℝ) {θ : ℝ}
    (hres : ∀ t < H, l2 (Hist.mu P s t)
      (fun w => p t w - angF (lamC d) (fun i => Hist.pull P s i (p (t + 1)) w)) ≤ θ)
    (w₀ : Word d 0) : |p 0 w₀ - hcAngle G (lamC d) s.S s.x| ≤ H * θ := by
  have h := err_le_of_residuals P s hd hs hH p hres 0 (Nat.zero_le H)
  rw [Hist.l2_mu_zero P s w₀, Y_zero P s w₀] at h
  simpa using h

/-! ### Main theorem -/

/-- **Acceptance implies accuracy for one directed query** (§3.3, "Why acceptance is
sufficient", including the two shortcuts).  Let `(P, s)` be a good directed query with
`|S| ≤ H`.  Let `p_t` (`t ≤ H`) be predictions that are cylinder combinations of order `≤ l` with
coefficient sum `≤ A`, and suppose every level `t < H` passes (`LevelPass`: the full check with
(3.11), or one of the two shortcuts) for a trial satisfying `TrialOK` (in particular
`CheckBoundSub d m τ`, `(1 + A)² ≤ R`, `R√ζ ≤ τ`, `2√ζ ≤ θ ≤ 1`), with the auxiliary dimension bound
`√#{order ≤ l} · 2^l ≤ A` at each level.  Then `‖p_t − Y_t‖_{µ_t} ≤ (H − t) θ` for every
`t ≤ H`, and the root prediction satisfies `|p_0 − Y_0| ≤ H θ` with `Y_0 = hcAngle G λ S x`. -/
theorem accept_accuracy (hd : 2 ≤ d) (hs : P.Good s) {H : ℕ} (hH : s.S.card ≤ H)
    {l m : ℕ} {τ ζ b₀ θ A R : ℝ} (hT : TrialOK d m τ ζ b₀ θ A R)
    (hN : ∀ t < H, √(#{c : Pat V d t | order c ≤ l} : ℝ) * 2 ^ l ≤ A)
    (p : (t : ℕ) → Word d t → ℝ)
    (hpred : ∀ t ≤ H, ∃ α : Pat V d t → ℝ, OrderLE l α ∧ l1 α ≤ A ∧ ∀ w, p t w = linCyl P s α w)
    (hpass : ∀ t < H, LevelPass P s l m τ ζ b₀ θ t (p t) (p (t + 1))) :
    (∀ t ≤ H, l2 (Hist.mu P s t) (fun w => p t w - Hist.Y P s t w) ≤ ((H - t : ℕ) : ℝ) * θ) ∧
    ∀ w₀ : Word d 0, |p 0 w₀ - hcAngle G (lamC d) s.S s.x| ≤ H * θ := by
  have hres : ∀ t < H, l2 (Hist.mu P s t)
      (fun w => p t w - angF (lamC d) (fun i => Hist.pull P s i (p (t + 1)) w)) ≤ θ :=
    fun t ht => levelPass_sound P s hd hT (hN t ht) (hpred t ht.le) (hpred (t + 1) ht)
      (hpass t ht)
  exact ⟨err_le_of_residuals P s hd hs hH p hres, root_err_of_residuals P s hd hs hH p hres⟩

/-! ### The paper's parameters -/

/-- `A_j = 3 · 2^j · D_j` with `D_j = (Δ(n+2))^{2j+2}`, `Δ = d + 1` (§3.1). -/
def Acoef (d n j : ℕ) : ℝ := 3 * 2 ^ j * (((d + 1) * (n + 2)) ^ (2 * j + 2) : ℕ)

/-- `R = 4(1 + A_l)²` (§3.3). -/
def Rpar (d n l : ℕ) : ℝ := 4 * (1 + Acoef d n l) ^ 2

/-- `ζ = (τ/R)²` (§3.3). -/
def zetaPar (τ R : ℝ) : ℝ := (τ / R) ^ 2

lemma Dnat_pos (d n j : ℕ) : 0 < ((d + 1) * (n + 2)) ^ (2 * j + 2) := by positivity

lemma three_le_Acoef (d n j : ℕ) : 3 ≤ Acoef d n j := by
  unfold Acoef
  have h1 : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
  have h2 : (1 : ℝ) ≤ (((d + 1) * (n + 2)) ^ (2 * j + 2) : ℕ) := by
    exact_mod_cast Dnat_pos d n j
  nlinarith

lemma Acoef_mono (d n : ℕ) {h l : ℕ} (hhl : h ≤ l) : Acoef d n h ≤ Acoef d n l := by
  unfold Acoef
  have h1 : (2 : ℝ) ^ h ≤ 2 ^ l := pow_le_pow_right₀ (by norm_num) hhl
  have h2 : (((d + 1) * (n + 2)) ^ (2 * h + 2) : ℕ) ≤ ((d + 1) * (n + 2)) ^ (2 * l + 2) :=
    Nat.pow_le_pow_right (by positivity) (by omega)
  have h2' : ((((d + 1) * (n + 2)) ^ (2 * h + 2) : ℕ) : ℝ)
      ≤ (((d + 1) * (n + 2)) ^ (2 * l + 2) : ℕ) := by exact_mod_cast h2
  have h3 : (0 : ℝ) ≤ (((d + 1) * (n + 2)) ^ (2 * h + 2) : ℕ) := Nat.cast_nonneg _
  have h4 : (0 : ℝ) ≤ 2 ^ h := by positivity
  nlinarith [mul_le_mul h1 h2' h3 (by positivity : (0 : ℝ) ≤ 2 ^ l)]

lemma Rpar_pos (d n l : ℕ) : 0 < Rpar d n l := by
  unfold Rpar; have := three_le_Acoef d n l; nlinarith

lemma R_zeta_eq {τ R : ℝ} (hτ : 0 ≤ τ) (hR : 0 < R) : R * √(zetaPar τ R) = τ := by
  unfold zetaPar
  rw [sqrt_sq (div_nonneg hτ hR.le)]
  field_simp

/-- With `ζ = (τ/R)²`, `R ≥ 4` and `τ ≤ 2θ`: `2√ζ ≤ θ`. -/
lemma two_sqrt_zeta_le {τ R θ : ℝ} (hτ : 0 ≤ τ) (hR : 4 ≤ R) (hτθ : τ ≤ 2 * θ) :
    2 * √(zetaPar τ R) ≤ θ := by
  unfold zetaPar
  have hR0 : 0 < R := by linarith
  rw [sqrt_sq (div_nonneg hτ hR0.le)]
  rw [show 2 * (τ / R) = 2 * τ / R by ring, div_le_iff₀ hR0]
  nlinarith

/-- The paper's `τ = θ²/(h+1)` satisfies `τ ≤ θ` for `0 ≤ θ ≤ 1`. -/
lemma tau_le_theta {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (h : ℕ) : θ ^ 2 / (h + 1) ≤ θ := by
  have hh : (1 : ℝ) ≤ h + 1 := by linarith [(Nat.cast_nonneg h : (0 : ℝ) ≤ h)]
  rw [div_le_iff₀ (by linarith)]
  nlinarith

/-- The auxiliary dimension bound `√#{order ≤ l} · 2^l ≤ A_l` at depths `t ≤ |V| + 1`. -/
lemma sqrt_card_mul_le_Acoef {t : ℕ} (ht : t ≤ Fintype.card V + 1) (l : ℕ) :
    √(#{c : Pat V d t | order c ≤ l} : ℝ) * 2 ^ l ≤ Acoef d (Fintype.card V) l := by
  have hN : √(#{c : Pat V d t | order c ≤ l} : ℝ)
      ≤ (((d + 1) * (Fintype.card V + 2)) ^ (2 * l + 2) : ℕ) :=
    (sqrt_natCast_le _).trans (by exact_mod_cast card_pat_le_D ht l)
  unfold Acoef
  have h0 : (0 : ℝ) ≤ (((d + 1) * (Fintype.card V + 2)) ^ (2 * l + 2) : ℕ) := Nat.cast_nonneg _
  calc √(#{c : Pat V d t | order c ≤ l} : ℝ) * 2 ^ l
      ≤ (((d + 1) * (Fintype.card V + 2)) ^ (2 * l + 2) : ℕ) * 2 ^ l :=
        mul_le_mul_of_nonneg_right hN (by positivity)
    _ ≤ 3 * 2 ^ l * (((d + 1) * (Fintype.card V + 2)) ^ (2 * l + 2) : ℕ) := by
        have : (0 : ℝ) ≤ 2 ^ l := by positivity
        nlinarith

/-- **The kernel ridge fit (3.4) is an admissible prediction**: the prediction
`Ŷ(w) = ∑_k b_k B_h(m(w, pts k))` computed from a solution of `(K + 2^{-2h} W⁻¹) b = r` (positive
weights of total mass `≤ 1`, responses `|r_k| ≤ 3`, depth `t ≤ |V| + 1`) is a cylinder combination
of order `≤ h` with coefficient sum `≤ A_h`.  (An empty sample gives the zero prediction.) -/
theorem fit_pred_ok {t h : ℕ} (ht : t ≤ Fintype.card V + 1) {κ : Type*} [Fintype κ]
    (pts : κ → Word d t) {W r : κ → ℝ} (hW : ∀ k, 0 < W k) (hW1 : ∑ k, W k ≤ 1)
    (hr : ∀ k, |r k| ≤ 3) {b : κ → ℝ}
    (hb : KernelSolves (cylFeat P s t h) pts W r ((2 : ℝ)⁻¹ ^ (2 * h)) b) :
    ∃ α : Pat V d t → ℝ, OrderLE h α ∧ l1 α ≤ Acoef d (Fintype.card V) h ∧
      ∀ w, (∑ k, b k * (Bker h #(agree P s w (pts k)) : ℝ)) = linCyl P s α w :=
  ⟨coefPat (coefOf (cylFeat P s t h) pts b), orderLE_coefPat _,
    l1_coefPat_le_A P s ht pts hW hW1 hr hb, fun w => (predict_eq P s pts b w).1.symm⟩

/-- The zero prediction is admissible. -/
lemma zero_pred_ok {t h : ℕ} (A : ℝ) (hA : 0 ≤ A) :
    ∃ α : Pat V d t → ℝ, OrderLE h α ∧ l1 α ≤ A ∧ ∀ w, (0 : ℝ) = linCyl P s α w :=
  ⟨0, fun _ _ => rfl, by simpa [l1] using hA, fun w => by simp [linCyl]⟩

/-! ### Kernel form of the check objective (3.10) -/

section KernelForm

variable {t : ℕ} {κ : Type*} [Fintype κ]

/-- Auxiliaries in kernel form: `c_{ij} = ∑_k β_{ijk} Φ_l(P_k)` on the cylinders of order `≤ l`
(extended by zero to all patterns), for kernel weights `β` at points `pts`. -/
def auxKer (l : ℕ) (pts : κ → Word d t) (β : Fin (d + 1) → ℕ → κ → ℝ) : AuxCoef V d t :=
  fun i j => coefPat (coefOf (cylFeat P s t l) pts (β i j))

/-- The kernel sum `∑_k β_k B_l(m(w, P_k))`. -/
def kerSum (l : ℕ) (pts : κ → Word d t) (β : κ → ℝ) (w : Word d t) : ℝ :=
  ∑ k, β k * (Bker l #(agree P s w (pts k)) : ℝ)

/-- The quadratic form `βᵀ K β` with `K_{kk'} = B_l(m(P_k, P_{k'}))`. -/
def kerQuad (l : ℕ) (pts : κ → Word d t) (β : κ → ℝ) : ℝ :=
  ∑ k, ∑ k', β k * β k' * (Bker l #(agree P s (pts k) (pts k')) : ℝ)

/-- `u_{ij}` of (3.8) with every auxiliary replaced by its kernel sum. -/
def auxUK (J l : ℕ) (b₀ : ℝ) (pts : κ → Word d t) (β : Fin (d + 1) → ℕ → κ → ℝ)
    (i : Fin (d + 1)) (j : ℕ) (w : Word d t) : ℝ :=
  if j = 0 then (if (i : ℕ) = 0 then b₀ else kerSum P s l pts (β i 0) w)
  else if j = J then (if i = Fin.last d then 1 else 0)
  else kerSum P s l pts (β i j) w

/-- `E_{ij}` of (3.8) with every auxiliary replaced by its kernel sum. -/
def resEK (J l : ℕ) (b₀ : ℝ) (p : Word d t → ℝ) (pn : Word d (t + 1) → ℝ) (pts : κ → Word d t)
    (β : Fin (d + 1) → ℕ → κ → ℝ) (i : Fin (d + 1)) (j : ℕ) (w : Word d t) : ℝ :=
  rowRes d (fun k => xVec P s p pn k w) (fun k j' => auxUK P s J l b₀ pts β k j' w)
    (fun k => if h : k < d + 1 then auxUK P s J l b₀ pts β ⟨k, h⟩ 0 w else 0) i j

/-- Kernel-form auxiliaries have order `≤ l` (the `OrderLE l` hypothesis of `LevelPass.full`). -/
lemma orderLE_auxKer (l : ℕ) (pts : κ → Word d t) (β : Fin (d + 1) → ℕ → κ → ℝ) (i : Fin (d + 1))
    (j : ℕ) : OrderLE l (auxKer P s l pts β i j) :=
  orderLE_coefPat _

/-- `u_{ij}(w) = ∑_k β_{ijk} B_l(m(w, P_k))` (by (3.6)). -/
lemma linCyl_auxKer (l : ℕ) (pts : κ → Word d t) (β : Fin (d + 1) → ℕ → κ → ℝ)
    (i : Fin (d + 1)) (j : ℕ) (w : Word d t) :
    linCyl P s (auxKer P s l pts β i j) w = kerSum P s l pts (β i j) w :=
  (predict_eq P s pts (β i j) w).1

/-- `‖c_{ij}‖²_2 = β_{ij}ᵀ K β_{ij}`. -/
lemma l2sq_auxKer (l : ℕ) (pts : κ → Word d t) (β : Fin (d + 1) → ℕ → κ → ℝ)
    (i : Fin (d + 1)) (j : ℕ) :
    l2sq (auxKer P s l pts β i j) = kerQuad P s l pts (β i j) := by
  unfold auxKer
  rw [l2sq_coefPat]
  unfold l2sq kerQuad
  rw [l2sq_coefOf]
  simp_rw [kerG_cyl]

lemma auxU_auxKer (J l : ℕ) (b₀ : ℝ) (pts : κ → Word d t) (β : Fin (d + 1) → ℕ → κ → ℝ)
    (i : Fin (d + 1)) (j : ℕ) (w : Word d t) :
    auxU P s J b₀ (auxKer P s l pts β) i j w = auxUK P s J l b₀ pts β i j w := by
  simp only [auxU, auxUK, linCyl_auxKer]

lemma resE_auxKer (J l : ℕ) (b₀ : ℝ) (p : Word d t → ℝ) (pn : Word d (t + 1) → ℝ)
    (pts : κ → Word d t) (β : Fin (d + 1) → ℕ → κ → ℝ) (i : Fin (d + 1)) (j : ℕ)
    (w : Word d t) :
    resE P s J b₀ p pn (auxKer P s l pts β) i j w = resEK P s J l b₀ p pn pts β i j w := by
  unfold resE resEK auxB
  simp only [auxU_auxKer]

/-- The penalty `‖c'‖²_2` of kernel-form auxiliaries: `∑_{(i,j) block} β_{ij}ᵀ K β_{ij}`. -/
lemma auxPen_auxKer (J l : ℕ) (pts : κ → Word d t) (β : Fin (d + 1) → ℕ → κ → ℝ) :
    auxPen J (auxKer P s l pts β) = ∑ i : Fin (d + 1), ∑ j ∈ range J,
      if j = 0 ∧ (i : ℕ) = 0 then 0 else kerQuad P s l pts (β i j) := by
  simp only [auxPen, l2sq_auxKer]

/-- **Kernel form of the objective (3.10)** at kernel-form auxiliaries: the sample residuals
`E^K_{ij}` use only the predictions `p`, the pulls of `pn`, and the kernel values
`B_l(m(w, P_k))`; the penalty uses only `K_{kk'} = B_l(m(P_k, P_{k'}))`.  Together with
`orderLE_auxKer` this is what `LevelPass.full_of_acceptQ` needs from a computed `σ²`. -/
theorem checkObj_auxKer {J l : ℕ} {b₀ : ℝ} {p : Word d t → ℝ} {pn : Word d (t + 1) → ℝ}
    {ν : Word d t → ℝ} (hν : ∀ w, 0 ≤ ν w) (pts : κ → Word d t) (β : Fin (d + 1) → ℕ → κ → ℝ) :
    checkObj P s J l b₀ p pn ν (auxKer P s l pts β) =
      ∑ i : Fin (d + 1), ∑ j ∈ range J, ∑ w, ν w * resEK P s J l b₀ p pn pts β i j w ^ 2
      + (2⁻¹ : ℝ) ^ (2 * l) * ∑ i : Fin (d + 1), ∑ j ∈ range J,
          (if j = 0 ∧ (i : ℕ) = 0 then 0 else kerQuad P s l pts (β i j)) := by
  unfold checkObj
  rw [auxPen_auxKer]
  congr 1
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [l2_sq hν]
  exact sum_congr rfl fun w _ => by rw [resE_auxKer]

end KernelForm

/-- For a sample given as a list of `(word, weight)` pairs, with `ν(w)` the total weight of the
entries at `w` (the shape of HC-sample's `wfun`), `∑_w ν(w) g(w)` is the sum over the list. -/
lemma sum_listWeight_mul {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (out : List (Ω × ℚ))
    (g : Ω → ℝ) :
    ∑ w, ((out.filter fun q => q.1 = w).map fun q => (q.2 : ℝ)).sum * g w
      = (out.map fun q => (q.2 : ℝ) * g q.1).sum := by
  induction out with
  | nil => simp
  | cons a out ih =>
    have e : ∀ w, (((a :: out).filter fun q => q.1 = w).map fun q => (q.2 : ℝ)).sum
        = (if a.1 = w then (a.2 : ℝ) else 0)
          + ((out.filter fun q => q.1 = w).map fun q => (q.2 : ℝ)).sum := by
      intro w
      by_cases h : a.1 = w <;> simp [h]
    simp_rw [e, add_mul, sum_add_distrib, ite_mul, zero_mul, sum_ite_eq, mem_univ, if_true, ih]
    simp

/-- **The trial conditions for the paper's parameters**: `A = A_l`, `R = 4(1 + A_l)²`,
`ζ = (τ/R)²`, given (3.9) for subprobabilities, `0 ≤ τ ≤ 2θ`, `θ ≤ 1` and `b₀ ∈ [0, √λ]` within `τ`
of `√λ`. -/
theorem trialOK_paper (hd : 2 ≤ d) (n l m : ℕ) {τ θ b₀ : ℝ} (hCB : CheckBoundSub d m τ)
    (hτ : 0 ≤ τ) (hτθ : τ ≤ 2 * θ) (hθ1 : θ ≤ 1)
    (hb0 : 0 ≤ b₀) (hb0' : b₀ ≤ √(lamC d)) (hb0'' : √(lamC d) - b₀ ≤ τ) :
    TrialOK d m τ (zetaPar τ (Rpar d n l)) b₀ θ (Acoef d n l) (Rpar d n l) := by
  have hA3 := three_le_Acoef d n l
  have hR0 := Rpar_pos d n l
  exact
    { check := hCB
      tau_nonneg := hτ
      theta_le_one := hθ1
      b0_nonneg := hb0
      b0_le := hb0'
      b0_close := hb0''
      one_le_A := by linarith
      b0_le_A := by linarith [sqrt_lamC_le_two hd]
      R_ge := by
        have : 0 ≤ (1 + Acoef d n l) ^ 2 := sq_nonneg _
        show (1 + Acoef d n l) ^ 2 ≤ 4 * (1 + Acoef d n l) ^ 2
        linarith
      R_zeta := (R_zeta_eq hτ hR0).le
      zeta_small := two_sqrt_zeta_le hτ (by show 4 ≤ 4 * (1 + Acoef d n l) ^ 2; nlinarith) hτθ }

/-- **Non-vacuity of `TrialOK`**: for every `d ≥ 2` the trial conditions hold with `m = 4`,
`τ = θ = 1`, `b₀ = √λ`, `A = 3`, `R = 16`, `ζ = (1/16)²` (via HC-check's `checkBound_sub`). -/
theorem trialOK_witness (hd : 2 ≤ d) :
    TrialOK d 4 1 (zetaPar 1 16) √(lamC d) 1 3 16 := by
  have hm : OrderOK 4 (1 : ℝ) := ⟨le_rfl, by norm_num⟩
  exact
    { check := checkBound_sub hd hm
      tau_nonneg := zero_le_one
      theta_le_one := le_rfl
      b0_nonneg := sqrt_nonneg _
      b0_le := le_rfl
      b0_close := by simp
      one_le_A := by norm_num
      b0_le_A := by linarith [sqrt_lamC_le_two hd]
      R_ge := by norm_num
      R_zeta := (R_zeta_eq zero_le_one (by norm_num)).le
      zeta_small := two_sqrt_zeta_le zero_le_one (by norm_num) (by norm_num) }

/-- **Acceptance implies accuracy with the paper's parameters** (§3.3): `H = n + 1` levels
(`n = |V|`), predictions of order `≤ h ≤ l` with coefficient sum `≤ A_h = 3·2^h·D_h`,
`R = 4(1 + A_l)²`, `ζ = (τ/R)²`, `J = 2m + 1`, (3.9) for subprobabilities (`CheckBoundSub d m τ`),
a dyadic `b₀ ∈ [0, √λ]` within `τ` of `√λ`, `0 ≤ τ ≤ 2θ`, `θ ≤ 1` (e.g. `τ = θ²/(h+1)`, see
`tau_le_theta`).  If every level passes (full check (3.11) or a shortcut), the root prediction is
within `(n + 1) θ` of the true angle. -/
theorem accept_accuracy_paper (hd : 2 ≤ d) (hs : P.Good s) {h l m : ℕ} (hhl : h ≤ l)
    {τ θ b₀ : ℝ} (hCB : CheckBoundSub d m τ) (hτ : 0 ≤ τ) (hτθ : τ ≤ 2 * θ) (hθ1 : θ ≤ 1)
    (hb0 : 0 ≤ b₀) (hb0' : b₀ ≤ √(lamC d)) (hb0'' : √(lamC d) - b₀ ≤ τ)
    (p : (t : ℕ) → Word d t → ℝ)
    (hpred : ∀ t ≤ Fintype.card V + 1, ∃ α : Pat V d t → ℝ, OrderLE h α ∧
      l1 α ≤ Acoef d (Fintype.card V) h ∧ ∀ w, p t w = linCyl P s α w)
    (hpass : ∀ t < Fintype.card V + 1, LevelPass P s l m τ
      (zetaPar τ (Rpar d (Fintype.card V) l)) b₀ θ t (p t) (p (t + 1))) :
    (∀ t ≤ Fintype.card V + 1, l2 (Hist.mu P s t) (fun w => p t w - Hist.Y P s t w)
      ≤ ((Fintype.card V + 1 - t : ℕ) : ℝ) * θ) ∧
    ∀ w₀ : Word d 0, |p 0 w₀ - hcAngle G (lamC d) s.S s.x| ≤ (Fintype.card V + 1) * θ := by
  set n := Fintype.card V
  set A := Acoef d n l
  have hT := trialOK_paper hd n l m hCB hτ hτθ hθ1 hb0 hb0' hb0''
  have hS : s.S.card ≤ n + 1 := (card_le_univ s.S).trans (Nat.le_succ _)
  have hN : ∀ t < n + 1, √(#{c : Pat V d t | order c ≤ l} : ℝ) * 2 ^ l ≤ A :=
    fun t ht => sqrt_card_mul_le_Acoef (by omega) l
  have hpred' : ∀ t ≤ n + 1, ∃ α : Pat V d t → ℝ, OrderLE l α ∧ l1 α ≤ A ∧
      ∀ w, p t w = linCyl P s α w := by
    intro t ht
    obtain ⟨α, hα, hαA, hpα⟩ := hpred t ht
    exact ⟨α, hα.mono hhl, hαA.trans (Acoef_mono d n hhl), hpα⟩
  have := accept_accuracy P s hd hs hS hT hN p hpred' hpass
  push_cast at this
  exact this

/-- **Acceptance implies accuracy, with (3.9) discharged** (§3.2–§3.3): as
`accept_accuracy_paper`, but the hypothesis (3.9) is replaced by the paper's truncation-order
condition `OrderOK m τ` (`m ≥ 4`, `4(2/3)^m ≤ τ`), from which HC-check's `checkBound_sub` proves
(3.9) for subprobabilities; `τ > 0` follows from `OrderOK`. -/
theorem accept_accuracy_paper_of_orderOK (hd : 2 ≤ d) (hs : P.Good s) {h l m : ℕ} (hhl : h ≤ l)
    {τ θ b₀ : ℝ} (hm : OrderOK m τ) (hτθ : τ ≤ 2 * θ) (hθ1 : θ ≤ 1)
    (hb0 : 0 ≤ b₀) (hb0' : b₀ ≤ √(lamC d)) (hb0'' : √(lamC d) - b₀ ≤ τ)
    (p : (t : ℕ) → Word d t → ℝ)
    (hpred : ∀ t ≤ Fintype.card V + 1, ∃ α : Pat V d t → ℝ, OrderLE h α ∧
      l1 α ≤ Acoef d (Fintype.card V) h ∧ ∀ w, p t w = linCyl P s α w)
    (hpass : ∀ t < Fintype.card V + 1, LevelPass P s l m τ
      (zetaPar τ (Rpar d (Fintype.card V) l)) b₀ θ t (p t) (p (t + 1))) :
    (∀ t ≤ Fintype.card V + 1, l2 (Hist.mu P s t) (fun w => p t w - Hist.Y P s t w)
      ≤ ((Fintype.card V + 1 - t : ℕ) : ℝ) * θ) ∧
    ∀ w₀ : Word d 0, |p 0 w₀ - hcAngle G (lamC d) s.S s.x| ≤ (Fintype.card V + 1) * θ :=
  accept_accuracy_paper P s hd hs hhl (checkBound_sub hd hm) hm.tau_pos.le hτθ hθ1 hb0 hb0' hb0''
    p hpred hpass

/-! ### The rational acceptance tests and parameters (executed by the algorithm) -/

/-- The bound `(θ − 2(d+1)τ)/(10(d+1)J²) − τ` on `σ` isolated from (3.11), `J = 2m + 1`. -/
def sigmaLimQ (d m : ℕ) (τ θ : ℚ) : ℚ :=
  (θ - 2 * (d + 1) * τ) / (10 * (d + 1) * (2 * m + 1) ^ 2) - τ

/-- **The test (3.11) on the computed `σ²`**: "Isolate `σ`, reject a negative upper bound and
otherwise square both sides." -/
def acceptQ (d m : ℕ) (τ θ σsq : ℚ) : Bool :=
  decide (0 ≤ sigmaLimQ d m τ θ) && decide (σsq ≤ sigmaLimQ d m τ θ ^ 2)

/-- The exact-sample test `‖Ŷ_t − r_t‖_{ν_t} + τ ≤ θ`, on the computed squared loss. -/
def exactAcceptQ (τ θ loss : ℚ) : Bool := decide (τ ≤ θ) && decide (loss ≤ (θ - τ) ^ 2)

lemma acceptQ_iff (d m : ℕ) (τ θ σsq : ℚ) (hσ : 0 ≤ σsq) :
    acceptQ d m τ θ σsq = true ↔
      2 * (d + 1) * (τ : ℝ) + 10 * (d + 1) * (2 * m + 1) ^ 2 * (√(σsq : ℝ) + τ) ≤ θ := by
  have hK : (0 : ℝ) < 10 * (d + 1) * (2 * m + 1) ^ 2 := by positivity
  have hKq : (0 : ℚ) < 10 * (d + 1) * (2 * m + 1) ^ 2 := by positivity
  set L : ℝ := ((θ : ℝ) - 2 * (d + 1) * τ) / (10 * (d + 1) * (2 * m + 1) ^ 2) - τ with hL
  have hLc : ((sigmaLimQ d m τ θ : ℚ) : ℝ) = L := by simp [sigmaLimQ, hL]
  have hσr : (0 : ℝ) ≤ σsq := by exact_mod_cast hσ
  -- the real inequality is `√σsq ≤ L`
  have hiff : 2 * (d + 1) * (τ : ℝ) + 10 * (d + 1) * (2 * m + 1) ^ 2 * (√(σsq : ℝ) + τ) ≤ θ
      ↔ √(σsq : ℝ) ≤ L := by
    rw [hL, le_sub_iff_add_le, le_div_iff₀ hK]
    constructor <;> intro h <;> linarith
  rw [hiff]
  simp only [acceptQ, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨h0, h1⟩
    have h0' : (0 : ℝ) ≤ L := by rw [← hLc]; exact_mod_cast h0
    have h1' : (σsq : ℝ) ≤ L ^ 2 := by rw [← hLc]; exact_mod_cast h1
    calc √(σsq : ℝ) ≤ √(L ^ 2) := sqrt_le_sqrt h1'
      _ = L := sqrt_sq h0'
  · intro h
    have h0' : (0 : ℝ) ≤ L := (sqrt_nonneg _).trans h
    have h1' : (σsq : ℝ) ≤ L ^ 2 := by
      have := pow_le_pow_left₀ (sqrt_nonneg _) h 2
      rwa [sq_sqrt hσr] at this
    constructor
    · have : ((0 : ℚ) : ℝ) ≤ ((sigmaLimQ d m τ θ : ℚ) : ℝ) := by rw [hLc]; simpa using h0'
      exact_mod_cast this
    · have : ((σsq : ℚ) : ℝ) ≤ ((sigmaLimQ d m τ θ ^ 2 : ℚ) : ℝ) := by push_cast; rw [hLc]; exact h1'
      exact_mod_cast this

lemma exactAcceptQ_iff (τ θ loss : ℚ) (hl : 0 ≤ loss) :
    exactAcceptQ τ θ loss = true ↔ √(loss : ℝ) + τ ≤ θ := by
  have hlr : (0 : ℝ) ≤ loss := by exact_mod_cast hl
  simp only [exactAcceptQ, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨h0, h1⟩
    have h0r : (τ : ℝ) ≤ θ := by exact_mod_cast h0
    have h0' : (0 : ℝ) ≤ (θ : ℝ) - τ := by linarith
    have h1' : (loss : ℝ) ≤ ((θ : ℝ) - τ) ^ 2 := by exact_mod_cast h1
    have := sqrt_le_sqrt h1'
    rw [sqrt_sq h0'] at this
    linarith
  · intro h
    have h0' : (τ : ℝ) ≤ θ := by linarith [sqrt_nonneg (loss : ℝ)]
    refine ⟨by exact_mod_cast h0', ?_⟩
    have h2 : √(loss : ℝ) ≤ (θ : ℝ) - τ := by linarith
    have := pow_le_pow_left₀ (sqrt_nonneg _) h2 2
    rw [sq_sqrt hlr] at this
    exact_mod_cast this

/-- A full check accepted by the rational test `acceptQ` on a computed `σ² ≥` the objective
(3.10) is a passing level. -/
theorem LevelPass.full_of_acceptQ {l m : ℕ} {τ θ : ℚ} {ζ b₀ : ℝ} {t : ℕ} {p : Word d t → ℝ}
    {pn : Word d (t + 1) → ℝ} (ν : Word d t → ℝ) (c : AuxCoef V d t) (σsq : ℚ)
    (hν : ∀ w, 0 ≤ ν w) (hM : MomentMatch P s t l (Hist.mu P s t) ν ζ)
    (hc : ∀ i j, OrderLE l (c i j)) (hσ : 0 ≤ σsq)
    (hobj : checkObj P s (2 * m + 1) l b₀ p pn ν c ≤ σsq)
    (hacc : acceptQ d m τ θ σsq = true) : LevelPass P s l m τ ζ b₀ θ t p pn := by
  have hσr : (0 : ℝ) ≤ σsq := by exact_mod_cast hσ
  refine LevelPass.full ν c √(σsq : ℝ) hν hM hc (sqrt_nonneg _) ?_
    ((acceptQ_iff d m τ θ σsq hσ).mp hacc)
  rwa [sq_sqrt hσr]

/-- An exact sample (`ν = µ_t`) accepted by `exactAcceptQ` on the computed squared loss
`∑_w ν(w) (Ŷ(w) − r(w))²` is a passing level. -/
theorem LevelPass.exact_of_exactAcceptQ {l m : ℕ} {τ θ : ℚ} {ζ b₀ : ℝ} {t : ℕ}
    {p : Word d t → ℝ} {pn : Word d (t + 1) → ℝ} (ν r : Word d t → ℝ) (loss : ℚ)
    (hν : ∀ w, ν w = Hist.mu P s t w)
    (hr : ∀ w, ν w ≠ 0 → |r w - angF (lamC d) (fun i => Hist.pull P s i pn w)| ≤ τ)
    (hl : 0 ≤ loss) (hloss : ∑ w, ν w * (p w - r w) ^ 2 = loss)
    (hacc : exactAcceptQ τ θ loss = true) : LevelPass P s l m τ ζ b₀ θ t p pn := by
  refine LevelPass.exact ν r hν hr ?_
  have e : l2 ν (fun w => p w - r w) = √(loss : ℝ) := by unfold l2; rw [hloss]
  rw [e]
  exact (exactAcceptQ_iff τ θ loss hl).mp hacc

/-- `A_j` over `ℚ`. -/
def AcoefQ (d n j : ℕ) : ℚ := 3 * 2 ^ j * (((d + 1) * (n + 2)) ^ (2 * j + 2) : ℕ)

/-- `R = 4(1 + A_l)²` over `ℚ`. -/
def RparQ (d n l : ℕ) : ℚ := 4 * (1 + AcoefQ d n l) ^ 2

/-- `ζ = (τ/R)²` over `ℚ`. -/
def zetaParQ (τ R : ℚ) : ℚ := (τ / R) ^ 2

/-- `τ = θ²/(h+1)` over `ℚ`. -/
def tauParQ (θ : ℚ) (h : ℕ) : ℚ := θ ^ 2 / (h + 1)

lemma AcoefQ_cast (d n j : ℕ) : ((AcoefQ d n j : ℚ) : ℝ) = Acoef d n j := by
  simp [AcoefQ, Acoef]

lemma RparQ_cast (d n l : ℕ) : ((RparQ d n l : ℚ) : ℝ) = Rpar d n l := by
  simp [RparQ, Rpar, AcoefQ_cast]

lemma zetaParQ_cast (τ R : ℚ) : ((zetaParQ τ R : ℚ) : ℝ) = zetaPar τ R := by
  simp [zetaParQ, zetaPar]

lemma tauParQ_cast (θ : ℚ) (h : ℕ) : ((tauParQ θ h : ℚ) : ℝ) = (θ : ℝ) ^ 2 / (h + 1) := by
  simp [tauParQ]

end CriticalCounting.Walks.HardCore
