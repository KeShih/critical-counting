import CriticalCounting.Walks.HardCore.AlgMain
import CriticalCounting.Walks.HardCore.CompleteWitness
import CriticalCounting.Walks.SolveFit
import CriticalCounting.Walks.HardCore.BridgeCheck

/-!
# Walks/HardCore/BridgeFit: the computed fit is the analysis fit (deliverable 1(a))

Paper: *Critical Ising and hard-core counting by compressing walks* (December 2026), §3.1:

> On each history of `ν_t` apply `F` to the pulls of `Ŷ_{t+1}` and round within `τ` to obtain
> `r_t`. Set `Ŷ_t = cᵀΦ_t`, `c = argmin_b {‖bᵀΦ_t − r_t‖²_{2,ν_t} + 2^{-2h}‖b‖²_2}`.         (3.4)
> … With `K` the matrix in (3.6) on the sample and `W` its positive diagonal weight matrix, solve
> `(K + 2^{-2h} W^{-1}) b = r_t`. Then `Ŷ_t(P) = ∑_{P'} b_{P'} B_h(m(P, P'))` by the normal
> equations. An empty sample gives zero.

## Results

* `respQ`, `fitCoef`, `fitOn`, `fitVals`, `pullsAt`, `levelTest`: HC-alg's level (`levelOn`) split
  into the fit (no check) and its test; **`levelOn_eq`**: `levelOn = if empty then some [] else
  if levelTest then some fitOn else none`.
* `cpOf`: the coefficient vector `∑_k b_k Φ_h(P_k)` of a predictor `[(P_k, b_k)]`;
  `linCyl_cpOf`: the predictor's values `predVal` are its cylinder combination; `cpOf_ofFn`,
  `cpOf_nil`, `orderLE_cpOf`.
* `ridgeObj_list`: the ridge objective of `Fit.lean` on a list sample is HC-complete's `ridgeW`
  on the sample's weight function.
* **`fitOn_isRidgeMin`** (deliverable 1(a)): the computed fit is an exact minimiser of (3.4)
  (`IsRidgeMin` of `CompleteRidge.lean`) on `ν = wfun out` with the rounded responses `respQ`, for
  any list with positive weights (the empty list gives the zero predictor, the minimiser on the
  zero sample).  Via HC-solve's `ridge_cyl` (`solve_posDef` + `ridgeMatrix_posDef`, `normal_eq`,
  `ridgeObj_le`) and `fitMat_eq_ridgeMatrix`.

## Deviations

* Requires `PortInj P` (computable `agreeC` = `agree`).
* Sample lists may contain repeated histories; the responses are a function of the history, so
  the list objective equals the weight-function objective (`ridgeObj_list`).
-/

set_option linter.unusedSectionVars false

namespace CriticalCounting.Walks.HardCore.Alg

open Finset CriticalCounting Matrix

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} (P : PortNumbering G d) (st : HState V d)

/-- The rounded response `r(w) = evalF(pulls of Ŷ_{t+1} at w)` as a function of the history. -/
def respQ (pp : Par) {t : ℕ} (pn : Pred d (t + 1)) (w : Word d t) : ℚ :=
  Arith.evalF d pp.τ (fun i => pullQ P st pp.h pn w i)

/-- The coefficients of the fit: the exact solution of `(K^h + 2^{-2h} W⁻¹) b = r`. -/
def fitCoef (pp : Par) {t : ℕ} (out : List (Word d t × ℚ)) (pn : Pred d (t + 1)) :
    Fin out.length → ℚ :=
  Solve.solve out.length (fitMat (kerMat P st pp.h fun k => out[k].1) (fun k => out[k].2) pp.h)
    (fun k => Arith.evalF d pp.τ (fun i => pullQ P st pp.h pn out[k].1 i))

/-- The predictor of one level without its check. -/
def fitOn (pp : Par) {t : ℕ} (out : List (Word d t × ℚ)) (pn : Pred d (t + 1)) : Pred d t :=
  if out.isEmpty then [] else
    List.ofFn fun k : Fin out.length => (out[k].1, fitCoef P st pp out pn k)

/-- The kernel predictions `p = K^h b` at the sample points. -/
def fitVals (pp : Par) {t : ℕ} (out : List (Word d t × ℚ)) (pn : Pred d (t + 1)) :
    Fin out.length → ℚ :=
  fun k => ∑ k', kerMat P st pp.h (fun k => out[k].1) k k' * fitCoef P st pp out pn k'

/-- The pulls `q_k` at the sample points. -/
def pullsAt (pp : Par) {t : ℕ} (out : List (Word d t × ℚ)) (pn : Pred d (t + 1)) :
    Fin out.length → Fin d → ℚ :=
  fun k i => pullQ P st pp.h pn out[k].1 i

/-- The acceptance test of one level on a nonempty sample (exact-sample shortcut if `flag`, else
the full check (3.11) on `σ² = objQ(β)`). -/
def levelTest (pp : Par) {t : ℕ} (out : List (Word d t × ℚ)) (flag : Bool)
    (pn : Pred d (t + 1)) : Bool :=
  if flag then
    exactAcceptQ pp.τ pp.θ (lossQ (fun k => out[k].2) (fitVals P st pp out pn)
      (fun k => Arith.evalF d pp.τ (pullsAt P st pp out pn k)))
  else
    acceptQ d pp.m pp.τ pp.θ (objQ (2 * pp.m + 1) pp.l pp.b0 (fun k => out[k].2)
      (kerMat P st pp.l fun k => out[k].1) (xOf (pullsAt P st pp out pn) (fitVals P st pp out pn))
      (betaOf (2 * pp.m + 1) (checkSolV (2 * pp.m + 1) pp.l pp.b0 (fun k => out[k].2)
        (kerMat P st pp.l fun k => out[k].1)
        (xOf (pullsAt P st pp out pn) (fitVals P st pp out pn)))))

/-- **`levelOn` is the fit followed by its test.** -/
theorem levelOn_eq (pp : Par) {t : ℕ} (out : List (Word d t × ℚ)) (flag : Bool)
    (pn : Pred d (t + 1)) :
    levelOn P st pp out flag pn =
      if out.isEmpty then some [] else
        if levelTest P st pp out flag pn then some (fitOn P st pp out pn) else none := by
  unfold levelOn levelTest fitOn fitVals pullsAt fitCoef
  simp only [tab1_get, tab2_get, solveV_get]
  by_cases h0 : out.isEmpty = true
  · simp only [h0, if_true]
  · simp only [h0]
    cases flag <;> rfl

/-! ### Coefficient vectors of predictors -/

/-- The coefficient vector of a predictor `[(P_k, b_k)]`: `c = ∑_k b_k Φ_h(P_k)` on the cylinders of
order `≤ h` (zero above). -/
noncomputable def cpOf (h : ℕ) {t : ℕ} (pr : Pred d t) : Pat V d t → ℝ :=
  fun c => if order c ≤ h then (pr.map fun q => (q.2 : ℝ) * cyl P st c q.1).sum else 0

lemma orderLE_cpOf (h : ℕ) {t : ℕ} (pr : Pred d t) : OrderLE h (cpOf P st h pr) := by
  intro c hc; simp [cpOf, not_le.mpr hc]

lemma cpOf_eq (h : ℕ) {t : ℕ} (pr : Pred d t) :
    cpOf P st h pr = coefPat (coefOf (cylFeat P st t h) (fun k : Fin pr.length => pr[k].1)
      (fun k => (pr[k].2 : ℝ))) := by
  funext c
  unfold cpOf coefPat coefOf cylFeat
  split_ifs with hc
  · rw [← Fin.sum_univ_fun_getElem]; rfl
  · rfl

lemma cpOf_ofFn (h : ℕ) {t N : ℕ} (pts : Fin N → Word d t) (b : Fin N → ℚ) :
    cpOf P st h (List.ofFn fun k => (pts k, b k))
      = coefPat (coefOf (cylFeat P st t h) pts (fun k => (b k : ℝ))) := by
  funext c
  unfold cpOf coefPat coefOf cylFeat
  rw [List.map_ofFn, List.sum_ofFn]
  split_ifs <;> rfl

lemma cpOf_nil (h : ℕ) {t : ℕ} : cpOf P st h ([] : Pred d t) = 0 := by
  funext c; simp [cpOf]

/-- The predictor's values are the cylinder combination of its coefficient vector. -/
lemma linCyl_cpOf (hP : PortInj P) (h : ℕ) {t : ℕ} (pr : Pred d t) (w : Word d t) :
    linCyl P st (cpOf P st h pr) w = (predVal P st h pr w : ℝ) := by
  rw [cpOf_eq, (predict_eq P st _ _ w).1]
  unfold predVal
  rw [← Fin.sum_univ_fun_getElem]
  push_cast
  simp_rw [Sample.agreeC_eq P hP]
  rfl

lemma linCyl_cpOf_fun (hP : PortInj P) (h : ℕ) {t : ℕ} (pr : Pred d t) :
    linCyl P st (cpOf P st h pr) = fun w => (predVal P st h pr w : ℝ) :=
  funext fun w => linCyl_cpOf P st hP h pr w

/-! ### (a) The fit is an exact ridge minimiser -/

lemma fitMat_eq_ridgeMatrix (hP : PortInj P) (h : ℕ) {t N : ℕ} (pts : Fin N → Word d t)
    (W : Fin N → ℚ) :
    fitMat (kerMat P st h pts) W h = Solve.ridgeMatrix
      (fun i j => (Bker h #(agree P st (pts i) (pts j)) : ℚ)) W ((2 : ℚ)⁻¹ ^ (2 * h)) := by
  funext k k'
  simp [fitMat, Solve.ridgeMatrix, kerMat, Sample.agreeC_eq P hP]

/-- The ridge objective on a list sample, with responses a function of the history, is `ridgeW`
of the sample's weight function. -/
lemma ridgeObj_list {t h : ℕ} (out : List (Word d t × ℚ)) (r : Word d t → ℝ)
    (c : {c : Pat V d t // order c ≤ h} → ℝ) :
    ridgeObj (cylFeat P st t h) (fun k : Fin out.length => out[k].1) (fun k => (out[k].2 : ℝ))
        (fun k => r out[k].1) ((2 : ℝ)⁻¹ ^ (2 * h)) c
      = ridgeW P st h (Sample.wfun out) r (coefPat c) := by
  unfold ridgeObj ridgeW
  congr 1
  · rw [sum_wfun_fin]
    refine sum_congr rfl fun k _ => ?_
    rw [fitted_cylFeat]
  · rw [show ∑ j, c j ^ 2 = l2sq c from rfl, ← l2sq_coefPat]

/-- **(a) The computed fit is an exact minimiser of (3.4)** on the sample `ν = wfun out` with the
rounded responses `r = respQ` (any list with positive weights; the empty list gives the zero
predictor, which is the minimiser on the zero sample). -/
theorem fitOn_isRidgeMin (hP : PortInj P) (pp : Par) {t : ℕ} (out : List (Word d t × ℚ))
    (hpos : ∀ p ∈ out, 0 < p.2) (pn : Pred d (t + 1)) :
    IsRidgeMin P st pp.h (Sample.wfun out) (fun w => (respQ P st pp pn w : ℝ))
      (cpOf P st pp.h (fitOn P st pp out pn)) := by
  refine ⟨orderLE_cpOf P st _ _, fun c' hc' => ?_⟩
  have hc'e : c' = coefPat (fun q : {c : Pat V d t // order c ≤ pp.h} => c' q.1) := by
    funext p
    unfold coefPat
    split_ifs with hp
    · rfl
    · exact hc' p (not_le.mp hp)
  by_cases h0 : out.isEmpty = true
  · have hnil : out = [] := List.isEmpty_iff.mp h0
    subst hnil
    have hf : fitOn P st pp ([] : List (Word d t × ℚ)) pn = [] := by simp [fitOn]
    rw [hf, cpOf_nil]
    have hw : Sample.wfun ([] : List (Word d t × ℚ)) = fun _ => 0 := by
      funext w; simp [Sample.wfun]
    unfold ridgeW
    rw [hw]
    simp only [zero_mul, sum_const_zero, zero_add]
    have : l2sq (0 : Pat V d t → ℝ) = 0 := by simp [l2sq]
    rw [this, mul_zero]
    exact mul_nonneg (by positivity) (l2sq_nonneg _)
  · have hf : fitOn P st pp out pn = List.ofFn fun k : Fin out.length =>
        (out[k].1, fitCoef P st pp out pn k) := by simp [fitOn, h0]
    rw [hf, cpOf_ofFn]
    set pts : Fin out.length → Word d t := fun k => out[k].1
    set W : Fin out.length → ℚ := fun k => out[k].2
    have hW : ∀ k, 0 < W k := fun k => hpos _ (List.getElem_mem _)
    have hb : fitCoef P st pp out pn = Solve.solve out.length (Solve.ridgeMatrix
        (fun i j => (Bker pp.h #(agree P st (pts i) (pts j)) : ℚ)) W ((2 : ℚ)⁻¹ ^ (2 * pp.h)))
        (fun k => respQ P st pp pn (pts k)) := by
      unfold fitCoef
      rw [fitMat_eq_ridgeMatrix P st hP]
      rfl
    have hmin := (Solve.ridge_cyl P st (h := pp.h) pts W hW (fun k => respQ P st pp pn (pts k))).2.1
      (fun q => c' q.1)
    rw [← hb] at hmin
    have e1 := ridgeObj_list P st out (fun w => (respQ P st pp pn w : ℝ))
      (coefOf (cylFeat P st t pp.h) pts fun k => (fitCoef P st pp out pn k : ℝ))
    have e2 := ridgeObj_list P st out (fun w => (respQ P st pp pn w : ℝ))
      (fun q : {c : Pat V d t // order c ≤ pp.h} => c' q.1)
    rw [← hc'e] at e2
    have hW' : (fun k : Fin out.length => ((W k : ℚ) : ℝ)) = fun k => (out[k].2 : ℝ) := rfl
    rw [← e1, ← e2]
    exact hmin

end CriticalCounting.Walks.HardCore.Alg
