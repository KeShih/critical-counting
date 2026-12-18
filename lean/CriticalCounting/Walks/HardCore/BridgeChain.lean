import CriticalCounting.Walks.HardCore.BridgeFit

/-!
# Walks/HardCore/BridgeChain: the computed directed query is the analysis query

Paper: *Critical Ising and hard-core counting by compressing walks* (December 2026), §3.1 and §3.3:

> Given finite positive samples `ν_t` of live histories of total mass at most one, fit the angles
> backwards from `Ŷ_H = 0`. …
> At each level of every directed query take `p = Ŷ_t` and let `q_i` be the pulls of `Ŷ_{t+1}`. …
> Accept the trial if at every check `2(d+1)τ + 10(d+1)J²(σ + τ) ≤ θ`. (3.11)
> **Two shortcuts.** If no prefix law was changed in constructing `ν_t`, then `ν_t = µ_t`. In that
> case one may replace (3.11) by `‖Ŷ_t − r_t‖_{2,ν_t} + τ ≤ θ`. … On any empty sample … Predict
> zero and skip the check.

## Results

* `objQ_le_checkObj` (deliverable 1(b), final form): the computed `σ² = objQ(β)` is at most (3.10)
  at every auxiliary choice of order `≤ l`, i.e. it is the exact minimum (it is attained at
  `auxKer β`, `objQ_cast`).
* `fitStep`, `chain`: the backward chain of fits ignoring the checks; `levelStep_some`: an
  accepted level returns the fit; **`queryGo_eq_chain`**: if every level of the chain is accepted,
  the computed query (`queryGo`) is the chain.
* `predAt`, `cpAt`, `nuAt`, `respAt`: the chain's predictors, their coefficient vectors, the
  samples `ν_t = wfun (sample …)` and the rounded responses `r_t`.
* **`chain_exactFits`** (deliverables 1(a), 1(c), 1(d)): HC-complete's `ExactFits` holds for the
  chain at `τ = pp.τ` and any `ζ > 0` with `M ≥ (H+2)² J₀/ζ²` (HC-sample's `sample_spec`: moment
  matching, positivity, mass `≤ 1`; HC-check's `abs_evalF_sub_angF_le`: `|r − F(pulls)| ≤ τ`;
  `fitOn_isRidgeMin`; `Ŷ_H = 0`).
* `FullCheckAt`, `ExactCheckAt`: the two clauses of HC-complete's `LevelChecksPass` at one level,
  in the trial's rational `τ, θ`; **`levelStep_isSome`**: if they hold, HC-alg's level accepts
  (empty sample: always; exact sample: `exactAcceptQ` via `exactAcceptQ_iff`; otherwise `acceptQ`
  via `acceptQ_iff` and `objQ_le_checkObj` with `σ = √objQ`); **`queryGo_isSome_of_checks`**.

## Deviations

* The levels are indexed by depth `t < H` with `H = pp.H`; `predAt t = chain (H − t) t`.
* Requires `PortInj P`, `2 ≤ d` (for `evalF`'s accuracy) and the sample-size condition on `M`.
-/

set_option linter.unusedSectionVars false

namespace CriticalCounting.Walks.HardCore.Alg

open Finset CriticalCounting Matrix

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} (P : PortNumbering G d) (st : HState V d)

/-! ### Values of the computed fit at the sample points -/

lemma predVal_fitOn_pt (pp : Par) {t : ℕ} (out : List (Word d t × ℚ)) (h0 : out.isEmpty = false)
    (pn : Pred d (t + 1)) (k : Fin out.length) :
    predVal P st pp.h (fitOn P st pp out pn) out[k].1 = fitVals P st pp out pn k := by
  have hf : fitOn P st pp out pn = List.ofFn fun k : Fin out.length =>
      (out[k].1, fitCoef P st pp out pn k) := by simp [fitOn, h0]
  rw [hf, predVal_ofFn]
  unfold fitVals kerMat
  exact sum_congr rfl fun k' _ => mul_comm _ _

/-- The computed `σ²` is at most the objective (3.10) at every auxiliary choice of order `≤ l`
(it is the exact minimum). -/
theorem objQ_le_checkObj (hP : PortInj P) (J l : ℕ) (hJ : 0 < J) (b0 : ℚ) {t : ℕ}
    (out : List (Word d t × ℚ)) (hpos : ∀ p ∈ out, 0 < p.2)
    (x : Fin out.length → Fin (d + 1) → ℚ) (pR : Word d t → ℝ) (pnR : Word d (t + 1) → ℝ)
    (hx : ∀ k i, (x k i : ℝ) = xVec P st pR pnR i out[k].1)
    (c' : AuxCoef V d t) (hc' : ∀ i j, OrderLE l (c' i j)) :
    ((objQ J l b0 (fun k => out[k].2) (kerMat P st l fun k => out[k].1) x
        (betaOf J (checkSolV J l b0 (fun k => out[k].2)
          (kerMat P st l fun k : Fin out.length => out[k].1) x)) : ℚ) : ℝ)
      ≤ checkObj P st J l (b0 : ℝ) pR pnR (Sample.wfun out) c' := by
  have hν : ∀ w, 0 ≤ Sample.wfun out w := by
    intro w
    unfold Sample.wfun
    refine List.sum_nonneg fun y hy => ?_
    simp only [List.mem_map, List.mem_filter] at hy
    obtain ⟨q, ⟨hq, -⟩, rfl⟩ := hy
    exact_mod_cast (hpos q hq).le
  rw [objQ_cast P st J l b0 out (kerMat P st l fun k : Fin out.length => out[k].1)
    (fun k k' => kerMat_cast P st hP l (fun k : Fin out.length => out[k].1) k k') x pR pnR hx _ hν]
  exact checkObj_auxKer_le P st J l b0 out x pR pnR hx hP hJ hpos c' hc'

/-! ### The unchecked chain of fits -/

/-- The fit of one level on HC-sample's sample (no check). -/
def fitStep (pp : Par) (t : ℕ) (pn : Pred d (t + 1)) : Pred d t :=
  fitOn P st pp (Sample.sample P st t pp.l pp.H pp.M).1 pn

/-- The backward chain of fits from `Ŷ_H = 0`, ignoring the checks. -/
def chain (pp : Par) : (k t : ℕ) → Pred d t
  | 0, _ => []
  | k + 1, t => fitStep P st pp t (chain pp k (t + 1))

lemma levelStep_eq (pp : Par) (t : ℕ) (pn : Pred d (t + 1)) :
    levelStep P st pp t pn = levelOn P st pp (Sample.sample P st t pp.l pp.H pp.M).1
      (Sample.sample P st t pp.l pp.H pp.M).2 pn := rfl

lemma levelStep_some (pp : Par) (t : ℕ) (pn : Pred d (t + 1)) {pr : Pred d t}
    (h : levelStep P st pp t pn = some pr) : pr = fitStep P st pp t pn := by
  rw [levelStep_eq, levelOn_eq] at h
  unfold fitStep
  split_ifs at h with h0 h1
  · cases h
    simp [fitOn, h0]
  · cases h; rfl

/-- **The computed query is the chain of fits** when every level of the chain passes. -/
theorem queryGo_eq_chain (pp : Par)
    (hpass : ∀ t < pp.H, (levelStep P st pp t (chain P st pp (pp.H - (t + 1)) (t + 1))).isSome) :
    ∀ k t, t + k = pp.H → queryGo P st pp k t = some (chain P st pp k t) := by
  intro k
  induction k with
  | zero => intro t _; rfl
  | succ k ih =>
    intro t htk
    rw [queryGo_succ, ih (t + 1) (by omega), Option.bind_some]
    have hk : k = pp.H - (t + 1) := by omega
    have hs := hpass t (by omega)
    rw [← hk] at hs
    obtain ⟨pr, hpr⟩ := Option.isSome_iff_exists.mp hs
    rw [hpr, levelStep_some P st pp t _ hpr]
    rfl

/-! ### The analysis objects of the chain -/

/-- The predictor of the chain at depth `t` (`Ŷ_t`). -/
def predAt (pp : Par) (t : ℕ) : Pred d t := chain P st pp (pp.H - t) t

/-- The coefficient vector of `Ŷ_t`. -/
noncomputable def cpAt (pp : Par) (t : ℕ) : Pat V d t → ℝ := cpOf P st pp.h (predAt P st pp t)

/-- The sample `ν_t` (weight function). -/
noncomputable def nuAt (pp : Par) (t : ℕ) : Word d t → ℝ :=
  Sample.wfun (Sample.sample P st t pp.l pp.H pp.M).1

/-- The rounded responses `r_t`. -/
noncomputable def respAt (pp : Par) (t : ℕ) (w : Word d t) : ℝ :=
  (respQ P st pp (predAt P st pp (t + 1)) w : ℝ)

lemma predAt_succ (pp : Par) {t : ℕ} (ht : t < pp.H) :
    predAt P st pp t = fitStep P st pp t (predAt P st pp (t + 1)) := by
  unfold predAt
  rw [show pp.H - t = (pp.H - (t + 1)) + 1 by omega]
  rfl

lemma predAt_H (pp : Par) : predAt P st pp pp.H = [] := by
  unfold predAt; rw [Nat.sub_self]; rfl

/-- **`ExactFits` holds for the chain** (deliverables 1(a), 1(c), 1(d)): HC-sample's samples are
nonnegative of mass `≤ 1` and match the moments at the `ζ` of the sample size condition, the
responses `evalF` are within `τ` of `F`, the fits are exact ridge minimisers, and `Ŷ_H = 0`. -/
theorem chain_exactFits (hP : PortInj P) (hd : 2 ≤ d) (pp : Par) (hτ : 0 < pp.τ) {ζ : ℝ}
    (hζ : 0 < ζ)
    (hM : ((pp.H : ℝ) + 2) ^ 2 * (Sample.J0 d (4 * pp.l) pp.H : ℝ) / ζ ^ 2 ≤ pp.M) :
    ExactFits P st pp.h pp.l (pp.τ : ℝ) ζ pp.H (cpAt P st pp) (nuAt P st pp) (respAt P st pp) := by
  have hspec : ∀ t < pp.H, _ := fun t (ht : t < pp.H) =>
    Sample.sample_spec P hP (by omega) st (t := t) (l := pp.l) ht.le hζ hM
  refine ⟨fun t ht w => (hspec t ht).2.2.1 w, fun t ht => (hspec t ht).2.2.2.2.1,
    fun t ht => (hspec t ht).1, fun t ht w _ => ?_, fun t ht => ?_, ?_, ?_⟩
  · -- responses
    unfold respAt cpAt
    rw [linCyl_cpOf_fun P st hP]
    have := Arith.abs_evalF_sub_angF_le hd hτ
      (fun i => pullQ P st pp.h (predAt P st pp (t + 1)) w i)
    simp only [pullQ_cast P st hP] at this
    exact this
  · -- ridge
    unfold cpAt nuAt respAt
    rw [predAt_succ P st pp ht]
    exact fitOn_isRidgeMin P st hP pp _ (fun p hp => ((hspec t ht).2.1 p hp).1) _
  · unfold cpAt; exact orderLE_cpOf P st _ _
  · unfold cpAt
    rw [predAt_H, cpOf_nil]
    simp only [l1, Pi.zero_apply, abs_zero, sum_const_zero]
    linarith [three_le_Acoef d (Fintype.card V) pp.h]

/-! ### Every level of the chain passes when the analysis checks hold -/

/-- The (3.11) clause of `LevelChecksPass` at one level, in the trial's own `τ, θ` (real casts). -/
def FullCheckAt (pp : Par) (t : ℕ) : Prop :=
  ∀ σ : ℝ, 0 ≤ σ →
    (∀ c' : AuxCoef V d t, (∀ i j, OrderLE pp.l (c' i j)) →
      σ ^ 2 ≤ checkObj P st (2 * pp.m + 1) pp.l (pp.b0 : ℝ) (linCyl P st (cpAt P st pp t))
        (linCyl P st (cpAt P st pp (t + 1))) (nuAt P st pp t) c') →
    2 * (d + 1) * (pp.τ : ℝ) + 10 * (d + 1) * (2 * pp.m + 1) ^ 2 * (σ + pp.τ) ≤ pp.θ

/-- The exact-sample clause of `LevelChecksPass` at one level. -/
def ExactCheckAt (pp : Par) (t : ℕ) : Prop :=
  (∀ w, nuAt P st pp t w = Hist.mu P st t w) →
    l2 (nuAt P st pp t) (fun w => linCyl P st (cpAt P st pp t) w - respAt P st pp t w)
      + pp.τ ≤ pp.θ

/-- **One level of the chain is accepted** when the analysis-level checks hold there. -/
theorem levelStep_isSome (hP : PortInj P) (hd : 2 ≤ d) (pp : Par) {ζ : ℝ} (hζ : 0 < ζ)
    (hM : ((pp.H : ℝ) + 2) ^ 2 * (Sample.J0 d (4 * pp.l) pp.H : ℝ) / ζ ^ 2 ≤ pp.M)
    {t : ℕ} (ht : t < pp.H) (hfull : FullCheckAt P st pp t) (hexact : ExactCheckAt P st pp t) :
    (levelStep P st pp t (predAt P st pp (t + 1))).isSome := by
  have hspec := Sample.sample_spec P hP (by omega) st (t := t) (l := pp.l) ht.le hζ hM
  obtain ⟨-, hpos, hν0, -, -, hexs, -, -⟩ := hspec
  set out := (Sample.sample P st t pp.l pp.H pp.M).1 with hout
  set flag := (Sample.sample P st t pp.l pp.H pp.M).2 with hflag
  set pn := predAt P st pp (t + 1) with hpn
  have hposW : ∀ p ∈ out, 0 < p.2 := fun p hp => (hpos p hp).1
  rw [levelStep_eq, levelOn_eq]
  by_cases h0 : out.isEmpty = true
  · simp [← hout, h0]
  suffices htest : levelTest P st pp out flag pn = true by
    simp [← hout, ← hflag, h0, htest]
  have h0' : out.isEmpty = false := by simpa using h0
  -- the predictions at the sample points
  have hcp : ∀ k : Fin out.length, linCyl P st (cpAt P st pp t) out[k].1
      = (fitVals P st pp out pn k : ℝ) := by
    intro k
    unfold cpAt
    rw [linCyl_cpOf P st hP, predAt_succ P st pp ht]
    unfold fitStep
    exact congrArg (fun q : ℚ => (q : ℝ)) (predVal_fitOn_pt P st pp out h0' pn k)
  have hcpn : linCyl P st (cpAt P st pp (t + 1)) = fun w => (predVal P st pp.h pn w : ℝ) :=
    linCyl_cpOf_fun P st hP _ _
  unfold levelTest
  cases hfl : flag
  · -- full check
    simp only [Bool.false_eq_true, if_false]
    set W : Fin out.length → ℚ := fun k => out[k].2 with hW
    set Kl := kerMat P st pp.l fun k : Fin out.length => out[k].1 with hKl
    set x := xOf (pullsAt P st pp out pn) (fitVals P st pp out pn) with hx
    have hx' : ∀ k i, (x k i : ℝ) = xVec P st (linCyl P st (cpAt P st pp t))
        (linCyl P st (cpAt P st pp (t + 1))) i out[k].1 := by
      intro k i
      simp only [hx, xOf, xVec, pullsAt]
      split_ifs with hi
      · rw [hcpn, pullQ_cast P st hP]
      · rw [hcp k]
    set σsq := objQ (2 * pp.m + 1) pp.l pp.b0 W Kl x
      (betaOf (2 * pp.m + 1) (checkSolV (2 * pp.m + 1) pp.l pp.b0 W Kl x)) with hσsq
    have hσ0 : 0 ≤ σsq := objQ_nonneg (J := 2 * pp.m + 1) pp.l pp.b0 W Kl x
      (fun k => (hposW _ (List.getElem_mem _)).le) (kerMat_psd P st hP pp.l _) _
    rw [acceptQ_iff d pp.m pp.τ pp.θ σsq hσ0]
    refine hfull _ (Real.sqrt_nonneg _) fun c' hc' => ?_
    rw [Real.sq_sqrt (by exact_mod_cast hσ0)]
    exact objQ_le_checkObj P st hP (2 * pp.m + 1) pp.l (by omega) pp.b0 out hposW x _ _ hx' c' hc'
  · -- exact-sample shortcut
    simp only [if_true]
    have hν : nuAt P st pp t = Hist.mu P st t := hexs hfl
    have hl := hexact (fun w => by rw [hν])
    have hloss0 : 0 ≤ lossQ (fun k => out[k].2) (fitVals P st pp out pn)
        (fun k => Arith.evalF d pp.τ (pullsAt P st pp out pn k)) := by
      unfold lossQ
      exact sum_nonneg fun k _ => mul_nonneg (hposW _ (List.getElem_mem _)).le (sq_nonneg _)
    rw [exactAcceptQ_iff _ _ _ hloss0]
    have e : l2 (nuAt P st pp t) (fun w => linCyl P st (cpAt P st pp t) w - respAt P st pp t w)
        = √((lossQ (fun k => out[k].2) (fitVals P st pp out pn)
          (fun k => Arith.evalF d pp.τ (pullsAt P st pp out pn k)) : ℚ) : ℝ) := by
      unfold l2 nuAt
      congr 1
      refine (sum_wfun_fin out (fun o =>
        (linCyl P st (cpAt P st pp t) o - respAt P st pp t o) ^ 2)).trans ?_
      unfold lossQ
      push_cast
      refine sum_congr rfl fun k _ => ?_
      rw [hcp k]
      rfl
    rw [← e]
    exact hl

/-- **A directed query is accepted** when the analysis-level checks hold at every level. -/
theorem queryGo_isSome_of_checks (hP : PortInj P) (hd : 2 ≤ d) (pp : Par) {ζ : ℝ} (hζ : 0 < ζ)
    (hM : ((pp.H : ℝ) + 2) ^ 2 * (Sample.J0 d (4 * pp.l) pp.H : ℝ) / ζ ^ 2 ≤ pp.M)
    (hchecks : ∀ t < pp.H, FullCheckAt P st pp t ∧ ExactCheckAt P st pp t) :
    (queryGo P st pp pp.H 0).isSome := by
  rw [queryGo_eq_chain P st pp (fun t ht => levelStep_isSome P st hP hd pp hζ hM ht
    (hchecks t ht).1 (hchecks t ht).2) pp.H 0 (by omega)]
  rfl

end CriticalCounting.Walks.HardCore.Alg
