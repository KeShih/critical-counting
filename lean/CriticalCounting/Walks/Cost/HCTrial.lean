import CriticalCounting.Walks.Cost.HCArithTop
import CriticalCounting.Walks.HardCore.AlgMain

/-!
# Walks/Cost/HCTrial: the cost of one trial, given the cost of one level step

Paper: *Critical Ising and hard-core counting by compressing walks* (December 2026), §3.3:

> Put `θ = ε/(16Δ(n+2)²)`. Try `l = 1, 2, 4, …`, and for each `l` try `1 ≤ h ≤ l`. … For each
> trial construct the samples and fit as in Section 3.1. At each level of every directed query …
> Accept the trial if at every check (3.11). … Project the resulting angle estimates onto
> `[0, 2]`. Compute the top ratio within `θ`, project it onto `[1, 1+λ]` and multiply the ratios
> exactly.

Monadic mirrors of the outer layers of one trial of `Walks/HardCore/AlgTrial.lean`, with value
theorems, **parameterized by a monadic mirror `lvM` of the level step `Alg.levelStep`** (the fit,
the check and their solves; see "The level step itself" below):
`queryGoM` (`= Alg.queryGo`), `predValM` (`= Alg.predVal`), `queryRootM` (`= Alg.queryRoot`),
`projAngleM` (`= projAngle`), `portAngleM` (`= Alg.portAngle`), `optVecM` (`= Alg.optVec`),
`stepRatioM` (`= Alg.stepRatio`), **`trialProdM` (`= Alg.trialProd`)**.

## The level-step interface (`LevelSpec`)

The invariant `PredInv Dg Bg Np pr`: the predictor `pr` has at most `Np` points, and **some**
`0 < D ≤ Dg` is a common denominator of its coefficients, all of absolute value `≤ Bg`
(`∀ q ∈ pr, OnGrid D Bg q.2`).  The denominator `D` is existential *per predictor*; it is not a
single grid shared by all predictors.

`LevelSpec P lvM pp TL Dg Bg Np` says: (value) `lvM` mirrors `Alg.levelStep`; (time) every level
`t < pp.H` **whose input predictor satisfies the invariant** costs at most `TL`; (output) every
level `t < pp.H` maps an input predictor satisfying the invariant to an output predictor
satisfying it; and `0 < Dg` (so that the empty start predictor satisfies the invariant).  The
input restriction is necessary: `Alg.levelOn` evaluates the input predictor `pn` (a sum over all
of `pn`) at every sample point with a live child, and the responses `evalF` cost more for larger
pulls, so an honest mirror's time grows with `|pn|` and with the sizes of its coefficients; no
`TL` bounds it for arbitrary `pn`.  The output part is what makes the invariant propagate
(`queryGo_inv`): the output predictor of `Alg.levelOn` is `List.ofFn (pts k, b k)`, with `b` the
solution of **one** fit system, whose right-hand side consists of responses rounded anew
(`sizeQ (evalFQ …) ≤ 2 sizeQ τ + 17`, independent of `pn`).  By Cramer's rule the coefficients of
one solve share a denominator `|D| ≤ minorBound` (HC-solve's `LevelOf.den_solve` in
`SolveBits`).  This bound depends only on the sizes of the system, not on `pn`, so it can serve
as `Dg`.  Different solves (different states `st` and levels `t`) have different denominators.
A single grid shared by all `2^n n (d+1)` states would have to be a common multiple of all of
them.  The generic bounds on the bit length of such a multiple (at most the number of states
times the per-solve bit length `b`, or `O(2^b)`) are not quasipolynomial, and no better bound is
known; hence the existential `D`.  (An earlier version of this file
used one fixed grid `OnGrid Dg Bg`; an adversarial referee showed with `#eval` on small graphs
that the per-state denominators differ.)  Only levels `t < pp.H` are constrained, since
`Alg.queryGo` runs only those.

## Main result (in `HCTrialTime.lean`)

* **`HCTrialTime.trialProdM_time_le`**: assume `LevelSpec P lvM pp TL Dg Bg Np`, `2 ≤ d` and
  `sizeQ pp.θ ≤ Sθ`.  Then for every deletion list `l` with `l.length ≤ N`,
  `(trialProdM P lvM pp l S).time ≤ l.length · tDel V d pp.H pp.h TL Dg Bg Np Sθ N`, where
  `tDel = tStepR + g + (SR + N SR + 3)²`.  Here `tStepR` is the explicit cost of one deletion step:
  `d + 1` port angles, each a directed root (`(2d+6) g`), `H` level steps (`H · TL`), the root
  prediction (`Np` kernel entries at depth `0` and a grid sum) and the projection; then the vector
  check and the top ratio (`tLam d + tTop (d+1) (d+1) Sy Sθ (SL d)`).  The other terms of `tDel`
  are the erasure (`g`) and one exact multiplication of the running product.  All top ratios have
  size `≤ SR = 2 SL d + 4 Sθ + 37`, so a product of at most `N` of them has size `≤ N SR + 2`.

This file contains the mirrors, their value theorems, the invariant propagation `queryGo_inv`,
`queryGoM_time_le` and the root-prediction bound `predValM_root_time_le`.

## The level step itself (lane HC-cost, `HCLevel*.lean`)

The mirror of `Alg.levelStep` is `lvlStepM` (`HCLevelDefs.lean`), and `lvlSpec`
(`HCLevelSpec.lean`) proves `LevelSpec P (lvlStepM P) pp (TLv V d pp) (DgV V d pp) (DgV V d pp)
(NsV V d pp)` for `PortInj P`, `0 < d`, `1 ≤ pp.M`: `Np` is the sample-size bound `M|V|(d+1)`,
`Dg = Bg` the Cramer bound of the single fit solve (via HC-solve's `LevelOf.den_solve`).
-/

namespace CriticalCounting.Walks.Cost

open CriticalCounting CriticalCounting.Ising.Cost TimeM Finset
open CriticalCounting.Walks.HardCore CriticalCounting.Walks.HardCore.Arith
open CriticalCounting.Walks.HardCore.Alg (Par Pred)

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} (P : PortNumbering G d)

/-- A monadic level step. -/
abbrev LevelM (V : Type) (d : ℕ) :=
  HState V d → Par → (t : ℕ) → Pred d (t + 1) → TimeM (Option (Pred d t))

/-- The predictor invariant: at most `Np` points, and some common denominator `0 < D ≤ Dg` of
its coefficients, all of absolute value `≤ Bg`.  The denominator is chosen per predictor: one
fit solve gives one Cramer denominator, and different states and levels give different ones. -/
def PredInv (Dg Bg Np : ℕ) {d t : ℕ} (pr : Pred d t) : Prop :=
  pr.length ≤ Np ∧ ∃ D, 0 < D ∧ D ≤ Dg ∧ ∀ q ∈ pr, OnGrid D Bg q.2

theorem predInv_nil {Dg : ℕ} (hDg : 0 < Dg) (Bg Np : ℕ) {d t : ℕ} :
    PredInv Dg Bg Np ([] : Pred d t) :=
  ⟨Nat.zero_le _, 1, one_pos, hDg, fun q hq => by simp at hq⟩

/-- A predictor satisfying the invariant has coefficients of size `≤ gsz Dg Bg`. -/
theorem PredInv.sizeQ_le {Dg Bg Np d t : ℕ} {pr : Pred d t} (h : PredInv Dg Bg Np pr) :
    ∀ q ∈ pr, sizeQ q.2 ≤ gsz Dg Bg := by
  obtain ⟨_, D, hD, hDD, hg⟩ := h
  exact fun q hq => ((hg q hq).sizeQ_le hD).trans (gsz_mono hDD le_rfl)

/-- **The level-step interface** (see the module docstring): time and output are constrained
only at the levels `t < pp.H` run by `Alg.queryGo`, and only for input predictors satisfying the
invariant `PredInv Dg Bg Np`. -/
structure LevelSpec (lvM : LevelM V d) (pp : Par) (TL Dg Bg Np : ℕ) : Prop where
  val : ∀ st t pn, (lvM st pp t pn).val = Alg.levelStep P st pp t pn
  time : ∀ st t pn, t < pp.H → PredInv Dg Bg Np pn → (lvM st pp t pn).time ≤ TL
  out : ∀ st t pn pr, t < pp.H → PredInv Dg Bg Np pn → Alg.levelStep P st pp t pn = some pr →
    PredInv Dg Bg Np pr
  den_pos : 0 < Dg

/-! ## Directed queries -/

/-- `Alg.queryGo` with a monadic level step. -/
def queryGoM (lvM : LevelM V d) (st : HState V d) (pp : Par) :
    (k t : ℕ) → TimeM (Option (Pred d t))
  | 0, _ => pure (some [])
  | k + 1, t => do
    let o ← queryGoM lvM st pp k (t + 1)
    match o with
    | none => pure none
    | some pn => lvM st pp t pn

omit [Fintype V] [DecidableRel G.Adj] in
theorem queryGoM_val (lvM : LevelM V d) (st : HState V d) (pp : Par)
    (hv : ∀ t pn, (lvM st pp t pn).val = Alg.levelStep P st pp t pn) :
    ∀ k t, (queryGoM lvM st pp k t).val = Alg.queryGo P st pp k t
  | 0, _ => rfl
  | k + 1, t => by
    simp only [queryGoM, val_bind', Alg.queryGo, queryGoM_val lvM st pp hv k (t + 1)]
    rcases Alg.queryGo P st pp k (t + 1) with _ | pn
    · rfl
    · exact hv t pn

omit [Fintype V] [DecidableRel G.Adj] in
/-- The invariant propagates along a directed query: every predictor computed by the levels
`t, …, t + k - 1 < pp.H` satisfies `PredInv` (the start `[]` does). -/
theorem queryGo_inv {lvM : LevelM V d} {pp : Par} {TL Dg Bg Np : ℕ}
    (hS : LevelSpec P lvM pp TL Dg Bg Np) (st : HState V d) :
    ∀ k t, t + k ≤ pp.H → ∀ pr, Alg.queryGo P st pp k t = some pr → PredInv Dg Bg Np pr
  | 0, t, _, pr, h => by
    simp only [Alg.queryGo, Option.some.injEq] at h
    subst h; exact predInv_nil hS.den_pos Bg Np
  | k + 1, t, hk, pr, h => by
    simp only [Alg.queryGo] at h
    rcases hq : Alg.queryGo P st pp k (t + 1) with _ | pn
    · rw [hq] at h; simp at h
    · rw [hq, Option.bind_some] at h
      exact hS.out st t pn pr (by omega) (queryGo_inv hS st k (t + 1) (by omega) pn hq) h

omit [Fintype V] [DecidableRel G.Adj] in
/-- The time of the levels `t, …, t + k - 1 < pp.H` of a directed query: each level receives a
predictor satisfying the invariant (`queryGo_inv`), so costs at most `TL`. -/
theorem queryGoM_time_le {lvM : LevelM V d} {pp : Par} {TL Dg Bg Np : ℕ}
    (hS : LevelSpec P lvM pp TL Dg Bg Np) (st : HState V d) :
    ∀ k t, t + k ≤ pp.H → (queryGoM lvM st pp k t).time ≤ k * TL
  | 0, _, _ => by simp [queryGoM]
  | k + 1, t, hk => by
    simp only [queryGoM, time_bind']
    have ih := queryGoM_time_le hS st k (t + 1) (by omega)
    rw [queryGoM_val P lvM st pp (hS.val st) k (t + 1)]
    rcases hq : Alg.queryGo P st pp k (t + 1) with _ | pn
    · simp only [time_pure]; rw [Nat.succ_mul]; omega
    · dsimp only
      have := hS.time st t pn (by omega) (queryGo_inv P hS st k (t + 1) (by omega) pn hq)
      rw [Nat.succ_mul]; omega

/-- The predictor's value `∑_k b_k B_h(m(w, P_k))`. -/
def predValM (st : HState V d) (h : ℕ) {t : ℕ} (pr : Pred d t) (w : Word d t) : TimeM ℚ :=
  sumL (fun q => do
    let m ← agreeCM P st w q.1
    let b ← BkerM h m
    let bq ← castQ b
    mulQ q.2 bq) pr

omit [DecidableRel G.Adj] in
theorem predValM_val (st : HState V d) (h : ℕ) {t : ℕ} (pr : Pred d t) (w : Word d t) :
    (predValM P st h pr w).val = Alg.predVal P st h pr w := by
  simp only [predValM, sumL_val, val_bind', agreeCM_val, BkerM_val, castQ_v, mulQ_v, Alg.predVal]

/-- The cost of one kernel entry of a root prediction. -/
def tRootTerm (V : Type) [Fintype V] (d h S : ℕ) : ℕ :=
  (2 * gU V d + 4) + (2 * (4 * 12 ^ 2) + (Nat.size h + 2)) + 3 + (S + 4) ^ 2

omit [DecidableRel G.Adj] in
/-- The time of a root prediction from a predictor satisfying the invariant (its common
denominator `D ≤ Dg` is used for the grid sum and then bounded by `Dg`). -/
theorem predValM_root_time_le (st : HState V d) (h : ℕ) (pr : Pred d 0) {Dg Bg Np : ℕ}
    (hinv : PredInv Dg Bg Np pr) :
    (predValM P st h pr word0).time ≤
      Np * (tRootTerm V d h (gsz Dg (Np * (2 * Bg))) + (2 * gsz Dg (Np * (2 * Bg)) + 1) ^ 2) := by
  obtain ⟨hlen, D, hD, hDD, hg⟩ := hinv
  have hterm : ∀ q ∈ pr, OnGrid D (2 * Bg)
      (q.2 * (Bker h (Sample.agreeC P st word0 q.1) : ℚ)) := by
    intro q hq
    have hm := agreeC_le P st word0 word0 |>.trans (le_refl _)
    have hB : Bker h (Sample.agreeC P st word0 q.1) ≤ 2 := by
      have := Bker_le_two_pow h (Sample.agreeC P st word0 q.1)
      have h2 := agreeC_le P st word0 q.1
      have : 2 ^ Sample.agreeC P st word0 q.1 ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) h2
      omega
    have := (hg q hq).mul (OnGrid.natCast (D := 1) hB)
    rw [mul_one, mul_comm Bg] at this
    exact this
  refine (sumL_time_grid _ pr hD (B := 2 * Bg)
    (c := tRootTerm V d h (gsz Dg (Np * (2 * Bg)))) (fun q hq => ?_) (fun q hq => ?_)).trans ?_
  · simp only [time_bind', agreeCM_val, BkerM_val, castQ_v]
    have h1 := agreeCM_time_le P st word0 q.1
    have h1' : cRun V d 0 = 0 := by simp [cRun]
    rw [h1'] at h1
    have hm := agreeC_le P st word0 q.1
    have h2 := BkerM_time_le h (Sample.agreeC P st word0 q.1)
    have h2' : (Sample.agreeC P st word0 q.1 + 1) * (4 * (4 * Sample.agreeC P st word0 q.1
        + 8) ^ 2) ≤ 2 * (4 * 12 ^ 2) :=
      Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2))
    have hs : sizeN (Sample.agreeC P st word0 q.1) ≤ 1 := (size_le_self _).trans hm
    have h3 : (castQ (Bker h (Sample.agreeC P st word0 q.1))).time ≤ 3 := by
      show sizeN _ + 1 ≤ 3
      have := Bker_le_two_pow h (Sample.agreeC P st word0 q.1)
      have : 2 ^ Sample.agreeC P st word0 q.1 ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) hm
      have hle : Bker h (Sample.agreeC P st word0 q.1) ≤ 2 := by omega
      have := size_mono hle
      have h22 : Nat.size 2 = 2 := by decide
      unfold sizeN; omega
    have h4 : (mulQ q.2 (Bker h (Sample.agreeC P st word0 q.1) : ℚ)).time ≤
        (gsz Dg (Np * (2 * Bg)) + 4) ^ 2 := by
      show (sizeQ q.2 + sizeQ ((Bker h (Sample.agreeC P st word0 q.1) : ℕ) : ℚ) + 1) ^ 2 ≤ _
      rw [sizeQ_natCast]
      have e1 : sizeQ q.2 ≤ gsz Dg (Np * (2 * Bg)) := ((hg q hq).sizeQ_le hD).trans
        (gsz_mono hDD (by
          have := List.length_pos_of_mem hq
          nlinarith))
      have := Bker_le_two_pow h (Sample.agreeC P st word0 q.1)
      have : 2 ^ Sample.agreeC P st word0 q.1 ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) hm
      have hle : Bker h (Sample.agreeC P st word0 q.1) ≤ 2 := by omega
      have := size_mono hle
      have h22 : Nat.size 2 = 2 := by decide
      exact Nat.pow_le_pow_left (by omega) 2
    unfold tRootTerm
    simp only [sizeN] at *
    omega
  · simp only [val_bind', agreeCM_val, BkerM_val, castQ_v, mulQ_v]; exact hterm q hq
  · exact Nat.mul_le_mul hlen (Nat.add_le_add_left (Nat.pow_le_pow_left (by
      have := gsz_mono hDD (Nat.mul_le_mul_right (2 * Bg) hlen); omega) 2) _)

/-- The root prediction `Ŷ_0(∅)` of a directed query. -/
def queryRootM (lvM : LevelM V d) (st : HState V d) (pp : Par) : TimeM (Option ℚ) := do
  let o ← queryGoM lvM st pp pp.H 0
  match o with
  | none => pure none
  | some pr => do
    let v ← predValM P st pp.h pr word0
    pure (some v)

omit [DecidableRel G.Adj] in
theorem queryRootM_val (lvM : LevelM V d) (st : HState V d) (pp : Par)
    (hv : ∀ t pn, (lvM st pp t pn).val = Alg.levelStep P st pp t pn) :
    (queryRootM P lvM st pp).val = Alg.queryRoot P st pp := by
  simp only [queryRootM, val_bind', queryGoM_val P lvM st pp hv, Alg.queryRoot]
  rcases Alg.queryGo P st pp pp.H 0 with _ | pr
  · rfl
  · simp only [val_bind', predValM_val, pure_v, Option.map_some]

/-! ## Port angles, step ratios, the product -/

/-- `projAngle x = max 0 (min 2 x)` (two comparisons). -/
def projAngleM (x : ℚ) : TimeM ℚ := do
  let c1 ← hc_leQ 2 x
  let c2 ← hc_leQ 0 (if c1 then 2 else x)
  pure (if c2 then (if c1 then 2 else x) else 0)

theorem projAngleM_val (x : ℚ) : (projAngleM x).val = projAngle x := by
  simp only [projAngleM, val_bind', leQ_v, pure_v, projAngle, clampQ, min_def, max_def]
  by_cases h1 : (2 : ℚ) ≤ x <;> by_cases h2 : (0 : ℚ) ≤ (if 2 ≤ x then 2 else x) <;>
    simp_all

theorem projAngle_mem (x : ℚ) : 0 ≤ projAngle x ∧ projAngle x ≤ 2 :=
  clampQ_mem (by norm_num) x

/-- The angle through port `i` of the deleted vertex `v`. -/
def portAngleM (lvM : LevelM V d) (pp : Par) (S : Finset V) (v : V) (i : Fin (d + 1)) :
    TimeM (Option ℚ) := do
  let o ← charge (Alg.rootChildC P S v i) ((2 * d + 6) * gU V d)
  match o with
  | none => pure (some 0)
  | some st => do
    let r ← queryRootM P lvM st pp
    match r with
    | none => pure none
    | some y => do
      let a ← projAngleM y
      pure (some a)

omit [DecidableRel G.Adj] in
theorem portAngleM_val (lvM : LevelM V d) (pp : Par)
    (hv : ∀ st t pn, (lvM st pp t pn).val = Alg.levelStep P st pp t pn)
    (S : Finset V) (v : V) (i : Fin (d + 1)) :
    (portAngleM P lvM pp S v i).val = Alg.portAngle P pp S v i := by
  simp only [portAngleM, val_bind', val_charge, Alg.portAngle]
  rcases Alg.rootChildC P S v i with _ | st
  · rfl
  · simp only [val_bind', queryRootM_val P lvM st pp (hv st)]
    rcases Alg.queryRoot P st pp with _ | y
    · rfl
    · simp only [val_bind', projAngleM_val, pure_v, Option.map_some]

/-- `Alg.optVec` with a monadic vector. -/
def optVecM {k : ℕ} (f : Fin k → TimeM (Option ℚ)) : TimeM (Option (Fin k → ℚ)) := do
  let g ← tabF f
  let b ← allL (fun i => charge (g i).isSome (i.val + 1)) (List.finRange k)
  pure (if b then some (fun i => (g i).getD 0) else none)

theorem optVecM_val {k : ℕ} (f : Fin k → TimeM (Option ℚ)) :
    (optVecM f).val = Alg.optVec (fun i => (f i).val) := by
  simp only [optVecM, val_bind', tabF_val, allL_val, val_charge, pure_v, Alg.optVec, Alg.tab1_get]

/-- The top ratio of the deletion of `v`. -/
def stepRatioM (lvM : LevelM V d) (pp : Par) (S : Finset V) (v : V) : TimeM (Option ℚ) := do
  let o ← optVecM (portAngleM P lvM pp S v)
  match o with
  | none => pure none
  | some y => do
    let r ← topRatioM d pp.θ y
    pure (some r)

omit [DecidableRel G.Adj] in
theorem stepRatioM_val (lvM : LevelM V d) (pp : Par)
    (hv : ∀ st t pn, (lvM st pp t pn).val = Alg.levelStep P st pp t pn) (S : Finset V) (v : V) :
    (stepRatioM P lvM pp S v).val = Alg.stepRatio P pp S v := by
  simp only [stepRatioM, val_bind', optVecM_val]
  have e : (fun i => (portAngleM P lvM pp S v i).val) = Alg.portAngle P pp S v := by
    funext i; exact portAngleM_val P lvM pp hv S v i
  rw [e, Alg.stepRatio]
  rcases Alg.optVec (Alg.portAngle P pp S v) with _ | y
  · rfl
  · simp only [val_bind', topRatioM_val, pure_v, Option.map_some]

/-- **One trial**: the product of the top ratios along the deletions. -/
def trialProdM (lvM : LevelM V d) (pp : Par) : List V → Finset V → TimeM (Option ℚ)
  | [], _ => pure (some 1)
  | v :: l, S => do
    let o ← stepRatioM P lvM pp S v
    match o with
    | none => pure none
    | some r => do
      let S' ← charge (S.erase v) (gU V d)
      let o' ← trialProdM lvM pp l S'
      match o' with
      | none => pure none
      | some z => do
        let p ← mulQ r z
        pure (some p)

omit [DecidableRel G.Adj] in
theorem trialProdM_val (lvM : LevelM V d) (pp : Par)
    (hv : ∀ st t pn, (lvM st pp t pn).val = Alg.levelStep P st pp t pn) :
    ∀ (l : List V) (S : Finset V), (trialProdM P lvM pp l S).val = Alg.trialProd P pp l S
  | [], _ => rfl
  | v :: l, S => by
    simp only [trialProdM, val_bind', stepRatioM_val P lvM pp hv, Alg.trialProd]
    rcases Alg.stepRatio P pp S v with _ | r
    · rfl
    · simp only [val_bind', val_charge, trialProdM_val lvM pp hv l (S.erase v), Option.bind_some]
      rcases Alg.trialProd P pp l (S.erase v) with _ | z
      · rfl
      · simp only [val_bind', mulQ_v, pure_v, Option.map_some]

end CriticalCounting.Walks.Cost
