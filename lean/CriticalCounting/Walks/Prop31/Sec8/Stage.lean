import CriticalCounting.Walks.Prop31.Sec8.FirstRow

/-!
# Sec8/Stage: the stage process of Lemma 8.1 on L4's tree (B3 S8.22, definitions)

Lane L8. Paper (§8, proof of Lemma 8.1, "Choosing the common reference", tex 682–685):

> At a history let `s(I)` be the conditional probability of ever reaching `N_I` in the raw prefix
> tree, ignoring the target-specific fixed deletions, the varying masks and the auxiliary cutoff.
> Retain the value one after a hit. This is a martingale. Define `s_j` for reaching `z_j` with the
> fixed deletions of target `j` enforced, so its initial value is at most `h_j`.
> Start with each interval of Lemma 5.2. During a stage on `I` take as reference the common base
> with just the emissions before `I` and the same varying vacancies. At the first `s(I) ≥ a`, for a
> small inverse polynomial `a`, use (eq:partition) at the current site. Start individual stages for
> the `O(L)` removed indices. On each of the at most two remaining intervals restart with the
> corresponding new reference. … An individual stage uses the actual prior just before deleting
> `z_j` as reference and stops at `s_j ≥ a`, possibly immediately.

## The abstract stage model (`StageData`)
Nodes are L4's words; `ostop` is the outer stopping rule (death, auxiliary cutoff from the root).
Targets are indexed by `κ`; a *piece* is a `Finset κ` (an interval of indices).
* `sI I y` = `s(I)` at `y`, `sj j y` = `s_j` at `y` (graph-level functions);
* `spl I ρ = (J', I'_L)` is the Lemma 5.2 split used at a crossing of `I` at `ρ`;
  the second remaining interval is `rest I ρ = I \ J' \ I'_L`;
* `piece0 j` is the Lemma 5.2 piece containing `j`;
* `YI I` is the reference angle system of an interval stage on `I` (prior `D_0 ∪ E_{<min I}`),
  `Yj j` that of the individual stage of `j` (prior `D^{(j)}`).

The **stage of a target** is a descriptor `Stg.inter I` (interval stage on the piece `I`) or
`Stg.indiv` (individual stage). It is computed along the path by the transition `tr` (B3 S8.22
rules 1–3): an interval stage on `I` crosses at the first row with `a ≤ s(I)`; there `j` moves to
`indiv` if `j ∈ J'`, else to the restarted stage of the remaining piece containing it.
`stage j y` is the stage of `j` *at* `y` (after the transition at `y`); `runQ j st q x` is the stage
at `q ++ x` given the stage `st` at `q`.

The **stage first factor** of `j` is `Kst j y i = K^*_i` of the reference system of `j`'s stage
at `y` (`KstS` of `SecD.lean`); `KQ j st q` is the same from a node `q` with stage `st` at `q`.

Generic tree lemmas used by the stage sum: `pathSym_append_list`, `fwdProc_cocycle`,
`fwdProc_congr`, `sum_tE_le` (splitting a sum of path expectations at a stopping time),
`tE_le_transfer` (changing the stopping rule on the support), `tE_le_one`.

Deviation: an individual stage never "ends" in the descriptor; its end `τ_j` (first `s_j ≥ a`)
is a stop of the target's own comparison (hypotheses of `lemma81_stage`).
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset Real

namespace CriticalCounting.Walks.Prop31.Sec8

open Transport

variable {d : ℕ} {ι : Type} [Fintype ι] {w : ι → ℝ}

/-- Stage descriptors: interval stage on a piece, or individual stage. -/
inductive Stg (κ : Type*) where
  | inter : Finset κ → Stg κ
  | indiv : Stg κ

/-- The data of the stage model. -/
structure StageData (d : ℕ) (ι : Type) (κ : Type*) where
  /-- the crossing threshold `a` -/
  a : ℝ
  /-- the outer stopping rule (death, auxiliary cutoff) -/
  ostop : Word d → Bool
  /-- `s(I)`: hitting probability of `N_I` -/
  sI : Finset κ → Word d → ℝ
  /-- `s_j`: hitting probability of `z_j` with the fixed deletions of `j` -/
  sj : κ → Word d → ℝ
  /-- the Lemma 5.2 split `(J', I'_L)` at a crossing -/
  spl : Finset κ → Word d → Finset κ × Finset κ
  /-- the Lemma 5.2 piece of a target -/
  piece0 : κ → Finset κ
  /-- reference system of an interval stage -/
  YI : Finset κ → Word d → ι → ℝ
  /-- reference system of an individual stage -/
  Yj : κ → Word d → ι → ℝ

namespace StageData

variable {κ : Type*} [DecidableEq κ] (S : StageData d ι κ)

/-- The second remaining piece `I \ J' \ I'_L`. -/
def rest (I : Finset κ) (y : Word d) : Finset κ := (I \ (S.spl I y).1) \ (S.spl I y).2

/-- The stage transition at a row `y` (B3 S8.22 rules 2, 3). -/
def tr (j : κ) (y : Word d) : Stg κ → Stg κ
  | .inter I =>
    if S.a ≤ S.sI I y then
      (if j ∈ (S.spl I y).1 then .indiv
       else if j ∈ (S.spl I y).2 then .inter (S.spl I y).2 else .inter (S.rest I y))
    else .inter I
  | .indiv => .indiv

/-- The stage at `q ++ x` given the stage `st` at `q`. -/
def runQ (j : κ) : Stg κ → Word d → List (Fin d) → Stg κ
  | st, _, [] => st
  | st, q, i :: x => runQ j (S.tr j (q ++ [i]) st) (q ++ [i]) x

/-- The stage of `j` at the node `y` (rule 1 at the root). -/
def stage (j : κ) (y : Word d) : Stg κ := S.runQ j (S.tr j [] (.inter (S.piece0 j))) [] y

/-- The reference system of a stage. -/
def refOf (j : κ) : Stg κ → Word d → ι → ℝ
  | .inter I => S.YI I
  | .indiv => S.Yj j

/-- Stage first factors from a node `q` with stage `st` at `q`. -/
def KQ (j : κ) (st : Stg κ) (q : Word d) : Word d → Fin d → ι → ℝ :=
  fun y i => KstS d (S.refOf j (S.runQ j st q (y.drop q.length))) y i

/-- **The stage first factor** `K^*_{j,y,i}` of target `j`. -/
def Kst (j : κ) : Word d → Fin d → ι → ℝ := S.KQ j (S.tr j [] (.inter (S.piece0 j))) []

/-- The target stopping rule `ostop ∨ s_j ≥ a`. -/
def ts (j : κ) (y : Word d) : Bool := S.ostop y || decide (S.a ≤ S.sj j y)

/-- Indicator of `s_j ≥ a`. -/
def Tj (j : κ) (y : Word d) : ℝ := if S.a ≤ S.sj j y then 1 else 0

/-- The crossing stopping rule of a piece, `ostop ∨ s(I) ≥ a`. -/
def crS (I : Finset κ) (y : Word d) : Bool := S.ostop y || decide (S.a ≤ S.sI I y)

/-- Indicator of `s(I) ≥ a`. -/
def Ecr (I : Finset κ) (y : Word d) : ℝ := if S.a ≤ S.sI I y then 1 else 0

/-! ### The stage process -/

@[simp] lemma runQ_nil (j : κ) (st : Stg κ) (q : Word d) : S.runQ j st q [] = st := rfl

lemma runQ_cons (j : κ) (st : Stg κ) (q : Word d) (i : Fin d) (x : List (Fin d)) :
    S.runQ j st q (i :: x) = S.runQ j (S.tr j (q ++ [i]) st) (q ++ [i]) x := rfl

lemma runQ_append (j : κ) : ∀ (x x' : List (Fin d)) (st : Stg κ) (q : Word d),
    S.runQ j st q (x ++ x') = S.runQ j (S.runQ j st q x) (q ++ x) x'
  | [], x', st, q => by simp
  | i :: x, x', st, q => by
    simp only [List.cons_append, runQ_cons]
    rw [runQ_append j x x']
    simp [List.append_assoc]

lemma runQ_snoc (j : κ) (st : Stg κ) (q : Word d) (x : List (Fin d)) (i : Fin d) :
    S.runQ j st q (x ++ [i]) = S.tr j (q ++ x ++ [i]) (S.runQ j st q x) := by
  rw [runQ_append]; rfl

@[simp] lemma tr_indiv (j : κ) (y : Word d) : S.tr j y .indiv = .indiv := rfl

lemma runQ_indiv (j : κ) : ∀ (x : List (Fin d)) (q : Word d), S.runQ j .indiv q x = .indiv
  | [], _ => rfl
  | i :: x, q => by rw [runQ_cons, tr_indiv, runQ_indiv j x]

lemma tr_inter_of_lt {j : κ} {y : Word d} {I : Finset κ} (h : S.sI I y < S.a) :
    S.tr j y (.inter I) = .inter I := by
  simp [tr, not_le.mpr h]

lemma tr_cross {j : κ} {y : Word d} {I : Finset κ} (h : S.a ≤ S.sI I y) :
    S.tr j y (.inter I) = if j ∈ (S.spl I y).1 then .indiv
       else if j ∈ (S.spl I y).2 then .inter (S.spl I y).2 else .inter (S.rest I y) := by
  simp [tr, h]

/-- An interval stage persists while there is no crossing. -/
lemma runQ_inter_of_lt (j : κ) (I : Finset κ) : ∀ (x : List (Fin d)) (q : Word d),
    (∀ k < x.length, S.sI I (q ++ x.take (k + 1)) < S.a) → S.runQ j (.inter I) q x = .inter I
  | [], _, _ => rfl
  | i :: x, q, h => by
    rw [runQ_cons]
    have h0 := h 0 (by simp)
    simp only [List.take_succ_cons, List.take_zero] at h0
    rw [S.tr_inter_of_lt h0]
    refine runQ_inter_of_lt j I x (q ++ [i]) fun k hk => ?_
    have := h (k + 1) (by simp; omega)
    simpa [List.take_succ_cons, List.append_assoc] using this

lemma stage_nil (j : κ) : S.stage j [] = S.tr j [] (.inter (S.piece0 j)) := rfl

lemma stage_snoc (j : κ) (y : Word d) (i : Fin d) :
    S.stage j (y ++ [i]) = S.tr j (y ++ [i]) (S.stage j y) := by
  unfold stage; rw [runQ_snoc]; simp

lemma Kst_eq (j : κ) (y : Word d) (i : Fin d) :
    S.Kst j y i = KstS d (S.refOf j (S.stage j y)) y i := by
  simp [Kst, KQ, stage]

lemma KQ_restart (j : κ) (st : Stg κ) (q : Word d) (x x' : List (Fin d)) :
    S.KQ j st q (q ++ x ++ x') = S.KQ j (S.runQ j st q x) (q ++ x) (q ++ x ++ x') := by
  funext i
  simp only [KQ]
  have e1 : (q ++ x ++ x').drop q.length = x ++ x' := by simp [List.append_assoc]
  have e2 : (q ++ x ++ x').drop (q ++ x).length = x' := by simp
  rw [e1, e2, runQ_append]

lemma KQ_indiv (j : κ) (q y : Word d) : S.KQ j .indiv q y = KstS d (S.Yj j) y := by
  funext i; simp [KQ, runQ_indiv, refOf]

end StageData

/-! ### Generic path lemmas -/

lemma pathSym_append_list (K : Word d → Fin d → ι → ℝ) :
    ∀ (x x' : List (Fin d)) (v : Word d),
      pathSym K v (x ++ x') = pathSym K v x * pathSym K (v ++ x) x'
  | [], x', v => by simp [pathSym]
  | i :: x, x', v => by
    simp only [List.cons_append, pathSym]
    rw [pathSym_append_list K x x' (v ++ [i])]
    simp [mul_assoc, List.append_assoc]

/-- The forward product restarts at an intermediate node. -/
lemma fwdProc_cocycle (Λ : LiftSys ι w) (σ : Bool) (K : Word d → Fin d → ι → ℝ) (v : Word d)
    (w0 : ι → ℂ) (x x' : List (Fin d)) :
    fwdProc Λ σ K v w0 (v ++ x ++ x') =
      fwdProc Λ σ K (v ++ x) (fwdProc Λ σ K v w0 (v ++ x)) (v ++ x ++ x') := by
  simp only [fwdProc, LiftSys.Lr]
  have e1 : (v ++ x ++ x').drop v.length = x ++ x' := by simp [List.append_assoc]
  have e2 : (v ++ x ++ x').drop (v ++ x).length = x' := by simp
  have e3 : (v ++ x).drop v.length = x := by simp
  rw [e1, e2, e3, pathSym_append_list]
  have : cx (pathSym K v x * pathSym K (v ++ x) x') =
      cx (pathSym K v x) * cx (pathSym K (v ++ x) x') := by
    funext y; simp [cx]
  rw [this, Λ.mul_apply, Λ.comm_apply]

lemma pathSym_congr {K K' : Word d → Fin d → ι → ℝ} :
    ∀ (x : List (Fin d)) (v : Word d),
      (∀ k < x.length, K (v ++ x.take k) = K' (v ++ x.take k)) → pathSym K v x = pathSym K' v x
  | [], _, _ => rfl
  | i :: x, v, h => by
    simp only [pathSym]
    have h0 := h 0 (by simp)
    simp only [List.take_zero, List.append_nil] at h0
    rw [h0, pathSym_congr x (v ++ [i]) (fun k hk => by
      have := h (k + 1) (by simp; omega)
      simpa [List.take_succ_cons, List.append_assoc] using this)]

/-- The forward product depends only on the factors along the path. -/
lemma fwdProc_congr {K K' : Word d → Fin d → ι → ℝ} (Λ : LiftSys ι w) (σ : Bool) (v : Word d)
    (w0 : ι → ℂ) (x : List (Fin d))
    (h : ∀ k < x.length, K (v ++ x.take k) = K' (v ++ x.take k)) :
    fwdProc Λ σ K v w0 (v ++ x) = fwdProc Λ σ K' v w0 (v ++ x) := by
  simp only [fwdProc, List.drop_left]; rw [pathSym_congr x v h]

/-! ### Generic tree lemmas -/

/-- **Splitting a sum of path expectations at a stopping time.** If every stopping rule `st j`
is dominated by `stop'`, the sum is bounded by `E_{stop'} f` as soon as `f` dominates the sum of
the continuations at every reachable `stop'`-terminal node. -/
lemma sum_tE_le {κ : Type*} (T : Finset κ) (st : κ → Word d → Bool) (g : κ → Word d → ℝ)
    (stop' : Word d → Bool) (hst : ∀ j ∈ T, ∀ y, st j y = true → stop' y = true)
    (f : Word d → ℝ) : ∀ (n : ℕ) (v : Word d),
    (∀ x : Word d, x.length ≤ n → (∀ k < x.length, stop' (v ++ x.take k) = false) →
      (x.length = n ∨ stop' (v ++ x) = true) →
      ∑ j ∈ T, tE (st j) (g j) (v ++ x) (n - x.length) ≤ f (v ++ x)) →
    ∑ j ∈ T, tE (st j) (g j) v n ≤ tE stop' f v n := by
  intro n
  induction n with
  | zero => intro v h; simpa using h [] le_rfl (by simp) (Or.inl rfl)
  | succ n ih =>
    intro v h
    by_cases hs : stop' v = true
    · rw [tE_of_stop stop' hs]; simpa using h [] (by simp) (by simp) (Or.inr (by simpa using hs))
    · have hsf : stop' v = false := by simpa using hs
      have hj : ∀ j ∈ T, st j v = false := fun j hj => by
        cases hh : st j v
        · rfl
        · exact absurd (hst j hj v hh) hs
      rw [tE_succ_of_not stop' _ hsf]
      rw [sum_congr rfl fun j hjT => tE_succ_of_not (st j) (g j) (hj j hjT) n, ← sum_div, sum_comm]
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      refine sum_le_sum fun i _ => ih (v ++ [i]) fun x hx hp ht => ?_
      have := h ([i] ++ x) (by simp; omega) (by
        intro k hk
        cases k with
        | zero => simpa using hsf
        | succ k =>
          have := hp k (by simp at hk; omega)
          simpa [List.take_succ_cons] using this) (by
        rcases ht with ht | ht
        · left; simp; omega
        · right; simpa using ht)
      have e : n + 1 - ([i] ++ x).length = n - x.length := by simp
      rw [e] at this
      simpa using this

/-- **Changing the stopping rule on the support.** If at every reachable `stop`-terminal node
either `g ≤ 0`, or the node is also a reachable `stop'`-terminal node with `g ≤ g'`, then
`E_{stop} g ≤ E_{stop'} g'` (for `g' ≥ 0`). -/
lemma tE_le_transfer [NeZero d] (stop stop' : Word d → Bool) {g g' : Word d → ℝ}
    (hg' : ∀ y, 0 ≤ g' y) : ∀ (n : ℕ) (v : Word d),
    (∀ x : Word d, x.length ≤ n → (∀ k < x.length, stop (v ++ x.take k) = false) →
      (x.length = n ∨ stop (v ++ x) = true) →
      g (v ++ x) ≤ 0 ∨ ((∀ k < x.length, stop' (v ++ x.take k) = false) ∧
        (x.length = n ∨ stop' (v ++ x) = true) ∧ g (v ++ x) ≤ g' (v ++ x))) →
    tE stop g v n ≤ tE stop' g' v n := by
  intro n
  induction n with
  | zero =>
    intro v h
    rcases h [] le_rfl (by simp) (Or.inl rfl) with h0 | ⟨_, _, h1⟩
    · simp only [List.append_nil] at h0; simp only [tE_zero]; linarith [hg' v]
    · simpa using h1
  | succ n ih =>
    intro v h
    by_cases hs : stop v = true
    · rw [tE_of_stop stop hs]
      rcases h [] (by simp) (by simp) (Or.inr (by simpa using hs)) with h0 | ⟨_, h1, h2⟩
      · simp only [List.append_nil] at h0
        exact h0.trans (tE_nonneg' stop' hg' v _)
      · rcases h1 with h1 | h1
        · simp at h1
        · simp only [List.append_nil] at h1 h2; rw [tE_of_stop stop' h1]; exact h2
    · have hsf : stop v = false := by simpa using hs
      by_cases hs' : stop' v = true
      · rw [tE_of_stop stop' hs']
        have hz : tE stop g v (n + 1) ≤ tE stop (fun _ => (0 : ℝ)) v (n + 1) := by
          refine tE_mono_reach stop fun x hx ht hp => ?_
          rcases x with _ | ⟨i, x⟩
          · rcases ht with ht | ht
            · simp at ht
            · simp [hsf] at ht
          · rcases h (i :: x) hx hp ht with h0 | ⟨h1, _, _⟩
            · exact h0
            · have := h1 0 (by simp); simp [hs'] at this
        rw [tE_const] at hz
        exact hz.trans (hg' v)
      · have hsf' : stop' v = false := by simpa using hs'
        rw [tE_succ_of_not stop _ hsf, tE_succ_of_not stop' _ hsf']
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
        refine sum_le_sum fun i _ => ih (v ++ [i]) fun x hx hp ht => ?_
        have hp' : ∀ k < ([i] ++ x).length, stop (v ++ ([i] ++ x).take k) = false := by
          intro k hk
          cases k with
          | zero => simpa using hsf
          | succ k =>
            have := hp k (by simp at hk; omega)
            simpa [List.take_succ_cons] using this
        have ht' : ([i] ++ x).length = n + 1 ∨ stop (v ++ ([i] ++ x)) = true := by
          rcases ht with ht | ht
          · left; simp; omega
          · right; simpa using ht
        rcases h ([i] ++ x) (by simp; omega) hp' ht' with h0 | ⟨h1, h2, h3⟩
        · left; simpa using h0
        · right
          refine ⟨fun k hk => ?_, ?_, by simpa using h3⟩
          · have := h1 (k + 1) (by simp; omega)
            simpa [List.take_succ_cons] using this
          · rcases h2 with h2 | h2
            · left; simp at h2; omega
            · right; simpa using h2

/-- Path probabilities are at most one. -/
lemma tE_le_one [NeZero d] (stop : Word d → Bool) {E : Word d → ℝ} (hE : ∀ y, E y ≤ 1)
    (v : Word d) (n : ℕ) : tE stop E v n ≤ 1 := by
  have := tE_mono stop (g := E) (g' := fun _ => (1 : ℝ)) (v := v) (n := n) (fun x _ _ => hE _)
  rwa [tE_const] at this

end CriticalCounting.Walks.Prop31.Sec8
