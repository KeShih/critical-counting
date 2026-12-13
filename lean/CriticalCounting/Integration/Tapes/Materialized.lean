import CriticalCounting.Integration.Tapes.Provider

/-!
# A materialized bottom-up representative table

One node contributes one concrete list of rows, one row per supplied
parent key. Each row records M assignments, each an explicit list of N
letter values. Reading this table never reruns a representative picker.
Dummies are arbitrary and supplied by the caller, not fixed by choice.

Integration notes (review). Integration notes (review). Scope. build, frame, view and Input.materialize are compiled Lean code. They take a supplied MarkovForest T, an integer Input I, a key list dom, a dummy letter d and a row Labelling lab, and produce an explicit nested List (Archive). Nodes are processed N−1 down to 0, and each frame is computed by Provider.picker on the table read back from the earlier frames (`histories`). The repository provides no computable Labelling (the only one is the Classical `labels` in IntegerGreedy), no computable concrete T and no #eval, so no run on an actual Ising or hard-core input is shown. shadow is proof-only (it uses the Classical x0). decode_shadow, block_shadow and gram_shadow show that the caller's dummy d may replace x0. Input.materialize_error bounds the mathematical, real-valued rootAvg of `view d` of this concrete archive by N/√M, for every bijective labelling, ties included. rootAvg is not computed here. As defined, it sums over all M^{#roots} root index vectors; integer root evaluation is a separate module. archiveCells counts innermost (coordinate, letter) pairs, i.e. list length, so materialize_cells = N·dom.length·M·N. This is not a bit, memory or time bound. It is minimal only for a duplicate-free dom of length |σ|+1. It stores all N coordinates of each representative (dummy d outside the subtree), not the paper's pointer encoding. No operation count, running time or compiler sharing is formalised; the comparison counts in Archive-Receipt.txt are informal. findKey and findKey_map generalise CachedMessages.fetch and cache_mem. archive_error parallels Provider.picker_error, but no lemma relates the archive to mkReps. Gram correctness rests on Provider/ScaledInput. Coverage is binary pair factors on a single Markov forest only: no branching split, Tape 2/3, components, spine decoder or Hybrid construction. Installed verbatim from the handoff resumed-forecast-20261213/ising-materialized/Archive.lean (sha256 089d510f…); the earlier scratch Materialized.lean was not used.

Contributed through the Dot helper handoff resumed-forecast-20261213/ising-materialized (Archive.lean, sha256 089d510f..., installed as Materialized.lean); rechecked here.

Integration notes (review, batch patch). Scope. build, frame, view, frameBatch, buildBatch and Input.materialize are compiled Lean code. They take a supplied MarkovForest T, an integer Input I, a key list dom, a dummy letter d and a row Labelling lab, and produce an explicit nested List (Archive). Nodes are processed N−1 down to 0. Input.materialize is I.buildBatch … N (batch patch, handoff resumed-forecast-20261213/ising-materialized-batch). For each parent key y, frameBatch forms Input.row once and the greedy list zPrefix … M once, then reads entry i for each i : Fin M. prefix_picks and prefix_read prove that this list's i-th entry is exactly Provider's intPick … i, for every input and including ties. frameBatch_eq and buildBatch_eq prove the batch frame and archive equal (as lists) to frame and build with Provider.picker. So materialize is the same archive as before, and all statements here and in IntegerRoot are unchanged. histories, archive_sweep and archive_error are stated for build and apply to materialize through buildBatch_eq. Rule, Input.picker, frame and build are kept. Direct uses of picker still rebuild the row and rerun the greedy prefix for each index. 'One row and one prefix per key', '@[noinline]' and 'reads only stored picks' describe the shape of the definitions. They are not proved properties of the generated code. The helper's generated-C site inspection (CheckBatchOwner.c, a combined check file rather than the split modules) and its batched schedule are informal and are not reproduced in the repository. The repository provides no computable Labelling for general σ (IntegerTape.ordered covers Fin alphabets), no computable concrete T and no #eval. shadow is proof-only (it uses the Classical x0). decode_shadow, block_shadow and gram_shadow show that the caller's dummy d may replace x0. Input.materialize_error bounds the real-valued rootAvg of view d of this archive by N/√M, for every bijective labelling and every covering dom, ties included. Integer root evaluation is in IntegerRoot. archiveCells counts innermost (coordinate, letter) pairs, so materialize_cells = N·dom.length·M·N. This is a list length, not a bit, memory or time bound. All N coordinates of each representative are stored (dummy d outside the subtree), not the paper's pointer encoding. Representatives are passed to Input.row as view d old, which scans the archive at each lookup. Each Input.entry still reruns the journal DP over nodes 0..t. No operation count, running time or compiler sharing is formalised, and the project has no cost model. archive_error parallels Provider.picker_error, but no lemma relates the archive to mkReps. Coverage is binary pair factors on a single Markov forest only: no branching split, Tape 2/3, components, spine decoder or Hybrid construction. Note: earlier paragraphs of this docstring describe the pre-batch version, in which frames were computed by `Provider.picker`; `Input.materialize` now calls `Input.buildBatch`, proved equal to the old archive (`buildBatch_eq`).

Contributed through the Dot helper handoff resumed-forecast-20261213/ising-materialized-batch (Materialized.lean, sha256 b996d7d1...; size lane batch patch); rechecked here.
-/

set_option linter.unusedSectionVars false
open Finset
namespace CriticalCounting.Integration.Tapes.Compact.DP

def findKey {α β : Type*} [DecidableEq α] (fallback : β) (i : α) :
    List (α × β) → β
  | [] => fallback
  | (k,v) :: tail => if i = k then v else findKey fallback i tail

lemma findKey_map {α β : Type*} [DecidableEq α] (fallback : β) (xs : List α)
    (f : α → β) (i : α) (hi : i ∈ xs) :
    findKey fallback i (xs.map fun k => (k,f k)) = f i := by
  induction xs with
  | nil => simp at hi
  | cons a xs ih =>
    by_cases h : i = a
    · simp [findKey, h]
    · simpa [findKey, h] using ih ((List.mem_cons.mp hi).resolve_left h)

abbrev Frame (N : ℕ) (σ : Type*) (m : ℕ) :=
  List (Option σ × List (Fin m × List (Fin N × σ)))

abbrev Archive (N : ℕ) (σ : Type*) (m : ℕ) := List (Fin N × Frame N σ m)

variable {N M K : ℕ} [NeZero M] {σ : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ]
    (T : MarkovForest N σ)

def readFrame (d : σ) (F : Frame N σ M) (y : Option σ) (i : Fin M) (w : Fin N) : σ :=
  findKey d w (findKey [] i (findKey [] y F))

def view (d : σ) (S : Archive N σ M) : Reps N σ M :=
  fun t => readFrame d (findKey [] t S)

lemma view_cons (d : σ) (v : Fin N) (F : Frame N σ M) (S : Archive N σ M) (u : Fin N) :
    view d ((v,F) :: S) u = if u = v then readFrame d F else view d S u := by
  unfold view
  rw [findKey]
  split_ifs <;> rfl

/-- A successful lookup is a sequence of four finite scans. No functional
representative or previous-table closure is stored in this list. -/
def frame (d : σ) (dom : List (Option σ)) (pick : Rule T M) (t : Fin N)
    (R : Reps N σ M) : Frame N σ M :=
  dom.map fun y =>
    (y, let c := pick t R y
        (List.finRange M).map fun i =>
          (i, let a := T.blockAsg t R (fun _ => d) (inflate T t (c i.val))
              (List.finRange N).map fun w => (w,a w)))

lemma read_frame (d : σ) (dom : List (Option σ)) (hall : ∀ y, y ∈ dom)
    (pick : Rule T M) (t : Fin N) (R : Reps N σ M) (y : Option σ) (i : Fin M) :
    readFrame d (frame T d dom pick t R) y i =
      T.blockAsg t R (fun _ => d) (inflate T t (pick t R y i.val)) := by
  funext w
  unfold readFrame frame
  rw [findKey_map _ dom _ y (hall y)]
  dsimp only
  rw [findKey_map _ _ _ i (List.mem_finRange i)]
  rw [findKey_map _ _ _ w (List.mem_finRange w)]

/-- Explicitly process the vertices N-1,...,0. Each step extends the prior
list by the materialized data of just one more node. -/
def build (d : σ) (dom : List (Option σ)) (pick : Rule T M) : ℕ → Archive N σ M
  | 0 => []
  | k+1 =>
    let old := build d dom pick k
    if h : k < N then
      let t : Fin N := ⟨N-1-k, by omega⟩
      (t, frame T d dom pick t (view d old)) :: old
    else old

def frameCells (F : Frame N σ M) : ℕ :=
  (F.map fun h => (h.2.map fun i => i.2.length).sum).sum

def archiveCells (S : Archive N σ M) : ℕ := (S.map fun f => frameCells f.2).sum

lemma archive_cons (v : Fin N) (F : Frame N σ M) (S : Archive N σ M) :
    archiveCells ((v,F) :: S) = frameCells F + archiveCells S := by
  simp [archiveCells]

lemma sum_constant {α : Type*} (xs : List α) (b : ℕ) :
    (xs.map (fun _ => b)).sum = xs.length * b := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih, Nat.add_mul, one_mul]
    rw [Nat.add_comm]

lemma cells_frame (d : σ) (dom : List (Option σ)) (pick : Rule T M) (t : Fin N)
    (R : Reps N σ M) :
    frameCells (frame T d dom pick t R) = dom.length * (M * N) := by
  simp only [frameCells, frame, List.map_map, Function.comp_def, List.length_map,
    List.length_finRange, sum_constant]

/-- Exact number of stored alphabet values, not including the finite keys. -/
theorem cells_build (d : σ) (dom : List (Option σ)) (pick : Rule T M) (k : ℕ)
    (hk : k ≤ N) : archiveCells (build T d dom pick k) = k * (dom.length * (M * N)) := by
  induction k with
  | zero => simp [build, archiveCells]
  | succ k ih =>
    simp only [build, dif_pos (show k < N from hk), archive_cons, cells_frame,
      ih (by omega), Nat.succ_mul]
    rw [Nat.add_comm]

/-- A completed row has the history with which it was built. All later
writes are to earlier vertices and cannot affect its dependencies. -/
theorem histories (d : σ) (dom : List (Option σ)) (hall : ∀ y, y ∈ dom)
    (pick : Rule T M) (k : ℕ) (hk : k ≤ N) (t : Fin N) (ht : N-k ≤ t.val) :
    let R := view d (build T d dom pick k)
    ∃ J : Reps N σ M, (∀ u : Fin N, t < u → J u = R u) ∧
      ∀ y (i : Fin M), R t y i = T.blockAsg t J (fun _ => d) (inflate T t (pick t J y i.val)) := by
  induction k generalizing t with
  | zero => omega
  | succ k ih =>
    let v : Fin N := ⟨N-1-k, by omega⟩
    let old := view d (build T d dom pick k)
    let R := view d (build T d dom pick (k+1))
    have step (u : Fin N) : R u = if u = v then
        readFrame d (frame T d dom pick v old) else old u := by
      simp only [R, old, v, build, dif_pos (show k < N from hk), view_cons]
    have keepRow (u : Fin N) (hu : v < u) : old u = R u := by
      rw [step, if_neg (ne_of_gt hu)]
    by_cases he : t = v
    · rw [he]
      refine ⟨old, keepRow, ?_⟩
      intro y i
      change R v y i = _
      rw [step, if_pos rfl, read_frame T d dom hall]
    · have hvt : v < t := by
        have hv : v.val = N-1-k := rfl
        have ht' : t.val ≠ v.val := fun h => he (Fin.ext h)
        omega
      have hv : v.val = N-1-k := rfl
      obtain ⟨J, heq, hh⟩ := ih (by omega) t (by omega)
      refine ⟨J, fun u hu => (heq u hu).trans (keepRow u (lt_trans hvt hu)), ?_⟩
      intro y i
      change R t y i = _
      rw [← keepRow t hvt]
      exact hh y i

/-- Only for comparing with the reference proof. No evaluator needs the
particular arbitrary letter in x0. -/
noncomputable def shadow (R : Reps N σ M) : Reps N σ M :=
  fun t y i w => if T.anc t w = true then R t y i w else x0 w

lemma decode_shadow (R : Reps N σ M) (k : ℕ) (x : Fin N → σ) (j : Fin N → Fin M) :
    T.decode k (shadow T R) x j = T.decode k R x j := by
  funext w
  rw [MarkovForest.decode, MarkovForest.decode]
  by_cases hw : w.val < k
  · rw [if_pos hw, if_pos hw]
  · simp only [hw, if_false, shadow, T.anc_top (Nat.le_of_not_gt hw), if_true]

lemma block_shadow (R : Reps N σ M) (t : Fin N) (x : Fin N → σ) (z : Blk N σ M) :
    T.blockAsg t (shadow T R) x z = T.blockAsg t R x z := by
  funext w
  cases hw : T.anc t w
  · rw [T.blockAsg_of_not_anc _ _ _ hw, T.blockAsg_of_not_anc _ _ _ hw]
  · rw [T.blockAsg_of_anc _ _ _ hw, T.blockAsg_of_anc _ _ _ hw]
    by_cases he : w = t
    · rw [if_pos he, if_pos he]
    · simp only [he, if_false, shadow, T.anc_top (T.succ_le_of_anc_ne hw he), if_true]

lemma gram_shadow (fs : Fin K → PairFactor N σ) (R : Reps N σ M) (t : Fin N)
    (y : Option σ) :
    gramTable T fs t (shadow T R) y = gramTable T fs t R y := by
  funext a b
  simp only [gramTable, T.binOracle_eq_gramTrue, MarkovForest.gramTrue,
    decode_shadow, block_shadow]

theorem archive_sweep (fs : Fin K → PairFactor N σ) (d : σ)
    (dom : List (Option σ)) (hall : ∀ y, y ∈ dom)
    (pick : Rule T M) (hv : Valid T fs pick) :
    Sweep T fs (shadow T (view d (build T d dom pick N))) := by
  let R := view d (build T d dom pick N)
  intro t
  obtain ⟨J,hj,he⟩ := histories T d dom hall pick N le_rfl t (by omega)
  refine ⟨pick t J, ?_, ?_⟩
  · intro y
    have hg : gramTable T fs t J y = gramTable T fs t R y := by
      funext a b
      simp only [gramTable, T.binOracle_eq_gramTrue, T.gramTrue_congr hj, R]
    rw [gram_shadow, ← hg]
    exact hv t J y
  · intro y i
    change (fun w => if T.anc t w = true then R t y i w else x0 w) = _
    rw [block_shadow, ← T.blockAsg_congr_reps hj]
    have h : R t y i = T.blockAsg t J (fun _ => d) (inflate T t (pick t J y i.val)) :=
      he y i
    rw [h, inflate_eq]
    exact T.merge_blockAsg J x0 (fun _ => d) _

theorem archive_error (fs : Fin K → PairFactor N σ) (d : σ)
    (dom : List (Option σ)) (hall : ∀ y, y ∈ dom)
    (pick : Rule T M) (hv : Valid T fs pick) :
    |rootAvg T (view d (build T d dom pick N)) (prodFactors (fun k => (fs k).toFactor)) -
      T.integralFactors (fun k => (fs k).toFactor)| ≤ (N : ℝ) / Real.sqrt (M : ℝ) := by
  have h := sweep_error T fs _ (archive_sweep T fs d dom hall pick hv)
  simpa only [rootAvg, decode_shadow] using h

namespace Input

variable {T : MarkovForest N σ} {fs : Fin K → PairFactor N σ}
    {A B : ℕ} (I : Input T fs A B)

/-- The integer prefix in chronological order, with no positivity or
distribution assumptions. Each update appends the next actual pick. -/
theorem prefix_picks {n : ℕ} (s : ℕ) (w : Fin (n+1) → ℤ) (G : Fin (n+1) → Fin (n+1) → ℤ)
    (j : ℕ) :
    TapeInt.zPrefix s w G j = (List.range j).map (intPick s w G) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    calc
      TapeInt.zPrefix s w G (j+1) = TapeInt.zPrefix s w G j ++ [intPick s w G j] := rfl
      _ = _ := by rw [ih, List.range_succ, List.map_append, List.map_singleton]

theorem prefix_read {n : ℕ} (s : ℕ) (w : Fin (n+1) → ℤ) (G : Fin (n+1) → Fin (n+1) → ℤ)
    (i : Fin M) :
    ((TapeInt.zPrefix s w G M)[i.val]?).getD 0 = intPick s w G i.val := by
  simp only [prefix_picks, List.getElem?_map, List.getElem?_range i.isLt,
    Option.map_some, Option.getD_some]

/-- Build one integer Gram table and one full prefix for this parent key.
The inner two maps read only stored picks and the previous archive. -/
@[noinline] def frameBatch (d : σ) (dom : List (Option σ)) (hall : ∀ y, y ∈ dom)
    (lab : Labelling T M) (t : Fin N) (R : Reps N σ M) : Frame N σ M :=
  dom.map fun y =>
    let Q := I.row dom hall t R y (lab t)
    let choices := TapeInt.zPrefix (A * M^(T.children t).card) Q.w Q.G M
    (y, (List.finRange M).map fun i =>
      let z := lab t ((choices[i.val]?).getD 0)
      let a := T.blockAsg t R (fun _ => d) (inflate T t z)
      (i, (List.finRange N).map fun w => (w,a w)))

theorem frameBatch_eq (d : σ) (dom : List (Option σ)) (hall : ∀ y, y ∈ dom)
    (lab : Labelling T M) (t : Fin N) (R : Reps N σ M) :
    I.frameBatch d dom hall lab t R = frame T d dom (I.picker dom hall lab) t R := by
  simp only [frameBatch, frame, picker, prefix_read]

def buildBatch (d : σ) (dom : List (Option σ)) (hall : ∀ y, y ∈ dom)
    (lab : Labelling T M) : ℕ → Archive N σ M
  | 0 => []
  | k+1 =>
    let old := buildBatch d dom hall lab k
    if h : k < N then
      let t : Fin N := ⟨N-1-k, by omega⟩
      (t, I.frameBatch d dom hall lab t (view d old)) :: old
    else old

theorem buildBatch_eq (d : σ) (dom : List (Option σ)) (hall : ∀ y, y ∈ dom)
    (lab : Labelling T M) (k : ℕ) :
    I.buildBatch d dom hall lab k = build T d dom (I.picker dom hall lab) k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [buildBatch, build, frameBatch_eq, ih]

/-- The actual provider, with its archives stored as nested lists. -/
def materialize (d : σ) (dom : List (Option σ)) (hall : ∀ y, y ∈ dom)
    (lab : Labelling T M) : Archive N σ M :=
  I.buildBatch d dom hall lab N

theorem materialize_cells (d : σ) (dom : List (Option σ)) (hall : ∀ y, y ∈ dom)
    (lab : Labelling T M) :
    archiveCells (I.materialize d dom hall lab) = N * (dom.length * (M * N)) :=
  by
    rw [materialize, buildBatch_eq]
    exact cells_build T d dom _ N le_rfl

theorem materialize_error (ha : 0 < A) (hb : 0 < B) (d : σ)
    (dom : List (Option σ)) (hall : ∀ y, y ∈ dom) (lab : Labelling T M) :
    |rootAvg T (view d (I.materialize d dom hall lab)) (prodFactors (fun k => (fs k).toFactor)) -
      T.integralFactors (fun k => (fs k).toFactor)| ≤ (N : ℝ) / Real.sqrt (M : ℝ) :=
  by
    rw [materialize, buildBatch_eq]
    exact archive_error T fs d dom hall _ (I.picker_valid ha hb dom hall lab)

end Input
end CriticalCounting.Integration.Tapes.Compact.DP
