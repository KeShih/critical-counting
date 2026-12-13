import CriticalCounting.Ising.SpineActiveLabels
import CriticalCounting.Integration.Tapes.Materialized

/-!
# Strict positive-support batches

One installed archive is passed to the next frame, and one integer grid
and one prefix are constructed per parent key. The row function need not
be invariant under changing data outside the installed subtrees: pad the
input history before calling it. This gives equality to the reference
Positive.tables with an explicit minimizing picker, including all ties.

Integration notes (review). For any supplied Positive.Archive P, this module gives compiled code. Packed.stored builds the archive bottom-up over nodes N−1..0. Each frame makes one P call and one integer prefix zPrefix per parent key, on a snapshot of the stored history: installed subtree entries are kept and the caller's letter d is written elsewhere. kernel_snapshot shows that the joint kernel reads only installed subtree data. Hence padded_minimizes: padded P is an exactly minimizing Picker, ties included, for every Archive. stored_eq and exact_table identify the archive (up to the proof-only shadow) with Positive.tables (padded P), i.e. the noncomputable Compact.mkReps reference. root gives the whole root row with no shadow and no permutation when r is an ancestor of every vertex (e.g. SpineRootID.ancestor). With P = BinaryGram.rows code I D E J M … and dom = BinaryGram.parents code, this closes, relative to supplied computable T, I, J, code, psi, p and d, the open items 'the sweep goes through the noncomputable Compact.mkReps' (SpineActiveLabels/SpineBinaryGram) and 'Grid.pick reruns the greedy prefix for each index'. The following are not done here. No def composing stored with rows is given, and there is no concrete Ising-row T, I, J or psi and no #eval. No theorem gives support plus Component for view d (stored … N) r none. That would combine root, SpineRootID.ancestor/raw_support/transport and padded_minimizes. SpineRootID.archive_component is stated for integerPick ar, not padded P, and their equality for rows (which holds since cells are exact casts) is unproved. ψ = psi/p by fiat, and Oracle E ψ ζ is a hypothesis, with no link to SpineScalar. rows needs pair-factor tests (hf, hg), which are not shown for the micro-trace tests. line_keys' degree ≤ 1 is not discharged. Pool.Swap/Pool.Hybrid, the decoder identity, the floor γ and the row chain remain open. stored_cells counts list entries. 'First-order', '@[noinline]', 'one P call and one prefix per key' and the helper's generated-C audit describe the shape of the definitions only. Lookups still go through snapshot over view (list scans), and each rows call reruns Input.entry per pair entry. This project has no cost model. stored/frame/padded parallel Materialized's buildBatch/frameBatch for the positive two-objective Rule.

Contributed through the Dot helper handoff resumed-forecast-20261213/ising-spine-positive-batch (sha256 a88bb20a...); rechecked here.
-/

open Finset
open CriticalCounting.Integration
open CriticalCounting.Integration.Tapes
open CriticalCounting.Integration.Tapes.MarkovForest
open CriticalCounting.Integration.Tapes.Compact
set_option linter.unusedSectionVars false
namespace CriticalCounting.Ising.Spine.Positive.Packed

variable {N M K L : ℕ} [NeZero M] {σ Z A : Type}
  [Fintype σ] [DecidableEq σ] [Nonempty σ] [Fintype Z] [DecidableEq A]
  (T : MarkovForest N σ) (D : Tests N K L σ A) (E : Exterior Z A) (ψ : Finset A → ℝ)
  (d : σ) (dom : List (Option σ)) (P : Positive.Archive T D E ψ M)

/-- Only already installed subtree entries may affect the selector. -/
def snapshot (t : Fin N) (R : Reps N σ M) : Reps N σ M :=
  fun u y i w => if t < u ∧ T.anc u w = true then R u y i w else d

theorem snapshot_eq (t : Fin N) {J W : Reps N σ M}
    (h : ∀ u, t < u → DP.shadow T J u = W u) :
    snapshot T d t J = snapshot T d t (restrictAbove t W) := by
  funext u y i w
  by_cases hu : t < u
  · rw [snapshot, snapshot, restrictAbove_of_lt _ hu, ← h u hu]
    by_cases hw : T.anc u w = true <;> simp [hu,hw,DP.shadow]
  · simp [snapshot,hu]

theorem kernel_shadow (t : Fin N) (y : Option σ) (R : Reps N σ M) :
    kernel T t y D E (DP.shadow T R) ψ = kernel T t y D E R ψ := by
  funext v w
  simp only [kernel, Cut.table, Cut.U, Cut.V, pairValue, jointCut, blockG,
    DP.decode_shadow, DP.block_shadow]

theorem kernel_snapshot (t : Fin N) (y : Option σ) (R : Reps N σ M) :
    kernel T t y D E (snapshot T d t R) ψ = kernel T t y D E R ψ := by
  rw [← kernel_shadow T D E ψ t y (snapshot T d t R), ← kernel_shadow T D E ψ t y R]
  refine kernel_congr T t y D E _ ψ ?_
  intro u hu
  funext v i w
  by_cases hw : T.anc u w = true <;> simp [DP.shadow, snapshot, hu, hw]

def padded : Picker T M := fun t R y k =>
  let Q := P t (snapshot T d t R) y
  Q.e (intPick Q.W Q.mass Q.cell k)

theorem padded_minimizes : Minimizes T D E ψ (padded T D E ψ d P) := by
  intro t R y
  rw [← kernel_snapshot T D E ψ d t y R]
  exact (P t (snapshot T d t R) y).minimizes

def raw : Rule T M := fun t R y k => (padded T D E ψ d P t R y k).val

/-- The inner map reads a stored prefix, never a function that recomputes
the preceding prefixes or the row. -/
@[noinline] def frame (t : Fin N) (R : Reps N σ M) : DP.Frame N σ M :=
  let W := snapshot T d t R
  dom.map fun y =>
    let Q := P t W y
    let choices := TapeInt.zPrefix Q.W Q.mass Q.cell M
    (y, (List.finRange M).map fun i =>
      let z := (Q.e ((choices[i.val]?).getD 0)).val
      let a := T.blockAsg t R (fun _ => d) (DP.inflate T t z)
      (i, (List.finRange N).map fun w => (w,a w)))

theorem frame_eq (t : Fin N) (R : Reps N σ M) :
    frame T D E ψ d dom P t R = DP.frame T d dom (raw T D E ψ d P) t R := by
  simp only [frame, DP.frame, raw, padded, DP.Input.prefix_read]

def stored : ℕ → DP.Archive N σ M
  | 0 => []
  | k+1 =>
    let old := stored k
    if h : k < N then
      let t : Fin N := ⟨N-1-k, by omega⟩
      (t, frame T D E ψ d dom P t (DP.view d old)) :: old
    else old

theorem stored_eq (k : ℕ) :
    stored T D E ψ d dom P k = DP.build T d dom (raw T D E ψ d P) k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [stored, DP.build, frame_eq, ih]

theorem stored_cells :
    DP.archiveCells (stored T D E ψ d dom P N) = N * (dom.length * (M * N)) := by
  rw [stored_eq]
  exact DP.cells_build T d dom _ N le_rfl

/-- At step k+1, there is exactly one additional frame, atomically
computed from the view of the preceding k frames. -/
theorem single_step (k : ℕ) (hk : k < N) :
    let old := stored T D E ψ d dom P k
    let t : Fin N := ⟨N-1-k,by omega⟩
    stored T D E ψ d dom P (k+1) =
      (t, frame T D E ψ d dom P t (DP.view d old)) :: old := by
  simp only [stored, dif_pos hk]

/-- Equality to the very picker used by the mathematical replacement
theorems, not just agreement of the objective optimum. -/
theorem exact_table (hall : ∀ y, y ∈ dom) :
    DP.shadow T (DP.view d (stored T D E ψ d dom P N)) =
      tables T (padded T D E ψ d P) := by
  rw [stored_eq]
  let R := DP.view d (DP.build T d dom (raw T D E ψ d P) N)
  let W := tables T (padded T D E ψ d P)
  suffices h : ∀ k : ℕ, ∀ t : Fin N, N-k ≤ t.val → DP.shadow T R t = W t from
    funext (fun t => h N t (by omega))
  intro k
  induction k with
  | zero => intro t ht; omega
  | succ k ih =>
    intro t ht
    obtain ⟨J,hj,he⟩ := DP.histories T d dom hall (raw T D E ψ d P) N le_rfl t (by omega)
    have high (u : Fin N) (hu : t < u) : DP.shadow T J u = W u := by
      have hh : J u = R u := hj u hu
      refine Eq.trans ?_ (ih u (by omega))
      funext v i w
      simp only [DP.shadow, hh]
    have same : padded T D E ψ d P t J = padded T D E ψ d P t (restrictAbove t W) := by
      unfold padded
      rw [snapshot_eq T d t high]
    funext y i
    have hrow : R t y i = T.blockAsg t J (fun _ => d)
        (DP.inflate T t (raw T D E ψ d P t J y i.val)) := he y i
    change (fun w => if T.anc t w = true then R t y i w else x0 w) = W t y i
    rw [hrow, T.merge_blockAsg, ← DP.block_shadow T J, T.blockAsg_congr_reps high]
    simp only [raw, same, DP.inflate_eq]
    exact (installed T t (padded T D E ψ d P) y i).symm

/-- The whole root row is usable directly, with no shadow and no arbitrary
representative readout permutation in the executable function. -/
theorem root (hall : ∀ y, y ∈ dom) (r : Fin N) (hr : ∀ w, T.anc r w = true) :
    DP.view d (stored T D E ψ d dom P N) r =
      tables T (padded T D E ψ d P) r := by
  rw [← exact_table T D E ψ d dom P hall]
  funext y i w
  simp only [DP.shadow, hr, if_true]

end CriticalCounting.Ising.Spine.Positive.Packed
