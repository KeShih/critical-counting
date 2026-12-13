import CriticalCounting.Ising.SpineRoute

/-!
# A strict postorder evaluator

Each application of the local program sees only the materialized list of
its immediate child results; the recursive evaluator is not passed to the
program. When used for port tables, the list contains first-order entries,
not functions which rerun a child's selection procedure. The nondependent
parameter A is the type of one stored cell. No bound on the work *inside*
the supplied local program is asserted.

Integration notes (review). Scope (review 2026-12-13). This module provides generic, shape-recursive bookkeeping; no Ising object is instantiated. run evaluates a Program (address, shape, child values → value) bottom-up. It passes the program only a list of the immediate child results (List.ofFn, then invoke) and terminates by s.nodes. run_step and local_step state the semantic recursion: the program applied to the child results at every Visit-reachable address, with localResult as the mathematical name of the local result. save and view store a grid V → Fin N → Fin M → A as an association list. view_save (dom covering V, duplicates allowed) and cells_save (dom.length·N·M list cells) state the round trip and the cell count. run_correct shows that the snapshot-based (freeze) evaluation reads back exactly the function-based evaluation, for arbitrary repeated access to any child cell. 'Strict', '@[noinline]' and 'materialized' describe the compiled definitions only. They were observed in the helper's private IR/#eval receipts, which are not part of the release, and no theorem depends on the evaluation strategy. Entries are first-order only after freeze. With D = Grid the child list holds closures, so a cell function may recompute a picker; insert row-level caching before save. Not proved: that each address is evaluated once, or any relation between run and SpineRoute.jobs (postorder order and Nodup remain open there; a trace form of run_step would close them). Not instantiated: a Program whose cells are (PathPay weight, tidy PacketQ.Data) from SpinePacketTable.direct_graph. Also missing are any link to Positive.tables, Packed.stored or an Archive, and any lemma producing the next level's Pool/pick/buf or Catalogue ∧ Packaged. The Program type passes no frame data to children, which is the structural shape required by SpineRoute (C). The dependence of the picker on O/ψ (SpineMix (i)) is not addressed. Lookups are list scans; cell size is unbounded. view/save parallel Integration.Tapes.Materialized.view and Positive.Packed.snapshot. This project has no cost model.

Contributed through the Dot helper handoff resumed-forecast-20261213/ising-spine-materialize (sha256 3aab283b...; lint fix: unused simp argument removed); rechecked here.
-/

open Finset
set_option linter.unusedSectionVars false
namespace CriticalCounting.Ising.Spine.Route
open Retain Bundle

abbrev Program (D : Type) := Address → (s : PlaneShape) → (Fin (arity s) → D) → D

variable {D V A : Type} {N M : ℕ}

def locate (r : PlaneShape) : Address → PlaneShape
  | [] => r
  | ⟨s,j⟩ :: _ => topAt s j.val

theorem locate_eq {r s : PlaneShape} {τ : Address} (h : Visit r τ s) :
    locate r τ = s := by cases h <;> rfl

/-- This call boundary takes a *list* of already computed child values. -/
@[noinline] def invoke (zero : D) (R : Program D)
    (τ : Address) (s : PlaneShape) (kids : List D) : D :=
  R τ s (fun j => (kids[j.val]?).getD zero)

def run (zero : D) (R : Program D) (τ : Address) (s : PlaneShape) : D :=
  invoke zero R τ s (List.ofFn fun j : Fin (arity s) =>
    run zero R (Route.next τ s j) (topAt s j.val))
termination_by s.nodes
decreasing_by exact top_lt s _

theorem run_step (zero : D) (R : Program D) (τ : Address) (s : PlaneShape) :
    run zero R τ s = R τ s (fun j => run zero R (Route.next τ s j) (topAt s j.val)) := by
  rw [run, invoke]
  apply congrArg (R τ s)
  funext j
  rw [List.getElem?_ofFn, dif_pos j.isLt]
  rfl

/-- A mathematical name for the local result in the one root run.
It need not be implemented as a separate evaluation for each address. -/
def localResult (zero : D) (R : Program D) (r : PlaneShape) (τ : Address) : D :=
  run zero R τ (locate r τ)

theorem local_step (zero : D) (R : Program D)
    {r s : PlaneShape} {τ : Address} (h : Visit r τ s) :
    localResult zero R r τ = R τ s (fun j => localResult zero R r (Route.next τ s j)) := by
  rw [localResult, locate_eq h, run_step]
  rfl

/-- Neighbouring entries with a common port are stored together, by
length and sample. In the Ising application, A consists of a natural
weight and a packet with rows and a rational sign. -/
abbrev Grid (V A : Type) (N M : ℕ) := V → Fin N → Fin M → A
abbrev Snapshot (V A : Type) := List (V × List (List A))

variable [DecidableEq V]

@[noinline] def save (dom : List V) (R : Grid V A N M) : Snapshot V A :=
  dom.map fun v => (v, List.ofFn (fun i => List.ofFn (R v i)))

def view (zero : A) (T : Snapshot V A) : Grid V A N M :=
  fun v i j =>
    let rows := (T.lookup v).getD []
    let lineData := (rows[i.val]?).getD []
    (lineData[j.val]?).getD zero

theorem lookup_save (dom : List V) (R : Grid V A N M) (v : V) (hv : v ∈ dom) :
    (save dom R).lookup v = some (List.ofFn (fun i => List.ofFn (R v i))) := by
  induction dom with
  | nil => simp at hv
  | cons x xs ih =>
    by_cases h : v = x
    · subst x
      simp [save]
    · have hs : v ∈ xs := (List.mem_cons.mp hv).resolve_left h
      simpa [save,List.lookup_cons,beq_eq_false_iff_ne.mpr h] using ih hs

theorem view_save (zero : A) (dom : List V) (cover : ∀ v, v ∈ dom) (R : Grid V A N M) :
    view zero (save dom R) = R := by
  funext v i j
  simp [view,lookup_save dom R v (cover v)]

def cells (T : Snapshot V A) : ℕ :=
  (T.map (fun p => (p.2.map List.length).sum)).sum

theorem cells_save (dom : List V) (R : Grid V A N M) :
    cells (save dom R) = dom.length * (N*M) := by
  induction dom with
  | nil => simp [cells,save]
  | cons x xs ih =>
    change (List.map List.length (List.ofFn fun i => List.ofFn (R x i))).sum +
      cells (save xs R) = _
    rw [ih,List.map_ofFn,Fin.sum_ofFn]
    simp [List.length_ofFn, add_mul, add_comm]

def freeze (zero : A) (dom : List V) (R : Program (Grid V A N M)) :
    Program (Snapshot V A) :=
  fun τ s kids => save dom (R τ s (fun j => view zero (kids j)))

/-- Evaluate the entire plan from a first-order result at each recursive
return. This equality is for arbitrary repeated and random-access reads
of any child, including entry rows not used by the final root readout. -/
theorem run_correct (zero : A) (dom : List V) (cover : ∀ v, v ∈ dom)
    (R : Program (Grid V A N M)) (τ : Address) (s : PlaneShape) :
    view zero (run [] (freeze zero dom R) τ s) =
      run (fun _ _ _ => zero) R τ s := by
  rw [run_step, freeze, view_save zero dom cover, run_step (fun _ _ _ => zero) R τ s]
  apply congrArg (R τ s)
  funext j
  exact run_correct zero dom cover R (Route.next τ s j) (topAt s j.val)
termination_by s.nodes
decreasing_by exact top_lt s _

theorem run_cells (zero : A) (dom : List V) (R : Program (Grid V A N M))
    (τ : Address) (s : PlaneShape) :
    cells (run [] (freeze zero dom R) τ s) = dom.length * (N*M) := by
  rw [run_step, freeze, cells_save]

end CriticalCounting.Ising.Spine.Route
