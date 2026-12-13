import CriticalCounting.Ising.SpineMaterialize
import CriticalCounting.Ising.SpinePathPool
import CriticalCounting.Ising.SpinePathStore
import CriticalCounting.Ising.SpinePacketTable
import CriticalCounting.Ising.SpinePlan

/-!
# Strict evaluation of a signed catalogue

The computational input is a supplier of augmented root paths, not
a supplier of estimates or analytic trees. Every incoming row uses the
same immediate-child snapshots, independently of the entry state. Only
the empirical integer weights and packets occur in those snapshots.
The recursive decoder of full records below is used only in proofs.

Integration notes (review). Scope (review 2026-12-13). This module instantiates SpineMaterialize's Route.Program with cells (PathPay weight : ℕ, tidy PacketQ.Data).

`program` reads a single PathStore per active row, drawn by a free input `draw : Address → s → child sheets → port → PathStore`. Both the weights PathPay.weights G pf ps U x rank s paths and the packets readPackets G pf ps x q s (packets C) paths come from paths := viewStore s (draw τ s C x). Rows with b s x = 0 are blank and do not use draw.

`strict_eq` (strict = freeze blank dom program) and `solve_eq` (under cover, solve r p = read (sheet r []) p) are extensional equalities. `catalogue r` is a SpinePlan.Table, with nn/sub from PathPay.prob_nn and prob_sum_le. Its prob is the cast of the sheet weights and its pick is a proof-only decoder `records`. It is exterior-independent by construction and indexed by the root shape r. `decode_step`, `prob_step`, `packet_step` and `zero_step` are one-step unfoldings at Visit-reachable rows. They state that at a live row r = prob(weights u), pick = unpackTree … (childIds (catalogue r) τ s) (u i) and packets = readPackets (packets (kids r τ s)) u, where u = viewStore (draw …). This is the shape of direct_graph's conclusion with P := childPool, pick := childIds and buf := packets (kids …). Under root-row Stored, `read_cast` identifies read with Mix.profile … ∅. It is not composed with solve_eq into (solve dom r p : ℝ) = output (catalogue r) [] p ∅.

Not proved, and all needed before Plan.root can feed stored_query:
- hu for draw (viewStore (draw τ s (kids r τ s) x) k = Positive.tables (Trace k P) (p k) (rootAt k (arity s)) none). This is the SpineInstall(ed) picker-agreement item; draw is still a named input.
- The link of b to z (intended b := z₀, z := masses = cast z₀, so b s x = 0 ↔ z s x = 0).
- Supported and Checks for catalogue r. Checks needs, for every O with exactAvoid O = Φ τ x: Minimizes for that O (the congruence lemma is untouched; O-independence of the Table only relocates it into hu/hp), Oracle O ψ ζ, hQ via stored_floor, hs, NP·(arity s+1) ≤ L and [NeZero M].
- The induction building child Catalogue ∧ Packaged from direct_graph at lower levels.
- The definitional bridge childPool (catalogue r) τ s = PathPool.pool (weights (kids r τ s)).
- The est s := solve dom s p corollary with M = SpineSchedule.samples.

Integers are the weights only; packet signs are rationals that tidy scales to integers. 'Strict', '@[noinline]', 'one PathStore per active row' and 'no draw in the inactive branch' come from the helper's private IR receipts. They are not theorems and are not part of the release. Here the decoder `records` reads draw at inactive rows too, which is harmless because prob = 0 there. Evaluation once per address is not proved, and solve recomputes the run per port and per shape. Child sheets reach draw as list-lookup closures. dom must be a computable covering list. Generic names (read, step, weight, weights, records, sheet, kids, program, solve, blank, catalogue) now live in Spine.Plan beside SpinePlan/SpineCascade/SpineSchedule. This closes SpineMaterialize's 'not instantiated Program' item and SpinePathPool's 'Table from Address-indexed weights' item. It also gives SpinePathStore its Program/PathPay.weights link (but not a link to direct_graph or PathPool). This project has no cost model. Review finding (major, scope): all sampling is in the free input `draw`; no theorem ties viewStore (draw …) to Positive.tables of a minimizing picker (direct_graph's hu), so Supported and Checks for `catalogue r` are not proved and Plan.root cannot yet be applied to it.

Contributed through the Dot helper handoff resumed-forecast-20261213/ising-spine-program (sha256 23ae9015...); rechecked here.
-/

open Finset
set_option linter.unusedSectionVars false
namespace CriticalCounting.Ising.Spine.Plan
open Retain Bundle Route Device AncestorMask Siblings Proposal PortEvents
open WeightedMultigraph

abbrev Cell (V : Type) := ℕ × PacketQ.Data V
abbrev Buffer (V : Type) (N M : ℕ) := Grid V (Cell V) N M
abbrev Records (V E : Type) (N M : ℕ) := V → (Fin N × Fin M) → Retain.Tree E

variable {V E : Type} {m N M : ℕ}

def blank (V : Type) : Cell V := (0,PacketQ.zeroSlot V)
def weight (R : Buffer V N M) (x : V) (k : Fin N) (i : Fin M) : ℕ := (R x k i).1
def packetAt (R : Buffer V N M) (x : V) (i : Fin N × Fin M) : PacketQ.Data V :=
  (R x i.1 i.2).2

def weights (C : Fin m → Buffer V N M) := fun j => weight (C j)
def packets (C : Fin m → Buffer V N M) := fun j => packetAt (C j)

def contribution [DecidableEq V] (a : PacketQ.Data V) : ℚ :=
  PacketQ.bitQ a.rows a.rows * a.sign

def read [DecidableEq V] (R : Buffer V N M) (x : V) : ℚ :=
  ∑ i : Fin N × Fin M, PathPay.prob (weight R x) i * contribution (packetAt R x i)

variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

theorem contribution_cast (H : WeightedMultigraph V E) (ord : V → Finset E → List V)
    (w : E → ℝ) (v : V) (t : Retain.Tree E) (a : PacketQ.Data V)
    (h : PacketQ.Stored H ord w v t a) :
    (contribution a : ℝ) = signal H ord w (v,∅) t := by
  rw [contribution,Rat.cast_mul,PacketQ.bitQ_cast,h.1,h.2,signal_good]
  have hh : AncestorMask.Good ∅ 0 (treeRows ord v t) ↔ Allows (treeRows ord v t) (treeRows ord v t) := by
    simp [AncestorMask.Good, AncestorMask.Safe, Allows]
  unfold bit flag
  by_cases hg : AncestorMask.Good ∅ 0 (treeRows ord v t)
  · rw [if_pos (hh.mp hg), if_pos hg]
  · rw [if_neg (mt hh.mpr hg), if_neg hg]

theorem read_cast (H : WeightedMultigraph V E) (ord : V → Finset E → List V)
    (w : E → ℝ) (v : V) (R : Buffer V N M) (d : Records V E N M)
    (h : ∀ i, (PathPay.prob (weight R v) i : ℝ) ≠ 0 →
      PacketQ.Stored H ord w v (d v i) (packetAt R v i)) :
    (read R v : ℝ) = Mix.profile H ord w
      (fun x i => (PathPay.prob (weight R x) i : ℝ)) d v ∅ := by
  rw [read,Rat.cast_sum,Mix.profile]
  refine sum_congr rfl fun i _ => ?_
  rw [Rat.cast_mul]
  by_cases hi : (PathPay.prob (weight R v) i : ℝ) = 0
  · rw [hi, zero_mul, zero_mul]
  · rw [contribution_cast H ord w v (d v i) _ (h i hi)]

variable {Δ B : ℕ} (G : WeightedMultigraph V E) (pf ps : E → Fin Δ)
  (U : Finset (V × Fin Δ)) (rank : XDart V E Δ → ℕ)
  (q : E → ℚ) (b : PlaneShape → (V × Fin Δ) → ℚ)

local notation "Port" => V × Fin Δ
local notation "NP" => Fintype.card (V × Fin Δ)
local notation "ID" => Fin NP × Fin M
local notation "Sheet" => Buffer Port NP M
local notation "Decode" => Records Port (XEdge V E Δ) NP M

abbrev Draw (V E : Type) [Fintype V] (Δ B M : ℕ) :=
  Address → (s : PlaneShape) → (Fin (arity s) → Buffer (V × Fin Δ) (Fintype.card (V × Fin Δ)) M) →
  V × Fin Δ → PacketQ.Direct.PathStore V E Δ B (Fintype.card (V × Fin Δ)) M s

variable (draw : Draw V E Δ B M)

def decoded (τ : Address) (s : PlaneShape) (C : Fin (arity s) → Sheet) (x : Port) :=
  PacketQ.Direct.viewStore s (draw τ s C x)

/-- The inactive branch never requests paths. The path supplier is
invoked without an exterior, a full tree, or an inherited obstacle. -/
def program : Program Sheet := fun τ s C x =>
  if b s x = 0 then fun _ _ => blank Port else
  let paths := decoded draw τ s C x
  fun k i =>
    (PathPay.weights G pf ps U x rank s paths k i,
      PacketQ.readPackets G pf ps x q s (packets C) paths (k,i))

/-- The path store is fully constructed outside this noinline boundary.
A single array of actual paths feeds both weights and signed packets. -/
@[noinline] def forceRow (x : Port) (s : PlaneShape) (C : Fin (arity s) → Sheet)
    (u : PacketQ.Direct.PathStore V E Δ B NP M s) : List (List (Cell Port)) :=
  let paths := PacketQ.Direct.viewStore s u
  List.ofFn fun k : Fin NP => List.ofFn fun i : Fin M =>
    (PathPay.weights G pf ps U x rank s paths k i,
      PacketQ.readPackets G pf ps x q s (packets C) paths (k,i))

def strict (dom : List Port) : Program (Snapshot Port (Cell Port)) := fun τ s K =>
  let C : Fin (arity s) → Sheet := fun j => view (blank Port) (K j)
  dom.map fun x => (x, if b s x = 0 then
      List.ofFn (fun _ : Fin NP => List.ofFn (fun _ : Fin M => blank Port))
    else forceRow G pf ps U rank q x s C (draw τ s C x))

theorem strict_eq (dom : List Port) : strict G pf ps U rank q b draw dom =
    freeze (blank Port) dom (program G pf ps U rank q b draw) := by
  funext τ s K
  unfold strict freeze save
  apply List.map_congr_left
  intro x _
  by_cases h : b s x = 0 <;> simp [h,program,forceRow,decoded]

def solve (dom : List Port) (r : PlaneShape) (p : Port) : ℚ :=
  read (N := NP) (M := M) (view (blank Port)
    (run [] (strict G pf ps U rank q b draw dom) [] r)) p

noncomputable section
local notation "Prog" => program G pf ps U rank q b draw
local notation "Empty" => (fun _ _ _ => blank Port)

def sheet (r : PlaneShape) (τ : Address) : Sheet :=
  localResult Empty Prog r τ

local notation "Sheets" => sheet G pf ps U rank q b draw

theorem solve_eq (dom : List Port) (cover : ∀ x, x ∈ dom) (r : PlaneShape) (p : Port) :
    solve G pf ps U rank q b draw dom r p = read (Sheets r []) p := by
  rw [solve,strict_eq,run_correct (blank Port) dom cover]
  rfl

def kids (r : PlaneShape) (τ : Address) (s : PlaneShape) : Fin (arity s) → Sheet :=
  fun j => Sheets r (Route.next τ s j)

local notation "Children" => kids G pf ps U rank q b draw

def decodeAt (r : PlaneShape) : Program Decode :=
  fun τ s d x i =>
    let u := decoded draw τ s (Children r τ s) x
    Bundle.unpackTree (B := B) G pf ps x s d (u i.1 i.2)

def records (r : PlaneShape) (τ : Address) : Decode :=
  localResult (fun _ _ => ⟨∅,.nil⟩) (decodeAt G pf ps U rank q b draw r) r τ

local notation "Ids" => records G pf ps U rank q b draw

/-- Assign a single semantic tree to each stored ID without evaluating
that tree. Off-support IDs can have arbitrary decoded values. -/
def catalogue (r : PlaneShape) : Table Port (XEdge V E Δ) ID where
  prob τ x i := PathPay.prob (weight (Sheets r τ) x) i
  pick := Ids r
  nn _ _ _ := PathPay.prob_nn _ _
  sub _ _ := PathPay.prob_sum_le _

local notation "Tab" => catalogue G pf ps U rank q b draw

theorem step {r s : PlaneShape} {τ : Address} (h : Visit r τ s) :
    Sheets r τ = Prog τ s (Children r τ s) :=
  local_step Empty Prog h

theorem decode_step {r s : PlaneShape} {τ : Address} (h : Visit r τ s)
    (x : Port) (i : ID) :
    (Tab r).pick τ x i =
      Bundle.unpackTree (B := B) G pf ps x s (childIds (Tab r) τ s)
        (decoded draw τ s (Children r τ s) x i.1 i.2) := by
  change Ids r τ x i = _
  rw [records,local_step _ _ h]
  rfl

theorem prob_step {r s : PlaneShape} {τ : Address} (h : Visit r τ s)
    (x : Port) (hx : b s x ≠ 0) :
    (Tab r).prob τ x = fun i : ID =>
      (PathPay.prob (PathPay.weights G pf ps U x rank s (decoded draw τ s (Children r τ s) x)) i : ℝ) := by
  funext i
  change (PathPay.prob (weight (Sheets r τ) x) i : ℝ) = _
  have he : weight (Sheets r τ) x =
      PathPay.weights G pf ps U x rank s (decoded draw τ s (Children r τ s) x) := by
    funext k j
    rw [step G pf ps U rank q b draw h]
    simp only [weight,program,if_neg hx]
  rw [he]

theorem packet_step {r s : PlaneShape} {τ : Address} (h : Visit r τ s)
    (x : Port) (hx : b s x ≠ 0) (i : ID) :
    packetAt (Sheets r τ) x i =
      PacketQ.readPackets G pf ps x q s (packets (Children r τ s))
        (decoded draw τ s (Children r τ s) x) i := by
  rw [step G pf ps U rank q b draw h]
  simp only [packetAt,program,if_neg hx]

theorem zero_step {r s : PlaneShape} {τ : Address} (h : Visit r τ s)
    (x : Port) (hx : b s x = 0) (i : ID) :
    (Tab r).prob τ x i = 0 := by
  change (PathPay.prob (weight (Sheets r τ) x) i : ℝ) = 0
  have he : weight (Sheets r τ) x = fun _ _ => 0 := by
    funext k j
    rw [step G pf ps U rank q b draw h]
    simp only [weight,program,if_pos hx,blank]
  rw [he,PathPay.prob_zero, Rat.cast_zero]

end
end CriticalCounting.Ising.Spine.Plan
