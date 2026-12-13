import CriticalCounting.Ising.PortEvents.GraphFirst
import CriticalCounting.Ising.SpinePacketWitness
import CriticalCounting.Ising.SpinePositiveBatch
import CriticalCounting.Ising.SpineRootID

/-!
# Integer positive archive from local guarded packet readers

Only the acceptance input, local rational packets, a finite alphabet
code and an integer mask column are used as data. The signed channel
reuses the acceptance kernel. The executable archive returns literal
root IDs, independently of any representation of the exterior law.

Integration notes (review). Scope (review 2026-12-13). This module instantiates SpineActiveLabels/BinaryGram.rows for guarded rational packet readers. `measured` is a test bundle with rational guarded signed entries, and `measured_eq` identifies it with Bundle.compile (readBound r) fs hf, the shape of SpinePacketWitness.totalTests. `signedInput` reuses the acceptance kernel I and scales the guarded pair/unary entries by c; its `pair` duplicates SpinePacketTable.signedInt. `entries` is a concrete Positive.Archive with dom = BinaryGram.parents code and a dummy exterior. The dummy is harmless because Minimizes does not read E (RootID.same_picker holds by definition). `minimized` composes Packed.padded_minimizes, same_picker, Packed.root and RootID.ancestor: for a single-root forest and any actual exterior O, the compiled root row view d (Packed.stored … N) u none equals Positive.tables T g u none for a picker g (= Packed.padded) minimizing for (T, measured, O, ψ). `transported` restates it after T = T', D = D' (subst only). So, for one trace length, this supplies the hu form that SpinePacketTable.direct_graph needs for the compiled archive. It makes SpineRootID/SpinePositiveBatch's 'padded rows = integerPick rows' unnecessary for that route, but does not prove it. Not stated here: the instantiation of direct_graph over all k : Fin NP (T := Trace k P, D' := Ds k via measured_eq, p by choice, front_one, rootAt) — deferred to SpinePacketPaths — and the support/Component corollary for the compiled root row. Pending inputs: a computable acceptance DP.Input I for the lifted gate factors; a computable forest T (Micro.physical is noncomputable with real b, S); hr, which is available as SpinePacketTable.all_signs at c = signScale q (s.nodes+1) but is not wired; code σ ≃ Fin h and the default d; psi, p, hψ (ψ = psi/p by fiat) with Oracle O ψ ζ for the same ψ; and the degree ≤ 1 hypothesis of queries_bound (a restatement of line_keys). The data used also include the forest's combinatorial structure (children, ancestors) and the scales a, b, c. 'Executable', 'first-order record', 'the same let-bound archive' and the archive/key counts describe definitions and list sizes, not running time. This project has no cost model. Review findings (major, scope): this module does not close SpinePacketTable.direct_graph's compiled-archive boundary; the family over k : Fin NP (T := Trace k P, D := Ds k via measured_eq, the choice of picker, front_one, rootAt.val = 0) is not stated. The forest T must itself be computable for `record` to be executable at the physical instance (Micro.physical is defined noncomputably from real data), and the acceptance Input must give an integer kernel exactly equal to κ·a for that forest; neither is established.

Contributed through the Dot helper handoff resumed-forecast-20261213/ising-spine-packet-gram (sha256 042db3fd...; 17 #print lines removed); rechecked here.
-/
open Finset
open CriticalCounting.Integration
open CriticalCounting.Integration.Tapes
open CriticalCounting.Integration.Tapes.Compact
set_option linter.unusedSectionVars false

namespace CriticalCounting.Ising.Spine.PacketQ.Direct

open PortEvents Denominators

variable {N K : ℕ} {σ A : Type} [DecidableEq A]

def slot (N : ℕ) : Fin (N*N+N) → Fin N × Fin N :=
  Fin.append finProdFinEquiv.symm (fun i => (i,i))

variable (r : Fin N → σ → Data A)

/-- Ordered pair slots, including self-pairs, then the unary signs. -/
def signs (j : Fin (N*N+N)) : PairFactor N σ where
  a := (slot N j).1
  b := (slot N j).2
  φ x y := (factorQ (guards r) j x y : ℝ)
  abs_le x y := by
    rw [guards_cast]
    exact (Bundle.factors (readBound r) j).abs_le _ _

theorem slot_eq (j : Fin (N*N+N)) :
    slot N j = ((Bundle.factors (readBound r) j).a,(Bundle.factors (readBound r) j).b) := by
  unfold slot Bundle.factors
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · rw [Fin.append_left, Fin.append_left]
    rfl
  · rw [Fin.append_right, Fin.append_right]
    rfl

theorem signs_eq (j : Fin (N*N+N)) : signs r j = Bundle.factors (readBound r) j :=
  RationalPort.query_eq _ _ (congrArg Prod.fst (slot_eq r j))
    (congrArg Prod.snd (slot_eq r j)) (funext fun x => funext fun y => guards_cast r j x y)

variable (f : Fin K → PairFactor N σ) (hf : ∀ i y, 0 ≤ (f i).toFactor.φ y)

def measured : Positive.Tests N K (N*N+N) σ A where
  accept i := (f i).toFactor
  signed i := (signs r i).toFactor
  nonneg := hf
  emit := PacketQ.emit (guards r)

theorem measured_eq : measured r f hf = Bundle.compile (readBound r) f hf := by
  unfold measured Bundle.compile
  rw [show signs r = Bundle.factors (readBound r) from funext (signs_eq r)]
  rfl

variable [Fintype σ] [DecidableEq σ] [Nonempty σ] {T : MarkovForest N σ}
  {a b c h M : ℕ} [NeZero M] {fs : Fin K → PairFactor N σ}
  (I : DP.Input T fs a b) (hr : ∀ i x, Denominators.Clears c ((r i x).sign : ℝ))

def signedInput : DP.Input T (signs r) a c where
  kern := I.kern
  pair j x y := RationalPort.scaled c (factorQ (guards r) j x y)
  hk := I.hk
  hp j x y := RationalPort.scaled_cast (guards_clear r hr j x y)

def trivialExterior (A : Type) : Positive.Exterior Unit A where
  π _ := 0
  nonneg _ := le_rfl
  mass := by simp
  outside _ := 0
  bounded _ := by simp
  blocked _ := ∅

variable (code : σ ≃ Fin h) (d : σ) (hf₀ : ∀ i y, 0 ≤ (fs i).toFactor.φ y)
  (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
  (ψ : Finset A → ℝ) (psi : Finset A → ℤ) {p : ℕ}
  (hp : 0 < p) (hψ : ∀ S, ψ S * (p : ℝ) = (psi S : ℝ))

local notation "D" => measured r fs hf₀
local notation "Z" => trivialExterior A
local notation "Parents" => Positive.BinaryGram.parents code

def entries (m : ℕ) [NeZero m] : Positive.Archive T D Z ψ m :=
  Positive.BinaryGram.rows code I D Z (signedInput r I hr) m rfl rfl ha hb hc d ψ psi hp hψ

local notation "Empirical" => entries r I hr code d hf₀ ha hb hc ψ psi hp hψ

/-- Stored means a finite archive populated in descending vertex order.
The root is looked up at the missing-parent key. -/
def outputs (m : ℕ) [NeZero m] (u : Fin N) : Fin m → Fin N → σ :=
  DP.view d (Positive.Packed.stored T D Z ψ d Parents (Empirical m) N) u none

variable {W : Type} [Fintype W] (O : Positive.Exterior W A)

local notation "PathsOut" => outputs r I hr code d hf₀ ha hb hc ψ psi hp hψ

/-- A picker witnessing correctness is not an input to outputs. -/
theorem minimized (u : Fin N) (hu : u.val = 0) (h1 : (T.front 0).card = 1) :
    ∃ g : Positive.Picker T M, Positive.Minimizes T D O ψ g ∧
      PathsOut M u = Positive.tables T g u none := by
  let g := Positive.Packed.padded T D Z ψ d (Empirical M)
  refine ⟨g, ?_, ?_⟩
  · exact RootID.same_picker T D Z O ψ g
      (Positive.Packed.padded_minimizes T D Z ψ d (Empirical M))
  · exact congrFun (Positive.Packed.root T D Z ψ d Parents (Empirical M)
      (Positive.BinaryGram.parents_mem code) u (RootID.ancestor T u hu h1)) none

theorem transported (u : Fin N) (hu : u.val = 0)
    (T' : MarkovForest N σ) (hT : T = T') (h1 : (T'.front 0).card = 1)
    (D' : Positive.Tests N K (N*N+N) σ A) (hD : D = D') :
    ∃ g : Positive.Picker T' M, Positive.Minimizes T' D' O ψ g ∧
      PathsOut M u = Positive.tables T' g u none := by
  subst T'
  subst D'
  exact minimized r I hr code d hf₀ ha hb hc ψ psi hp hψ O u hu h1


/-- Return all M × N root symbols in a first-order value, not a
partially applied provider that would rebuild the archive when queried. -/
@[noinline] def record (m : ℕ) [NeZero m] (u : Fin N) : List (List σ) :=
  let table₀ := Positive.Packed.stored T D Z ψ d Parents (Empirical m) N
  List.ofFn fun i : Fin m =>
    List.ofFn fun j : Fin N => DP.view d table₀ u none i j

theorem record_eq (m : ℕ) [NeZero m] (u : Fin N) :
    record r I hr code d hf₀ ha hb hc ψ psi hp hψ m u =
      List.ofFn fun i => List.ofFn (PathsOut m u i) := rfl

theorem archive_cells (m : ℕ) [NeZero m] :
    DP.archiveCells (Positive.Packed.stored T D Z ψ d Parents (Empirical m) N) =
      N * ((h+1) * (m*N)) := by
  rw [Positive.Packed.stored_cells, Positive.BinaryGram.parents_length]

/-- Number of mask-column keys in the grid calls for one layer.
An entry can be a multiset repeat; no reuse of such keys is assumed. -/
def queries (m : ℕ) [NeZero m] :=
  ∑ i, ∑ v : Option σ,
    (DP.pairKeys (Positive.BinaryGram.width code I i v m - 1 + 1)).length

include ha in
theorem queries_bound (m : ℕ) [NeZero m] (hL : ∀ i, (T.children i).card ≤ 1) :
    queries I code m ≤ N * (h+1) * (h*m)^2 :=
  Positive.BinaryGram.line_keys code I m ha hL

end CriticalCounting.Ising.Spine.PacketQ.Direct
