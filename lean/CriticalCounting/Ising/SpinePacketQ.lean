import CriticalCounting.Ising.SpineBundle
import CriticalCounting.Ising.PortEvents.RationalPort
import Mathlib.Data.Rat.BigOperators

/-!
# Finite child packet arithmetic

A stored packet is a finite set of stamped rows and one rational UNSCREENED
sign. Its mask is not applied during storage. Parent insertion shifts every
stamp uniformly and leaves the sign unchanged. Ordered tests include the
diagonal and are decided by a finite comparison, without classical equality.

Integration notes (review). Scope (review 2026-12-13). This module is a rational shadow of SpineBundle's packet arithmetic. Data/Realizes pair a rational packet (row Finset and ℚ sign) with a Bundle.Packet by equal rows and cast-equal sign. The cast lemmas are exact. factorQ_cast identifies the rational φ-tables entrywise with Bundle.factors ref (the N² ordered pair tests, diagonal included, then the N unary signs); the slot indices of the PairFactors stay those of Bundle. collect_cast identifies the collected rows and sign product. reader_ok identifies the rational slot reader with Bundle.slotReader on the (n+1)(m+1) layout, given hsg and a realized lookup. shift_child shows that a child stored at local offset 0 (rows = treeRows, sign = ratioW, under Unmasked) and shifted uniformly by p realizes Bundle.child at offset p; its content is rows_shift plus Station.reconstruct. The weight-bearing hypotheses are Stored (the stored rows and rational sign are given, not computed; a rational sign needs rational t and w) and Realizes for the lookup table. lookup, site, sg and entry remain free, so Bundle's Decoded is still only assumed and is trivially satisfiable. factorQ_clear is conditional on every packet sign being cleared by D (not discharged for ratioW or main signs) and is vacuous for D = 0. No magnitude or bit bound is proved. Not stated: a rational signed_exact, the composed factorQ∘reader cast, and any link of lookup to retained child representatives or laws. All Bundle open items remain: SpineAssemble, the law side, the SpineJoint instantiation and the Pool.Hybrid witnesses. emit duplicates Bundle.compile.emit and is unused. 'Decided by a finite comparison' describes a Decidable instance, not a cost; this project has no cost model.

Contributed through the Dot helper handoff resumed-forecast-20261213/ising-spine-packet-q (sha256 1110e64a...; #print lines removed); rechecked here.
-/
set_option linter.unusedSectionVars false
open Finset
open CriticalCounting.Integration.Tapes

namespace CriticalCounting.Ising.Spine.PacketQ

open WeightedMultigraph AncestorMask Station Retain PortEvents Proposal
variable {V E σ ι : Type} [DecidableEq V] {N n m : ℕ}

structure Data (V : Type) where
  rows : Finset (Row V)
  sign : ℚ

def Realizes (p : Data V) (a : Bundle.Packet V) : Prop :=
  p.rows = a.rows ∧ (p.sign : ℝ) = a.sign

def zeroSlot (V : Type) : Data V := ⟨∅,1⟩

theorem zeroSlot_ok : Realizes (zeroSlot V) (Bundle.idle V) :=
  ⟨rfl, Rat.cast_one⟩

local instance allowsDec (A B : Finset (Row V)) : Decidable (Bundle.Allows A B) := by
  unfold Bundle.Allows
  infer_instance

def bitQ (A B : Finset (Row V)) : ℚ := if Bundle.Allows A B then 1 else 0

theorem bitQ_cast (A B : Finset (Row V)) : (bitQ A B : ℝ) = Bundle.bit A B := by
  unfold bitQ Bundle.bit
  split_ifs <;> simp

def factorQ (read : Fin N → σ → Data V) : Fin (N*N+N) → σ → σ → ℚ :=
  Fin.append (fun ij a b =>
    let p : Fin N × Fin N := finProdFinEquiv.symm ij
    bitQ (read p.1 a).rows (read p.2 b).rows) (fun i a _ => (read i a).sign)

theorem factorQ_cast (read : Fin N → σ → Data V) (ref : Fin N → σ → Bundle.Packet V)
    (he : ∀ i a, Realizes (read i a) (ref i a))
    (k : Fin (N*N+N)) (a b : σ) :
    (factorQ read k a b : ℝ) = (Bundle.factors ref k).φ a b := by
  unfold Bundle.factors factorQ
  refine Fin.addCases (fun j => ?_) (fun j => ?_) k
  · rw [Fin.append_left, Fin.append_left]
    let p : Fin N × Fin N := finProdFinEquiv.symm j
    change (bitQ (read p.1 a).rows (read p.2 b).rows : ℝ) =
      Bundle.bit (ref p.1 a).rows (ref p.2 b).rows
    rw [(he _ _).1, (he _ _).1, bitQ_cast]
  · rw [Fin.append_right, Fin.append_right]
    exact (he _ _).2

theorem factorQ_clear {D : ℕ} (read : Fin N → σ → Data V)
    (hs : ∀ i a, Denominators.Clears D ((read i a).sign : ℝ))
    (k : Fin (N*N+N)) (a b : σ) :
    Denominators.Clears D (factorQ read k a b : ℝ) := by
  unfold factorQ
  refine Fin.addCases (fun j => ?_) (fun j => ?_) k
  · rw [Fin.append_left]
    let p : Fin N × Fin N := finProdFinEquiv.symm j
    change Denominators.Clears D (bitQ (read p.1 a).rows (read p.2 b).rows : ℝ)
    unfold bitQ
    split_ifs
    · rw [Rat.cast_one]
      exact Denominators.clears_one _
    · rw [Rat.cast_zero]
      exact Denominators.clears_zero _
  · rw [Fin.append_right]
    exact hs _ _

def emit (read : Fin N → σ → Data V) (i : Fin N) (a : σ) : Finset V :=
  (read i a).rows.image Row.label

def collect (read : Fin N → σ → Data V) (u : Fin N → σ) : Data V where
  rows := univ.biUnion fun i => (read i (u i)).rows
  sign := ∏ i, (read i (u i)).sign

theorem collect_cast (read : Fin N → σ → Data V) (ref : Fin N → σ → Bundle.Packet V)
    (he : ∀ i a, Realizes (read i a) (ref i a)) (u : Fin N → σ) :
    (collect read u).rows = Bundle.collected ref u ∧
    ((collect read u).sign : ℝ) = ∏ i, (ref i (u i)).sign := by
  constructor
  · have hh : ∀ i, (read i (u i)).rows = (ref i (u i)).rows := fun i => (he i (u i)).1
    simp only [collect, Bundle.collected, hh]
  · simp only [collect, Rat.cast_prod]
    exact prod_congr rfl (fun i _ => (he i (u i)).2)

/-- Shift a child-rooted packet from local preorder to a prescribed
global preorder index. Intervals retain their original half-open endpoints. -/
def shiftRow (p : ℕ) (r : Row V) : Row V :=
  ⟨r.label, p+r.owner, p+r.lo, p+r.hi⟩

def shift (p : ℕ) (x : Data V) : Data V :=
  ⟨x.rows.image (shiftRow p), x.sign⟩

theorem rows_shift (ord : V → Finset E → List V) (p o s : ℕ)
    (vs : List V) (F : CycleForest E) :
    (rows ord o s vs F).image (shiftRow p) = rows ord (p+o) (p+s) vs F := by
  induction F generalizing o s vs with
  | nil => cases vs <;> simp [rows]
  | skip F ih =>
    cases vs with
    | nil => simp [rows]
    | cons v vs =>
      rw [rows, rows, image_insert, ih]
      simp only [shiftRow, Nat.add_assoc]
  | cons D K F ihK ihF =>
    cases vs with
    | nil => simp [rows]
    | cons v vs =>
      rw [rows, rows, image_union, image_insert, ihK, ihF]
      simp only [shiftRow, Nat.add_assoc]

section Storage
variable [Fintype V] [Fintype E] [DecidableEq E] {H : WeightedMultigraph V E}
  {ord : V → Finset E → List V} {W : Finset V} {w : E → ℝ}

/-- An unmasked supported child stores only local rows and raw sign;
neither its orientation nor a tree search is consulted by the inserter. -/
def Stored (H : WeightedMultigraph V E) (ord : V → Finset E → List V)
    (w : E → ℝ) (v : V) (T : Retain.Tree E) (x : Data V) : Prop :=
  x.rows = treeRows ord v T ∧ (x.sign : ℝ) = Device.ratioW H w T

theorem shift_child (hw : ∀ e, |H.t e| ≤ w e) {v : V} {T : Retain.Tree E}
    (hu : Unmasked ord H W (ord v T.1) T.2)
    {x : Data V} (hx : Stored H ord w v T x) (p : ℕ) :
    Realizes (shift p x) (Bundle.child ord hw p v T.1 T.2) := by
  refine ⟨?_, hx.2⟩
  change x.rows.image (shiftRow p) =
    tags (entry v p (PlaneShape.erase T.2) ::
      (sites p (p+1) (PlaneShape.erase T.2) 0 (ord v T.1) (batches T.2) ++
        below ord (p+1) (ord v T.1) T.2))
  rw [hx.1, treeRows, image_insert, rows_shift, tags_cons, tags_append, ← reconstruct hu,
    stamp_entry, PlaneShape.nodes_erase]
  simp only [shiftRow, Nat.add_zero, Nat.add_assoc]

end Storage

def reader (entry : Row V) (site : σ → Site V) (sg : σ → ℚ)
    (lookup : Fin m → V → ι → Data V)
    (k : Fin ((n+1)*(m+1))) (u : σ × Option ι) : Data V :=
  let p := (finProdFinEquiv.symm k : Fin (n+1) × Fin (m+1))
  Fin.cases (motive := fun _ => Data V)
    ⟨(if p.1.val = 0 then {entry} else ∅) ∪
       (if p.1.val < n then {stamp (site u.1)} else ∅), sg u.1⟩
    (fun j =>
      let a := site u.1
      if p.1.val < n ∧ a.first ≤ j.val ∧ j.val < a.first + a.count then
        match u.2 with
        | none => zeroSlot V
        | some r => lookup j a.label r
      else zeroSlot V) p.2

theorem reader_ok (entry : Row V) (site : σ → Site V) (sg : σ → ℚ)
    (sign : σ → ℝ) (hs : ∀ a, |sign a| ≤ 1) (hsg : ∀ a, (sg a : ℝ) = sign a)
    (lookup : Fin m → V → ι → Data V) (ref : Fin m → V → ι → Bundle.Packet V)
    (h : ∀ j v k, Realizes (lookup j v k) (ref j v k))
    (k : Fin ((n+1)*(m+1))) (u : σ × Option ι) :
    Realizes (reader entry site sg lookup k u) (Bundle.slotReader entry site sign hs ref k u) := by
  obtain ⟨⟨i,j⟩,rfl⟩ := (finProdFinEquiv : Fin (n+1) × Fin (m+1) ≃ _).surjective k
  refine Fin.cases ?_ (fun l => ?_) j
  · simp only [reader, Bundle.slotReader, Equiv.symm_apply_apply, Fin.cases_zero]
    exact ⟨rfl,hsg _⟩
  · simp only [reader, Bundle.slotReader, Equiv.symm_apply_apply, Fin.cases_succ, Bundle.micro]
    split_ifs
    · cases hz : u.2 with
      | none => exact zeroSlot_ok
      | some r => exact h _ _ _
    · exact zeroSlot_ok

end CriticalCounting.Ising.Spine.PacketQ
