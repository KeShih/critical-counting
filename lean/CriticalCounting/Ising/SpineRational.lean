import CriticalCounting.Ising.SpinePhysical
import CriticalCounting.Ising.PortEvents.RationalPort
import Mathlib.Data.Rat.BigOperators

/-!
# Rational entries for the lifted Markov chain

Starting with rational child masses, evaluate each batch and counter
entry without taking a rounded logarithm. All comparisons in this
module are on finite labels; the valuation and its target are kept
separate from the rational rows.

Integration notes (review). Scope (review 2026-12-13). This module was installed byte-identical from the Dot packet file SpineCast.lean. It gives exact ℚ-valued versions of the lifted-chain entries and cast identities to the real objects: tableQ (Retain.table), Batch.row/offer, drawQ (Moves.draw), tickQ (PathMarks.tick), terminalQ (Moves.terminal), the generic transQ/liftGateQ (Lift.trans/Lift.gates) and three instances. chainQ casts to the kernel κ of Physical.chain, i.e. the chain of Physical.denominator, atom and atom_err. gatesQ casts to Lift.gates over Raw.checks U p rank ∅ ∅. signedGatesQ casts to Lift.gates over FiniteTape.signedChecks. The weight-bearing hypotheses are hb (the rational child masses b cast to the real c; b is a free input, not derived from rounded child masses or retained laws) and, for signedGatesQ, hq (rational edge weights) and ht. hv (Batch.Valid) is still assumed. Only κ- and φ-tables are rational; the parent array and factor slot indices are the real objects', and nothing is transported to the Fin-coded Atom alphabet. No clearing, scale, magnitude or bit statement is proved here. Those are in SpineScales (startScale, commonQ_bound, chainQ_clear, gatesQ_clear), which with SpinePhysicalDen and GraphFirst is not yet installed. signedGatesQ is a rational table for a gate family with no proved signed integral identity (SpinePhysical (d)). The counter is the Bernoulli-bit counter, not the §1.4 rounded logarithm; 'without taking a rounded logarithm' records that deviation. The header sentence about 'the valuation and its target' refers to nothing in this module. All SpinePhysical open items (a)–(e) remain. Nothing here is a cost statement, and the project has no cost model.

Contributed through the Dot helper handoff resumed-forecast-20261213/ising-spine-micro-q, file SpineCast.lean (sha256 8ec7c915...), installed as SpineRational.lean; rechecked here.
-/

set_option linter.unusedSectionVars false
open Finset
namespace CriticalCounting.Ising.Spine.Physical.Rational
open CriticalCounting.Integration.Tapes
open Proposal Batch Retain Moves PathMarks PortEvents

section Moves

variable {m B n K : ℕ} {V σ : Type*}

def tableQ (b : PlaneShape → V → ℚ) : PlaneShape → V → ℕ → ℚ
  | .nil, _, _ => 0
  | .branch a _, v, 0 => b a v
  | .branch _ t, v, i+1 => tableQ b t v i

theorem tableQ_cast (b : PlaneShape → V → ℚ) (c : PlaneShape → V → ℝ)
    (h : ∀ s v, (b s v : ℝ) = c s v) (s : PlaneShape) (v : V) (i : ℕ) :
    (tableQ b s v i : ℝ) = Retain.table c s v i := by
  induction s generalizing i with
  | nil => simp [tableQ, Retain.table]
  | branch a t _ ih =>
    cases i with
    | zero => exact h a v
    | succ i => exact ih i

theorem row_cast (w : ℕ → ℚ) (z : ℕ → ℝ) (hw : ∀ i, (w i : ℝ) = z i) (m i : ℕ) :
    ((Batch.row m w i : ℚ) : ℝ) = Batch.row m z i := by
  simp only [Batch.row, Batch.weight, Rat.cast_sum, Rat.cast_prod, hw]

theorem offer_cast (w : ℕ → ℚ) (z : ℕ → ℝ) (hw : ∀ i, (w i : ℝ) = z i) (m i a : ℕ) :
    ((Batch.offer m w i a : ℚ) : ℝ) = Batch.offer m z i a := by
  simp only [Batch.offer, Rat.cast_div, row_cast w z hw, Batch.weight, Rat.cast_prod, hw]

def drawQ (w : ℕ → ℚ) : State m B → Move m → ℚ
  | none, a => if a = (0,false) then 1 else 0
  | some (i,_), (r,u) =>
    if i.val + r.val ≤ m then
      Batch.offer m w i.val r.val *
        (if u then Batch.row m w i.val - 1 else 2 - Batch.row m w i.val)
    else 0

theorem drawQ_cast (w : ℕ → ℚ) (z : ℕ → ℝ) (hw : ∀ i, (w i : ℝ) = z i)
    (p : State m B) (a : Move m) : (drawQ w p a : ℝ) = Moves.draw z p a := by
  rcases p with _ | ⟨i,h⟩
  · rw [drawQ, Moves.draw]
    split_ifs <;> simp
  · obtain ⟨r,u⟩ := a
    rw [drawQ, Moves.draw]
    split_ifs <;> simp only [Rat.cast_mul, Rat.cast_sub, Rat.cast_zero, Rat.cast_one,
      Rat.cast_ofNat, offer_cast w z hw, row_cast w z hw]

def tickQ (z : V → ℕ → ℚ) : Option V → State m B → Mark m B → ℚ
  | none, q, a => if a = idle q then 1 else 0
  | some v, q, a => if a.1 = q then drawQ (z v) q a.2 else 0

theorem tickQ_cast (w : V → ℕ → ℚ) (z : V → ℕ → ℝ) (hw : ∀ v i, (w v i : ℝ) = z v i)
    (v : Option V) (q : State m B) (a : Mark m B) :
    (tickQ w v q a : ℝ) = PathMarks.tick z v q a := by
  cases v with
  | none => rw [tickQ, PathMarks.tick]; split_ifs <;> simp
  | some v =>
    rw [tickQ, PathMarks.tick, Moves.kernel]
    split_ifs
    · exact drawQ_cast (w v) (z v) (hw v) q a.2
    · simp

def terminalQ : State m B → ℚ
  | none => 0
  | some (i,h) => (2 : ℚ)^h.val / 2^B * (if i.val = m then 1 else 0)

theorem terminalQ_cast (p : State m B) :
    (terminalQ p : ℝ) = Moves.terminal p := by
  rcases p with _ | ⟨i,h⟩
  · simp [terminalQ, Moves.terminal]
  · rw [terminalQ, Moves.terminal, doneCount]
    split_ifs <;> simp

def transQ (κ : Fin (n+1) → Option σ → σ → ℚ) (tag : σ → Option V) (z : V → ℕ → ℚ)
    (i : Fin (n+1)) (p : Option (Lift.Symbol σ m B)) (x : Lift.Symbol σ m B) : ℚ :=
  κ i (p.map Prod.fst) x.1 *
    tickQ z (if i.val = n then none else tag x.1) (Lift.incoming p) x.2

theorem transQ_cast [Fintype σ] (T : MarkovForest (n+1) σ) (tag : σ → Option V)
    (κ : Fin (n+1) → Option σ → σ → ℚ) (w : V → ℕ → ℚ) (z : V → ℕ → ℝ)
    (hk : ∀ i p a, (κ i p a : ℝ) = T.κ i p a) (hw : ∀ v i, (w v i : ℝ) = z v i)
    (i : Fin (n+1)) (p : Option (Lift.Symbol σ m B)) (x : Lift.Symbol σ m B) :
    (transQ κ tag w i p x : ℝ) = Lift.trans T tag z i p x := by
  rw [transQ, Lift.trans, Rat.cast_mul, hk, tickQ_cast w z hw]

def liftGateQ (φ : Fin K → σ → σ → ℚ) :
    Fin (K+1) → Lift.Symbol σ m B → Lift.Symbol σ m B → ℚ :=
  Fin.cons (fun a _ => terminalQ a.2.1) (fun k a b => φ k a.1 b.1)

theorem liftGateQ_cast (fs : Fin K → PairFactor (n+1) σ)
    (φ : Fin K → σ → σ → ℚ) (hφ : ∀ i a b, (φ i a b : ℝ) = (fs i).φ a b)
    (k : Fin (K+1)) (a b : Lift.Symbol σ m B) :
    (liftGateQ φ k a b : ℝ) = (Lift.gates fs m B k).φ a b := by
  refine Fin.cases ?_ (fun i => ?_) k
  · rw [liftGateQ, Lift.gates, Fin.cons_zero, Fin.cons_zero]
    exact terminalQ_cast a.2.1
  · rw [liftGateQ, Lift.gates, Fin.cons_succ, Fin.cons_succ]
    exact hφ i a.1 b.1

end Moves

section Physical

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {Δ : ℕ} (G : WeightedMultigraph V E) (pf ps : E → Fin Δ)
  (U : Finset (V × Fin Δ)) (p : V × Fin Δ) (rank : XDart V E Δ → ℕ)
  (hΔ : 2 ≤ Δ) (hinj : Function.Injective (G.endPort pf ps))
  (s : PlaneShape) (B : ℕ)
  (b : PlaneShape → (V × Fin Δ) → ℚ) (c : PlaneShape → (V × Fin Δ) → ℝ)
  (hb : ∀ a v, (b a v : ℝ) = c a v)
  (S : V × Fin Δ → ℝ) (hv : ∀ v, Batch.Valid (Retain.table c s v) (S v))

local notation "Letters" => Lift.Symbol (Option (XDart V E Δ)) (arity s) B

def chainQ (n : ℕ) : Fin (n+1) → Option Letters → Letters → ℚ :=
  transQ (fun _ => RationalPort.rowQ G pf ps U p) (Physical.tag G pf ps) (tableQ b s)

include hb in
theorem chainQ_cast (n : ℕ) (i : Fin (n+1)) (y : Option Letters) (x : Letters) :
    (chainQ G pf ps U p s B b n i y x : ℝ) =
      (Physical.chain G pf ps U p hΔ hinj s B c S hv n).κ i y x :=
  transQ_cast (Raw.tape G pf ps U p hΔ hinj n) (Physical.tag G pf ps)
    (fun _ => RationalPort.rowQ G pf ps U p) (tableQ b s) (Retain.table c s)
    (fun _ => RationalPort.rowQ_cast G pf ps U p hΔ) (tableQ_cast b c hb s) i y x

def gatesQ (n : ℕ) : Fin ((n+1)*(n+1)+1+1) → Letters → Letters → ℚ :=
  liftGateQ (RationalPort.checkQ G pf ps U p rank n)

theorem gatesQ_cast (n : ℕ) (k : Fin ((n+1)*(n+1)+1+1)) (a d : Letters) :
    (gatesQ G pf ps U p rank s B n k a d : ℝ) =
      (Lift.gates (Raw.checks G pf ps U p rank ∅ ∅ hΔ n) (arity s) B k).φ a d :=
  liftGateQ_cast (Raw.checks G pf ps U p rank ∅ ∅ hΔ n)
    (RationalPort.checkQ G pf ps U p rank n)
    (RationalPort.checkQ_cast G pf ps U p rank hΔ n) k a d

def signedGatesQ (q : E → ℚ) (n : ℕ) :
    Fin ((n+1)*(n+1)+1+(n+1)+1) → Letters → Letters → ℚ :=
  liftGateQ (RationalPort.factorQ G pf ps U p rank q n)

theorem signedGatesQ_cast (q : E → ℚ) (hq : ∀ j, (q j : ℝ) = G.t j)
    (ht : ∀ j, |G.t j| ≤ 1 / dR Δ)
    (n : ℕ) (k : Fin ((n+1)*(n+1)+1+(n+1)+1)) (a d : Letters) :
    (signedGatesQ G pf ps U p rank s B q n k a d : ℝ) =
      (Lift.gates (FiniteTape.signedChecks G pf ps U p rank ∅ ∅ hΔ ht n)
        (arity s) B k).φ a d :=
  liftGateQ_cast (FiniteTape.signedChecks G pf ps U p rank ∅ ∅ hΔ ht n)
    (RationalPort.factorQ G pf ps U p rank q n)
    (RationalPort.factorQ_cast G pf ps U p rank hΔ ht q hq n) k a d

end Physical
end CriticalCounting.Ising.Spine.Physical.Rational
