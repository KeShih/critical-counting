import CriticalCounting.Ising.SpineRational
import CriticalCounting.Ising.SpinePhysicalDen
import CriticalCounting.Ising.PortEvents.GraphFirst

/-!
# Computing the physical mixed-chain scales

The finite vectors in this section run over direct child occurrences
and site records, never over paths or colourings. The absolute value
of each cleared rational numerator realizes the (noncomputable)
semantic floor from PhysicalDen. A supplied common D also works.

Integration notes (review). Scope (review 2026-12-13). numQ, commonQ, childDen and startScale are compiled ℕ-valued functions of rational data. Under hz/hc and Batch.Valid they equal the semantic scales of SpinePhysicalDen (numQ_eq, commonQ_eq, startScale_eq). Without those hypotheses they are just numbers, and no statement about them is made. chainQ_clear clears every entry of the rational lifted chain chainQ … n at startScale s b D, for every length n and independently of B. It is therefore the n-uniform discharge of SpineMicroQ's premise ha (A = startScale s b D, positive for D > 0 by startScale_pos), given hb, hv and hc. That instantiation (SpineMicroQ.kern/graph_scaled_cast at A = startScale) is not written down, and no micro-chain pair table or Input is built. childDen is the computable fallback for hc: it is the product, not the lcm, of all denominators over (top occurrence, port) entries, repeats included. For children on a dyadic grid it can greatly exceed the grid denominator, and commonQ_bound grows accordingly. A known common D (for example 2^{B+1}) can be supplied instead, but SpineRowOracle.rows uses childDen. gatesQ_clear and signedGatesQ_clear clear only gate tables; no signed integral or readout is cleared. markCode and labelled are computable alphabet codings used by SpineRowOracle. The module proves no rounding, recursion over shapes, derivation of hv, or bit/time bound, and the project has no cost model. The header phrase 'realizes the semantic floor' holds only under hz and Valid.

Contributed through the Dot helper handoff resumed-forecast-20261213/ising-spine-scales (sha256 861a43eb...); rechecked here.
-/

set_option linter.unusedSectionVars false
open Finset
namespace CriticalCounting.Ising.Spine.Physical.Rational
open CriticalCounting.Integration
open CriticalCounting.Integration.Tapes
open Proposal Batch Retain Moves PathMarks PortEvents Denominators

section Scales

variable {V : Type*} {D : ℕ}

def numQ (D m : ℕ) (w : ℕ → ℚ) (i : ℕ) : ℕ :=
  (RationalPort.scaled (D^m) (Batch.row m w i)).natAbs

theorem numQ_eq {z : ℕ → ℝ} {t : ℝ} (w : ℕ → ℚ) (hw : ∀ i, (w i : ℝ) = z i)
    (hz : ∀ j, Clears D (z j)) (hv : Valid z t) (m i : ℕ) :
    numQ D m w i = PhysicalDen.rowNum D m z i := by
  have h : (RationalPort.scaled (D^m) (Batch.row m w i) : ℝ) =
      (PhysicalDen.rowNum D m z i : ℝ) := by
    rw [PhysicalDen.rowNum_cast hz hv, ← row_cast w z hw]
    exact RationalPort.scaled_cast (D := D^m) (x := Batch.row m w i)
      (by rw [row_cast w z hw]; exact PhysicalDen.total_clear hz m i)
  have hi : RationalPort.scaled (D^m) (Batch.row m w i) =
      (PhysicalDen.rowNum D m z i : ℤ) := by exact_mod_cast h
  rw [numQ, hi, Int.natAbs_natCast]

variable [Fintype V]

def commonQ (D m : ℕ) (w : V → ℕ → ℚ) : ℕ :=
  (∏ p : V × Fin (m+1), numQ D m (w p.1) p.2.val) * D^m

theorem commonQ_eq {z : V → ℕ → ℝ} {t : V → ℝ} (w : V → ℕ → ℚ)
    (hw : ∀ v i, (w v i : ℝ) = z v i)
    (hz : ∀ v j, Clears D (z v j)) (hv : ∀ v, Valid (z v) (t v)) (m : ℕ) :
    commonQ D m w = PhysicalDen.common D m z := by
  unfold commonQ PhysicalDen.common
  apply congrArg (fun n : ℕ => n * D^m)
  exact prod_congr rfl fun p _ => numQ_eq (w p.1) (hw p.1) (hz p.1) (hv p.1) m p.2.val

theorem commonQ_bound {z : V → ℕ → ℝ} {t : V → ℝ} (w : V → ℕ → ℚ)
    (hw : ∀ v i, (w v i : ℝ) = z v i)
    (hz : ∀ v j, Clears D (z v j)) (hv : ∀ v, Valid (z v) (t v)) (m : ℕ) :
    commonQ D m w ≤ (2*D^m)^(Fintype.card V * (m+1)) * D^m := by
  rw [commonQ_eq w hw hz hv]
  exact PhysicalDen.common_bound hz hv m

/-- An optional fallback when a tighter shared denominator is not known. -/
def childVec (b : PlaneShape → V → ℚ) (s : PlaneShape)
    (p : Fin (Device.tops s).length × V) : ℚ :=
  b ((Device.tops s).get p.1) p.2

def childDen (b : PlaneShape → V → ℚ) (s : PlaneShape) : ℕ :=
  TapeInt.den (childVec b s)

theorem childDen_pos (b : PlaneShape → V → ℚ) (s : PlaneShape) : 0 < childDen b s :=
  TapeInt.den_pos _

theorem childDen_cap (b : PlaneShape → V → ℚ) (s : PlaneShape) :
    childDen b s ≤ 2 ^ (∑ p, (childVec b s p).den.size) :=
  TapeInt.den_le _

theorem child_clears (b : PlaneShape → V → ℚ) (c : PlaneShape → V → ℝ)
    (hb : ∀ a v, (b a v : ℝ) = c a v) (s : PlaneShape) :
    ∀ a ∈ Device.tops s, ∀ v, Clears (childDen b s) (c a v) := by
  intro a ha v
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp ha
  let p := (j,v)
  refine ⟨TapeInt.numer (childDen b s) (childVec b s p), ?_⟩
  have h := congrArg (fun y : ℚ => (y : ℝ)) (TapeInt.cast_numer (childVec b s) p)
  rw [Rat.cast_intCast, Rat.cast_mul, Rat.cast_natCast] at h
  rw [← hb]
  exact h.symm

end Scales

section Codes

/-- Counter states and moves are packed by mixed-radix finite arithmetic. -/
def markCode (m B : ℕ) : Mark m B ≃ Fin (((m+1)*(B+1)+1) * ((m+1)*2)) :=
  let a : State m B ≃ Fin ((m+1)*(B+1)+1) :=
    (Equiv.optionCongr finProdFinEquiv).trans (finSuccEquiv _).symm
  let c : Move m ≃ Fin ((m+1)*2) :=
    (Equiv.prodCongr (Equiv.refl _) finTwoEquiv.symm).trans finProdFinEquiv
  (Equiv.prodCongr a c).trans finProdFinEquiv

def labelled {V E : Type*} [Fintype V] [Fintype E] {Δ : ℕ}
    (e : Option (XDart V E Δ) ≃ Fin (FiniteTape.width V E Δ + 1)) (m B : ℕ) :
    Lift.Symbol (Option (XDart V E Δ)) m B ≃ Fin (size V E Δ m B - 1 + 1) :=
  ((Equiv.prodCongr e (markCode m B)).trans finProdFinEquiv).trans
    (finCongr (Nat.sub_add_cancel (size_pos V E Δ m B)).symm)

theorem labelled_injective {V E : Type*} [Fintype V] [Fintype E] {Δ : ℕ}
    (e : Option (XDart V E Δ) ≃ Fin (FiniteTape.width V E Δ + 1)) (m B : ℕ) :
    Function.Injective (labelled e m B) := (labelled e m B).injective

end Codes


section Application

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {D Δ : ℕ} (G : WeightedMultigraph V E) (pf ps : E → Fin Δ)
  (U : Finset (V × Fin Δ)) (p : V × Fin Δ) (rank : XDart V E Δ → ℕ)
  (hΔ : 2 ≤ Δ) (hinj : Function.Injective (G.endPort pf ps))
  (s : PlaneShape) (B : ℕ)
  (b : PlaneShape → (V × Fin Δ) → ℚ) (c : PlaneShape → (V × Fin Δ) → ℝ)
  (hb : ∀ a v, (b a v : ℝ) = c a v)
  (S : V × Fin Δ → ℝ) (hv : ∀ v, Batch.Valid (Retain.table c s v) (S v))
  (hc : ∀ a ∈ Device.tops s, ∀ v, Clears D (c a v))

local notation "Letters" => Lift.Symbol (Option (XDart V E Δ)) (arity s) B

def startScale (s : PlaneShape) (b : PlaneShape → (V × Fin Δ) → ℚ) (D : ℕ) : ℕ :=
  kernelDen Δ * commonQ D (arity s) (tableQ b s)

include hb hv hc in
theorem startScale_eq : startScale s b D =
    kernelDen Δ * PhysicalDen.common D (arity s) (Retain.table c s) := by
  unfold startScale
  rw [commonQ_eq _ (tableQ_cast b c hb s) (PhysicalDen.table_clear c s hc) hv]

include hb hv hc in
theorem startScale_pos (hD : 0 < D) : 0 < startScale s b D := by
  rw [startScale_eq s b c hb S hv hc]
  exact Nat.mul_pos (kernelDen_pos Δ)
    (PhysicalDen.common_pos (PhysicalDen.table_clear c s hc) hv hD _)

include hΔ hinj hb hv hc in
theorem chainQ_clear (n : ℕ) (i : Fin (n+1)) (y : Option Letters) (a : Letters) :
    Clears (startScale s b D) ((chainQ G pf ps U p s B b n i y a : ℚ) : ℝ) := by
  rw [startScale_eq s b c hb S hv hc, chainQ_cast G pf ps U p hΔ hinj s B b c hb S hv]
  exact PhysicalDen.chain_clear G pf ps U p hΔ hinj s c S hv hc n i y a

include hΔ in
theorem gatesQ_clear (n : ℕ) (k : Fin ((n+1)*(n+1)+1+1)) (a d : Letters) :
    Clears (factorDen Δ (2^B)) (gatesQ G pf ps U p rank s B n k a d : ℝ) := by
  rw [gatesQ_cast G pf ps U p rank hΔ]
  exact PhysicalDen.gate_clear G pf ps U p rank hΔ s n k a d

include hΔ in
theorem signedGatesQ_clear (q : E → ℚ) (hq : ∀ j, (q j : ℝ) = G.t j)
    (ht : ∀ j, |G.t j| ≤ 1 / dR Δ) (n : ℕ)
    (k : Fin ((n+1)*(n+1)+1+(n+1)+1)) (a d : Letters) :
    Clears (factorDen Δ (TapeInt.den q * 2^B))
      (signedGatesQ G pf ps U p rank s B q n k a d : ℝ) := by
  rw [signedGatesQ_cast G pf ps U p rank hΔ s B q hq ht]
  exact PhysicalDen.signed_gate_clear G pf ps U p rank hΔ s
    (RationalPort.edge_scale G q hq) ht n k a d

end Application

end CriticalCounting.Ising.Spine.Physical.Rational
