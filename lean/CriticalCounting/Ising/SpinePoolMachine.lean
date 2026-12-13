import CriticalCounting.Ising.SpinePathPool
import CriticalCounting.Ising.SpineMicroQ
import CriticalCounting.Ising.SpineRowOracle

/-!
# Integer kernel and acceptance table of the main-plus-micro graph

A complete row of the inserted tape uses one denominator for all
transitions and a separate one for all pairwise acceptance tests.
The common transition denominator includes the sparse path normalization
at each direct occurrence and port, not at each child identifier.

Integration notes (review). Scope (review 2026-12-13). For one port x, one length n and free natural child weights w : Fin (arity s) → V×Fin Δ → Fin N → Fin M → ℕ, `machine n` is a MarkovForest on (n+1)(arity s+1) positions over Letter × Option (Fin N × Fin M). Its κ is the cast of the rational micro chain Micro.Rational.chainQ (owner 0, pool codes PathPay.probTable w); z, S, P, hb, hv and hw enter only the proof fields. `machine_eq` gives machine n = Micro.physical … z S hv 0 n P (= SpinePacketTable's Trace n P) for every P with P.prob = probTable w, e.g. P := PathPay.pool w with hw := rfl, including the zero-row residual convention. `accepts_eq` identifies the lifted gates with Bundle.liftMain (Lift.gates (Raw.checks … ∅ ∅ hΔ n)), the accept family of SpinePacketWitness.totalTests. `acceptedInput n : DP.Input (machine n) (accepts n) Common FP` is a concrete integer input with exact (kern : ℝ) = κ·Common and (pair : ℝ) = φ·FP. Here Common = startScale s b (childDen b s) · PathPay.shared w (n-uniform; one payDen per (child slot, port)), FP = (Δ−1)!·2^B, and both are positive (common_pos, factorDen_pos). This supplies SpinePacketGram's pending 'computable acceptance DP.Input I' and 'computable forest T' (definitionally: machine is not marked noncomputable and its computational fields read only rational data), via transported with hT := machine_eq. It also closes SpineMicroQ's 'no Input term' item, with SpineScales.chainQ_clear as the n-uniform ha. Existence alone was already available through DP.input_nonempty and the clearing lemmas; what this module adds is the concrete term. Not proved: any link of w to Plan.weights (kids r τ s) or of P to catalogue's childPool; Catalogue/Packaged for pool w; the family over k : Fin NP and its composition with SpinePacketGram.minimized and direct_graph (deferred to SpinePacketPaths); SpineInstalled's Chosen; hr, the code σ ≃ Fin h, d, ψ/psi/p and Oracle; the signed pair table (SpinePacketGram.signedInput); any bound on |kern|, |pair| or Common (the pair scale is per gate, so the DP products scale like FP^((n+1)^2+2)). The header phrase 'for both Gram channels' means that the signed channel reuses this kern; the signed pair entries are not built here. 'No child-launch coupling is charged to the exterior' (packet README) is not a theorem. Picker and Input types depend on the local DecidableEq instance Micro.symbolEq. `gate` duplicates Bundle.firstSlot ∘ PathPay.positions. This project has no cost model.

Contributed through the Dot helper handoff resumed-forecast-20261213/ising-spine-pool-machine (sha256 0784291d...; 7 #print lines removed); rechecked here.
-/
open Finset
open CriticalCounting.Integration
open CriticalCounting.Integration.Tapes
set_option linter.unusedSectionVars false


namespace CriticalCounting.Ising.Spine.PacketQ.Direct

open Proposal Retain PortEvents Denominators
open CriticalCounting.Integration.Tapes.Compact.DP

local instance localGraphEq (V E : Type) [DecidableEq V] [DecidableEq E] (a m t : ℕ) :
    DecidableEq (Lift.Symbol (Option (XDart V E a)) m t) := Micro.symbolEq V E a m t

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {Δ n N M : ℕ} (G : WeightedMultigraph V E) (pf ps : E → Fin Δ)
  (U : Finset (V × Fin Δ)) (x : V × Fin Δ) (rank : XDart V E Δ → ℕ)
  (hΔ : 2 ≤ Δ) (hinj : Function.Injective (G.endPort pf ps))
  (s : PlaneShape) (B : ℕ)
  (b : PlaneShape → V × Fin Δ → ℚ) (z : PlaneShape → V × Fin Δ → ℝ)
  (hb : ∀ a v, (b a v : ℝ) = z a v)
  (S : V × Fin Δ → ℝ) (hv : ∀ v, Batch.Valid (table z s v) (S v))
  (w : Fin (arity s) → V × Fin Δ → Fin N → Fin M → ℕ)
  (P : Micro.Pool (arity s) (V × Fin Δ) (Fin N × Fin M))
  (hw : ∀ j v i, (PathPay.probTable w j v i : ℝ) = P.prob j v i)

local notation "Letter" => Lift.Symbol (Option (XDart V E Δ)) (arity s) B
local notation "Cell" => Letter × Option (Fin N × Fin M)
local notation "Den" => Physical.Rational.childDen b s
local notation "Base" => Physical.Rational.startScale s b Den
local notation "Common" => Base * PathPay.shared w
local notation "Main" => Physical.Rational.mixTree G pf ps U x hΔ hinj s B b z hb S hv
local notation "Prior" => Micro.physical G pf ps U x hΔ hinj s B z S hv 0
local notation "FP" => factorDen Δ (2^B)
local notation "Codes" => PathPay.probTable w

include hb hv in
theorem common_pos : 0 < Common :=
  Nat.mul_pos (Physical.Rational.startScale_pos s b z hb S hv
    (Physical.Rational.child_clears b z hb s) (Physical.Rational.childDen_pos b s))
    (PathPay.shared_pos w)

/-- The directed forest evaluated with rational probabilities. No
oracle is substituted for a missing-mass ID; the residual is preserved. -/
def machine (n : ℕ) : MarkovForest ((n+1)*(arity s+1)) (Cell) where
  par := Micro.par (Main n) (arity s)
  par_lt := Micro.par_lt (Main n)
  κ k y a := (Micro.Rational.chainQ G pf ps U x s B b 0 n Codes k y a : ℝ)
  κ_nonneg k y a := by
    rw [Micro.Rational.chainQ_cast G pf ps U x hΔ hinj s B b z hb S hv 0 n Codes P hw]
    exact (Prior n P).κ_nonneg _ _ _
  κ_sum k y := by
    simp only [Micro.Rational.chainQ_cast G pf ps U x hΔ hinj s B b z hb S hv 0 n Codes P hw]
    exact (Prior n P).κ_sum _ _

local notation "TreeQ" => machine G pf ps U x hΔ hinj s B b z hb S hv w P hw

theorem machine_eq (n : ℕ) : TreeQ n = Prior n P :=
  RationalPort.forest_eq _ _ rfl (funext fun k => funext fun y => funext fun a =>
    Micro.Rational.chainQ_cast G pf ps U x hΔ hinj s B b z hb S hv 0 n Codes P hw k y a)

/-- Positions of the acceptance gates after insertion of m extra slots
in each block. Only the first slot in each block is read. -/
def gate (m : ℕ) (n : ℕ) (j : Fin ((n+1)*(n+1)+1+1)) :
    Fin ((n+1)*(m+1)) × Fin ((n+1)*(m+1)) :=
  (finProdFinEquiv ((PathPay.positions n j).1,0), finProdFinEquiv ((PathPay.positions n j).2,0))

def accepts (N M n : ℕ) (j : Fin ((n+1)*(n+1)+1+1)) :
    PairFactor ((n+1)*(arity s+1)) (Letter × Option (Fin N × Fin M)) where
  a := (gate (arity s) n j).1
  b := (gate (arity s) n j).2
  φ a d := (Physical.Rational.gatesQ G pf ps U x rank s B n j a.1 d.1 : ℝ)
  abs_le a d := by
    rw [Physical.Rational.gatesQ_cast G pf ps U x rank hΔ]
    exact (Lift.gates (Raw.checks G pf ps U x rank ∅ ∅ hΔ n) (arity s) B j).abs_le _ _

local notation "Accept" => accepts G pf ps U x rank hΔ s B N M

theorem accepts_eq (n : ℕ) (j : Fin ((n+1)*(n+1)+1+1)) :
    Accept n j = Bundle.liftMain (arity s) (Fin N × Fin M)
      (Lift.gates (Raw.checks G pf ps U x rank ∅ ∅ hΔ n) (arity s) B j) := by
  have h := PathPay.positions_eq (B := B) G pf ps U x rank hΔ s j
  exact RationalPort.query_eq _ _
    (congrArg (fun p : Fin (n+1) × Fin (n+1) => Bundle.firstSlot (arity s) p.1) h)
    (congrArg (fun p : Fin (n+1) × Fin (n+1) => Bundle.firstSlot (arity s) p.2) h)
    (funext fun a => funext fun d =>
      Physical.Rational.gatesQ_cast G pf ps U x rank hΔ s B n j a.1 d.1)

/-- A single exact integer source table for both Gram channels. -/
def acceptedInput (n : ℕ) : Input (TreeQ n) (Accept n) (Common) FP where
  kern := Micro.Rational.kern G pf ps U x s B b 0 n Codes Base (PathPay.shared w)
  pair i a d := RationalPort.scaled FP (Physical.Rational.gatesQ G pf ps U x rank s B n i a.1 d.1)
  hk i y a := RationalPort.scaled_cast (Micro.Rational.chainQ_clear G pf ps U x s B b 0 n Codes
    (Physical.Rational.chainQ_clear G pf ps U x hΔ hinj s B b z hb S hv
      (Physical.Rational.child_clears b z hb s) n)
    (PathPay.shared_clear w) i y a)
  hp i a d := RationalPort.scaled_cast (Physical.Rational.gatesQ_clear G pf ps U x rank hΔ s B n i a.1 d.1)

end CriticalCounting.Ising.Spine.PacketQ.Direct
