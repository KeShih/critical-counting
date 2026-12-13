import CriticalCounting.Ising.SpineMicroFibre
import CriticalCounting.Ising.SpineBundle

/-!
# Active fibres for the graph acceptance test

Accepted and supported main words supply one and only one launching position
for each child occurrence; no gate depends on the child index. Thus the
augmented line preserves the denominator exactly, and its accepted tests
can be evaluated as one conditional draw per child on that base word.

Integration notes (review). Scope (review 2026-12-13). SpineMicroGates discharges hu for D = the unsigned Lift.gates(Raw.checks … rank ∅ ∅) product, which is graphTests' accept by graph_accept (physical_unique, via Emit.supported, Physical.clean and Bundle.active_unique). The Micro.active/Bundle.active and Micro.mains/Bundle.mains identifications hold by defeq inside these proofs; no bridge lemma is stated. physical_denominator (the lifted gates integrate to rowIntegral) uses neither hu nor hm and holds for every Pool, since it is physical_forget plus Physical.denominator. physical_accepted is physical_regroup with that gate product and hm as the only extra hypothesis. Closed: Decoded.unique on support, in substance (for Base words; the restatement for Aug words u via physical_support.1 and lift_value is immediate but not stated), and the denominator identity for the augmented chain (not packaged as a TapeBridge.Atom). Still open: deriving hm and the pool-support premise C.prob j v k ≠ 0 → pick j v k ∈ candidates ∧ ρ, without which SpineAssemble.Supported and recover cannot be applied inside the k-sum; the stated composition with recover (hx, hsum and hcopy for Aug-supported u); the per-child product step ∑_k ∏_j = ∏_j ∑_k for signed child packets and the identity with SignedRow.suffix and J_n/Q_n; signed-check and ancestor-blocker variants of the guard; inductive descendant lists and signed child decoding; error control; and the Pool.Hybrid witnesses. Micro.select is unrelated to Bundle.select. No cost, size or running-time statement is made.

Contributed through the Dot helper handoff resumed-forecast-20261213/ising-microfibre-gates (sha256 977d38cf...); rechecked here.
-/
noncomputable section
open Finset
open CriticalCounting.Integration.Tapes
set_option linter.unusedSectionVars false

namespace CriticalCounting.Ising.Spine.Micro

open Proposal PortEvents Retain Station PathMarks

variable {V E ι : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {Δ : ℕ} (G : WeightedMultigraph V E) (pf ps : E → Fin Δ)
  (U : Finset (V × Fin Δ)) (x : V × Fin Δ) (rank : XDart V E Δ → ℕ)
  (hΔ : 2 ≤ Δ) (hinj : Function.Injective (G.endPort pf ps))
  (s : PlaneShape) (B : ℕ) (b : PlaneShape → (V × Fin Δ) → ℝ)
  (S : (V × Fin Δ) → ℝ) (hv : ∀ v, Batch.Valid (table b s v) (S v))
  (owner n : ℕ)

local notation "Letter" => Lift.Symbol (Option (XDart V E Δ)) (arity s) B
local notation "Base" => Physical.chain G pf ps U x hΔ hinj s B b S hv n
local notation "Sites" => rowSites G pf ps x s B owner n
local notation "Gate" => Emit.readSite G pf ps x owner (owner+1) s
local notation "Tests" => Lift.gates (Raw.checks G pf ps U x rank ∅ ∅ hΔ n) (arity s) B

theorem physical_unique (q : Fin (n+1) → Letter) (hq : (Base).law q ≠ 0)
    (ha : prodFactors (fun i => (Tests i).toFactor) q ≠ 0) :
    ∀ j : Fin (arity s), ∃! i, active i j (Sites q i) := by
  obtain ⟨ht, hx⟩ := Emit.supported G pf ps U x rank hΔ hinj s b S hv q hq ha owner (owner+1)
  let d := Lift.letters q
  let a := Lift.marks q
  change prodFactors (fun i => (Tests i).toFactor) (Lift.zip d a) ≠ 0 at ha
  rw [Lift.gates_zip] at ha
  obtain ⟨y, _, he⟩ := Physical.clean G pf ps U x rank hΔ n d (right_ne_zero_of_mul ha)
  have hl : (Physical.ports G pf ps d).length = (counts a).length := by
    rw [← he, labels, counts, List.length_ofFn, List.length_ofFn]
  exact Bundle.active_unique Gate q owner (owner+1) s (Physical.ports G pf ps d)
    (counts a) hl ht hx

variable [Fintype ι] [DecidableEq ι] (P : Pool (arity s) (V × Fin Δ) ι)
local notation "Aug" => physical G pf ps U x hΔ hinj s B b S hv owner n P

theorem physical_denominator :
    (Aug).integralFactors (fun i => (Bundle.liftMain (arity s) ι (Tests i)).toFactor) =
      rowIntegral G pf ps U x rank hΔ hinj s B b n := by
  change (Aug).integral (fun u => prodFactors (fun i => (Tests i).toFactor)
    (mains (arity s) u)) = _
  rw [physical_forget]
  exact Physical.denominator G pf ps U x rank hΔ hinj s B b S hv n

theorem physical_accepted
    (hm : ∀ (j : Fin (arity s)) v, 0 < table b s v j.val → ∑ k, P.prob j v k = 1)
    (F : (Pos n (arity s) → Cell Letter ι) → ℝ) :
    (Aug).integral (fun u => prodFactors (fun i => (Bundle.liftMain (arity s) ι (Tests i)).toFactor) u * F u) =
      ∑ q, (Base).law q * (prodFactors (fun i => (Tests i).toFactor) q *
        ∑ k, childMass P (Sites q) k * F (pack q (install (select (Sites q)) k))) :=
  physical_regroup G pf ps U x hΔ hinj s B b S hv owner n P hm
    (prodFactors (fun i => (Tests i).toFactor))
    (physical_unique G pf ps U x rank hΔ hinj s B b S hv owner n) F

end CriticalCounting.Ising.Spine.Micro
