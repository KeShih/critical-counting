import CriticalCounting.Ising.SpinePhysical
import CriticalCounting.Ising.SpineSignedRow

/-!
# The signed physical tape integrated against exact child laws

The remaining observable is a single table at the actual allocation vector. It
no longer contains any paid factors. All Bernoulli payments have moved into the
stochastic chain and its terminal screen, and all root signs are unary tests.
This does not assert that the child table itself is inexpensive to enumerate.

Integration notes (review). Scope (review 2026-12-13). `numerator` is an exact per-length identity. Take the lifted chain of SpinePhysical (`Lift.chain (Raw.tape …) tag (table b s) S hv`, the same chain whose `integralFactors` with `Raw.checks` gates is `rowIntegral … n` by `Physical.denominator`). Its joint integral with the gates `FiniteTape.signedChecks` plus the unary `terminal` factor, against the observable `readout (ports q) (counts marks)`, equals `SignedRow.signedIntegral (suffix …) n`, i.e. J_n. `walk_readout` integrates the allocation-indicator table entrywise (via PathMarks.sum_table). Duplicate allocation vectors index distinct forests and are never collapsed. `gates_split` (root signs = unary projections, a = b = j) and `gates_nonneg` (unsigned gates ≥ 0 on every draw) are side facts and are not used by `numerator`. This closes the part of SpinePhysical item (d) that asked for a Lift instance of `signedIntegral`/`suffix`. Only the root allocation's batch payments and root signs are moved into the chain. `readout` still contains every descendant's thinning and normalization through `childLaw` = ∏ `Retain.law` (defined via the global `pre`), the `Station.screen` ancestor tests, and the descendant ratios t/w. It is keyed by the whole port list and the whole allocation vector. Hypotheses: hΔ, hinj, ht (|t| ≤ 1/(Δ−1), critical value included; needed only to make the signs PairFactors) and hv (assumed, derivable from 0 ≤ b ≤ S ≤ 1/8 by `table_valid`). Down/Capped/0 < b s p are not needed here, only for the link to `mean`. Not proved here: the composite Σ_n joint_n / Σ_n (lifted denominator)_n = `Retain.mean` (a few lines from `SignedRow.pooled_mean`, `canonical_raw`, `Physical.denominator`), any bound |readout| ≤ 1, a decomposition of `readout` into unary/pair factors on slots (site emission, allocation indicators per slot, the screen as pair tests), replacement of the exact child laws by frozen compressed child lists and its error, and a signed Atom with an error bound. The tape deviations of FiniteTape and the Bernoulli-bit counter carry over unchanged. This file makes no cost, size, bit or runtime statement, and the project has no cost model.

Contributed through the Dot helper handoff resumed-forecast-20261213/ising-physical-signed (sha256 13503913...); rechecked here.
-/
noncomputable section
open Finset
open CriticalCounting.Integration.Tapes
set_option linter.unusedSectionVars false

namespace CriticalCounting.Ising.Spine.Physical

open AncestorMask WeightedMultigraph Proposal WalkNorm Retain Moves PathMarks
open PortEvents TapeBridge

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

def payload (H : WeightedMultigraph V E) (ord : V → Finset E → List V)
    (W : Finset V) (w : E → ℝ) (b : PlaneShape → V → ℝ) (ξ : ℝ) (B : ℕ)
    (s : PlaneShape) (x : V) (vs : List V) (F : CycleForest E) : ℝ :=
  SignedRow.childLaw H ord W (capLaw ord b w ξ B) b vs F *
    Station.screen (SignedRow.packet ord s x vs F) * F.weight (fun e => H.t e / w e)

def readout (H : WeightedMultigraph V E) (ord : V → Finset E → List V)
    (W : Finset V) (w : E → ℝ) (b : PlaneShape → V → ℝ) (ξ : ℝ) (B : ℕ)
    (s : PlaneShape) (x : V) (vs : List V) (u : List ℕ) : ℝ :=
  ∑ F ∈ Device.unmaskedSet H ord W s vs,
    (if u = batches F then 1 else 0) * payload H ord W w b ξ B s x vs F

theorem walk_table {I : Type*} (base : V) (m B : ℕ) (z : V → ℕ → ℝ) (vs : List V)
    (s : Finset I) (rs : I → List ℕ) (f : I → ℝ)
    (hlen : ∀ x ∈ s, (rs x).length = vs.length) :
    walk m B z vs (Batch.encode m B 0 0)
      (fun u => ∑ x ∈ s, (if u = rs x then 1 else 0) * f x) =
    ∑ x ∈ s, paid m B z vs (rs x) 0 0 * f x := by
  let y : Fin (vs.length+1) → V := Fin.snoc (α := fun _ => V) vs.get base
  have hy : labels y = vs := by
    rw [labels]
    simp only [y, Fin.snoc_castSucc, List.ofFn_get]
  have h := sum_table m B z y s rs f (fun x hx => (hlen x hx).trans (congrArg List.length hy.symm))
  rwa [sum_marks, hy] at h

theorem walk_readout (H : WeightedMultigraph V E) (ord : V → Finset E → List V)
    (W : Finset V) (w : E → ℝ) (b : PlaneShape → V → ℝ) (ξ : ℝ) (B : ℕ)
    (s : PlaneShape) (x : V) (vs : List V) :
    walk (arity s) B (table b s) vs (Batch.encode (arity s) B 0 0)
      (readout H ord W w b ξ B s x vs) =
      SignedRow.suffix H ord W w b ξ B s x vs := by
  unfold readout SignedRow.suffix
  rw [walk_table x (arity s) B (table b s) vs (Device.unmaskedSet H ord W s vs)
    batches (payload H ord W w b ξ B s x vs)
    (fun F hF => batches_length ((Device.mem_unmaskedSet H ord W s vs F).mp hF).1)]
  refine sum_congr rfl fun F _ => ?_
  simp only [SignedRow.term, payload, mul_assoc]

variable {Δ : ℕ} (G : WeightedMultigraph V E) (pf ps : E → Fin Δ)
  (U : Finset (V × Fin Δ)) (p : V × Fin Δ) (rank : XDart V E Δ → ℕ)
  (hΔ : 2 ≤ Δ) (hinj : Function.Injective (G.endPort pf ps))
  (ht : ∀ e, |G.t e| ≤ 1 / dR Δ)

local notation "X" => G.expand Δ pf ps
local notation "A" => Polymer.ordered G pf ps rank

/-- The physical acceptance gate is nonnegative even on failed draws. -/
theorem gates_nonneg (s : PlaneShape) (B n : ℕ) (i : Fin ((n+1)*(n+1)+1+1))
    (u : Fin (n+1) → Lift.Symbol (Option (XDart V E Δ)) (arity s) B) :
    0 ≤ (Lift.gates (Raw.checks G pf ps U p rank ∅ ∅ hΔ n) (arity s) B i).toFactor.φ u := by
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [Lift.gates, Fin.cons_zero]
    exact (terminal_bound (u (Fin.last n)).2.1).1
  · rw [Lift.gates, Fin.cons_succ]
    exact Raw.checks_nonneg G pf ps U p hΔ rank ∅ ∅ j (Lift.letters u)

/-- All additional root signs are separate unary tests on the letter projection. -/
theorem gates_split (s : PlaneShape) (B n : ℕ)
    (u : Fin (n+1) → Lift.Symbol (Option (XDart V E Δ)) (arity s) B) :
    prodFactors (fun i => (Lift.gates
      (FiniteTape.signedChecks G pf ps U p rank ∅ ∅ hΔ ht n) (arity s) B i).toFactor) u =
    prodFactors (fun i => (Lift.gates
      (Raw.checks G pf ps U p rank ∅ ∅ hΔ n) (arity s) B i).toFactor) u *
    prodFactors (fun j : Fin (n+1) =>
      (Lift.project (arity s) B (FiniteTape.signQuery G pf ps hΔ ht j)).toFactor) u := by
  have hu : u = Lift.zip (Lift.letters u) (Lift.marks u) := rfl
  rw [hu, Lift.gates_zip, Lift.gates_zip, FiniteTape.signedChecks_eq, ← mul_assoc]
  rfl

variable (s : PlaneShape) (B : ℕ) (b : PlaneShape → (V × Fin Δ) → ℝ)
  (S : (V × Fin Δ) → ℝ) (hv : ∀ v, Batch.Valid (table b s v) (S v))

/-- The only residual observable reads the allocation and the child table.
The signed filters themselves have exactly the same stochastic chain as Q. -/
theorem numerator (ξ : ℝ) (n : ℕ) :
    Lift.joint (Raw.tape G pf ps U p hΔ hinj n) (tag G pf ps) (table b s) S hv
      (FiniteTape.signedChecks G pf ps U p rank ∅ ∅ hΔ ht n) (arity s) B
      (fun q => readout X A U wEnv b ξ B s p (ports G pf ps q)) =
    SignedRow.signedIntegral G pf ps U p rank hΔ hinj
      (SignedRow.suffix X A U wEnv b ξ B s p) n := by
  rw [Lift.joint_eq (Raw.tape G pf ps U p hΔ hinj n) (tag G pf ps) (table b s) S hv
    (FiniteTape.signedChecks G pf ps U p rank ∅ ∅ hΔ ht n) rfl (ports G pf ps)
    (clean_signed G pf ps U p rank hΔ ht n), SignedRow.signedIntegral]
  apply congrArg (Raw.tape G pf ps U p hΔ hinj n).integral
  funext q
  rw [FiniteTape.signedChecks_eq, walk_readout, mul_assoc]
  rfl

end CriticalCounting.Ising.Spine.Physical

