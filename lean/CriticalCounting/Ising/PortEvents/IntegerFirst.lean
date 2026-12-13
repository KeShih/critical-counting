import CriticalCounting.Ising.PortEvents.IntegerTape
import CriticalCounting.Ising.PortEvents.Denominators
import CriticalCounting.Ising.PortEvents.PolymerSums

/-!
# Integer sweep for the signed first coefficient

The local scaled arrays are inputs. Their existence follows from the
clearing statements for the port tape, not from an assumption that the
target coefficient is known. The result concerns k=1 only.

Integration notes (review). Scope. first_error states |pooled atoms₀ I (3(Δ−1)) m − [z¹](H.expand Δ pf ps).Bser U x| ≤ 3·dR Δ·L²/√m, with L = |V|·Δ. It holds for every family I of integer tables whose casts equal κ·kernelDen Δ and φ·factorDen Δ D of the actual length atoms, with D > 0, injective rank, hinj, 2 ≤ Δ and |t_e| ≤ 1/dR Δ. The left side is the exact rational readout of the integer sweeps. The right side is the true first coefficient: it is reached through PolymerSums.plan_first, which has zero bias. This is the integer/rational counterpart of PolymerSums.estimate_first, with the same bound, and supersedes it for k = 1. arrays shows that such tables exist whenever D clears every t_e, for example D = TapeInt.den q for rational weights (RationalPort.edge_scale, TapeInt.den_pos). Hence the hypotheses are satisfiable and the statement is not vacuous for rational inputs. arrays uses Classical.choice. It also discharges, for this Input interface, the Denominators note that the instantiation of Clears had not been carried out. What remains. (1) lengthAtom is a noncomputable abbrev: its alphabet coding FiniteTape.code is Fintype.equivFinOfCardEq, and its kernels are real-valued. So pooled atoms₀ I … is not an executable term, and no #eval exists. (2) I is a hypothesis, not a construction. No theorem builds Local (atoms₀ i) A₀ B₀ from the RationalPort tables (for example kern = scaled A₀ ∘ rowQ ∘ code.symm and pair = scaled B₀ ∘ factorQ ∘ code.symm with D = den q). That needs a computable letter code and a computable topology/endpoint-only stand-in for Atom. (3) The graph encoding is not formalised: the ports, U, x and a computable injective rank from G. (4) No bit, memory or time bound beyond the output-size lemma, and the project has no cost model. first_keys and first_slots are counts, not costs. (5) Only k = 1 is covered. The bias hypothesis of portExpansion_algorithm_eps_of_tapes for 2 ≤ k ≤ K is not discharged. The plan inherits FiniteTape's deviations from §1.4 and from the spine route: fixed lengths 1..|Ṽ|, decoding of all positions, and no stopped first-return path, retained masses or Hybrid. This is a direct theorem about the first coefficient, not an FPTAS statement.

Contributed through the Dot helper handoff resumed-forecast-20261213/ising-integer-first (FirstCorrect.lean, sha256 d0c2bb5d..., installed as IntegerFirst); rechecked here.
-/

set_option linter.unusedSectionVars false
namespace CriticalCounting.Ising.PortEvents.IntegerTape
open CriticalCounting.Ising.Proposal
open CriticalCounting.Ising.PortEvents.FiniteTape
open CriticalCounting.Ising.PortEvents.Denominators
open CriticalCounting.Integration.Tapes
open CriticalCounting.Integration.Tapes.Compact
open CriticalCounting.Integration.Tapes.Compact.DP

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {Δ D : ℕ} (H : WeightedMultigraph V E) (pf ps : E → Fin Δ)
  (U : Finset (V × Fin Δ)) (x : V × Fin Δ)
  (hΔ : 2 ≤ Δ) (hinj : Function.Injective (H.endPort pf ps))
  (ht : ∀ e, |H.t e| ≤ 1 / dR Δ) (rank : XDart V E Δ → ℕ)

local notation "L₀" => Fintype.card (V × Fin Δ)
noncomputable abbrev lengthAtom (i : Fin L₀) :=
  atom H pf ps U x rank ∅ ∅ hΔ hinj ht i.val

local notation "atoms₀" => lengthAtom H pf ps U x hΔ hinj ht rank
local notation "A₀" => kernelDen Δ
local notation "B₀" => factorDen Δ D

/-- Existence of integer arrays for these actual kernels and factors,
including sign, endpoint and dummy values. Not an extraction procedure. -/
theorem arrays (hD : ∀ e, Denominators.Clears D (H.t e)) :
    Nonempty (∀ i, Local (atoms₀ i) A₀ B₀) := by
  have h (i : Fin L₀) : Nonempty (Local (atoms₀ i) A₀ B₀) :=
    input_nonempty (atoms₀ i).tree (atoms₀ i).fs
      (atom_kernel H pf ps U x hΔ hinj ht rank ∅ ∅ i.val)
      (atom_factors H pf ps U x hΔ hinj ht rank ∅ ∅ hD i.val)
  exact ⟨fun i => Classical.choice (h i)⟩

/-- Each length has exactly one chain. Their root labels are pooled by
addition, never combined into an assignment with one coordinate per length. -/
theorem first_slots (m : ℕ) [NeZero m] :
    (∑ i, Fintype.card (Slots ((atoms₀ i).tree.front 0) m)) ≤ L₀ * m :=
  pooled_slots atoms₀ (fun i => atom_front H pf ps U x hΔ hinj ht rank ∅ ∅ i.val 0) m

theorem first_keys (m : ℕ) [NeZero m] :
    (∑ i, ∑ t, nodeKeys (atoms₀ i).tree m t) ≤
      L₀ * (L₀ * ((width V E Δ+1+1) * ((width V E Δ+1)*m)^2)) :=
  pooled_keys atoms₀ (fun i => atom_children H pf ps U x hΔ hinj ht rank ∅ ∅ i.val)
    (fun i => i.isLt) (fun _ => rfl) m

/-- An actual rational output on local integer input, for the signed
first coefficient of the residual expanded graph. -/
theorem first_error (hD : 0 < D) (hr : Function.Injective rank)
    (I : ∀ i, Local (atoms₀ i) A₀ B₀) (m : ℕ) [NeZero m] :
    |(pooled atoms₀ I (3*(Δ-1)) m : ℝ) - PowerSeries.coeff 1 ((H.expand Δ pf ps).Bser U x)| ≤
      3 * dR Δ * (L₀ : ℝ)^2 / Real.sqrt (m : ℝ) := by
  have hw (i : Fin L₀) : (atoms₀ i).wt = ((3*(Δ-1) : ℕ) : ℝ) := by
    change 3 * dR Δ = _
    rw [Nat.cast_mul, Nat.cast_ofNat]
  have h := pooled_error atoms₀ I (kernelDen_pos Δ) (factorDen_pos Δ hD)
    (3*(Δ-1)) hw m
  rw [← Polymer.plan_first H pf ps U x rank hΔ hinj ht hr]
  exact h.trans (div_le_div_of_nonneg_right
    (plan_load H pf ps U x hΔ hinj ht rank ∅ ∅) (Real.sqrt_nonneg _))

end CriticalCounting.Ising.PortEvents.IntegerTape
