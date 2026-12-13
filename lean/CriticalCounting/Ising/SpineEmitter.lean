import CriticalCounting.Ising.SpineSolver
import CriticalCounting.Ising.SpineGraphColumn
import CriticalCounting.Ising.SpinePacketPaths
import CriticalCounting.Ising.SpineSchedule

/-!
# The prescribed signed row algorithm at a positive retained root

Both integer path selection and the route column evaluator are now
instantiated. All occurrence tapes are obtained by the same recursion
and a single path supplier, with no weight or sample witness as input.

Integration notes (review). Scope (review 2026-12-13). `emitter` is a concrete Draw. At (τ, s, C, x) it is PacketQ.Direct.directStore over PathPay weights (weights C) and cleanBuf packets (packets C), with real column ψ := (GraphColumn.numeric … e m a dom τ p x · : ℝ) (route root p, target x), integer column psi := GraphColumn.mask … τ p x and scale 2^a (hψ := mask_eq). It depends on the data G pf ps U p rank q b z S e dom m a and on the proofs hb and valid. It takes no picker, Chosen witness, accuracy or Good witness. `emitter_chosen` proves SpineInstalled.Chosen for draw := emitter and ψ := that numeric column (storedPaths_correct at N := NP, O := (Route.start x).row x). It holds for every τ, s and x, not only visited live rows. `signed_hybrid` is Plan.solver with Chosen and hψ discharged. hψ comes from GraphColumn.pointwise on every visited live row: Floor from hQ and Down's 0 ≤ z, |τ| ≤ r.nodes via visit_depth, and the same ζ, γ in hs. Conclusion: Pool.Hybrid NP M L ((r.nodes+1)·NP) ζ γ (Retain.mean … r p) (solve … emitter dom r p). Remaining hypotheses: hΔ, hinj, ht, hq, hb, valid, cover, injective rank, 0 < ξ, Down, Capped, 0 < z r p, (r.nodes+1)·NP ≤ L, 0 ≤ ζ, 0 < γ, the floor hQ at every shape, 2·NP·cost L M ζ ≤ γ, 2δ ≤ γ, 2^-a ≤ δ/γ and 3·r.nodes·δ ≤ ζγ with δ = NP²/√m. A computable e and dom must be supplied. Closed: SpineInstalled open items (1) and (2) for this draw and column; SpinePacketPaths open items (1) and (2); SpineGraphColumn open items (1) and (2). Available elsewhere but not composed: for z := Z₀ = masses = cast z₀ (b := z₀, hb by rfl), Down = stored_down, hQ = floor_le ∘ stored_floor (γ = 1/floorDen Δ B, ξ ≤ 1 by scale_le_one), and hlen, hs, hδ, hround, htol from SpineBudget.settings (a := Budget.p, m := Budget.m, ζ = 1/(6M), L = (k+1)·NP, r ∈ layer k so r.nodes = k). Not stated: Capped and valid for Z₀ at every shape (capLaw_capped and table_valid_strict from certified and canonical_stability). Still open: the stored_query composition giving |coefficient − [z^{k+1}]B| ≤ η for the emitted solve (R = (k+1)·NP), the choices of X and H, truncOrder for the outer depth, and the Bser bridge. The exterior transport in certify remains definitional (no congruence lemma). 'Concrete' means a defined term, not a running-time statement. The IR observation that the real ψ is captured but not evaluated is an inspection, not a theorem. This project has no cost model. Skeptic review (second lens): no remaining hypothesis is Chosen or hψ in disguise; the orientation of the column is consistent; dead and zero-mass rows are handled. Review finding (major, scope, both lenses): no coefficient error bound |coefficient − [z^{k+1}]B| ≤ η is stated; the stored_query composition (Z₀, Capped/valid for Z₀, the layer-k instantiation, est := solve … emitter), the outer depth vs truncOrder and the Bser presentation bridge remain open.

Contributed through the Dot helper handoff resumed-forecast-20261213/ising-spine-emitter (sha256 7be4fa9a...); rechecked here.
-/

open Finset
set_option linter.unusedSectionVars false
namespace CriticalCounting.Ising.Spine.Plan
open Retain Bundle Route Device Proposal PortEvents WeightedMultigraph

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {Δ B M : ℕ} [NeZero M] {ξ : ℝ}
  (G : WeightedMultigraph V E) (pf ps : E → Fin Δ)
  (U : Finset (V × Fin Δ)) (p : V × Fin Δ) (rank : XDart V E Δ → ℕ)
  (hΔ : 2 ≤ Δ) (hinj : Function.Injective (G.endPort pf ps))
  (ht : ∀ e, |G.t e| ≤ 1 / dR Δ)
  (q : E → ℚ) (hq : ∀ e, (q e : ℝ) = G.t e)
  (b : PlaneShape → (V × Fin Δ) → ℚ)
  (z : PlaneShape → (V × Fin Δ) → ℝ)
  (hb : ∀ s v, (b s v : ℝ) = z s v)
  (S : (V × Fin Δ) → ℝ)
  (valid : ∀ s v, Batch.Valid (table z s v) (S v))
  (e : Option (XDart V E Δ) ≃ Fin (FiniteTape.width V E Δ + 1))
  (dom : List (V × Fin Δ)) (m : ℕ) [NeZero m] (a : ℕ)

local notation "Port" => V × Fin Δ
local notation "NP" => Fintype.card (V × Fin Δ)
local notation "X" => G.expand Δ pf ps
local notation "A" => Polymer.ordered G pf ps rank
local notation "Law" => capLaw A z wEnv ξ B
local notation "ψQ" => GraphColumn.numeric G pf ps U rank hΔ hinj B b z hb S valid e m a dom
local notation "ψZ" => GraphColumn.mask G pf ps U rank hΔ hinj B b z hb S valid e m a dom
local notation "maskEq" => GraphColumn.mask_eq G pf ps U rank hΔ hinj B b z hb S valid e m a dom

def emitter : Draw V E Δ B M := fun τ s C x =>
  PacketQ.Direct.directStore G pf ps U x rank hΔ hinj s B b z hb S (valid s)
    (weights C) q (packets C) e (fun D => (ψQ τ p x D : ℝ))
    (ψZ τ p x) (p := 2^a) (by positivity) (fun D => by rw [Nat.cast_pow]; exact maskEq τ p x D)

local notation "Run" => emitter (B := B) (M := M) G pf ps U p rank hΔ hinj q b z hb S valid e dom m a

theorem emitter_chosen (r : PlaneShape) :
    Chosen G pf ps U rank hΔ hinj q b z S valid r Run
      (fun τ x D => (ψQ τ p x D : ℝ)) := by
  intro τ s _ x _
  let C := kids G pf ps U rank q b Run r τ s
  exact PacketQ.Direct.storedPaths_correct G pf ps U x rank hΔ hinj s B b z hb S (valid s)
    (weights C) q (packets C) e (fun D => (ψQ τ p x D : ℝ))
    (ψZ τ p x) (p := 2^a) (by positivity) (fun D => by rw [Nat.cast_pow]; exact maskEq τ p x D) ((Route.start x).row x)

local notation "δ" => (NP:ℝ)^2 / Real.sqrt (m:ℝ)

include ht hq in
theorem signed_hybrid (r : PlaneShape) (cover : ∀ v, v ∈ dom)
    (hr : Function.Injective rank) (hξ : 0 < ξ) (hd : Down X A U Law z)
    (hL : Capped Law ξ wEnv) (hp : 0 < z r p)
    {L : ℕ} {ζ γ : ℝ} (hlen : (r.nodes+1)*NP ≤ L) (hζ : 0 ≤ ζ) (hγ : 0 < γ)
    (hQ : ∀ s x, 0 < z s x → γ ≤ ∑ k : Fin NP, rowIntegral G pf ps U x rank hΔ hinj s B z k.val)
    (hs : 2 * (NP * Pool.cost L M ζ) ≤ γ)
    (hδ : 2*δ ≤ γ) (hround : 1 / (2:ℝ)^a ≤ δ/γ)
    (htol : 3 * (r.nodes:ℝ) * δ ≤ ζ*γ) :
    Pool.Hybrid NP M L ((r.nodes+1)*NP) ζ γ (mean X A U Law z wEnv r p)
      (solve G pf ps U rank q b Run dom r p : ℝ) := by
  refine solver G pf ps U p rank hΔ hinj ht q hq b z S valid r Run
    (fun τ x D => (ψQ τ p x D : ℝ)) hr hξ hd hL hb ?_
    (emitter_chosen (B := B) (M := M) G pf ps U p rank hΔ hinj q b z hb S valid e dom m a r)
    hlen hζ hγ hQ hs dom cover hp
  intro τ s h x _ D
  have hlen' : (τ.length:ℝ) ≤ r.nodes :=
    by exact_mod_cast ((Nat.le_add_right _ _).trans (visit_depth h))
  have herr : 3 * (τ.length:ℝ) * δ ≤ ζ*γ :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlen' (by norm_num : (0:ℝ) ≤ 3))
      (by positivity)).trans htol
  have hf : GraphColumn.Floor G pf ps U rank hΔ hinj B z γ τ :=
    fun i _ y h0 => hQ i.1 y (lt_of_le_of_ne (hd i.1 y).1 (Ne.symm h0))
  exact GraphColumn.pointwise G pf ps U rank hΔ hinj ht B b z hb S valid e m a dom τ p x
    cover hγ hf hδ hround herr D

end CriticalCounting.Ising.Spine.Plan
