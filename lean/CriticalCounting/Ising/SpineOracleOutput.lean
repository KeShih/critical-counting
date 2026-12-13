import CriticalCounting.Ising.SpineLayerOutput
import CriticalCounting.Ising.SpineEndpoint

/-!
# Clearing denominators for the public coefficient estimator

The positive cache stores dyadic entries. To bound the magnitude of an
individual entry it suffices to use the first position of the legal
one-child batch containing that very shape. No resummation or inherited
lower bound is needed. The input graph correspondence to real weights
is relevant for accuracy, not for this bit estimate.

Integration notes (review 2026-12-13). The four trailing #print axioms lines of the handoff were removed (audited in Audit.lean). `oracle_cap` is the unfolded RunCost.Price of the public oracle's output. Magnitudes only.

Contributed through the Dot helper handoff resumed-forecast-20261213/ising-spine-oracle-output (sha256 57a62801...); rechecked here.
-/

open Finset
set_option linter.unusedSectionVars false
namespace CriticalCounting.Ising.Spine.Plan.Output
open Retain Device Proposal PortEvents Denominators WalkNorm WeightedMultigraph Physical.Rational

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {Δ : ℕ}
  (G : WeightedMultigraph V E) (pf ps : E → Fin Δ)
  (U : Finset (V × Fin Δ)) (p : V × Fin Δ) (rank : XDart V E Δ → ℕ)
  (hΔ : 2 ≤ Δ) (hinj : Function.Injective (G.endPort pf ps))
  (q : E → ℚ)
  (e : Option (XDart V E Δ) ≃ Fin (FiniteTape.width V E Δ + 1))
  (dom : List (V × Fin Δ)) (cover : ∀ v, v ∈ dom)
  (hr : Function.Injective rank) (h3 : 3 ≤ Δ)
  (B : ℕ) (c : ℚ)

local notation "NP" => Fintype.card (V × Fin Δ)
local notation "Z" => masses G pf ps U rank hΔ hinj B c e dom
local notation "slow" => stored G pf ps U rank hΔ hinj B c e dom
local notation "make" => MassCache.build G pf ps U rank hΔ hinj B c e dom
local notation "lookup" => fun r => MassCache.total dom (make r) slow
local notation "S" => fun _ : V × Fin Δ => ((1/8:ℚ):ℝ)

variable (valid : ∀ s v, Batch.Valid (table (masses G pf ps U rank hΔ hinj B c e dom) s v) ((1/8:ℚ):ℝ))
  (k M m a : ℕ) [NeZero M] [NeZero m]
local notation "DrawAt" => fun r => emitter (B := B) (M := M) G pf ps U p rank hΔ hinj q
  ((lookup) r) Z (cache_cast G pf ps U rank hΔ hinj e dom B c r) S valid e dom m a
local notation "Coeff" => layerEval G pf ps U p rank hΔ hinj q e dom B c valid k M m a

include cover valid in
theorem cache_cap (t : PlaneShape) :
    Clears (2^(B+1)) ((lookup) t t p : ℝ) ∧ |((lookup) t t p : ℝ)| ≤ 1 := by
  rw [cache_cast G pf ps U rank hΔ hinj e dom B c t t p]
  have hw : 0 ≤ Z t p ∧ Z t p ≤ ((1/8:ℚ):ℝ) :=
    (valid (.branch t .nil) p).entries 0
  exact ⟨masses_clear G pf ps U rank hΔ hinj B c e dom cover t p,
    by rw [abs_of_nonneg hw.1]; exact hw.2.trans (by norm_num)⟩

include cover in
theorem layerEval_cap :
    ∃ F : ℕ, 0 < F ∧ F ≤ cap Δ NP M B k q c ∧
      Clears F (Coeff : ℝ) ∧ |(Coeff : ℝ)| ≤ sizeLimit k c :=
  layer_cap (B := B) (M := M) G pf ps U p rank q hΔ dom cover k c lookup DrawAt
    (fun t _ => cache_cap G pf ps U p rank hΔ hinj e dom cover B c valid t)

section Tuning
variable (D H : ℕ) (hD : 0 < D)
  (hsmall : 2 * (1 / (D:ℝ)) * constWalk Δ ≤ 1/64)
  (cfg : Budget Δ k (Fintype.card (V × Fin Δ)) D H)
local notation "ξ₀" => (1 / (D:ℚ))
local notation "B₀" => capIndex k NP D H
local notation "valid₀" => primal_valid G pf ps U rank hΔ hinj e dom cover hr h3 B₀ ξ₀
  (recip_pos D hD) (recip_small D hsmall)
local notation "Tuned" => tuned G pf ps U p rank hΔ hinj q e dom cover hr h3 k D H hD hsmall cfg

theorem tuned_cap :
    ∃ F : ℕ, 0 < F ∧ F ≤ cap Δ NP cfg.M B₀ k q ξ₀ ∧
      Clears F (Tuned : ℝ) ∧ |(Tuned : ℝ)| ≤ sizeLimit k ξ₀ := by
  letI : NeZero cfg.M := ⟨cfg.main_pos.ne'⟩
  letI : NeZero cfg.m := ⟨cfg.scalar_pos.ne'⟩
  exact layerEval_cap G pf ps U p rank hΔ hinj q e dom cover B₀ ξ₀ valid₀ k cfg.M cfg.m cfg.p

end Tuning

theorem oracle_cap (ε : ℚ) (hε : 0 < ε) :
    let npos : 0 < NP := Fintype.card_pos_iff.mpr ⟨p⟩
    let D := tiltDen Δ
    let H := requested ε
    let cfg := settings Δ k NP D H npos (tiltDen_pos Δ) (requested_pos hε)
    let y := oracle G pf ps U p rank hΔ hinj q e dom cover hr h3 k ε hε
    ∃ F : ℕ, 0 < F ∧ F ≤ cap Δ NP cfg.M (capIndex k NP D H) k q (1/(D:ℚ)) ∧
      Clears F (y : ℝ) ∧ |(y : ℝ)| ≤ sizeLimit k (1/(D:ℚ)) := by
  have npos : 0 < NP := Fintype.card_pos_iff.mpr ⟨p⟩
  exact tuned_cap G pf ps U p rank hΔ hinj q e dom cover hr h3 k (tiltDen Δ) (requested ε)
    (tiltDen_pos Δ) (tiltDen_small h3)
    (settings Δ k NP (tiltDen Δ) (requested ε) npos (tiltDen_pos Δ) (requested_pos hε))

end CriticalCounting.Ising.Spine.Plan.Output

