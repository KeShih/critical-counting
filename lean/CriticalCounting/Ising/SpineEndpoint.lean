import CriticalCounting.Ising.SpineEvaluation
import CriticalCounting.Ising.SpineSettings

/-!
# A deterministic coefficient oracle on a critical expanded graph

The order is k+1. Each actual shape builds its positive table once and
passes it as a first-order argument to the signed evaluator. The only
precision input to the public algorithm is a positive rational ε.
This file does not assert a machine-time bound.

Integration notes (review 2026-12-13). `oracle_bound` closes item (i) of SpineEvaluation's notes at the level of one query: for every U, p ∈ U, k and rational ε > 0 the public `oracle` is within ε of [z^{k+1}](G.expand Δ pf ps).Bser U p; `tuned_bound` discharges the five numerical inequalities via SpineBudget.settings at X = tiltDen Δ, H = requested ε. hΔ is redundant given h3. Accuracy only; no cost model.

Contributed through the Dot helper handoff resumed-forecast-20261213/ising-spine-endpoint (sha256 94bc9c40...); rechecked here.
-/

open Finset PowerSeries
set_option linter.unusedSectionVars false
namespace CriticalCounting.Ising.Spine.Plan
open Retain Device Proposal PortEvents WalkNorm WeightedMultigraph Physical.Rational

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {Δ : ℕ}
  (G : WeightedMultigraph V E) (pf ps : E → Fin Δ)
  (U : Finset (V × Fin Δ)) (p : V × Fin Δ) (rank : XDart V E Δ → ℕ)
  (hΔ : 2 ≤ Δ) (hinj : Function.Injective (G.endPort pf ps))
  (ht : ∀ f, |G.t f| ≤ 1 / dR Δ)
  (q : E → ℚ) (hq : ∀ f, (q f : ℝ) = G.t f)
  (e : Option (XDart V E Δ) ≃ Fin (FiniteTape.width V E Δ + 1))
  (dom : List (V × Fin Δ)) (cover : ∀ v, v ∈ dom)
  (hr : Function.Injective rank) (h3 : 3 ≤ Δ)
  (k : ℕ)

local notation "NP" => Fintype.card (V × Fin Δ)
local notation "X" => G.expand Δ pf ps

section Tuned

variable (D H : ℕ) (hD : 0 < D) (hH : 0 < H)
  (hsmall : 2 * (1 / (D:ℝ)) * constWalk Δ ≤ 1/64)
  (cfg : Budget Δ k (Fintype.card (V × Fin Δ)) D H)

local notation "B₀" => capIndex k NP D H
local notation "ξ₀" => (1 / (D:ℚ))

theorem recip_pos (n : ℕ) (hn : 0 < n) : 0 < ((1/(n:ℚ) : ℚ):ℝ) := by
  rw [Rat.cast_div,Rat.cast_one,Rat.cast_natCast]
  positivity

include hsmall in
theorem recip_small :
    2 * ((ξ₀ : ℚ):ℝ) * constWalk Δ ≤ 1/64 := by
  rw [Rat.cast_div,Rat.cast_one,Rat.cast_natCast]
  exact hsmall

local notation "valid₀" => primal_valid G pf ps U rank hΔ hinj e dom cover hr h3 B₀ ξ₀
  (recip_pos D hD) (recip_small D hsmall)

@[noinline] def tuned : ℚ :=
  letI : NeZero cfg.M := ⟨cfg.main_pos.ne'⟩
  letI : NeZero cfg.m := ⟨cfg.scalar_pos.ne'⟩
  layerEval G pf ps U p rank hΔ hinj q e dom B₀ ξ₀ valid₀ k cfg.M cfg.m cfg.p

include ht hq hH in
theorem tuned_bound (hp : p ∈ U) :
    |(tuned G pf ps U p rank hΔ hinj q e dom cover hr h3 k D H hD hsmall cfg : ℝ) -
      coeff (k+1) ((X).Bser U p)| ≤ 1 / (H:ℝ) := by
  letI : NeZero cfg.M := ⟨cfg.main_pos.ne'⟩
  letI : NeZero cfg.m := ⟨cfg.scalar_pos.ne'⟩
  have hξ : ((ξ₀ : ℚ):ℝ) = 1/(D:ℝ) := by
    rw [Rat.cast_div,Rat.cast_one,Rat.cast_natCast]
  have hg : (0:ℝ) < 1 / (baseDen Δ k NP D H : ℝ) :=
    one_div_pos.mpr (by exact_mod_cast (show 0 < baseDen Δ k NP D H from floorDen_pos _ _))
  refine layerEval_bound G pf ps U p rank hΔ hinj ht q hq e dom cover hr h3
    B₀ ξ₀ (recip_pos D hD) (recip_small D hsmall) valid₀ k cfg.M cfg.m cfg.p hp
    (by positivity) (ζ := 1/(6*(cfg.M:ℝ))) (by positivity) hg ?_ le_rfl cfg.safe ?_ cfg.accurate
  · rw [hξ,capIndex_eq]
  · rw [hξ]; exact cfg.steps

end Tuned

variable (ε : ℚ) (hε : 0 < ε)

/-- Approximate the coefficient of order k+1 at p using only finite
graph data and rational arithmetic. The edge labels q are the actual
input, with correspondence to G.t needed only in the theorem. -/
def oracle : ℚ :=
  let hN : 0 < NP := Fintype.card_pos_iff.mpr ⟨p⟩
  tuned G pf ps U p rank hΔ hinj q e dom cover hr h3 k (tiltDen Δ) (requested ε)
    (tiltDen_pos Δ) (tiltDen_small h3)
    (settings Δ k NP (tiltDen Δ) (requested ε) hN (tiltDen_pos Δ) (requested_pos hε))

include ht hq in
theorem oracle_bound (hp : p ∈ U) :
    |(oracle G pf ps U p rank hΔ hinj q e dom cover hr h3 k ε hε : ℝ) -
      coeff (k+1) ((X).Bser U p)| ≤ (ε:ℝ) := by
  have hN : 0 < NP := Fintype.card_pos_iff.mpr ⟨p⟩
  exact (tuned_bound G pf ps U p rank hΔ hinj ht q hq e dom cover hr h3 k
    (tiltDen Δ) (requested ε) (tiltDen_pos Δ) (requested_pos hε) (tiltDen_small h3)
    (settings Δ k NP (tiltDen Δ) (requested ε) hN (tiltDen_pos Δ) (requested_pos hε))
    hp).trans (requested_le hε)

end CriticalCounting.Ising.Spine.Plan
