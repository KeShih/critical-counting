import CriticalCounting.Ising.SpineSchedule
import CriticalCounting.Ising.SpineRowOracle

/-!
# Integer parameters for one actual coefficient query

There are N length classes and N ports. There are r.nodes+1 jobs and
a uniform length bound (k+1)N. The prefactor of N in Pool.cost is not
folded into the sample accuracy a second time.

Integration notes (review). Scope (review 2026-12-13). Integer parameter package for one coefficient query at layer k. With N = nP, L = R = sizeLimit k N = (k+1)N, B = capIndex k N X H (so bits (k+1) N (1/X) (1/H) = B by capIndex_eq), γ = 1/baseDen = 1/floorDen Δ B and ζ = 1/(6M), `settings` (N, X, H > 0) constructs M, m, p with exactly the premises hm, hs, hR of SpineCertified.stored_query (ξ = 1/X, η = 1/H) and of Plan.solver (hs). It also gives the scalar-sweep inequalities with t = k (enough, since |τ| ≤ r.nodes = k by visit_depth). This closes the arithmetic part of SpineSchedule's and SpineCascade's 'charges … not composed' item: the parameters are now jointly instantiated. Not done: no theorem consumes a Budget. X with 2(1/X)·constWalk Δ ≤ 1/64 (hsmall) and H with 1/H ≤ the outer oracle tolerance are not chosen. γ is not composed with stored_floor (needs floor_le and scale_le_one). The scalar precision is not linked to a Sound/Good oracle or to solver's hψ. Plan.Budget (structure) and Plan.budget (SpineCascade theorem) differ only in case. Magnitudes only; no cost model.

Contributed through the Dot helper handoff resumed-forecast-20261213/ising-spine-budget (sha256 581afdad...); rechecked here.
-/

namespace CriticalCounting.Ising.Spine.Plan
open Device WalkNorm Physical.Rational

def sizeLimit (k N : ℕ) := (k+1)*N

def baseDen (Δ k N X H : ℕ) := floorDen Δ (capIndex k N X H)

def countMain (Δ k N X H : ℕ) :=
  samples (sizeLimit k N) N (baseDen Δ k N X H) (tapeDen k X H)

def countScalar (Δ k N X H : ℕ) :=
  scalarSamples k (countMain Δ k N X H) N (baseDen Δ k N X H)

structure Budget (Δ k N X H : ℕ) where
  M : ℕ
  m : ℕ
  p : ℕ
  main_pos : 0 < M
  scalar_pos : 0 < m
  safe : 2 * (N * Pool.cost (sizeLimit k N) M (1 / (6 * (M:ℝ)))) ≤
    1 / (baseDen Δ k N X H : ℝ)
  steps : sizeLimit k N * Pool.rowCost N M (sizeLimit k N)
    (1/(6*(M:ℝ))) (1/(baseDen Δ k N X H : ℝ)) ≤
    devTape (k+1) (1 / (X:ℝ)) (1 / (H:ℝ))
  accurate :
    let δ := (N:ℝ)^2 / Real.sqrt (m:ℝ)
    let γ := 1 / (baseDen Δ k N X H : ℝ)
    2*δ ≤ γ ∧ 1 / (2:ℝ)^p ≤ δ / γ ∧ 3*(k:ℝ)*δ ≤ (1 / (6*(M:ℝ))) * γ

/-- Computes only three natural numbers. Real quantities occur only
in erased proof fields. -/
def settings (Δ k N X H : ℕ) (hN : 0 < N) (hX : 0 < X) (hH : 0 < H) :
    Budget Δ k N X H := by
  have hL : 0 < sizeLimit k N := Nat.mul_pos (Nat.succ_pos k) hN
  have hD : 0 < baseDen Δ k N X H := floorDen_pos _ _
  have hT : 0 < tapeDen k X H := by unfold tapeDen; positivity
  have h := charges hN hL hD hT
  have hm : 0 < countMain Δ k N X H := h.1
  have g := scalar_budget k hm hN hD (Nat.le_succ k)
  exact ⟨countMain Δ k N X H, countScalar Δ k N X H, roundBits k (countMain Δ k N X H),
    hm, g.1, h.2.2.2.1, h.2.2.2.2.trans_eq (tapeDen_eq k X H), g.2.2⟩

/-- A closed upper bound in the cap target, without the clog. -/
theorem base_bound (Δ k N X H : ℕ) (hX : 0 < X) (hH : 0 < H) :
    baseDen Δ k N X H ≤ 4 * capTarget k N X H * (1+6*(Δ-1)*capTarget k N X H) := by
  have hc := (capIndex_range k N X H hX hH).2.le
  unfold baseDen floorDen
  rw [pow_succ]
  calc
    _ ≤ 2*capTarget k N X H * 2 * (1+3*(Δ-1)*(2*capTarget k N X H)) := by gcongr
    _ = _ := by ring

end CriticalCounting.Ising.Spine.Plan
