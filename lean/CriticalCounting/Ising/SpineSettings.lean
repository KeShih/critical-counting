import CriticalCounting.Ising.SpineBudget
import CriticalCounting.Ising.SpineCertified

/-!
# Input precision and walk normalization without real oracles

For every Δ≥3 choose a single integer X(Δ), independent of the graph,
coefficient order and requested accuracy. For a positive rational target
ε choose H = ceil(1/ε), not the denominator of an input encoding.

Integration notes (review). Scope (review 2026-12-13). The module fixes two numerical parameters only. tiltDen Δ = 128·(3d(1+K)+2d²(1+K))+1 (d = Δ−1, K = d(d+3)) is an integer that depends only on Δ. For Δ ≥ 3, tiltDen_small proves the hsmall shape 2·(1/X)·constWalk Δ ≤ 1/64 over ℝ: sExt ≤ 3 since d ≥ 2, constB ≤ K, and constWalk ≤ 3d(1+K) + 2d²(1+K) < X/128. requested ε = ⌈1/ε⌉₊ for rational ε > 0 satisfies 0 < H, 1/H ≤ ε (requested_le, over ℝ) and H < 1/ε + 1 (requested_lt, over ℚ). With ε := localError K N ε₀ ρ (localError_pos, localError_cast), this gives 1/H ≤ oracleTol. Closed: the 'choice of X with 2(1/X)C_Δ ≤ 1/64' and 'choice of H with 1/H ≤ localError' items recorded in SpineBudget, SpineSolver, SpineEmitter and SpineOuter, at the level of choices. Not stated here: the rational ξ := 1/(tiltDen Δ : ℚ) with the cast to stored_query's hsmall form, 0 < ξ, and ξ ≤ 1 (scale_le_one). Also not stated: the instance of SpineBudget.settings at X := tiltDen Δ, H := requested(localError …); the stored_floor/floor_le link for γ; and the stored_query composition at Z₀ with est := solve … emitter, which needs Capped/valid for Z₀, the layer-k instantiation and R = L = (k+1)·nP. Still open: depth vs truncOrder (no generic-K end-to-end theorem), the d/N casts, orc := Plan.coefficient per residual and per k, and the Bser bridge. No declaration here is consumed yet; SpineEndpoint is not in the repository. The SpineCertified and SpineBudget imports are unused by this file (only WalkNorm constants are needed). The magnitude is X ≈ 256(Δ−1)⁴. No size or cost claim; this project has no cost model.


Update (integration 2026-12-13): consumed by SpineEndpoint (`oracle`, `tuned_bound`), now in the repository; the 'still open' items above are closed by SpineEndpoint and SpineCount.

Contributed through the Dot helper handoff resumed-forecast-20261213/ising-spine-settings (sha256 e4c02a65...); rechecked here.
-/

namespace CriticalCounting.Ising.Spine.Plan
open Proposal WalkNorm

def tiltDen (Δ : ℕ) : ℕ :=
  let d := Δ - 1
  let K := d * (d + 3)
  128 * (3*d*(1+K) + 2*d^2*(1+K)) + 1

theorem tiltDen_pos (Δ : ℕ) : 0 < tiltDen Δ := Nat.succ_pos _

theorem tiltDen_small {Δ : ℕ} (h3 : 3 ≤ Δ) :
    2 * (1 / (tiltDen Δ : ℝ)) * constWalk Δ ≤ 1/64 := by
  have hd : (2:ℝ) ≤ dR Δ := by
    unfold dR
    exact_mod_cast (show 2 ≤ Δ - 1 by omega)
  have hd0 : 0 ≤ dR Δ := by linarith
  have hs : sExt Δ ≤ 3 :=
    (div_le_iff₀ (by linarith : 0 < dR Δ - 1)).2 (by linarith)
  let K := dR Δ * (dR Δ + 3)
  have hK : constB Δ ≤ K :=
    mul_le_mul_of_nonneg_left (add_le_add le_rfl hs) hd0
  have hW : constWalk Δ ≤ 3*dR Δ*(1+K) + 2*(dR Δ)^2*(1+K) := by
    unfold constWalk
    exact add_le_add
      (mul_le_mul_of_nonneg_left (by linarith only [hK]) (by positivity))
      (mul_le_mul_of_nonneg_left (by linarith only [hK]) (by positivity))
  have hc : (tiltDen Δ : ℝ) =
      128 * (3*dR Δ*(1+K) + 2*(dR Δ)^2*(1+K)) + 1 := by
    simp only [tiltDen, K, dR, Nat.cast_add, Nat.cast_mul, Nat.cast_one,
      Nat.cast_pow, Nat.cast_ofNat]
  have hx : (0:ℝ) < tiltDen Δ := by exact_mod_cast tiltDen_pos Δ
  rw [← mul_div_assoc, mul_one, div_mul_eq_mul_div]
  exact (div_le_iff₀ hx).2 (by linarith only [hW,hc])

def requested (ε : ℚ) := ⌈ε⁻¹⌉₊

theorem requested_pos {ε : ℚ} (h : 0 < ε) : 0 < requested ε :=
  Nat.ceil_pos.mpr (inv_pos.mpr h)

theorem requested_lt {ε : ℚ} (h : 0 < ε) :
    (requested ε : ℚ) < ε⁻¹ + 1 :=
  Nat.ceil_lt_add_one (inv_nonneg.mpr h.le)

theorem requested_le {ε : ℚ} (h : 0 < ε) :
    1 / (requested ε : ℝ) ≤ (ε:ℝ) := by
  have hH := requested_pos h
  have hq : 1 / (requested ε : ℚ) ≤ ε :=
    (one_div_le (by positivity) h).2 (by rw [one_div]; exact Nat.le_ceil _)
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_natCast] using (Rat.cast_le (K := ℝ)).mpr hq

end CriticalCounting.Ising.Spine.Plan
