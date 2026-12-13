import CriticalCounting.Ising.SpinePool
import CriticalCounting.Ising.Proposal.Basic

/-!
# An integer schedule for the signed postorder sweep

For reciprocal inputs ξ = 1/X and η = 1/H the sample count, positive
row floor denominator and oracle tolerance denominator are integers.
The shared length bound is also the total number of row replacements.
This does not assert an arithmetic running time for finding the samples.

Integration notes (review). Scope (review 2026-12-13). This module is integer arithmetic for the spine parameters. `floor_le` shows 1/floorDen Δ B ≤ 2^{-(B+1)}/max(1, 3·dR Δ·x·2^B) for x ≤ 1, where floorDen Δ B = 2^(B+1)(1+3(Δ−1)2^B). The right side is the left side of SpineCertified.stored_floor at x = ξ (and ξ ≤ 1 by scale_le_one). This module does not itself bound any acceptance from below. That bound follows only through stored_floor (positive rows of the stored table Z₀, ξ ∈ ℚ, hsmall). `tapeDen_eq` shows 1/(H·X^(k+1)·4^(k+1)) = devTape (k+1) (1/X) (1/H). `charges` is Pool.representatives at a = 1/(2LNDT) plus Pool.counts with R := L, ρ = 1/T and γ = 1/D. For M = samples L N D T = (8L²NDT)² and ζ = 1/(6M) it gives 0 < M, 0 < ζ, 0 < γ, 2·N·cost L M ζ ≤ γ and L·rowCost N M L ζ γ ≤ 1/T. Take N = nP, R = L, D = floorDen Δ B, T = tapeDen k X H, ξ = 1/X ∈ ℚ, η = 1/H and B = capIndex k nP X H (SpineRowOracle.capIndex_eq). Then these are exactly the premises hm, hζ, hγ, hs, hR of SpineCertified.stored_query (and of SpineAnalytic.canonical_analytic and SpineLayer.canonical_query). No corollary states this composition. The intended L = (k+1)·nP plays two roles. It is the Bucket position count: SpinePlan (a) needs L ≥ nP·(arity s+1), and arity s ≤ k on layer k. It is also the replacement count R: SpinePlan (d) has (s.nodes+1)·nP. The module bounds neither actual count by L, and it does not pad a shorter Hybrid or Bucket to exactly L steps. `scalar_budget` takes m = scalarSamples k M N D = (N²·18(k+1)M·D)², p = roundBits k M = clog₂(18(k+1)M), τ = N²/√m = 1/(18(k+1)M·D), γ = 1/D, ζ = 1/(6M) and t ≤ k+1. It gives 0 < τ, 2τ ≤ γ, 2^{-p} ≤ τ/γ and 3tτ ≤ ζγ, the numerical premises of SpineScalar.sweep_target / sweep_accurate, with τ in the form NP²/√m of SpineTransferOutput.pair_error. It is stated over ℝ with Real.sqrt, while sweep_target is over ℚ. The identity τ = 1/(roundDen k M·D) is internal to the proof, so applying the result needs a cast or a restatement. It closes SpineTransferOutput open item (b) ('no explicit budget m') at the level of arithmetic. It does not supply three things: the floor Q ≥ γ of SpineScalar.Sound (SpineTransferOutput (a)), the Sound oracle, or a bound of k+1 on the route length. Using the same D for the scalar floor and the pool floor is a design choice. The scalar normalizer Σ_n rowIntegral at Stack.parent rows matches stored_floor only for z = Z₀, and that is not stated. With M = samples, the sweep's ζ is the Cut.Accurate tolerance of Pool.Joint. Still open: γ = 1/D is not linked to the witnesses Q of Pool.Swap. The Pool.Hybrid premise hy is still unconstructed and satisfiable by R = 0 with est = mean. Plugging these parameters into stored_query therefore does not change what it says, which is still an exact-signed-mean statement. The parameters become meaningful only once a Hybrid of length ≤ L is built with these M, ζ and γ. 'Sample count', 'integer' and all sizes are magnitude statements, and this project has no cost model. The declarations sit in namespace Spine.Plan, but the module does not import SpinePlan.

Contributed through the Dot helper handoff resumed-forecast-20261213/ising-spine-schedule (sha256 05d3cd3d...; an unreachable ring removed); rechecked here.
-/

open Finset
namespace CriticalCounting.Ising.Spine.Plan
open Device Proposal WalkNorm

/-- For rows retained above the cutoff, γ = 1 / floorDen is a common
lower bound on the aggregate unscaled acceptance across lengths. -/
def floorDen (Δ B : ℕ) := 2^(B+1) * (1+3*(Δ-1)*2^B)
def tapeDen (k X H : ℕ) := H * X^(k+1) * 4^(k+1)
def chargeDen (L N D T : ℕ) := 2 * L * N * D * T
def samples (L N D T : ℕ) := (4 * L * chargeDen L N D T)^2

theorem floorDen_pos (Δ B : ℕ) : 0 < floorDen Δ B := by
  unfold floorDen
  positivity

theorem floor_le (Δ B : ℕ) {x : ℝ} (hx : x ≤ 1) :
    1 / (floorDen Δ B : ℝ) ≤ (1 / 2^(B+1)) / max 1 (3 * dR Δ * x * 2^B) := by
  have hd : 0 ≤ dR Δ := by unfold dR; positivity
  have hm : max 1 (3 * dR Δ * x * 2^B) ≤ 1 + 3 * dR Δ * 2^B := by
    refine max_le (le_add_of_nonneg_right (by positivity)) ?_
    have hh := mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (show 0 ≤ 3*dR Δ by positivity) hx)
      (show (0:ℝ) ≤ 2^B by positivity)
    exact hh.trans (le_add_of_nonneg_left zero_le_one)
  rw [div_div]
  apply one_div_le_one_div_of_le (by positivity)
  unfold floorDen
  push_cast
  exact mul_le_mul_of_nonneg_left hm (by positivity)

theorem tapeDen_eq (k X H : ℕ) :
    1 / (tapeDen k X H : ℝ) = devTape (k+1) (1 / (X:ℝ)) (1 / (H:ℝ)) := by
  simp only [tapeDen, devTape, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    div_eq_mul_inv, one_mul, mul_inv, inv_pow]

theorem charges {N L D T : ℕ} (hn : 0 < N) (hl : 0 < L) (hd : 0 < D) (ht : 0 < T) :
    let m := samples L N D T
    let ζ := 1 / (6 * (m:ℝ))
    let γ := 1 / (D:ℝ)
    0 < m ∧ 0 < ζ ∧ 0 < γ ∧ 2 * (N * Pool.cost L m ζ) ≤ γ ∧
      L * Pool.rowCost N m L ζ γ ≤ 1 / (T:ℝ) := by
  let A := chargeDen L N D T
  have ha : 0 < A := by unfold A chargeDen; positivity
  let a := 1 / (A:ℝ)
  have hp : 0 < a := by unfold a; positivity
  have hm : (4 * (L:ℝ) / a)^2 = (samples L N D T : ℝ) := by
    unfold a A samples
    push_cast
    rw [div_div_eq_mul_div, div_one]
  have hz : (a / (4 * (L:ℝ)))^2 / 6 = 1 / (6 * (samples L N D T : ℝ)) := by
    rw [← hm]
    field_simp
  have hc := Pool.representatives hp hl
  dsimp only at hc
  rw [hm, Nat.ceil_natCast, hz] at hc
  have hm0 := hc.1
  have h1 : 1 / (T:ℝ) ≤ 1 := by
    exact (div_le_iff₀ (by positivity : (0:ℝ) < T)).2 (by
      rw [one_mul]
      exact_mod_cast (show 1 ≤ T from ht))
  have he : (2:ℝ) * L * N * a ≤ 1 / (T:ℝ) * (1 / (D:ℝ)) := by
    unfold a A chargeDen
    push_cast
    field_simp
    exact le_rfl
  have hg : 0 < 1 / (D:ℝ) := by positivity
  exact ⟨hm0, by positivity, hg, Pool.counts hl hg h1 hc.2.2.2 he⟩

/-- The scalar sweep uses its own representatives and roundoff grid.
Both are natural-number parameters; no root or logarithm on exact reals
is needed to obtain them. -/
def roundDen (k M : ℕ) := 18 * (k+1) * M
def roundBits (k M : ℕ) := Nat.clog 2 (roundDen k M)
def scalarSamples (k M N D : ℕ) := (N^2 * (roundDen k M * D))^2

theorem scalar_budget (k : ℕ) {M N D : ℕ} (hm : 0 < M) (hn : 0 < N)
    (hd : 0 < D) {t : ℕ} (ht : t ≤ k+1) :
    let m := scalarSamples k M N D
    let p := roundBits k M
    let δ := (N:ℝ)^2 / Real.sqrt m
    let ζ := 1 / (6 * (M:ℝ))
    let γ := 1 / (D:ℝ)
    0 < m ∧ 0 < δ ∧ 2*δ ≤ γ ∧ 1 / (2:ℝ)^p ≤ δ / γ ∧ 3*t*δ ≤ ζ*γ := by
  have h1 : 0 < roundDen k M := by unfold roundDen; positivity
  have h2 : 2 ≤ roundDen k M := by
    unfold roundDen
    exact (show 2 ≤ 18 by decide).trans ((Nat.le_mul_of_pos_right 18 (Nat.succ_pos k)).trans
      (Nat.le_mul_of_pos_right _ hm))
  have he : (N:ℝ)^2 / Real.sqrt (scalarSamples k M N D : ℝ) =
      1 / ((roundDen k M : ℝ) * D) := by
    unfold scalarSamples
    push_cast
    rw [Real.sqrt_sq (by positivity)]
    field_simp
  have hscale : 1 / (2:ℝ)^(roundBits k M) ≤ 1 / (roundDen k M : ℝ) := by
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast Nat.le_pow_clog one_lt_two (roundDen k M)
  dsimp only
  rw [he]
  refine ⟨by unfold scalarSamples; positivity, by positivity, ?_, ?_, ?_⟩
  · have hh : (2:ℝ) ≤ roundDen k M := by exact_mod_cast h2
    field_simp
    exact hh
  · apply hscale.trans
    exact le_of_eq (by field_simp)
  · have hh : (t:ℝ) ≤ (k:ℝ) + 1 := by exact_mod_cast ht
    have hraw : 3 * (t:ℝ) * (6 * M) ≤ (roundDen k M : ℝ) := by
      unfold roundDen
      push_cast
      calc _ ≤ 3 * ((k:ℝ) + 1) * (6*M) := by gcongr
        _ = _ := by ring
    field_simp
    linarith only [hraw]

end CriticalCounting.Ising.Spine.Plan
