import CriticalCounting.Ising.Tail.Main

/-!
# Rational outer precision and a computable truncation order

There is no real logarithm in the program. We apply monotonicity of
the real logarithm to T ≤ 2^clog(⌈T⌉) and then use log 2 ≤ 1. Thus
the proof does not depend on replacing ln by log₂ at a number below 1.

Integration notes (review). Scope (review 2026-12-13). Rational/natural outer parameters. ratioQ_cast: ratioQ Δ = ratioConst Δ; depth_ok: d·log(12d²N/(ερ)) ≤ depth d N ε ρ (hK of Algorithm.tail_le_of_le_K); localError_cast: localError = oracleTol; runQ_cast: runQ = runAlg on cast oracles; query_live: queried roots lie in their residual (hp of stored_query). Note: depth is NOT truncOrder. portExpansion_algorithm_eps_of_oracle / portExpansion_algorithm_eps are stated only at K = truncOrder (a real ceiling) and do not apply with K = depth. A generic-K end-to-end theorem (algorithm_error_le_eps + tail_le_of_le_K + natCast_mul_oracleTol_le + coeff tail + RatioLB), stated on H.expand via SpinePresentation, is still to be written. Also open: d := Δ−1 and N := card V·Δ casts; the oracle orc U x k := Plan.coefficient at layer k−1 (per residual U, per-k parameters); the choice of H with 1/H ≤ localError; OracleAccurate itself. Names height/depth/threshold/residual are generic for namespace Spine.Plan. No cost model. Review finding (major): SpineOuter does not supply K = truncOrder: depth = d·clog₂⌈12d²N/(ερ)⌉ is generally larger than truncOrder = ⌈d·log(...)⌉₊. portExpansion_algorithm_eps_of_oracle and portExpansion_algorithm_eps are stated only at K = truncOrder (a real ceiling), so they cannot be instantiated with the computable K = depth. No generic-K end-to-end theorem exists, although its ingredients are in Algorithm.lean (algorithm_error_le_eps, tail_le_of_le_K, natCast_mul_oracleTol_le). η = localError matches oracleTol only after a cast. Choosing H with 1/H ≤ localError, the d := Δ−1 and N := card V·Δ casts, and the definition of orc U x k := Plan.coefficient at layer k−1 (per-U Z₀, per-k B and M) are all unstated.


Update (integration 2026-12-13): the generic-K end-to-end theorem at K = depth is applied in SpineCount.count_correct (algorithm_error_le_eps with tail_le_of_le_K, depth_ok, localError_cast); the oracle and the casts are supplied there. The 'still to be written' items above are closed.

Contributed through the Dot helper handoff resumed-forecast-20261213/ising-spine-outer (sha256 ae6a2de3...); rechecked here.
-/

open Finset
namespace CriticalCounting.Ising.Spine.Plan
open WeightedMultigraph Proposal

def ratioQ (Δ : ℕ) : ℚ :=
  let d := (Δ:ℚ)-1
  ((1 - 1/d) / (1 + 1/d))^(6*Δ) * (1 - 1/d)^3

theorem ratioQ_cast (Δ : ℕ) : (ratioQ Δ : ℝ) = ratioConst Δ := by
  simp only [ratioQ, ratioConst, Rat.cast_mul, Rat.cast_pow, Rat.cast_sub,
    Rat.cast_div, Rat.cast_natCast, Rat.cast_one, Rat.cast_add]

theorem ratioQ_pos {Δ : ℕ} (h3 : 3 ≤ Δ) : 0 < ratioQ Δ := by
  apply (Rat.cast_pos (K := ℝ)).mp
  rw [ratioQ_cast]
  exact ratioConst_pos h3

def height (d N : ℕ) (ε ρ : ℚ) : ℚ := 12 * (d:ℚ)^2 * N / (ε*ρ)

def threshold (d N : ℕ) (ε ρ : ℚ) : ℕ := ⌈height d N ε ρ⌉₊

def depth (d N : ℕ) (ε ρ : ℚ) : ℕ := d * Nat.clog 2 (threshold d N ε ρ)

def localError (K N : ℕ) (ε ρ : ℚ) : ℚ := ε * ρ / (4 * N * (K+1))

theorem localError_pos (K : ℕ) {N : ℕ} (hN : 0 < N) {ε ρ : ℚ}
    (he : 0 < ε) (hr : 0 < ρ) : 0 < localError K N ε ρ := by
  unfold localError
  positivity

theorem localError_cast (K N : ℕ) (ε ρ : ℚ) :
    (localError K N ε ρ : ℝ) = oracleTol K N ε ρ := by
  simp only [localError,oracleTol,Rat.cast_mul,Rat.cast_add,Rat.cast_div,
    Rat.cast_natCast,Rat.cast_ofNat,Rat.cast_one]

theorem threshold_pos {d N : ℕ} (hd : 0 < d) (hN : 0 < N)
    {ε ρ : ℚ} (he : 0 < ε) (hr : 0 < ρ) : 0 < threshold d N ε ρ :=
  Nat.ceil_pos.mpr (by unfold height; positivity)

theorem threshold_lt {d N : ℕ} (hd : 0 < d) (hN : 0 < N)
    {ε ρ : ℚ} (he : 0 < ε) (hr : 0 < ρ) :
    (threshold d N ε ρ : ℚ) < height d N ε ρ + 1 :=
  Nat.ceil_lt_add_one (by unfold height; positivity)

theorem log_clog (t : ℚ) (ht : 0 < t) :
    Real.log (t:ℝ) ≤ Nat.clog 2 ⌈t⌉₊ := by
  let n := Nat.clog 2 ⌈t⌉₊
  have ha : t ≤ (2:ℚ)^n := (Nat.le_ceil t).trans
    (by exact_mod_cast (show ⌈t⌉₊ ≤ (2:ℕ)^n from Nat.le_pow_clog one_lt_two _))
  have hb : (t:ℝ) ≤ (2:ℝ)^n := by exact_mod_cast ha
  have hc : Real.log 2 ≤ 1 := by
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  calc
    Real.log (t:ℝ) ≤ Real.log ((2:ℝ)^n) :=
      Real.log_le_log (by exact_mod_cast ht) hb
    _ = n * Real.log 2 := Real.log_pow _ _
    _ ≤ n := mul_le_of_le_one_right (Nat.cast_nonneg _) hc

theorem depth_ok {d N : ℕ} (hd : 0 < d) (hN : 0 < N)
    {ε ρ : ℚ} (he : 0 < ε) (hr : 0 < ρ) :
    (d:ℝ) * Real.log (12 * (d:ℝ)^2 * N / ((ε:ℝ) * ρ)) ≤ depth d N ε ρ := by
  have ht : 0 < height d N ε ρ := by unfold height; positivity
  have hh : (height d N ε ρ : ℝ) = 12 * (d:ℝ)^2 * N / ((ε:ℝ) * ρ) := by
    simp only [height,Rat.cast_mul,Rat.cast_div,Rat.cast_pow,Rat.cast_natCast,Rat.cast_ofNat]
  rw [← hh,depth,Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left (log_clog _ ht) (Nat.cast_nonneg _)

/-- This is the actual finite rational list recursion used in the output.
In particular the empty list returns 1. -/
def runQ {V : Type} [DecidableEq V] (f : Finset V → V → ℕ → ℚ) (K : ℕ) :
    Finset V → List V → ℚ
  | _, [] => 1
  | U, x::xs => (1 + ∑ k ∈ range K, f U x (k+1)) * runQ f K (U.erase x) xs

theorem runQ_cast {V : Type} [DecidableEq V]
    (f : Finset V → V → ℕ → ℚ) (K : ℕ) (U : Finset V) (l : List V) :
    (runQ f K U l : ℝ) = runAlg (fun W x k => (f W x k : ℝ)) K U l := by
  induction l generalizing U with
  | nil => simp only [runQ,runAlg,Rat.cast_one]
  | cons x xs ih =>
    rw [runQ, runAlg, Rat.cast_mul, Rat.cast_add, Rat.cast_one, Rat.cast_sum, ih]

theorem query_live {V : Type} [DecidableEq V] (U : Finset V)
    (l : List V) (hnd : l.Nodup) (hh : ∀ x ∈ l, x ∈ U)
    (p : Finset V × V) (hp : p ∈ queries U l) : p.2 ∈ p.1 := by
  induction l generalizing U with
  | nil => simp [queries] at hp
  | cons x xs ih =>
    rw [queries, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact hh x (by simp)
    · refine ih (U.erase x) (List.nodup_cons.mp hnd).2 (fun v hv => ?_) hp
      exact mem_erase.mpr ⟨fun h => (List.nodup_cons.mp hnd).1 (h ▸ hv),
        hh v (List.mem_cons_of_mem x hv)⟩

end CriticalCounting.Ising.Spine.Plan
