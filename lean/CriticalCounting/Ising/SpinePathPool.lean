import CriticalCounting.Ising.SpinePathPay
import CriticalCounting.Ising.SpineMicro

/-!
# A single common scale for the actual inserted child kernel

Each direct child occurrence and each possible port contributes one
normalizer to a product. Its size does not have a factor per ID in the
exponent. A zero child row uses residual mass one and no invented ID.

Integration notes (review). Scope (review 2026-12-13). For any natural weights w : Fin m → V → Fin N → Fin M → ℕ (free; not tied to PathPay.weights, Positive.tables, an archive or direct_graph), `pool w` is a genuine Micro.Pool m V (Fin N × Fin M) with entries PathPay.prob (w j v) i: nonnegative (prob_nn), row sums exactly `if total = 0 then 0 else 1` (prob_sum), hence ≤ 1. A zero row gives the zero vector; prob_zero states this only for the literal zero function. In SpineMicro.conditional that vector puts residual mass 1 on none. This is harmless only because active slots arise only at positive table entries (SpineMicroActive), and no lemma here uses that. `shared w` = ∏_{(j,v)} payDen (w j v) is positive and clears every entry (shared_clear). It is ≤ max(1,N·M·D)^(m·|V|) for entries ≤ D (shared_bound), with no per-ID factor in the exponent, unlike SpineMicroQ.poolDen. It is a product, not an lcm. Intended use: m := arity s, V := V × Fin Δ, N := NP, w j v := PathPay.weights … v … (topAt s j) (u j v), D := scale Δ B. That supplies hf (by rfl) and hd (shared_clear) of Micro.Rational.chainQ_cast/graph_scaled_cast, and the ι = Fin NP × Fin M pool shape of Catalogue/Packaged/Mix. None of this instantiation is stated. Not proved: Catalogue or Packaged for pool w (live-row Σ = 1 needs total ≠ 0, which follows from direct_graph's Σ r = 1 but is not wired; dead rows need total = 0 there); a SpinePlan.Table built from Address-indexed weights (prob_nn/prob_sum_le would give nn/sub); Supported/Checks; the shape induction; Pool.Hybrid. 'Actual inserted child kernel' describes intended use. No size, bit or runtime claim; the project has no cost model.

Contributed through the Dot helper handoff resumed-forecast-20261213/ising-spine-path-pool (sha256 e8274688...; #print lines removed, unused binders renamed); rechecked here.
-/
open Finset
open CriticalCounting.Integration
open CriticalCounting.Integration.Tapes
set_option linter.unusedSectionVars false

namespace CriticalCounting.Ising.Spine.PathPay

open Proposal Retain PortEvents Denominators
variable {m N M : ℕ}

theorem prob_nn (u : Fin N → Fin M → ℕ) (i : Fin N × Fin M) :
    0 ≤ (prob u i : ℝ) := by
  rw [prob,Rat.cast_div,Rat.cast_natCast,Rat.cast_natCast]
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem prob_sum (u : Fin N → Fin M → ℕ) :
    ∑ i, (prob u i : ℝ) = if total u = 0 then 0 else 1 := by
  rw [Fintype.sum_prod_type]
  simp only [prob,Rat.cast_div,Rat.cast_natCast,← Finset.sum_div]
  have hh : ∑ i, ∑ k, (u i k : ℝ) = (total u : ℝ) := by simp only [total,Nat.cast_sum]
  rw [hh]
  split_ifs with h
  · simp [h]
  · exact div_self (Nat.cast_ne_zero.mpr h)

theorem prob_sum_le (u : Fin N → Fin M → ℕ) :
    ∑ i, (prob u i : ℝ) ≤ 1 := by
  rw [prob_sum]
  split_ifs <;> simp

theorem prob_zero (i : Fin N × Fin M) :
    prob (fun _ _ => 0) i = 0 := by simp [prob]

variable {V : Type} [Fintype V]
  (w : Fin m → V → Fin N → Fin M → ℕ)

def probTable (j : Fin m) (v : V) (i : Fin N × Fin M) : ℚ := prob (w j v) i

def pool : Micro.Pool m V (Fin N × Fin M) where
  prob j v i := (probTable w j v i : ℝ)
  nn _ _ _ := prob_nn _ _
  mass _ _ := prob_sum_le _

def shared := ∏ p : Fin m × V, payDen (w p.1 p.2)

theorem shared_pos : 0 < shared w := prod_pos fun _ _ => payDen_pos _

theorem shared_clear (j : Fin m) (v : V) (i : Fin N × Fin M) :
    Clears (shared w) (probTable w j v i : ℝ) := by
  exact clears_dvd (prob_clear (w j v) i)
    (dvd_prod_of_mem (fun p : Fin m × V => payDen (w p.1 p.2)) (mem_univ (j,v)))

theorem shared_bound {D : ℕ} (hw : ∀ j v k i, w j v k i ≤ D) :
    shared w ≤ (max 1 (N*M*D)) ^ (m*Fintype.card V) := by
  calc
    shared w ≤ ∏ _ : Fin m × V, max 1 (N*M*D) :=
      prod_le_prod (fun _ _ => Nat.zero_le _) fun p _ => payDen_bound _ (hw p.1 p.2)
    _ = _ := by simp only [prod_const,card_univ,Fintype.card_prod,Fintype.card_fin]


end CriticalCounting.Ising.Spine.PathPay
