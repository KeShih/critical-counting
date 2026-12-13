import CriticalCounting.Ising.PortEvents.IntegerTape
import Mathlib.Data.Rat.Lemmas

/-!
# A common scale for all lengths and every partial sum

Assuming at most one root per atom and at most R pair factors, every
length's estimated rational has denominator dividing m·B^R. Multiplying
R by the number of lengths or enumerating their Cartesian product is
unnecessary. We bound the stored reduced numerator as well.

Integration notes (review). Scope (review 2026-12-13). This module bounds output magnitudes for IntegerTape.value and IntegerTape.pooled. Take atoms a i : Fin L → Atom whose integer tables all use the same scales A and B (I i : Local (a i) A B, 0 < B), each with at most one root ((a i).tree.front 0).card ≤ 1 and at most R pair factors ((a i).r ≤ R). `value_scaled` shows that value·m·B^R is an integer of absolute value ≤ m·B^R. This follows from IntegerRoot.evaluate_size: rootDen = m^{#roots}·B^r divides poolDen m B R = m·B^R, and |rootNum| ≤ rootDen. `partial_bounds` covers any natural weight w and any Finset s of lengths: the reduced rational y = Σ_{i∈s} w·value has y.den ∣ m·B^R and |y.num| ≤ |s|·w·m·B^R. Because s is arbitrary, this covers every partial sum in any summation order. `pooled_bounds` is the case s = univ, and `pooled_bits` restates it with Nat.size: den.size ≤ size m + size B·R + 1 and num.size ≤ size L + size w + size m + size B·R + 1. `reduced_bounds` and `poolDen_bits` are generic helpers. R is the maximum, not the sum, of the factor counts, and the kernel scale A does not enter the denominator. Hypotheses beyond the header: common scales A, B across all atoms and a common natural weight w. Here B is the pair-factor scale (factorDen Δ (2^B) in the spine modules), not the cap index B. `poolDen` is unrelated to Spine.Micro.Rational.poolDen. Not instantiated: GraphFirst.firstValue (A₀ = kernelDen Δ, B₀ = factorDen Δ (den q), w = 3(Δ−1), r = countQ n ≤ countQ (Len−1)) would need a root-count lemma for the transported packedAtom. The two pooled components of SpineTransferOutput.pair and SpineRowOracle's Σ rows (uniform pair scale within each component, w = 1, root hypothesis from mixAtom_front / Transfer.atom_front) are not stated either. 'Bits' means the Nat.size of the reduced output only. Nothing bounds the intermediate Gram rows, greedy scores, materialized archive or ℚ normalization work, there is no lower bound on denominators, and the project has no cost model. This extends IntegerTape's 'no bit bound beyond IntegerRoot.evaluate_size' from one atom to pooled sums and their partial sums, for output magnitude only. GraphFirst's 'no intermediate-bit bound' item remains open except for the final pooling step.

Contributed through the Dot helper handoff resumed-forecast-20261213/ising-port-pooled-bits (sha256 e6d6c781...; rebuilt directly against the current IntegerTape chain); rechecked here.
-/

set_option linter.unusedSectionVars false
open Finset
namespace CriticalCounting.Ising.PortEvents.IntegerTape
open CriticalCounting.Integration.Tapes
open CriticalCounting.Integration.Tapes.Compact
open CriticalCounting.Integration.Tapes.Compact.DP
open CriticalCounting.Ising.TapeBridge

def poolDen (m b k : ℕ) := m * b^k

theorem poolDen_bits (m b k : ℕ) :
    (poolDen m b k).size ≤ m.size + b.size * k + 1 := by
  rw [← Nat.size_pow]
  apply Nat.size_le_size
  rw [poolDen, pow_add]
  exact Nat.mul_le_mul (Nat.lt_size_self _).le (pow_cap _ _)

/-- Bounding an unreduced scaled presentation bounds the reduced fraction. -/
theorem reduced_bounds {y : ℚ} {D : ℕ} {z : ℤ} (hd : 0 < D)
    (hy : y * D = (z : ℚ)) : y.den ∣ D ∧ y.num.natAbs ≤ z.natAbs := by
  have h : y = Rat.divInt z D := by
    rw [Rat.divInt_eq_div, Int.cast_natCast]
    exact (eq_div_iff (Nat.cast_ne_zero.mpr hd.ne')).mpr hy
  rw [h]
  refine ⟨Int.natCast_dvd_natCast.mp (Rat.den_dvd z D), ?_⟩
  by_cases hz : z = 0
  · simp [hz]
  · exact Int.natAbs_le_of_dvd_ne_zero (Rat.num_dvd _ (Int.natCast_ne_zero.mpr hd.ne')) hz

variable {A B R L : ℕ}

lemma value_scaled (a : Atom) (I : Local a A B) (hb : 0 < B)
    (hr : (a.tree.front 0).card ≤ 1) (hk : a.r ≤ R) (m : ℕ) [NeZero m] :
    ∃ z : ℤ, value a I m * poolDen m B R = (z : ℚ) ∧ z.natAbs ≤ poolDen m B R := by
  let out := run a I m
  have hd : 0 < out.2 ∧ out.1.natAbs ≤ out.2 := by
    have h := I.evaluate_size hb 0 (parents a.s) (parents_cover a.s) (ordered a.tree m)
    exact ⟨h.1,h.2.1⟩
  have dv : out.2 ∣ poolDen m B R := by
    change m^(a.tree.front 0).card * B^a.r ∣ m * B^R
    exact Nat.mul_dvd_mul (by simpa only [pow_one] using pow_dvd_pow m hr) (pow_dvd_pow B hk)
  obtain ⟨c,hc⟩ := dv
  refine ⟨out.1 * c, ?_, ?_⟩
  · change (out.1 : ℚ) / out.2 * (poolDen m B R : ℚ) = _
    rw [hc, Nat.cast_mul, ← mul_assoc, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hd.1.ne'),
      Int.cast_mul, Int.cast_natCast]
  · rw [Int.natAbs_mul, Int.natAbs_natCast, hc]
    exact Nat.mul_le_mul_right c hd.2

variable (a : Fin L → Atom) (I : ∀ i, Local (a i) A B)
    (hb : 0 < B) (hr : ∀ i, ((a i).tree.front 0).card ≤ 1)
    (hk : ∀ i, (a i).r ≤ R)

include hb hr hk in
theorem partial_bounds (w m : ℕ) [NeZero m] (s : Finset (Fin L)) :
    let y := ∑ i ∈ s, (w : ℚ) * value (a i) (I i) m
    y.den ∣ poolDen m B R ∧ y.num.natAbs ≤ s.card * (w * poolDen m B R) := by
  choose z he hz using fun i => value_scaled (a i) (I i) hb (hr i) (hk i) m
  let D := poolDen m B R
  have hd : 0 < D := Nat.mul_pos (NeZero.pos m) (pow_pos hb _)
  have eq : (∑ i ∈ s, (w : ℚ) * value (a i) (I i) m) * D =
      ((∑ i ∈ s, (w : ℤ) * z i : ℤ) : ℚ) := by
    rw [sum_mul, Int.cast_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_assoc, show value (a i) (I i) m * D = (z i : ℚ) from he i,
      Int.cast_mul, Int.cast_natCast]
  have h := reduced_bounds hd eq
  refine ⟨h.1, h.2.trans ?_⟩
  rw [← Nat.cast_le (α := ℤ), Int.natCast_natAbs]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ s, (w : ℤ) * D := by
      refine sum_le_sum fun i _ => ?_
      rw [abs_mul, Nat.abs_cast]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg w)
      rw [← Int.natCast_natAbs]
      exact Nat.cast_le.mpr (hz i)
    _ = _ := by rw [sum_const, nsmul_eq_mul, Nat.cast_mul, Nat.cast_mul]

include hb hr hk in
theorem pooled_bounds (w m : ℕ) [NeZero m] :
    (pooled a I w m).den ∣ poolDen m B R ∧
    (pooled a I w m).num.natAbs ≤ L * (w * poolDen m B R) := by
  simpa only [pooled, card_univ, Fintype.card_fin] using
    partial_bounds a I hb hr hk w m univ


include hb hr hk in
theorem pooled_bits (w m : ℕ) [NeZero m] :
    let y := pooled a I w m
    y.den.size ≤ m.size + B.size * R + 1 ∧
    y.num.natAbs.size ≤ L.size + (w.size + (m.size + B.size * R)) + 1 := by
  have h := pooled_bounds a I hb hr hk w m
  have hd : 0 < poolDen m B R := Nat.mul_pos (NeZero.pos m) (pow_pos hb _)
  refine ⟨(Nat.size_le_size (Nat.le_of_dvd hd h.1)).trans (poolDen_bits _ _ _), ?_⟩
  rw [← Nat.size_pow]
  apply Nat.size_le_size
  rw [pow_add, pow_add, pow_add]
  exact h.2.trans (Nat.mul_le_mul (Nat.lt_size_self _).le
    (Nat.mul_le_mul (Nat.lt_size_self _).le
      (Nat.mul_le_mul (Nat.lt_size_self _).le (pow_cap _ _))))

end CriticalCounting.Ising.PortEvents.IntegerTape
