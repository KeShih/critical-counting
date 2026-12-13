import CriticalCounting.Integration.Tapes.Materialized

/-!
# The integer root sum

The result returned is a signed numerator and a positive natural
denominator. Only one representative label per root is enumerated.
The semantic real average is not evaluated.

Integration notes (review). Scope. Input.evaluate is compiled Lean code. It takes a supplied MarkovForest T, an integer Input I (tables kern = κ·A and pair = φ·B), a dummy letter d, a complete key list dom and a row Labelling lab. It materializes the archive (Materialized.Input.materialize) and returns the pair (rootNum, rootDen). rootNum is the integer sum, over all M^r root-label vectors (r = #(T.front 0)), of the K-fold products of the pair entries at the decoded representatives. rootDen = M^r·B^K. rootNum_cast is an exact identity: rootNum = rootAvg(view d archive)·rootDen. So evaluate_error bounds the output of this integer computation, |z/D − T.integralFactors| ≤ N/√M, for every labelling and every complete dom, provided A, B > 0. This closes two items recorded as open in Provider.lean and Materialized.lean: 'no integer or rational readout of the final estimate' and 'integer root evaluation is a separate module'. It also closes, for one binary Markov forest with I given, ScaledInput's note that no integer program is proved end to end to output the bounded estimate. The phrase 'one representative label per root' means one index coordinate per root rather than per node. The sum still enumerates M labels for each root, M^r terms in all, which is polynomial only when r is bounded (r ≤ 1 on chains). evaluate_size bounds only the returned pair: 0 < D, |z| ≤ D, and size D ≤ size(M)·r + size(B)·K + 1. It does not bound the intermediate Gram rows, greedy scores, archive contents or running time, and the project has no cost model. rootSlots is a definitional copy of CompactSupport.fill. The table I and the labelling are inputs, so no table is built from a graph here. Only binary pair factors on a single Markov forest are covered. This module has no Ising- or hard-core-specific content.

Contributed through the Dot helper handoff resumed-forecast-20261213/ising-integer-first (IntegerRoot, sha256 98dfa8b8...); rechecked here.
-/

set_option linter.unusedSectionVars false
open Finset

namespace CriticalCounting.Integration.Tapes.Compact.DP

variable {N M K A B : ℕ} [NeZero M] {σ : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ]
    (T : MarkovForest N σ)

def rootSlots (z : Slots (T.front 0) M) (u : Fin N) : Fin M :=
  if h : u ∈ T.front 0 then z ⟨u,h⟩ else 0

def rootDen (m b k : ℕ) : ℕ := m^(T.front 0).card * b^k

theorem rootDen_pos (hb : 0 < B) : 0 < rootDen T M B K :=
  Nat.mul_pos (pow_pos (NeZero.pos M) _) (pow_pos hb _)

theorem rootDen_bits (m b k : ℕ) :
    (rootDen T m b k).size ≤ m.size * (T.front 0).card + b.size * k + 1 := by
  rw [← Nat.size_pow]
  apply Nat.size_le_size
  rw [rootDen, pow_add]
  exact Nat.mul_le_mul (pow_cap _ _) (pow_cap _ _)

namespace Input

variable {T : MarkovForest N σ} {fs : Fin K → PairFactor N σ} (I : Input T fs A B)

def term (x : Fin N → σ) : ℤ := ∏ k, I.pair k (x (fs k).a) (x (fs k).b)

lemma term_cast (x : Fin N → σ) :
    (I.term x : ℝ) = prodFactors (fun k => (fs k).toFactor) x * (B : ℝ)^K := by
  simp only [term, Int.cast_prod, I.hp, prod_mul_distrib, prod_const, card_univ,
    Fintype.card_fin, prodFactors, PairFactor.toFactor]

theorem term_bound (x : Fin N → σ) : |I.term x| ≤ ((B : ℤ)^K) := by
  have h : |(I.term x : ℝ)| ≤ (B : ℝ)^K := by
    rw [I.term_cast, abs_mul, abs_of_nonneg (show 0 ≤ (B : ℝ)^K by positivity)]
    exact mul_le_of_le_one_left (by positivity)
      (abs_prodFactors_le (fun k => (fs k).toFactor) x)
  exact_mod_cast h

def rootNum (d : σ) (R : Reps N σ M) : ℤ :=
  ∑ z : Slots (T.front 0) M, I.term (T.decode 0 R (fun _ => d) (rootSlots T z))

theorem rootNum_cast (d : σ) (R : Reps N σ M) :
    (I.rootNum d R : ℝ) =
      rootAvg T R (prodFactors (fun k => (fs k).toFactor)) * rootDen T M B K := by
  rw [rootNum, Int.cast_sum, rootAvg, sum_mul]
  refine sum_congr rfl fun z _ => ?_
  have he : T.decode 0 R (fun _ => d) (rootSlots T z) =
      T.decode 0 R x0 (fill (T.front 0) z) := T.decode_zero R _ _ _
  rw [I.term_cast, he, MarkovForest.uw, rootDen,
    Nat.cast_mul, Nat.cast_pow, Nat.cast_pow]
  have hne : ((M : ℝ) ^ (T.front 0).card) ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne M))
  rw [mul_mul_mul_comm, inv_mul_cancel₀ hne, one_mul]

theorem rootNum_bound (d : σ) (R : Reps N σ M) :
    (I.rootNum d R).natAbs ≤ rootDen T M B K := by
  rw [← Nat.cast_le (α := ℤ), Int.natCast_natAbs, rootNum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum (fun z _ => I.term_bound (T.decode 0 R (fun _ => d)
    (rootSlots T z)))).trans_eq ?_
  rw [sum_const, card_univ, slots_card, nsmul_eq_mul, rootDen,
    Nat.cast_mul, Nat.cast_pow, Nat.cast_pow]

/-- Signed numerator, positive denominator. -/
def evaluate (d : σ) (dom : List (Option σ)) (hall : ∀ y, y ∈ dom)
    (lab : Labelling T M) : ℤ × ℕ :=
  let store := I.materialize d dom hall lab
  (I.rootNum d (view d store), rootDen T M B K)

theorem evaluate_size (hb : 0 < B) (d : σ) (dom : List (Option σ))
    (hall : ∀ y, y ∈ dom) (lab : Labelling T M) :
    let out := I.evaluate d dom hall lab
    0 < out.2 ∧ out.1.natAbs ≤ out.2 ∧
      out.2.size ≤ M.size * (T.front 0).card + B.size * K + 1 :=
  ⟨rootDen_pos T hb, I.rootNum_bound d (view d (I.materialize d dom hall lab)),
    rootDen_bits T M B K⟩

theorem evaluate_error (ha : 0 < A) (hb : 0 < B) (d : σ)
    (dom : List (Option σ)) (hall : ∀ y, y ∈ dom) (lab : Labelling T M) :
    let out := I.evaluate d dom hall lab
    |(out.1 : ℝ) / out.2 - T.integralFactors (fun k => (fs k).toFactor)| ≤
       (N : ℝ) / Real.sqrt (M : ℝ) := by
  dsimp only [evaluate]
  rw [I.rootNum_cast, mul_div_cancel_right₀ _
    (Nat.cast_ne_zero.mpr (rootDen_pos T (M := M) (K := K) hb).ne')]
  exact I.materialize_error ha hb d dom hall lab

end Input
end CriticalCounting.Integration.Tapes.Compact.DP
