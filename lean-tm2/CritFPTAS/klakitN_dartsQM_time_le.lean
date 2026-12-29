import CritFPTAS.klakitDefsEnum

/-!
# K-ENUM node `dartsQM_time_le` (obligation `klakit`, round 1)

Frozen statement: `lean/CritFPTAS/KEnumNodes.lean:62` (`CritFPTAS.KEnum.dartsQM_time_le`,
`(d : ℕ)` explicit), docstring there:

> Time of the dart list: `n` rounds, each over at most `|S|(d+2)` darts, `d` slot reads and
> membership queries per dart, and one deduplication of `≤ |S|(d+2)(d+1)` darts.

Design log: `formalization/reports/KLA-design.md` §12.6 (row 28) and §12.10 (prover log).
No `may_assume`.  This file defines no computation (proof-only node; it only bounds the time of
the mirrors `dartSuccM`, `dartStepM`, `dartsIterM`, `dartsQM` of `KEnumMirror.lean`).

## Proof

* `dartSuccM`: `flatMapL` over `List.finRange d`; each body is one `readF` (time `j + 1 ≤ d`) and
  at most one `eqC ce` (time `ce`), so (`flatMapL_time_le`) the time is `≤ d(d + ce + 1) + 1`.
  Its value `dartSucc P x` has length `≤ d` (one block of length `≤ 1` per slot).
* `dartStepM`: `flatMapL` over `L` of `dartSuccM` (time `≤ |L|(d(d+ce+1)+2) + 1`), then
  `dedupL ce` of a list of length `≤ |L|(d+1)` (`dedupL_time_le`: `≤ (|L|(d+1)+1)²(ce+2)`).
* `dartsIterM`: `k` rounds, each on `dartsIter P i` of length `≤ |S|(d+2)` (`length_dartsQ_le`),
  so the time is `≤ k·R` with `R` the round bound at `|L| = |S|(d+2)`.
* Arithmetic: with `Q = n + 2 ≥ 2`, `D = d + 2 ≥ 2`, `|S| ≤ n`: `R ≤ (ce+1)·Q⁴D⁴`, so
  `n·R ≤ (ce+1)·Q⁵D⁴`, and `D ≤ 2^D ≤ Q^D` gives `≤ (ce+1)·Q^(4d+13)`; `C = 4d + 13`.

Status labels: **[PROVED]** sorry-free.
-/
namespace CritFPTAS.KEnum.N

open Finset
open CriticalCounting.Ising.Cost CriticalCounting.Ising.Cost.TimeM
open CriticalCounting.Walks.Cost (flatMapL flatMapL_val flatMapL_time_le dedupL dedupL_val
  dedupL_time_le eqC eqC_val eqC_time hc_sum_map_le_mul)

section Darts

variable {V : Type} [DecidableEq V] {d : ℕ}

/-- **[PROVED]** A dart has at most `d` listed successors. -/
theorem dartsQM_time_le_lenSucc (P : DirectedProblem V d) (x : Option V × V) :
    (dartSucc P x).length ≤ d := by
  rw [dartSucc, List.length_flatMap]
  refine (hc_sum_map_le_mul _ _ (c := 1) fun j _ => ?_).trans (by simp)
  rcases P.slots x.2 x.1 j with _ | u
  · simp
  · by_cases h : u ∈ P.S <;> simp [h]

/-- **[PROVED]** Time of the successor list of one dart: `≤ d(d + ce + 1) + 1`. -/
theorem dartsQM_time_le_succM (P : DirectedProblem V d) (ce : ℕ) (x : Option V × V) :
    (dartSuccM P ce x).time ≤ d * (d + ce + 1) + 1 := by
  unfold dartSuccM
  refine (flatMapL_time_le _ (c := d + ce) (fun j => ?_) _).trans (by simp)
  have hj := j.isLt
  simp only [time_bind, readF, time_charge, val_charge]
  rcases P.slots x.2 x.1 j with _ | u
  · simp only [time_pure]; omega
  · simp only [time_bind, eqC_time]
    split <;> simp only [time_pure] <;> omega

/-- **[PROVED]** Time of one breadth-first round on a list `L`. -/
theorem dartsQM_time_le_stepM (P : DirectedProblem V d) (ce : ℕ) (L : List (Option V × V)) :
    (dartStepM P ce L).time ≤ L.length * (d * (d + ce + 1) + 2) + 1 +
      (L.length * (d + 1) + 1) ^ 2 * (ce + 2) := by
  have key : ∀ (m : TimeM (List (Option V × V))) (A B : ℕ), m.time ≤ A → m.val.length ≤ B →
      (m >>= dedupL ce).time ≤ A + (B + 1) ^ 2 * (ce + 2) := by
    intro m A B hA hB
    rw [time_bind]
    have h := dedupL_time_le ce m.val
    have hB' : (m.val.length + 1) ^ 2 * (ce + 2) ≤ (B + 1) ^ 2 * (ce + 2) := by gcongr
    omega
  unfold dartStepM
  refine key _ _ _ ?_ ?_
  · refine flatMapL_time_le _ (c := d * (d + ce + 1) + 1) (fun x => ?_) L
    simp only [time_bind, time_pure, add_zero]
    exact dartsQM_time_le_succM P ce x
  · simp only [flatMapL_val, val_bind, val_pure, dartSuccM_val, List.length_flatMap,
      List.length_cons]
    refine hc_sum_map_le_mul _ _ fun x _ => ?_
    have := dartsQM_time_le_lenSucc P x
    omega

/-- **[PROVED]** Time of `k` rounds: `≤ k·R`, `R` the round bound at `|L| = |S|(d+2)`. -/
theorem dartsQM_time_le_iterM [Fintype V] (P : DirectedProblem V d) (ce : ℕ) :
    ∀ k, (dartsIterM P ce k).time ≤ k * (P.S.card * (d + 2) * (d * (d + ce + 1) + 2) + 1 +
      (P.S.card * (d + 2) * (d + 1) + 1) ^ 2 * (ce + 2))
  | 0 => by simp [dartsIterM]
  | k + 1 => by
    rw [dartsIterM, time_bind, dartsIterM_val]
    have hL : (dartsIter P k).length ≤ P.S.card * (d + 2) := length_dartsQ_le P k
    have h1 := dartsQM_time_le_iterM P ce k
    have h2 := dartsQM_time_le_stepM P ce (dartsIter P k)
    have h3 : (dartsIter P k).length * (d * (d + ce + 1) + 2) + 1 +
        ((dartsIter P k).length * (d + 1) + 1) ^ 2 * (ce + 2) ≤
        P.S.card * (d + 2) * (d * (d + ce + 1) + 2) + 1 +
          (P.S.card * (d + 2) * (d + 1) + 1) ^ 2 * (ce + 2) := by
      gcongr
    rw [Nat.succ_mul]
    omega

/-- **[PROVED]** The arithmetic of the final bound: with `s ≤ n`,
`n·R ≤ (ce+1)·(n+2)^(4d+13)`. -/
theorem dartsQM_time_le_arith (d ce n s : ℕ) (hs : s ≤ n) :
    n * (s * (d + 2) * (d * (d + ce + 1) + 2) + 1 + (s * (d + 2) * (d + 1) + 1) ^ 2 * (ce + 2)) ≤
      (ce + 1) * (n + 2) ^ (4 * d + 13) := by
  set Q := n + 2 with hQ
  set D := d + 2 with hD
  set X := ce + 1 with hX
  have hQ2 : 2 ≤ Q := by omega
  have hD2 : 2 ≤ D := by omega
  have hX1 : 1 ≤ X := by omega
  -- the three terms of the round bound
  have e1 : d * (d + ce + 1) + 2 ≤ D * D * X := by
    simp only [hD, hX]
    nlinarith [Nat.zero_le (d * ce), Nat.zero_le (d * d * ce), Nat.zero_le ce, Nat.zero_le d]
  have e2 : s * D * (d + 1) + 1 ≤ Q * D * D := by
    have : s * D * (d + 1) ≤ n * D * D := by gcongr; omega
    have : n * D * D + 1 ≤ Q * D * D := by
      have : 1 ≤ D * D := Nat.one_le_iff_ne_zero.2 (by positivity)
      simp only [hQ]; nlinarith
    omega
  have e3 : ce + 2 ≤ 2 * X := by omega
  have t1 : s * D * (d * (d + ce + 1) + 2) ≤ Q * D * (D * D * X) := by
    gcongr; omega
  have t3 : (s * D * (d + 1) + 1) ^ 2 * (ce + 2) ≤ (Q * D * D) ^ 2 * (2 * X) := by
    gcongr
  set A := Q ^ 2 * D ^ 4 with hA
  have hA1 : 1 ≤ A := Nat.one_le_iff_ne_zero.2 (by positivity)
  have u1 : Q * D * (D * D * X) ≤ A * X := by
    have hq : Q ≤ Q ^ 2 := by nlinarith
    have hd : D ^ 3 ≤ D ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
    calc Q * D * (D * D * X) = Q * D ^ 3 * X := by ring
      _ ≤ Q ^ 2 * D ^ 4 * X := by gcongr
  have u3 : (Q * D * D) ^ 2 * (2 * X) = 2 * (A * X) := by simp only [hA]; ring
  have u2 : 1 ≤ A * X := Nat.one_le_iff_ne_zero.2 (by positivity)
  have hR : s * D * (d * (d + ce + 1) + 2) + 1 + (s * D * (d + 1) + 1) ^ 2 * (ce + 2) ≤
      4 * (A * X) := by omega
  have h4 : 4 ≤ Q ^ 2 := by nlinarith
  have hDQ : D ≤ Q ^ D := by
    calc D ≤ 2 ^ D := (Nat.lt_two_pow_self).le
      _ ≤ Q ^ D := Nat.pow_le_pow_left hQ2 D
  have hnQ : n ≤ Q := by omega
  calc n * (s * D * (d * (d + ce + 1) + 2) + 1 + (s * D * (d + 1) + 1) ^ 2 * (ce + 2))
      ≤ Q * (4 * (A * X)) := by gcongr
    _ ≤ Q * (Q ^ 2 * (A * X)) := by gcongr
    _ = X * (Q ^ 5 * D ^ 4) := by simp only [hA]; ring
    _ ≤ X * (Q ^ 5 * (Q ^ D) ^ 4) := by gcongr
    _ = X * Q ^ (4 * d + 13) := by
      rw [← pow_mul, ← pow_add, hD]; congr 2; ring

/-- **[PROVED]** (frozen statement `KEnumNodes.lean:62`, verbatim) Time of the dart list: `n`
rounds, each over at most `|S|(d+2)` darts, `d` slot reads and membership queries per dart, and one
deduplication of `≤ |S|(d+2)(d+1)` darts.  `C = 4d + 13`. -/
theorem dartsQM_time_le (d : ℕ) :
    ∃ C : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (ce n : ℕ),
      P.S.card ≤ n → (dartsQM P ce n).time ≤ (ce + 1) * (n + 2) ^ C := by
  refine ⟨4 * d + 13, fun V _ _ P ce n hn => ?_⟩
  exact (dartsQM_time_le_iterM P ce n).trans (dartsQM_time_le_arith d ce n P.S.card hn)

/-- The same theorem under the name requested by the workflow task. -/
theorem dartsQM_time_le_proof (d : ℕ) :
    ∃ C : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (ce n : ℕ),
      P.S.card ≤ n → (dartsQM P ce n).time ≤ (ce + 1) * (n + 2) ^ C :=
  dartsQM_time_le d

end Darts

end CritFPTAS.KEnum.N
