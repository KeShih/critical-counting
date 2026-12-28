import CritFPTAS.KEnum2Defs
import CritFPTAS.klakitN_dartsQM_time_le

/-!
# kenum2 nodes D1–D4: time of the re-priced dart list

Frozen statements: `KEnum2Nodes.lean` (`CritFPTAS.KEnum2.dartSuccM_time_le`, `dartStepM_time_le`,
`dartsIterM_time_le`, `dartsQM_arith`); design log `formalization/reports/KENUM2-design.md` §3.
Node-file convention: namespace `CritFPTAS.KEnum2.N`, the skeleton's `section` variable line, each
node theorem with the frozen statement verbatim.  No `may_assume` except D2 ← D1 and D3 ← D2 (the
proved theorems of this file).  This file defines no computation.

Proofs: the old klakit proofs (`KEnum.N.dartsQM_time_le_succM`, `…_stepM`, `…_iterM`) with the
old price `ce` replaced by the EngAKernel prices (`slotM_time`, `memSM_time`: `gT V d`; `dedupL` at
`2·gT V d + 1`); D4 by the old arithmetic `KEnum.N.dartsQM_time_le_arith` at `n' = n + |V|`,
`ce' = 2·gT V d + 1`, and `2·gT V d + 2 ≤ (n+|V|+2)^(2d+8)` (`gT_le_pow`).

Status labels: **[PROVED]** sorry-free.
-/

namespace CritFPTAS.KEnum2.N

open CriticalCounting.Ising.Cost CriticalCounting.Ising.Cost.TimeM
open CriticalCounting.Walks.Cost (flatMapL flatMapL_val flatMapL_time_le dedupL dedupL_val
  dedupL_time_le hc_sum_map_le_mul)
open CritFPTAS.EngA (gT slotM memSM slotM_val memSM_val slotM_time memSM_time)

/-- **[PROVED] (helper)** `a ≤ Y^a` for `Y ≥ 2`. -/
theorem le_pow_self {Y : ℕ} (hY : 2 ≤ Y) (a : ℕ) : a ≤ Y ^ a :=
  (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left hY a)

/-- **[PROVED] (helper)** The tariff is polynomial: `gT V d ≤ Y^(2d+6)` for `Y ≥ |V| + 2`. -/
theorem gT_le_pow (V : Type) [Fintype V] (d Y : ℕ) (hY : Fintype.card V + 2 ≤ Y) :
    gT V d ≤ Y ^ (2 * d + 6) := by
  have hY2 : 2 ≤ Y := by omega
  unfold gT
  have h1 : (Fintype.card V + 1) ^ 2 ≤ Y ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have h2 : (d + 2) ^ 2 ≤ (Y ^ (d + 2)) ^ 2 := Nat.pow_le_pow_left (le_pow_self hY2 _) 2
  calc (Fintype.card V + 1) ^ 2 * (d + 2) ^ 2 ≤ Y ^ 2 * (Y ^ (d + 2)) ^ 2 := Nat.mul_le_mul h1 h2
    _ = Y ^ (2 * d + 6) := by rw [← pow_mul, ← pow_add]; congr 1; ring

section Darts

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}

/-- **[PROVED] (node D1, frozen statement verbatim)** Time of the successor list of one dart (source,
the old node's plan re-priced: "each body is one `readF` … and at most one `eqC ce`" becomes one
`slotM` and at most one `memSM`, each `gT V d`): `≤ d(2·gT V d + 1) + 1`. -/
theorem dartSuccM_time_le (P : DirectedProblem V d) (x : Option V × V) :
    (dartSuccM P x).time ≤ d * (2 * gT V d + 1) + 1 := by
  unfold dartSuccM
  refine (flatMapL_time_le _ (c := 2 * gT V d) (fun j => ?_) _).trans (by simp)
  simp only [time_bind, slotM_time, slotM_val]
  rcases P.slots x.2 x.1 j with _ | u
  · simp only [time_pure]; omega
  · simp only [time_bind, memSM_time]
    split <;> simp only [time_pure] <;> omega

/-- **[PROVED] (node D2, frozen statement verbatim)** Time of one breadth-first round on a list `L`
(source: "`flatMapL` over `L` of `dartSuccM` …, then `dedupL ce` of a list of length
`≤ |L|(d+1)`", with the dart price `2·gT V d + 1`). -/
theorem dartStepM_time_le (P : DirectedProblem V d) (L : List (Option V × V)) :
    (dartStepM P L).time ≤ L.length * (d * (2 * gT V d + 1) + 2) + 1 +
      (L.length * (d + 1) + 1) ^ 2 * (2 * gT V d + 3) := by
  have key : ∀ (m : TimeM (List (Option V × V))) (A B : ℕ), m.time ≤ A → m.val.length ≤ B →
      (m >>= dedupL (2 * gT V d + 1)).time ≤ A + (B + 1) ^ 2 * (2 * gT V d + 3) := by
    intro m A B hA hB
    rw [time_bind]
    have h := dedupL_time_le (2 * gT V d + 1) m.val
    rw [show 2 * gT V d + 1 + 2 = 2 * gT V d + 3 by ring] at h
    have hB' : (m.val.length + 1) ^ 2 * (2 * gT V d + 3) ≤ (B + 1) ^ 2 * (2 * gT V d + 3) := by
      gcongr
    omega
  unfold dartStepM
  refine key _ _ _ ?_ ?_
  · refine flatMapL_time_le _ (c := d * (2 * gT V d + 1) + 1) (fun x => ?_) L
    simp only [time_bind, time_pure, add_zero]
    exact dartSuccM_time_le P x
  · simp only [flatMapL_val, val_bind, val_pure, dartSuccM_val, List.length_flatMap,
      List.length_cons]
    refine hc_sum_map_le_mul _ _ fun x _ => ?_
    have := KEnum.N.dartsQM_time_le_lenSucc P x
    omega

/-- **[PROVED] (node D3, frozen statement verbatim)** Time of `k` rounds (source: "`k` rounds, each
on `dartsIter P i` of length `≤ |S|(d+2)` (`length_dartsQ_le`)"). -/
theorem dartsIterM_time_le (P : DirectedProblem V d) (k : ℕ) :
    (dartsIterM P k).time ≤ k * (P.S.card * (d + 2) * (d * (2 * gT V d + 1) + 2) + 1 +
      (P.S.card * (d + 2) * (d + 1) + 1) ^ 2 * (2 * gT V d + 3)) := by
  induction k with
  | zero => simp [dartsIterM]
  | succ k ih =>
    rw [dartsIterM, time_bind, dartsIterM_val]
    have hL : (KEnum.dartsIter P k).length ≤ P.S.card * (d + 2) := KEnum.length_dartsQ_le P k
    have h2 := dartStepM_time_le P (KEnum.dartsIter P k)
    have h3 : (KEnum.dartsIter P k).length * (d * (2 * gT V d + 1) + 2) + 1 +
        ((KEnum.dartsIter P k).length * (d + 1) + 1) ^ 2 * (2 * gT V d + 3) ≤
        P.S.card * (d + 2) * (d * (2 * gT V d + 1) + 2) + 1 +
          (P.S.card * (d + 2) * (d + 1) + 1) ^ 2 * (2 * gT V d + 3) := by
      gcongr
    rw [Nat.succ_mul]
    omega

end Darts

/-- **[PROVED] (node D4, frozen statement verbatim)** With `s ≤ |V|`, `n` rounds of the bound of
node D3 are `≤ (n + |V| + 2)^(6d+21)` (source, recipe D-P2: "restated with
`(… + Fintype.card V + 2)^C` in place of `(ce + 1)·…`"; `gT V d ≤ (|V|+1)²(d+2)²`). -/
theorem dartsQM_arith (V : Type) [Fintype V] (d n s : ℕ) (hs : s ≤ Fintype.card V) :
    n * (s * (d + 2) * (d * (2 * gT V d + 1) + 2) + 1 +
      (s * (d + 2) * (d + 1) + 1) ^ 2 * (2 * gT V d + 3)) ≤
      (n + Fintype.card V + 2) ^ (6 * d + 21) := by
  obtain ⟨g, hg⟩ : ∃ g, g = gT V d := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = Fintype.card V := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = n + v + 2 := ⟨_, rfl⟩
  rw [← hg, ← hv, ← hQ]
  rw [← hv] at hs
  have hQ2 : 2 ≤ Q := by omega
  -- the old arithmetic at `n' = n + v`, `ce' = 2g + 1`
  have hold := KEnum.N.dartsQM_time_le_arith d (2 * g + 1) (n + v) s (by omega)
  rw [show n + v + 2 = Q by omega] at hold
  have hR : s * (d + 2) * (d * (2 * g + 1) + 2) + 1 +
      (s * (d + 2) * (d + 1) + 1) ^ 2 * (2 * g + 3) ≤
      s * (d + 2) * (d * (d + (2 * g + 1) + 1) + 2) + 1 +
      (s * (d + 2) * (d + 1) + 1) ^ 2 * (2 * g + 1 + 2) := by
    have : d * (2 * g + 1) ≤ d * (d + (2 * g + 1) + 1) := Nat.mul_le_mul_left _ (by omega)
    have e : 2 * g + 3 = 2 * g + 1 + 2 := by ring
    rw [e]
    gcongr
  have h1 : n * (s * (d + 2) * (d * (2 * g + 1) + 2) + 1 +
      (s * (d + 2) * (d + 1) + 1) ^ 2 * (2 * g + 3)) ≤ (2 * g + 1 + 1) * Q ^ (4 * d + 13) :=
    (Nat.mul_le_mul (by omega : n ≤ n + v) hR).trans hold
  -- the tariff: `2g + 2 ≤ Q^(2d+8)`
  have hg4 : 4 ≤ g := hg ▸ four_le_gT V d
  have hgQ : g ≤ Q ^ (2 * d + 6) := hg ▸ gT_le_pow V d Q (by omega)
  have hQsq : 4 ≤ Q ^ 2 := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ Q ^ 2 := Nat.pow_le_pow_left hQ2 2
  have hc : 2 * g + 1 + 1 ≤ Q ^ (2 * d + 8) := by
    calc 2 * g + 1 + 1 ≤ 4 * g := by omega
      _ ≤ Q ^ 2 * Q ^ (2 * d + 6) := Nat.mul_le_mul hQsq hgQ
      _ = Q ^ (2 * d + 8) := by rw [← pow_add]; congr 1; ring
  calc _ ≤ (2 * g + 1 + 1) * Q ^ (4 * d + 13) := h1
    _ ≤ Q ^ (2 * d + 8) * Q ^ (4 * d + 13) := Nat.mul_le_mul_right _ hc
    _ = Q ^ (6 * d + 21) := by rw [← pow_add]; congr 1; ring

end CritFPTAS.KEnum2.N
