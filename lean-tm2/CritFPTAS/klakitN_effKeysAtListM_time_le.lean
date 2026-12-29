import CritFPTAS.klakitDefsEnum

/-!
# K-ENUM node `effKeysAtListM_time_le` (obligation `klakit`, round 1)

Frozen statement: `lean/CritFPTAS/KEnumNodes.lean:89` (`CritFPTAS.KEnum.effKeysAtListM_time_le`,
`(d : ℕ)` explicit, `section Darts`; new in v1, statement review P6), docstring there:

> (v1, statement review P6) Time of the per-layer key list.

Design log: `formalization/reports/KLA-design.md` §12.6 (row 31) and §12.10 (prover log).
`may_assume`: `dartsQM_time_le`, `effKeysAtLM_time_le`, taken (convention §12.5) as the explicit
hypotheses `H_dartsQM_time_le`, `H_effKeysAtLM_time_le`, whose types are those frozen statements
verbatim at the node's own `d`.  This file defines no computation (proof-only node).

Proof: `time_bind`, `dartsQM_val`, `lettersQM_val`, `lettersQM_time` (exact: `d!(d+2) + 1`):
`time = D + (d!(d+2) + 1) + layer_j`, with `layer_j` the time of `effKeysAtLM` on the canonical
lists `lettersQ d`, `dartsQ P n` (exactly the object bounded by `effKeysAtLM_time_le`).  With
`Y = n·N^k·q^{km} + n + m + k + 2` (`Y ≥ n + 2 ≥ 2`): `D ≤ (ce+1)(n+2)^{C₁} ≤ (ce+1)Y^{C₁}`;
`layer_j ≤ (ce+1)Y^{C₂}` (the base is `Y` itself); `d!(d+2) + 1 < 2^{d!(d+2)+1} ≤ Y^{d!(d+2)+1}`.
Three terms, each `≤ (ce+1)Y^E` with `E = C₁ + C₂ + d!(d+2) + 1`, and `3 ≤ Y²`: the exponent is
`C = E + 2`.

Status labels: **[PROVED]** sorry-free.
-/
namespace CritFPTAS.KEnum.N

open Finset

section Darts

variable {V : Type} [DecidableEq V] {d : ℕ}

open CriticalCounting.Ising.Cost CriticalCounting.Ising.Cost.TimeM in
/-- **[PROVED]** The exact time decomposition of the per-layer key-list mirror: darts, letters,
and one layer on the canonical lists (`time_bind`, `dartsQM_val`, `lettersQM_val`,
`lettersQM_time`). -/
theorem effKeysAtListM_time_le_eq (P : DirectedProblem V d) (ce n : ℕ) {𝔗 : PublicTable V d}
    (sE : SuppEnum 𝔗) (j : ℕ) :
    (effKeysAtListM P ce n sE j).time = (dartsQM P ce n).time + (d.factorial * (d + 2) + 1) +
      (effKeysAtLM ce (lettersQ d) (dartsQ P n) sE j).time := by
  simp only [effKeysAtListM, time_bind, dartsQM_val, lettersQM_val, lettersQM_time]
  omega

/-- **[PROVED]** Absorption of the three terms: with `Y ≥ 2`, `c ≥ 1` and each of `A, L, B`
bounded as below, `A + L + B ≤ c·Y^(E+2)`. -/
theorem effKeysAtListM_time_le_absorb {Y c a A L B : ℕ} (hY : 2 ≤ Y) (hc : 1 ≤ c)
    (hA : A ≤ c * Y ^ a) (hL : L ≤ Y ^ a) (hB : B ≤ c * Y ^ a) :
    A + L + B ≤ c * Y ^ (a + 2) := by
  have h4 : 4 ≤ Y ^ 2 := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ Y ^ 2 := Nat.pow_le_pow_left hY 2
  have hcy : Y ^ a ≤ c * Y ^ a := Nat.le_mul_of_pos_left _ hc
  have hsum : A + L + B ≤ 3 * (c * Y ^ a) := by omega
  calc A + L + B ≤ 3 * (c * Y ^ a) := hsum
    _ ≤ Y ^ 2 * (c * Y ^ a) := Nat.mul_le_mul_right _ (by omega)
    _ = c * Y ^ (a + 2) := by rw [pow_add]; ring

/-- **[PROVED] (v1, statement review P6) Time of the per-layer key list** — from the frozen
`dartsQM_time_le` and `effKeysAtLM_time_le` at the same `d` (hypotheses `H_…`, verbatim). -/
theorem effKeysAtListM_time_le (d : ℕ)
    (H_dartsQM_time_le : ∃ C : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V]
      (P : DirectedProblem V d) (ce n : ℕ),
      P.S.card ≤ n → (dartsQM P ce n).time ≤ (ce + 1) * (n + 2) ^ C)
    (H_effKeysAtLM_time_le : ∃ C : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V]
      (P : DirectedProblem V d) (ce n : ℕ)
      (𝔗 : PublicTable V d) (sE : SuppEnum 𝔗) (j N m : ℕ), P.S.card ≤ n →
      (∀ i j p c ℓ, (sE.L i j p c ℓ).length ≤ N) → 𝔗.TupleLenLE m →
      (effKeysAtLM ce (lettersQ d) (dartsQ P n) sE j).time ≤
        (ce + 1) * (n * N ^ 𝔗.k * qEff d ^ (𝔗.k * m) + n + m + 𝔗.k + 2) ^ C) :
    ∃ C : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (ce n : ℕ)
      (𝔗 : PublicTable V d) (sE : SuppEnum 𝔗) (j N m : ℕ), P.S.card ≤ n →
      (∀ i j p c ℓ, (sE.L i j p c ℓ).length ≤ N) → 𝔗.TupleLenLE m →
      (effKeysAtListM P ce n sE j).time ≤
        (ce + 1) * (n * N ^ 𝔗.k * qEff d ^ (𝔗.k * m) + n + m + 𝔗.k + 2) ^ C := by
  obtain ⟨C₁, hC₁⟩ := H_dartsQM_time_le
  obtain ⟨C₂, hC₂⟩ := H_effKeysAtLM_time_le
  refine ⟨C₁ + C₂ + (d.factorial * (d + 2) + 1) + 2, ?_⟩
  intro V _ _ P ce n 𝔗 sE j N m hn hN hm
  rw [effKeysAtListM_time_le_eq]
  -- the layer bound, at the base `Y` of the target bound
  have hlayer := hC₂ V P ce n 𝔗 sE j N m hn hN hm
  generalize hY : n * N ^ 𝔗.k * qEff d ^ (𝔗.k * m) + n + m + 𝔗.k + 2 = Y at hlayer ⊢
  have hY2 : 2 ≤ Y := by omega
  have hY1 : 1 ≤ Y := by omega
  have hc : 1 ≤ ce + 1 := by omega
  -- the common exponent `E`
  generalize hE : C₁ + C₂ + (d.factorial * (d + 2) + 1) = E
  have hpow : ∀ a, a ≤ E → Y ^ a ≤ Y ^ E := fun a ha => Nat.pow_le_pow_right hY1 ha
  -- darts
  have hD : (dartsQM P ce n).time ≤ (ce + 1) * Y ^ E := by
    refine (hC₁ V P ce n hn).trans (Nat.mul_le_mul_left _ ?_)
    calc (n + 2) ^ C₁ ≤ Y ^ C₁ := Nat.pow_le_pow_left (by omega) _
      _ ≤ Y ^ E := hpow _ (by omega)
  -- the layer
  have hB : (effKeysAtLM ce (lettersQ d) (dartsQ P n) sE j).time ≤ (ce + 1) * Y ^ E :=
    hlayer.trans (Nat.mul_le_mul_left _ (hpow _ (by omega)))
  -- the letter constant
  have hL : d.factorial * (d + 2) + 1 ≤ Y ^ E := by
    calc d.factorial * (d + 2) + 1 ≤ 2 ^ (d.factorial * (d + 2) + 1) :=
          (Nat.lt_two_pow_self).le
      _ ≤ Y ^ (d.factorial * (d + 2) + 1) := Nat.pow_le_pow_left hY2 _
      _ ≤ Y ^ E := hpow _ (by omega)
  exact effKeysAtListM_time_le_absorb hY2 hc hD hL hB

/-- **[PROVED]** The task name of the node (alias of `N.effKeysAtListM_time_le`, same type). -/
theorem effKeysAtListM_time_le_proof (d : ℕ)
    (H_dartsQM_time_le : ∃ C : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V]
      (P : DirectedProblem V d) (ce n : ℕ),
      P.S.card ≤ n → (dartsQM P ce n).time ≤ (ce + 1) * (n + 2) ^ C)
    (H_effKeysAtLM_time_le : ∃ C : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V]
      (P : DirectedProblem V d) (ce n : ℕ)
      (𝔗 : PublicTable V d) (sE : SuppEnum 𝔗) (j N m : ℕ), P.S.card ≤ n →
      (∀ i j p c ℓ, (sE.L i j p c ℓ).length ≤ N) → 𝔗.TupleLenLE m →
      (effKeysAtLM ce (lettersQ d) (dartsQ P n) sE j).time ≤
        (ce + 1) * (n * N ^ 𝔗.k * qEff d ^ (𝔗.k * m) + n + m + 𝔗.k + 2) ^ C) :
    ∃ C : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (ce n : ℕ)
      (𝔗 : PublicTable V d) (sE : SuppEnum 𝔗) (j N m : ℕ), P.S.card ≤ n →
      (∀ i j p c ℓ, (sE.L i j p c ℓ).length ≤ N) → 𝔗.TupleLenLE m →
      (effKeysAtListM P ce n sE j).time ≤
        (ce + 1) * (n * N ^ 𝔗.k * qEff d ^ (𝔗.k * m) + n + m + 𝔗.k + 2) ^ C :=
  effKeysAtListM_time_le d H_dartsQM_time_le H_effKeysAtLM_time_le

end Darts

end CritFPTAS.KEnum.N
