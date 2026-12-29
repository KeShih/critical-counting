import CritFPTAS.klakitDefsEnum

/-!
# K-ENUM node `effKeysListM_time_le` (obligation `klakit`, round 1)

Frozen statement: `lean/CritFPTAS/KEnumNodes.lean:69` (`CritFPTAS.KEnum.effKeysListM_time_le`,
`(d : ℕ)` explicit, `section Darts`), docstring there:

> Time of the key list, polynomial in the enumeration bound `E = t·n(d+2)·d!d·N^k·q^{km}` (with
> `n ≥ |S|`) and the price `ce`.

Design log: `formalization/reports/KLA-design.md` §12.6 (row 29) and §12.10 (prover log).
`may_assume`: `dartsQM_time_le`, `effKeysAtLM_time_le`, taken (convention §12.5) as the explicit
hypotheses `H_dartsQM_time_le`, `H_effKeysAtLM_time_le`, whose types are those frozen statements
verbatim at the node's own `d`.  This file defines no computation (proof-only node).

Proof: `time_bind`, `dartsQM_val`, `lettersQM_val`, `lettersQM_time` (exact: `d!(d+2) + 1`), then
`effKeysLM_eq_flatMapL` (`rfl`) and `flatMapL_time`:
`time = D + (d!(d+2) + 1) + (Σ_{j<t} layer_j + t + 1)`.  With
`X = t·n·N^k·q^{km} + n + t + m + k + 2` (`X ≥ 2`): `D ≤ (ce+1)(n+2)^{C₁} ≤ (ce+1)X^{C₁}`; for
`j < t` (so `t ≥ 1`) the layer base `n·N^k·q^{km} + n + m + k + 2 ≤ X`, so
`layer_j ≤ (ce+1)X^{C₂}` and `Σ_{j<t} layer_j ≤ t(ce+1)X^{C₂} ≤ (ce+1)X^{C₂+1}` (`t ≤ X`;
`hc_sum_map_le_mul`); `d!(d+2) + 1 < 2^{d!(d+2)+1} ≤ X^{d!(d+2)+1}`.  Five terms, each
`≤ (ce+1)X^E` with `E = C₁ + (C₂+1) + d!(d+2) + 1`, and `5 ≤ X³`: the exponent is
`C = E + 3`.  (`t = 0` needs no separate case: the sum is empty.)

Status labels: **[PROVED]** sorry-free.
-/
namespace CritFPTAS.KEnum.N

open Finset

section Darts

variable {V : Type} [DecidableEq V] {d : ℕ}

open CriticalCounting.Ising.Cost CriticalCounting.Ising.Cost.TimeM in
open CriticalCounting.Walks.Cost (flatMapL flatMapL_time) in
/-- **[PROVED]** The exact time decomposition of the key-list mirror: darts, letters, and the
`flatMapL` over the layers `j < t` (`time_bind`, `dartsQM_val`, `lettersQM_val`,
`lettersQM_time`, `effKeysLM_eq_flatMapL`, `flatMapL_time`). -/
theorem effKeysListM_time_le_eq (P : DirectedProblem V d) (ce n : ℕ) {𝔗 : PublicTable V d}
    (sE : SuppEnum 𝔗) (t : ℕ) :
    (effKeysListM P ce n sE t).time = (dartsQM P ce n).time + (d.factorial * (d + 2) + 1) +
      (((List.range t).map fun j => (effKeysAtLM ce (lettersQ d) (dartsQ P n) sE j).time).sum +
        t + 1) := by
  simp only [effKeysListM, time_bind, dartsQM_val, lettersQM_val, lettersQM_time,
    effKeysLM_eq_flatMapL, flatMapL_time, List.length_range]
  omega

/-- **[PROVED]** Absorption of the five terms: with `X ≥ 2`, `c ≥ 1` and each of
`A, B, L, T` bounded as below, `A + L + B + T + 1 ≤ c·X^(E+3)`. -/
theorem effKeysListM_time_le_absorb {X c a A B L T : ℕ} (hX : 2 ≤ X) (hc : 1 ≤ c)
    (hA : A ≤ c * X ^ a) (hB : B ≤ c * X ^ a) (hL : L ≤ X ^ a) (hT : T ≤ X ^ a) :
    A + L + (B + T + 1) ≤ c * X ^ (a + 3) := by
  have h1 : 1 ≤ X ^ a := Nat.one_le_pow _ _ (by omega)
  have h8 : 8 ≤ X ^ 3 := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ X ^ 3 := Nat.pow_le_pow_left hX 3
  have hcx : X ^ a ≤ c * X ^ a := Nat.le_mul_of_pos_left _ hc
  have hsum : A + L + (B + T + 1) ≤ 5 * (c * X ^ a) := by omega
  calc A + L + (B + T + 1) ≤ 5 * (c * X ^ a) := hsum
    _ ≤ X ^ 3 * (c * X ^ a) := Nat.mul_le_mul_right _ (by omega)
    _ = c * X ^ (a + 3) := by rw [pow_add]; ring

/-- **[PROVED]** Time of the key list, polynomial in the enumeration bound
`E = t·n(d+2)·d!d·N^k·q^{km}` (with `n ≥ |S|`) and the price `ce` — from the frozen
`dartsQM_time_le` and `effKeysAtLM_time_le` at the same `d` (hypotheses `H_…`, verbatim). -/
theorem effKeysListM_time_le (d : ℕ)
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
      (𝔗 : PublicTable V d) (sE : SuppEnum 𝔗) (t N m : ℕ), P.S.card ≤ n →
      (∀ i j p c ℓ, (sE.L i j p c ℓ).length ≤ N) → 𝔗.TupleLenLE m →
      (effKeysListM P ce n sE t).time ≤
        (ce + 1) * (t * n * N ^ 𝔗.k * qEff d ^ (𝔗.k * m) + n + t + m + 𝔗.k + 2) ^ C := by
  obtain ⟨C₁, hC₁⟩ := H_dartsQM_time_le
  obtain ⟨C₂, hC₂⟩ := H_effKeysAtLM_time_le
  refine ⟨C₁ + (C₂ + 1) + (d.factorial * (d + 2) + 1) + 3, ?_⟩
  intro V _ _ P ce n 𝔗 sE t N m hn hN hm
  rw [effKeysListM_time_le_eq]
  -- the base `X` of the target bound
  generalize hX : t * n * N ^ 𝔗.k * qEff d ^ (𝔗.k * m) + n + t + m + 𝔗.k + 2 = X
  have hX2 : 2 ≤ X := by omega
  have hX1 : 1 ≤ X := by omega
  have hc : 1 ≤ ce + 1 := by omega
  -- the common exponent `E`
  generalize hE : C₁ + (C₂ + 1) + (d.factorial * (d + 2) + 1) = E
  have hpow : ∀ a, a ≤ E → X ^ a ≤ X ^ E := fun a ha => Nat.pow_le_pow_right hX1 ha
  -- darts
  have hD : (dartsQM P ce n).time ≤ (ce + 1) * X ^ E := by
    refine (hC₁ V P ce n hn).trans (Nat.mul_le_mul_left _ ?_)
    calc (n + 2) ^ C₁ ≤ X ^ C₁ := Nat.pow_le_pow_left (by omega) _
      _ ≤ X ^ E := hpow _ (by omega)
  -- one layer `j < t`
  have hlayer : ∀ j ∈ List.range t,
      (effKeysAtLM ce (lettersQ d) (dartsQ P n) sE j).time ≤ (ce + 1) * X ^ C₂ := by
    intro j hj
    have ht : 1 ≤ t := by have := List.mem_range.1 hj; omega
    refine (hC₂ V P ce n 𝔗 sE j N m hn hN hm).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _))
    have hmul : n * N ^ 𝔗.k * qEff d ^ (𝔗.k * m) ≤ t * n * N ^ 𝔗.k * qEff d ^ (𝔗.k * m) := by
      calc n * N ^ 𝔗.k * qEff d ^ (𝔗.k * m) = 1 * n * N ^ 𝔗.k * qEff d ^ (𝔗.k * m) := by ring
        _ ≤ t * n * N ^ 𝔗.k * qEff d ^ (𝔗.k * m) := by gcongr
    omega
  -- all layers
  have hlayers : ((List.range t).map fun j =>
      (effKeysAtLM ce (lettersQ d) (dartsQ P n) sE j).time).sum ≤ (ce + 1) * X ^ E := by
    refine (CriticalCounting.Walks.Cost.hc_sum_map_le_mul (List.range t) _ hlayer).trans ?_
    rw [List.length_range]
    calc t * ((ce + 1) * X ^ C₂) ≤ X * ((ce + 1) * X ^ C₂) :=
          Nat.mul_le_mul_right _ (by omega)
      _ = (ce + 1) * X ^ (C₂ + 1) := by rw [pow_succ]; ring
      _ ≤ (ce + 1) * X ^ E := Nat.mul_le_mul_left _ (hpow _ (by omega))
  -- the letter constant
  have hL : d.factorial * (d + 2) + 1 ≤ X ^ E := by
    calc d.factorial * (d + 2) + 1 ≤ 2 ^ (d.factorial * (d + 2) + 1) :=
          (Nat.lt_two_pow_self).le
      _ ≤ X ^ (d.factorial * (d + 2) + 1) := Nat.pow_le_pow_left hX2 _
      _ ≤ X ^ E := hpow _ (by omega)
  -- the layer count
  have hT : t ≤ X ^ E := by
    calc t ≤ X := by omega
      _ = X ^ 1 := (pow_one X).symm
      _ ≤ X ^ E := hpow _ (by omega)
  exact effKeysListM_time_le_absorb hX2 hc hD hlayers hL hT

/-- **[PROVED]** The task name of the node (alias of `N.effKeysListM_time_le`, same type). -/
theorem effKeysListM_time_le_proof (d : ℕ)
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
      (𝔗 : PublicTable V d) (sE : SuppEnum 𝔗) (t N m : ℕ), P.S.card ≤ n →
      (∀ i j p c ℓ, (sE.L i j p c ℓ).length ≤ N) → 𝔗.TupleLenLE m →
      (effKeysListM P ce n sE t).time ≤
        (ce + 1) * (t * n * N ^ 𝔗.k * qEff d ^ (𝔗.k * m) + n + t + m + 𝔗.k + 2) ^ C :=
  effKeysListM_time_le d H_dartsQM_time_le H_effKeysAtLM_time_le

end Darts

end CritFPTAS.KEnum.N
