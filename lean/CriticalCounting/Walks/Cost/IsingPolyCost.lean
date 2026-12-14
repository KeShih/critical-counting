import CriticalCounting.Walks.Cost.IsingFinalTime

/-!
# Walks/Cost/IsingPolyCost: the budgets of the Ising run are polynomial (generic form)

Paper: *Critical Ising and hard-core counting by compressing walks* (December 2026), §2, last
paragraph: "All arithmetic and comparisons therefore take polynomial bit time in the input size
and `1/ε`. This proves the Ising FPTAS."

The time bound `isingAlgM_time_le` of `IsingFinalTime.lean` is an explicit nested expression
(`isingCost`).  This file bounds every layer of it by a **monomial** in three quantities:

* `U` — a bound for the compression size `M` (the only "large" count; `M ≈ (nm/ε)^{d+1}`);
* `R` — a bound for every "small" count: `n`, `m`, `Δ`, the number of ports `nV = nΔ`, the number
  of darts `D`, the oracle price `c`, the number of iterations `J`, the departure bound `K`;
* `Z` — a bound for every bit-size budget (`spliceZ`, `herdZ`, `gramSize`, `mixUZ`, `asmZ`,
  `mulRZ`, `ansZ`, `insZ`, sizes of `M`, `errDen`, `kPar`, …).

with `2 ≤ U, R, Z`.  The layers (`avoid_le`, `gram_le`, `herd_le`, `splice_le`, `compress_le`,
`iter_le`, `u_le`, `asm_le`, `level_le`, `top_le`, `table_le`, `mans_le`, `ins_le`, `params_le`,
`run_le`, `check_le`) compose to

  **`ising_le`**: `isingCost n m Δ T ε P ≤ 400000 · R^14 · U^7 · Z^3`

under the hypotheses collected in the structure `Budget` (every count `≤ R` or `≤ U`, every size
budget `≤ Z`).  The degrees: one compression costs `O(R⁹ U⁷ Z²)` (the Gram table, `(s+1)²` entries
of `O(R⁷ Z²)` each with `s = O(R U²)` candidates, and the greedy, `O(U (s+1)³ Z²)`); the iterations,
the darts of a level, the levels and the insertions contribute `R⁵`.

Polynomial inequalities with numeric coefficients are proved by substituting `R = r + 2` etc.,
normalizing with `ring_nf` and comparing coefficients with `omega`.

## Deviations

* The constants are generous and not optimized.
-/

set_option linter.unusedSectionVars false
set_option maxRecDepth 100000

namespace CriticalCounting.Walks.Cost

namespace IsingRun

open CriticalCounting.Ising.Cost
open CriticalCounting.Walks.Ising CriticalCounting.Walks.Ising.Final
open IsingNet

/-! ## Monomials -/

theorem mono_le {R U Z a b c a' b' c' : ℕ} (hR : 1 ≤ R) (hU : 1 ≤ U) (hZ : 1 ≤ Z) (ha : a ≤ a')
    (hb : b ≤ b') (hc : c ≤ c') : R ^ a * U ^ b * Z ^ c ≤ R ^ a' * U ^ b' * Z ^ c' := by
  have h1 : R ^ a ≤ R ^ a' := Nat.pow_le_pow_right hR ha
  have h2 : U ^ b ≤ U ^ b' := Nat.pow_le_pow_right hU hb
  have h3 : Z ^ c ≤ Z ^ c' := Nat.pow_le_pow_right hZ hc
  exact Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3

theorem one_le_mono (R U Z a b c : ℕ) (hR : 1 ≤ R) (hU : 1 ≤ U) (hZ : 1 ≤ Z) :
    1 ≤ R ^ a * U ^ b * Z ^ c := by
  have := Nat.one_le_pow a R hR
  have := Nat.one_le_pow b U hU
  have := Nat.one_le_pow c Z hZ
  exact Nat.one_le_iff_ne_zero.2 (by positivity)

/-! ## The layers -/

section Layers

variable {R U Z : ℕ}

theorem avoid_le (hR : 2 ≤ R) (hZ : 2 ≤ Z) {n hl c E : ℕ} (hn : n ≤ R) (hh : hl ≤ 3 * R)
    (hc : c ≤ R) (hE : E ≤ Z) : avoidCost n hl c E ≤ 50 * R ^ 4 * Z ^ 2 := by
  refine (avoidCost_mono hn hh hc hE).trans ?_
  obtain ⟨r, rfl⟩ : ∃ r, R = r + 2 := ⟨R - 2, by omega⟩
  obtain ⟨z, rfl⟩ : ∃ z, Z = z + 2 := ⟨Z - 2, by omega⟩
  unfold avoidCost
  ring_nf; omega

theorem gram_le (hR : 2 ≤ R) (hZ : 2 ≤ Z) {n c D0 h ℓ : ℕ} (hn : n ≤ R) (hc : c ≤ R)
    (hh : h ≤ R) (hℓ : ℓ ≤ R) (hE : 2 * (h * Nat.size D0 + 1) ≤ Z)
    (hG : gramSize D0 h ℓ ℓ ≤ Z) : gramCost n c D0 h ℓ ℓ ≤ 2000 * R ^ 7 * Z ^ 2 := by
  have hA := avoid_le hR hZ hn (show ℓ + ℓ + 1 ≤ 3 * R by omega) hc hE
  unfold gramCost
  calc (ℓ + 1) * (ℓ + 1) * (2 * ((h + 1) * avoidCost n (ℓ + ℓ + 1) c (2 * (h * Nat.size D0 + 1)))
        + 3 * (2 * gramSize D0 h ℓ ℓ + 1) ^ 2 + 2 * c + ℓ + ℓ + 4)
      ≤ (R + 1) * (R + 1) * (2 * ((R + 1) * (50 * R ^ 4 * Z ^ 2)) + 3 * (2 * Z + 1) ^ 2 + 2 * R +
          R + R + 4) := by gcongr
    _ ≤ 2000 * R ^ 7 * Z ^ 2 := by
      obtain ⟨r, rfl⟩ : ∃ r, R = r + 2 := ⟨R - 2, by omega⟩
      obtain ⟨z, rfl⟩ : ∃ z, Z = z + 2 := ⟨Z - 2, by omega⟩
      ring_nf; omega

theorem herd_le (hR : 2 ≤ R) (hU : 2 ≤ U) (hZ : 2 ≤ Z) {s M Zh : ℕ} (hs : s + 1 ≤ 3 * R * U ^ 2)
    (hM : M ≤ U) (hZh : Zh ≤ Z) : herdCost s M Zh ≤ 20000 * R ^ 3 * U ^ 7 * Z ^ 2 := by
  unfold herdCost
  calc 40 * (M + 1) * (s + 1) ^ 3 * (2 * Zh + 1) ^ 2 ≤
      40 * (U + 1) * (3 * R * U ^ 2) ^ 3 * (2 * Z + 1) ^ 2 := by gcongr
    _ ≤ 20000 * R ^ 3 * U ^ 7 * Z ^ 2 := by
      obtain ⟨r, rfl⟩ : ∃ r, R = r + 2 := ⟨R - 2, by omega⟩
      obtain ⟨u, rfl⟩ : ∃ u, U = u + 2 := ⟨U - 2, by omega⟩
      obtain ⟨z, rfl⟩ : ∃ z, Z = z + 2 := ⟨Z - 2, by omega⟩
      ring_nf; omega

theorem splice_le (hR : 2 ≤ R) (hU : 2 ≤ U) (hZ : 2 ≤ Z) {K M ℓ c Zs : ℕ} (hK : K ≤ R)
    (hM : M ≤ U) (hℓ : ℓ ≤ R) (hc : c ≤ R) (hZs : Zs ≤ Z) :
    spliceCost (K * M + 2) M ℓ c Zs ≤ 2000 * R ^ 4 * U ^ 2 * Z ^ 2 := by
  unfold spliceCost
  calc 6 * (K * M + 2 + 1) * (M + 2) * ((2 * ℓ + 2) ^ 2 * (c + 2) + 4 * (2 * Zs + 1) ^ 2) ≤
      6 * (R * U + 2 + 1) * (U + 2) * ((2 * R + 2) ^ 2 * (R + 2) + 4 * (2 * Z + 1) ^ 2) := by
        gcongr
    _ ≤ 2000 * R ^ 4 * U ^ 2 * Z ^ 2 := by
      obtain ⟨r, rfl⟩ : ∃ r, R = r + 2 := ⟨R - 2, by omega⟩
      obtain ⟨u, rfl⟩ : ∃ u, U = u + 2 := ⟨U - 2, by omega⟩
      obtain ⟨z, rfl⟩ : ∃ z, Z = z + 2 := ⟨Z - 2, by omega⟩
      ring_nf; omega

theorem compress_le (hR : 2 ≤ R) (hU : 2 ≤ U) (hZ : 2 ≤ Z) {s M n c D0 h ℓ Dw Bw : ℕ}
    (hs : s + 1 ≤ 3 * R * U ^ 2) (hM : M ≤ U) (hn : n ≤ R) (hc : c ≤ R) (hh : h ≤ R)
    (hℓ : ℓ ≤ R) (hE : 2 * (h * Nat.size D0 + 1) ≤ Z) (hG : gramSize D0 h ℓ ℓ ≤ Z)
    (hH : herdZ s M Dw Bw (D0 ^ h) (ℓ * (ℓ * (2 * D0 ^ h))) ≤ Z) (hSM : Nat.size M + 4 ≤ Z) :
    compressCost s M n c D0 h ℓ Dw Bw ≤ 50000 * R ^ 9 * U ^ 7 * Z ^ 2 := by
  have hg := gram_le hR hZ hn hc hh hℓ hE hG
  have hd := herd_le hR hU hZ hs hM hH (M := M)
  unfold compressCost
  calc (s + 1) ^ 2 * (gramCost n c D0 h ℓ ℓ + 1) + (2 * s + 1) +
        herdCost s M (herdZ s M Dw Bw (D0 ^ h) (ℓ * (ℓ * (2 * D0 ^ h)))) +
        (Nat.size M + 4) ^ 2 + M * (s + 1) + 1 ≤
      (3 * R * U ^ 2) ^ 2 * (2000 * R ^ 7 * Z ^ 2 + 1) + (2 * (3 * R * U ^ 2) + 1) +
        20000 * R ^ 3 * U ^ 7 * Z ^ 2 + Z ^ 2 + U * (3 * R * U ^ 2) + 1 := by gcongr; omega
    _ ≤ 50000 * R ^ 9 * U ^ 7 * Z ^ 2 := by
      obtain ⟨r, rfl⟩ : ∃ r, R = r + 2 := ⟨R - 2, by omega⟩
      obtain ⟨u, rfl⟩ : ∃ u, U = u + 2 := ⟨U - 2, by omega⟩
      obtain ⟨z, rfl⟩ : ∃ z, Z = z + 2 := ⟨Z - 2, by omega⟩
      ring_nf; omega

theorem cand_le (hR : 2 ≤ R) (hU : 2 ≤ U) {K M : ℕ} (hK : K ≤ R) (hM : M ≤ U) :
    (K * M + 2) * (M + 1) + 1 ≤ 3 * R * U ^ 2 := by
  calc (K * M + 2) * (M + 1) + 1 ≤ (R * U + 2) * (U + 1) + 1 := by gcongr
    _ ≤ 3 * R * U ^ 2 := by
      obtain ⟨r, rfl⟩ : ∃ r, R = r + 2 := ⟨R - 2, by omega⟩
      obtain ⟨u, rfl⟩ : ∃ u, U = u + 2 := ⟨U - 2, by omega⟩
      ring_nf; omega

theorem iter_le (hR : 2 ≤ R) (hU : 2 ≤ U) (hZ : 2 ≤ Z) {n c D0 M K ℓ Dr h : ℕ} (hn : n ≤ R)
    (hc : c ≤ R) (hM : M ≤ U) (hK : K ≤ R) (hℓ : ℓ ≤ R) (hh : h ≤ R)
    (hSp : spliceZ M (fDen D0 M Dr) (fNum n M D0 Dr) M M D0 D0 ≤ Z)
    (hE : 2 * (h * Nat.size D0 + 1) ≤ Z) (hG : gramSize D0 h ℓ ℓ ≤ Z)
    (hH : herdZ ((K * M + 2) * (M + 1)) M (sDen D0 M Dr) (sNum n M D0 Dr) (D0 ^ h)
      (ℓ * (ℓ * (2 * D0 ^ h))) ≤ Z) (hSM : Nat.size M + 4 ≤ Z) :
    iterCost n c D0 M K ℓ Dr h ≤ 60000 * R ^ 9 * U ^ 7 * Z ^ 2 := by
  have h1 := splice_le hR hU hZ hK hM hℓ hc hSp
  have h2 := compress_le hR hU hZ (cand_le hR hU hK hM) hM hn hc hh hℓ hE hG hH hSM
  have h3 : R ^ 4 * U ^ 2 * Z ^ 2 ≤ R ^ 9 * U ^ 7 * Z ^ 2 :=
    mono_le (by omega) (by omega) (by omega) (by omega) (by omega) le_rfl
  unfold iterCost
  have e1 : 2000 * R ^ 4 * U ^ 2 * Z ^ 2 = 2000 * (R ^ 4 * U ^ 2 * Z ^ 2) := by ring
  have e2 : 50000 * R ^ 9 * U ^ 7 * Z ^ 2 = 50000 * (R ^ 9 * U ^ 7 * Z ^ 2) := by ring
  have e3 : 60000 * R ^ 9 * U ^ 7 * Z ^ 2 = 60000 * (R ^ 9 * U ^ 7 * Z ^ 2) := by ring
  omega

theorem u_le (hR : 2 ≤ R) (hU : 2 ≤ U) (hZ : 2 ≤ Z) {n c D0 M K J ℓ Dr h : ℕ}
    (hn : n ≤ R) (hc : c ≤ R) (hJ : J ≤ R)
    (hI : iterCost n c D0 M K ℓ Dr h ≤ 60000 * R ^ 9 * U ^ 7 * Z ^ 2) :
    uCost n c D0 M K J ℓ Dr h ≤ 70000 * R ^ 10 * U ^ 7 * Z ^ 2 := by
  unfold uCost
  have hp := one_le_mono R U Z 8 7 2 (by omega) (by omega) (by omega)
  calc n * (c + 1) + 1 + (1 + J * iterCost n c D0 M K ℓ Dr h) ≤
      R * (R + 1) + 1 + (1 + R * (60000 * R ^ 9 * U ^ 7 * Z ^ 2)) := by gcongr
    _ ≤ 70000 * R ^ 10 * U ^ 7 * Z ^ 2 := by
      have e : R * (60000 * R ^ 9 * U ^ 7 * Z ^ 2) = 60000 * (R ^ 10 * U ^ 7 * Z ^ 2) := by ring
      have e2 : 70000 * R ^ 10 * U ^ 7 * Z ^ 2 = 70000 * (R ^ 10 * U ^ 7 * Z ^ 2) := by ring
      have k : R * (R + 1) + 2 ≤ 10000 * (R ^ 10 * U ^ 7 * Z ^ 2) := by
        have : R ^ 2 * (R ^ 8 * U ^ 7 * Z ^ 2) = R ^ 10 * U ^ 7 * Z ^ 2 := by ring
        nlinarith
      omega

theorem asm_le (hR : 2 ≤ R) (hU : 2 ≤ U) (hZ : 2 ≤ Z) {n c TU M ℓ D0 Dr : ℕ} (hn : n ≤ R)
    (hc : c ≤ R) (hM : M ≤ U) (hℓ : ℓ ≤ R) (hT : TU ≤ 70000 * R ^ 10 * U ^ 7 * Z ^ 2)
    (hZm : mixUZ M M D0 D0 ≤ Z) (hZa : asmZ (n * M) M M D0 D0 Dr Dr ≤ Z) :
    asmCost n c TU M ℓ D0 Dr ≤ 80000 * R ^ 11 * U ^ 7 * Z ^ 2 := by
  unfold asmCost mixUCost mulRCost
  calc n * (n * (c + 1) + 2) + 1 +
        (n * (c + (2 * mixUZ M M D0 D0 + 1) ^ 2 + TU + M * ((2 * mixUZ M M D0 D0 + 1) ^ 2 + 1) + 3)
          + 1) + (n * M + 1) +
        n * M * (2 * asmZ (n * M) M M D0 D0 Dr Dr + 1) ^ 2 +
        (2 * asmZ (n * M) M M D0 D0 Dr Dr + 1) ^ 2 +
        ((n * M + 1) * ((ℓ + 1) * (c + (ℓ + 1) * (c + 1) + 2) + 2) + 1) + c +
        (n * M + 1 + 2) * (ℓ + 1 + 4 * (2 * asmZ (n * M) M M D0 D0 Dr Dr + 1) ^ 2 + 4) ≤
      R * (R * (R + 1) + 2) + 1 +
        (R * (R + (2 * Z + 1) ^ 2 + 70000 * R ^ 10 * U ^ 7 * Z ^ 2 + U * ((2 * Z + 1) ^ 2 + 1) + 3)
          + 1) + (R * U + 1) +
        R * U * (2 * Z + 1) ^ 2 + (2 * Z + 1) ^ 2 +
        ((R * U + 1) * ((R + 1) * (R + (R + 1) * (R + 1) + 2) + 2) + 1) + R +
        (R * U + 1 + 2) * (R + 1 + 4 * (2 * Z + 1) ^ 2 + 4) := by gcongr
    _ ≤ 80000 * R ^ 11 * U ^ 7 * Z ^ 2 := by
      obtain ⟨r, rfl⟩ : ∃ r, R = r + 2 := ⟨R - 2, by omega⟩
      obtain ⟨u, rfl⟩ : ∃ u, U = u + 2 := ⟨U - 2, by omega⟩
      obtain ⟨z, rfl⟩ : ∃ z, Z = z + 2 := ⟨Z - 2, by omega⟩
      ring_nf; omega

theorem level_le (hR : 2 ≤ R) (hU : 2 ≤ U) (hZ : 2 ≤ Z) {n c D0 M K J ℓ Dr h : ℕ}
    (hn : n ≤ R)
    (hA : asmCost n c (uCost n c D0 M K J ℓ Dr h) M ℓ D0 Dr ≤ 80000 * R ^ 11 * U ^ 7 * Z ^ 2) :
    levelCost n c D0 M K J ℓ Dr h ≤ 90000 * R ^ 12 * U ^ 7 * Z ^ 2 := by
  unfold levelCost
  have hp := one_le_mono R U Z 11 7 2 (by omega) (by omega) (by omega)
  calc n * (asmCost n c (uCost n c D0 M K J ℓ Dr h) M ℓ D0 Dr + 1) + 1 ≤
      R * (80000 * R ^ 11 * U ^ 7 * Z ^ 2 + 1) + 1 := by gcongr
    _ ≤ 90000 * R ^ 12 * U ^ 7 * Z ^ 2 := by
      have e : R * (80000 * R ^ 11 * U ^ 7 * Z ^ 2 + 1) + 1 =
          80000 * (R * (R ^ 11 * U ^ 7 * Z ^ 2)) + R + 1 := by ring
      have e2 : 90000 * R ^ 12 * U ^ 7 * Z ^ 2 = 90000 * (R * (R ^ 11 * U ^ 7 * Z ^ 2)) := by ring
      have k : R + 1 ≤ 10000 * (R * (R ^ 11 * U ^ 7 * Z ^ 2)) := by nlinarith
      omega

theorem top_le (hR : 2 ≤ R) (hZ : 2 ≤ Z) {n c Dr : ℕ} (hn : n ≤ R) (hc : c ≤ R)
    (hZr : mulRZ 1 1 1 Dr Dr ≤ Z) : topCost n c Dr ≤ 200 * R ^ 2 * Z ^ 2 := by
  unfold topCost mulRCost
  calc n * (c + (1 + 2) * (1 + 4 * (2 * mulRZ 1 1 1 Dr Dr + 1) ^ 2 + 4) + 1) + 1 ≤
      R * (R + (1 + 2) * (1 + 4 * (2 * Z + 1) ^ 2 + 4) + 1) + 1 := by gcongr
    _ ≤ 200 * R ^ 2 * Z ^ 2 := by
      obtain ⟨r, rfl⟩ : ∃ r, R = r + 2 := ⟨R - 2, by omega⟩
      obtain ⟨z, rfl⟩ : ∃ z, Z = z + 2 := ⟨Z - 2, by omega⟩
      ring_nf; omega


theorem table_le (hR : 2 ≤ R) (hU : 2 ≤ U) (hZ : 2 ≤ Z) {n m Δ T M J P : ℕ}
    (hnV : n * Δ ≤ R) (hsV : sizeN (n * Δ) ≤ Z)
    (hL : levelCost (dartCount n m Δ) (cRun n m Δ T) (Nat.factorial (Δ - 1)) M (Δ - 1) J (n * Δ) P
      (n * Δ) ≤ 90000 * R ^ 12 * U ^ 7 * Z ^ 2)
    (hT : topCost (dartCount n m Δ) (cRun n m Δ T) P ≤ 200 * R ^ 2 * Z ^ 2) :
    tableBd n m Δ T M J P ≤ 100000 * R ^ 13 * U ^ 7 * Z ^ 2 := by
  unfold tableBd
  calc (n * Δ - 1) * (2 * sizeN (n * Δ) + 1 + levelCost (dartCount n m Δ) (cRun n m Δ T)
        (Nat.factorial (Δ - 1)) M (Δ - 1) J (n * Δ) P (n * Δ)) + (2 * sizeN (n * Δ) + 1) +
        topCost (dartCount n m Δ) (cRun n m Δ T) P ≤
      R * (2 * Z + 1 + 90000 * R ^ 12 * U ^ 7 * Z ^ 2) + (2 * Z + 1) + 200 * R ^ 2 * Z ^ 2 := by
        gcongr; omega
    _ ≤ 100000 * R ^ 13 * U ^ 7 * Z ^ 2 := by
      have k1 : R * (2 * Z + 1) + (2 * Z + 1) + 200 * R ^ 2 * Z ^ 2 ≤ 300 * (R ^ 2 * U ^ 0 * Z ^ 2) := by
        obtain ⟨r, rfl⟩ : ∃ r, R = r + 2 := ⟨R - 2, by omega⟩
        obtain ⟨z, rfl⟩ : ∃ z, Z = z + 2 := ⟨Z - 2, by omega⟩
        ring_nf; omega
      have k2 := mono_le (a := 2) (b := 0) (c := 2) (a' := 13) (b' := 7) (c' := 2) (R := R) (U := U)
        (Z := Z) (by omega) (by omega) (by omega) (by omega) (by omega) le_rfl
      have e1 : R * (2 * Z + 1 + 90000 * R ^ 12 * U ^ 7 * Z ^ 2) =
          R * (2 * Z + 1) + 90000 * (R ^ 13 * U ^ 7 * Z ^ 2) := by ring
      have e2 : 100000 * R ^ 13 * U ^ 7 * Z ^ 2 = 100000 * (R ^ 13 * U ^ 7 * Z ^ 2) := by ring
      omega

theorem mans_le (hR : 2 ≤ R) (hU : 2 ≤ U) (hZ : 2 ≤ Z) {n m Δ T M P : ℕ} (hK : Δ - 1 ≤ R)
    (hM : M ≤ U) (hnV : n * Δ ≤ R) (hc : cRun n m Δ T ≤ R)
    (hF : Nat.size (fNum (dartCount n m Δ) M (Nat.factorial (Δ - 1)) P) +
      Nat.size (fDen (Nat.factorial (Δ - 1)) M P) + 3 ≤ Z) (hA : ansZ n m Δ M P ≤ Z) :
    mansBd n m Δ T M P ≤ 100 * R ^ 3 * U * Z ^ 2 := by
  unfold mansBd
  calc ((Δ - 1) * M + 2) * ((n * Δ + 1) * (3 * cRun n m Δ T + 2) +
        (Nat.size (fNum (dartCount n m Δ) M (Nat.factorial (Δ - 1)) P) +
          Nat.size (fDen (Nat.factorial (Δ - 1)) M P) + 3) ^ 2) +
        ((Δ - 1) * M + 2) * (2 * ansZ n m Δ M P + 1) ^ 2 ≤
      (R * U + 2) * ((R + 1) * (3 * R + 2) + Z ^ 2) + (R * U + 2) * (2 * Z + 1) ^ 2 := by gcongr
    _ ≤ 100 * R ^ 3 * U * Z ^ 2 := by
      obtain ⟨r, rfl⟩ : ∃ r, R = r + 2 := ⟨R - 2, by omega⟩
      obtain ⟨u, rfl⟩ : ∃ u, U = u + 2 := ⟨U - 2, by omega⟩
      obtain ⟨z, rfl⟩ : ∃ z, Z = z + 2 := ⟨Z - 2, by omega⟩
      ring_nf; omega

theorem ins_le (hR : 2 ≤ R) (hU : 2 ≤ U) (hZ : 2 ≤ Z) {n m Δ T M J P : ℕ} (hm : m ≤ R)
    (hsV : sizeN (n * Δ) ≤ Z) (hD : dartCount n m Δ ≤ R) (hc : cRun n m Δ T ≤ R)
    (hA : 2 * Nat.size (Nat.factorial (Δ - 1)) + ansZ n m Δ M P + 3 ≤ Z)
    (hT : tableBd n m Δ T M J P ≤ 100000 * R ^ 13 * U ^ 7 * Z ^ 2)
    (hB : mansBd n m Δ T M P ≤ 100 * R ^ 3 * U * Z ^ 2) :
    insCost n m Δ T M J P ≤ 110000 * R ^ 13 * U ^ 7 * Z ^ 2 := by
  unfold insCost
  have k1 : m + (sizeN (n * Δ) + 2) + (dartCount n m Δ * (cRun n m Δ T + 1) + 1) + cRun n m Δ T +
      (2 * Nat.size (Nat.factorial (Δ - 1)) + ansZ n m Δ M P + 1) ^ 2 +
      (2 * Nat.size (Nat.factorial (Δ - 1)) + ansZ n m Δ M P + 3) ^ 2 ≤
      R + (Z + 2) + (R * (R + 1) + 1) + R + Z ^ 2 + Z ^ 2 := by
    have := Nat.pow_le_pow_left (show 2 * Nat.size (Nat.factorial (Δ - 1)) + ansZ n m Δ M P + 1 ≤ Z
      by omega) 2
    have := Nat.pow_le_pow_left hA 2
    have : dartCount n m Δ * (cRun n m Δ T + 1) ≤ R * (R + 1) := Nat.mul_le_mul hD (by omega)
    omega
  have k2 : R + (Z + 2) + (R * (R + 1) + 1) + R + Z ^ 2 + Z ^ 2 ≤ 100 * (R ^ 2 * U ^ 0 * Z ^ 2) := by
    obtain ⟨r, rfl⟩ : ∃ r, R = r + 2 := ⟨R - 2, by omega⟩
    obtain ⟨z, rfl⟩ : ∃ z, Z = z + 2 := ⟨Z - 2, by omega⟩
    ring_nf; omega
  have k3 := mono_le (a := 2) (b := 0) (c := 2) (a' := 13) (b' := 7) (c' := 2) (R := R) (U := U)
    (Z := Z) (by omega) (by omega) (by omega) (by omega) (by omega) le_rfl
  have k4 := mono_le (a := 3) (b := 1) (c := 2) (a' := 13) (b' := 7) (c' := 2) (R := R) (U := U)
    (Z := Z) (by omega) (by omega) (by omega) (by omega) (by omega) le_rfl
  have e1 : 100 * R ^ 3 * U * Z ^ 2 = 100 * (R ^ 3 * U ^ 1 * Z ^ 2) := by ring
  have e2 : 100000 * R ^ 13 * U ^ 7 * Z ^ 2 = 100000 * (R ^ 13 * U ^ 7 * Z ^ 2) := by ring
  have e3 : 110000 * R ^ 13 * U ^ 7 * Z ^ 2 = 110000 * (R ^ 13 * U ^ 7 * Z ^ 2) := by ring
  omega

theorem params_le (hR : 2 ≤ R) (hZ : 2 ≤ Z) {n m Δ : ℕ} {ε : ℚ}
    (hB : sizeN (parBig n m Δ ε) ≤ Z) (hE : sizeN (errDen n m Δ) + sizeQ ε + 2 ≤ Z)
    (hΔ : Δ ≤ R) (hK : sizeN (kPar n m Δ ε) + 3 ≤ Z) (hL : Nat.log 2 (kPar n m Δ ε) + 1 ≤ Z) :
    paramsBd n m Δ ε ≤ 400 * R ^ 3 * Z ^ 3 := by
  unfold paramsBd
  calc 22 * (2 * sizeN (parBig n m Δ ε) + 1) ^ 2 + 3 * (sizeN (errDen n m Δ) + sizeQ ε + 2) ^ 2 +
        Δ * ((Δ + 1) * sizeN (kPar n m Δ ε) + 2) ^ 2 +
        (Nat.log 2 (kPar n m Δ ε) + 1) * (3 * (sizeN (kPar n m Δ ε) + 3) ^ 2) ≤
      22 * (2 * Z + 1) ^ 2 + 3 * Z ^ 2 + R * ((R + 1) * Z + 2) ^ 2 + Z * (3 * Z ^ 2) := by
        gcongr; omega
    _ ≤ 400 * R ^ 3 * Z ^ 3 := by
      obtain ⟨r, rfl⟩ : ∃ r, R = r + 2 := ⟨R - 2, by omega⟩
      obtain ⟨z, rfl⟩ : ∃ z, Z = z + 2 := ⟨Z - 2, by omega⟩
      ring_nf; omega

theorem run_le (hR : 2 ≤ R) (hU : 2 ≤ U) (hZ : 2 ≤ Z) {n m Δ T : ℕ} {ε : ℚ} {P : ℕ}
    (hP : paramsBd n m Δ ε ≤ 400 * R ^ 3 * Z ^ 3) (hW : n + m + Δ + 2 ≤ R)
    (hs1 : sizeN n + sizeN Δ + 1 ≤ Z) (hs2 : sizeN Δ + 2 ≤ Z) (hs3 : sizeN m + 2 ≤ Z)
    (hI : insCost n m Δ T (Mpar n m Δ ε) (Jpar n m Δ ε) P ≤ 110000 * R ^ 13 * U ^ 7 * Z ^ 2)
    (hZi : insZ n m Δ (Mpar n m Δ ε) P + 4 * (Δ - 1) + 23 ≤ Z) :
    runCost n m Δ T ε P ≤ 120000 * R ^ 14 * U ^ 7 * Z ^ 3 := by
  unfold runCost
  calc paramsBd n m Δ ε + 30 * (n + m + Δ + 2) ^ 2 + (sizeN n + sizeN Δ + 1) ^ 2 + (sizeN Δ + 2) +
        (m + 1) * (sizeN m + 2) +
        (m * (insCost n m Δ T (Mpar n m Δ ε) (Jpar n m Δ ε) P +
          6 * (insZ n m Δ (Mpar n m Δ ε) P + 4 * (Δ - 1) + 23) ^ 2) + m + 1) +
        m * ((m + 1) * (insZ n m Δ (Mpar n m Δ ε) P + 2 * (Δ - 1) + 11) + 3) ^ 2 ≤
      400 * R ^ 3 * Z ^ 3 + 30 * R ^ 2 + Z ^ 2 + Z + (R + 1) * Z +
        (R * (110000 * R ^ 13 * U ^ 7 * Z ^ 2 + 6 * Z ^ 2) + R + 1) +
        R * ((R + 1) * Z + 3) ^ 2 := by gcongr <;> omega
    _ ≤ 120000 * R ^ 14 * U ^ 7 * Z ^ 3 := by
      have k1 : 400 * R ^ 3 * Z ^ 3 + 30 * R ^ 2 + Z ^ 2 + Z + (R + 1) * Z + (R * (6 * Z ^ 2) + R + 1) +
          R * ((R + 1) * Z + 3) ^ 2 ≤ 1000 * (R ^ 3 * U ^ 0 * Z ^ 3) := by
        obtain ⟨r, rfl⟩ : ∃ r, R = r + 2 := ⟨R - 2, by omega⟩
        obtain ⟨z, rfl⟩ : ∃ z, Z = z + 2 := ⟨Z - 2, by omega⟩
        ring_nf; omega
      have k2 := mono_le (a := 3) (b := 0) (c := 3) (a' := 14) (b' := 7) (c' := 3) (R := R) (U := U)
        (Z := Z) (by omega) (by omega) (by omega) (by omega) (by omega) le_rfl
      have k3 := mono_le (a := 14) (b := 7) (c := 2) (a' := 14) (b' := 7) (c' := 3) (R := R) (U := U)
        (Z := Z) (by omega) (by omega) (by omega) le_rfl le_rfl (by omega)
      have e1 : R * (110000 * R ^ 13 * U ^ 7 * Z ^ 2 + 6 * Z ^ 2) =
          110000 * (R ^ 14 * U ^ 7 * Z ^ 2) + R * (6 * Z ^ 2) := by ring
      have e2 : 120000 * R ^ 14 * U ^ 7 * Z ^ 3 = 120000 * (R ^ 14 * U ^ 7 * Z ^ 3) := by ring
      omega

theorem check_le (hR : 2 ≤ R) {n m Δ : ℕ} (hW : wordW n m Δ ≤ R) : checkCost n m Δ ≤ 100 * R ^ 3 := by
  unfold checkCost
  calc 2 * wordW n m Δ * (30 * wordW n m Δ ^ 2 + 3 * wordW n m Δ + 2) + 4 * wordW n m Δ + 4 ≤
      2 * R * (30 * R ^ 2 + 3 * R + 2) + 4 * R + 4 := by gcongr
    _ ≤ 100 * R ^ 3 := by
      obtain ⟨r, rfl⟩ : ∃ r, R = r + 2 := ⟨R - 2, by omega⟩
      ring_nf; omega

end Layers

/-! ## The budget hypotheses and the composed bound -/

/-- **The budget hypotheses** of one run: every small count is at most `R`, the compression size at
most `U`, every bit-size budget at most `Z` (`D = dartCount`, `c = cRun`, `D0 = (Δ−1)!`,
`nV = n Δ`, `K = Δ − 1`, `M = Mpar`, `J = Jpar`, `P` the common denominator of the `r_f`). -/
structure Budget (n m Δ T : ℕ) (ε : ℚ) (P R U Z : ℕ) : Prop where
  two_R : 2 ≤ R
  two_U : 2 ≤ U
  two_Z : 2 ≤ Z
  -- small counts
  hnV : n * Δ ≤ R
  hD : dartCount n m Δ ≤ R
  hc : cRun n m Δ T ≤ R
  hJ : Jpar n m Δ ε ≤ R
  hK : Δ - 1 ≤ R
  hm : m ≤ R
  hΔ : Δ ≤ R
  hW : n + m + Δ + 2 ≤ R
  hword : wordW n m Δ ≤ R
  -- the compression size
  hM : Mpar n m Δ ε ≤ U
  -- bit-size budgets
  zSp : spliceZ (Mpar n m Δ ε) (fDen (Nat.factorial (Δ - 1)) (Mpar n m Δ ε) P)
    (fNum (dartCount n m Δ) (Mpar n m Δ ε) (Nat.factorial (Δ - 1)) P) (Mpar n m Δ ε)
    (Mpar n m Δ ε) (Nat.factorial (Δ - 1)) (Nat.factorial (Δ - 1)) ≤ Z
  zE : 2 * (n * Δ * Nat.size (Nat.factorial (Δ - 1)) + 1) ≤ Z
  zG : gramSize (Nat.factorial (Δ - 1)) (n * Δ) (n * Δ) (n * Δ) ≤ Z
  zH : herdZ (((Δ - 1) * Mpar n m Δ ε + 2) * (Mpar n m Δ ε + 1)) (Mpar n m Δ ε)
    (sDen (Nat.factorial (Δ - 1)) (Mpar n m Δ ε) P)
    (sNum (dartCount n m Δ) (Mpar n m Δ ε) (Nat.factorial (Δ - 1)) P)
    (Nat.factorial (Δ - 1) ^ (n * Δ)) (n * Δ * (n * Δ * (2 * Nat.factorial (Δ - 1) ^ (n * Δ)))) ≤ Z
  zM : Nat.size (Mpar n m Δ ε) + 4 ≤ Z
  zMix : mixUZ (Mpar n m Δ ε) (Mpar n m Δ ε) (Nat.factorial (Δ - 1)) (Nat.factorial (Δ - 1)) ≤ Z
  zAsm : asmZ (dartCount n m Δ * Mpar n m Δ ε) (Mpar n m Δ ε) (Mpar n m Δ ε)
    (Nat.factorial (Δ - 1)) (Nat.factorial (Δ - 1)) P P ≤ Z
  zTop : mulRZ 1 1 1 P P ≤ Z
  zNV : sizeN (n * Δ) ≤ Z
  zF : Nat.size (fNum (dartCount n m Δ) (Mpar n m Δ ε) (Nat.factorial (Δ - 1)) P) +
      Nat.size (fDen (Nat.factorial (Δ - 1)) (Mpar n m Δ ε) P) + 3 ≤ Z
  zA : 2 * Nat.size (Nat.factorial (Δ - 1)) + ansZ n m Δ (Mpar n m Δ ε) P + 3 ≤ Z
  zIns : insZ n m Δ (Mpar n m Δ ε) P + 4 * (Δ - 1) + 23 ≤ Z
  zPar : sizeN (parBig n m Δ ε) ≤ Z
  zErr : sizeN (errDen n m Δ) + sizeQ ε + 2 ≤ Z
  zK : sizeN (kPar n m Δ ε) + 3 ≤ Z
  zL : Nat.log 2 (kPar n m Δ ε) + 1 ≤ Z
  zs1 : sizeN n + sizeN Δ + 1 ≤ Z
  zs2 : sizeN Δ + 2 ≤ Z
  zs3 : sizeN m + 2 ≤ Z

/-- **The composed bound**: under the budget hypotheses, `isingCost ≤ 130000 R^14 U^7 Z^3`. -/
theorem ising_le {n m Δ T : ℕ} {ε : ℚ} {P R U Z : ℕ} (B : Budget n m Δ T ε P R U Z) :
    isingCost n m Δ T ε P ≤ 130000 * R ^ 14 * U ^ 7 * Z ^ 3 := by
  have hR := B.two_R
  have hU := B.two_U
  have hZ := B.two_Z
  have hI := iter_le hR hU hZ B.hD B.hc B.hM B.hK B.hnV B.hnV B.zSp B.zE B.zG B.zH B.zM
  have hu := u_le (J := Jpar n m Δ ε) hR hU hZ B.hD B.hc B.hJ hI
  have ha := asm_le hR hU hZ B.hD B.hc B.hM B.hnV hu B.zMix B.zAsm
  have hl := level_le hR hU hZ B.hD ha
  have ht := top_le hR hZ B.hD B.hc B.zTop
  have htab := table_le hR hU hZ B.hnV B.zNV hl ht
  have hA : ansZ n m Δ (Mpar n m Δ ε) P ≤ Z := by have := B.zA; omega
  have hmans := mans_le (T := T) hR hU hZ B.hK B.hM B.hnV B.hc B.zF hA
  have hins := ins_le hR hU hZ B.hm B.zNV B.hD B.hc B.zA htab hmans
  have hpar := params_le hR hZ B.zPar B.zErr B.hΔ B.zK B.zL
  have hrun := run_le hR hU hZ hpar B.hW B.zs1 B.zs2 B.zs3 hins B.zIns
  have hch := check_le hR B.hword
  have k := mono_le (a := 3) (b := 0) (c := 0) (a' := 14) (b' := 7) (c' := 3) (R := R) (U := U)
    (Z := Z) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have e1 : 100 * R ^ 3 = 100 * (R ^ 3 * U ^ 0 * Z ^ 0) := by ring
  have e2 : 120000 * R ^ 14 * U ^ 7 * Z ^ 3 = 120000 * (R ^ 14 * U ^ 7 * Z ^ 3) := by ring
  have e3 : 130000 * R ^ 14 * U ^ 7 * Z ^ 3 = 130000 * (R ^ 14 * U ^ 7 * Z ^ 3) := by ring
  unfold isingCost
  omega

end IsingRun

end CriticalCounting.Walks.Cost
