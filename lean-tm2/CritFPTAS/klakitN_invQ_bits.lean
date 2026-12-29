import CritFPTAS.klakitDefsLA

/-!
# klakit node `invQ_bits` (bits of the inverse; statement review P6)

Node file of the klakit v1 parallel plan (`reports/KLA-design.md` §12.5–§12.6, row 10; node-file
convention §12.5): namespace `CritFPTAS.KLA.N`, main theorem `invQ_bits` with the frozen statement
`CritFPTAS.KLA.invQ_bits` (`KLANodes.lean:135`) copied verbatim; no `may_assume` entries, hence no
`H_` hypotheses.  `invQ_bits_proof` is the same statement under the name requested by the prover
task.

Source: K-LDL row "solve/inverse, Bareiss bit bounds", COMPUTABLE-SIMPLIFIED §2: for every matrix
(no definiteness), every entry of `invQ n A` has polynomial size.

## Proof

Column `j` of `invQ n A` is `solveQ n A (unitQ n j)` (`rfl`).  The unit-vector entries are `0` or
`1`, of size `≤ 2` (`sizeQ_zero`, `sizeQ_one`), so with `t := s + 2` both the matrix and the
right-hand side have entries of size `≤ t`.  `solveQ_grid (le_refl n)` (the old
`Walks.Cost.solve_grid`, verbatim) gives one common denominator `0 < D ≤ solDen n t` with every
entry on the grid `OnGrid D (solDen n t)`; `OnGrid.sizeQ_le` and `gsz_mono` bound every entry by
`gsz B B ≤ 3·size B` with `B = solDen n t = minorBound n (2^E)`, `E = t + (n((n+1)t+1)+1)`
(`size_mul_le`).  Then `size_minorBound_le` and `Nat.size_pow` give
`size B ≤ n(size n + E + 1) + 2 ≤ X⁴ + X³ + 3X² + 2X + 2` with `X = n + s + 2` (`size_le_self`,
monotonicity), and `3(X⁴ + X³ + 3X² + 2X + 2) ≤ 27 X⁴ ≤ X⁹` since `X ≥ 2`.  So `C = 9`.  No
definiteness or symmetry of `A` is used.

Reuse (exact names): `CritFPTAS.KLA.{invQ, unitQ, solveQ, solveQ_grid}` (`KLADefs`,
`klakitDefsLA`); `CriticalCounting.Walks.Cost.{solDen, OnGrid, OnGrid.sizeQ_le, gsz, gsz_mono}`
(`Walks/Cost/HCBase.lean`, `HCLevelBase.lean`); `CriticalCounting.Walks.Solve.{minorBound,
size_minorBound_le}` (`Walks/SolveBits.lean`); `CriticalCounting.Ising.Cost.{sizeQ, sizeQ_zero,
sizeQ_one, size_mul_le, size_le_self}` (`Ising/Cost/TimeM.lean`); Mathlib `Nat.size_pow`.
-/

namespace CritFPTAS.KLA.N

open Matrix Finset
open CriticalCounting.Ising.Cost
open CriticalCounting.Walks.Solve (schur qf_cons qf_schur schur_posDef)

/-- The entries of a unit vector have size `≤ 2` (`sizeQ 1 = 2`, `sizeQ 0 = 1`). -/
theorem invQ_bits_unitQ_size (n : ℕ) (j k : Fin n) : sizeQ (unitQ n j k) ≤ 2 := by
  unfold unitQ
  split_ifs <;> simp

/-- A polynomial bound on the bit size of the common-denominator bound `solDen n t` of one
solve, for `n, t ≤ X`: `size (solDen n t) ≤ X⁴ + X³ + 3X² + 2X + 2`. -/
theorem invQ_bits_size_solDen {n t X : ℕ} (hn : n ≤ X) (ht : t ≤ X) :
    Nat.size (CriticalCounting.Walks.Cost.solDen n t) ≤
      X ^ 4 + X ^ 3 + 3 * X ^ 2 + 2 * X + 2 := by
  unfold CriticalCounting.Walks.Cost.solDen
  set E := t + (n * ((n + 1) * t + 1) + 1) with hE
  have h1 := CriticalCounting.Walks.Solve.size_minorBound_le n (2 ^ E)
  rw [Nat.size_pow] at h1
  have h2 : Nat.size n ≤ n := size_le_self n
  have h3 : n * (Nat.size n + (E + 1)) + 2 ≤ n * (n + (E + 1)) + 2 := by gcongr
  have h4 : n * (n + (E + 1)) + 2 ≤
      X * (X + (t + (X * ((X + 1) * X + 1) + 1) + 1)) + 2 := by
    rw [hE]; gcongr
  have h5 : X * (X + (t + (X * ((X + 1) * X + 1) + 1) + 1)) + 2 ≤
      X * (X + (X + (X * ((X + 1) * X + 1) + 1) + 1)) + 2 := by gcongr
  have e : X * (X + (X + (X * ((X + 1) * X + 1) + 1) + 1)) + 2 =
      X ^ 4 + X ^ 3 + 3 * X ^ 2 + 2 * X + 2 := by ring
  omega

/-- `3 (X⁴ + X³ + 3X² + 2X + 2) ≤ X⁹` for `X ≥ 2`. -/
theorem invQ_bits_poly_le {X : ℕ} (hX : 2 ≤ X) :
    3 * (X ^ 4 + X ^ 3 + 3 * X ^ 2 + 2 * X + 2) ≤ X ^ 9 := by
  have hX1 : 1 ≤ X := by omega
  have a1 : X ^ 3 ≤ X ^ 4 := Nat.pow_le_pow_right hX1 (by norm_num)
  have a2 : X ^ 2 ≤ X ^ 4 := Nat.pow_le_pow_right hX1 (by norm_num)
  have a3 : X ≤ X ^ 4 := by
    calc X = X ^ 1 := (pow_one X).symm
      _ ≤ X ^ 4 := Nat.pow_le_pow_right hX1 (by norm_num)
  have a4 : 1 ≤ X ^ 4 := Nat.one_le_pow _ _ (by omega)
  have a5 : 32 ≤ X ^ 5 := by
    calc 32 = 2 ^ 5 := by norm_num
      _ ≤ X ^ 5 := Nat.pow_le_pow_left hX 5
  have e : X ^ 9 = X ^ 5 * X ^ 4 := by ring
  have a6 : 32 * X ^ 4 ≤ X ^ 5 * X ^ 4 := Nat.mul_le_mul_right _ a5
  omega

/-- **[PROVED] (v1, statement review P6) Bits of the inverse** (source: K-LDL row "solve/inverse,
Bareiss bit bounds", COMPUTABLE-SIMPLIFIED §2): for every matrix (no definiteness), every entry of
`invQ n A` has polynomial size.  Statement verbatim from `KLANodes.lean`. -/
theorem invQ_bits :
    ∃ C : ℕ, ∀ (n s : ℕ) (A : Matrix (Fin n) (Fin n) ℚ), (∀ i j, sizeQ (A i j) ≤ s) →
      ∀ i j, sizeQ (invQ n A i j) ≤ (n + s + 2) ^ C := by
  refine ⟨9, fun n s A hA i j => ?_⟩
  have hA' : ∀ i j, sizeQ (A i j) ≤ s + 2 := fun i j => (hA i j).trans (by omega)
  have hy : ∀ k, sizeQ (unitQ n j k) ≤ s + 2 := fun k =>
    (invQ_bits_unitQ_size n j k).trans (by omega)
  obtain ⟨D, hD0, hDle, hgrid⟩ := solveQ_grid (le_refl n) A (unitQ n j) hA' hy
  set B := CriticalCounting.Walks.Cost.solDen n (s + 2) with hB
  have h1 : sizeQ (invQ n A i j) ≤ CriticalCounting.Walks.Cost.gsz D B :=
    CriticalCounting.Walks.Cost.OnGrid.sizeQ_le hD0 (hgrid i)
  have h2 : CriticalCounting.Walks.Cost.gsz D B ≤ CriticalCounting.Walks.Cost.gsz B B :=
    CriticalCounting.Walks.Cost.gsz_mono hDle le_rfl
  have h3 : CriticalCounting.Walks.Cost.gsz B B ≤ 3 * Nat.size B := by
    unfold CriticalCounting.Walks.Cost.gsz
    have := size_mul_le B B
    omega
  have h4 : Nat.size B ≤ (n + s + 2) ^ 4 + (n + s + 2) ^ 3 + 3 * (n + s + 2) ^ 2 +
      2 * (n + s + 2) + 2 :=
    invQ_bits_size_solDen (by omega) (by omega)
  have h5 := invQ_bits_poly_le (X := n + s + 2) (by omega)
  omega

/-- The frozen statement `invQ_bits` under the name requested by the prover task. -/
theorem invQ_bits_proof :
    ∃ C : ℕ, ∀ (n s : ℕ) (A : Matrix (Fin n) (Fin n) ℚ), (∀ i j, sizeQ (A i j) ≤ s) →
      ∀ i j, sizeQ (invQ n A i j) ≤ (n + s + 2) ^ C :=
  invQ_bits

end CritFPTAS.KLA.N
