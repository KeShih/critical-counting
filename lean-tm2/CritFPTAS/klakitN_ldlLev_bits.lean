import CritFPTAS.klakitDefsLA

/-!
# klakit node `ldlLev_bits` (LEV: level entries of `ldlQ` have polynomial size)

Frozen statement: `KLANodes.lean:65` (`CritFPTAS.KLA.ldlLev_bits`, v1 sub-node LEV of
`ldlInv_bits`); design report `formalization/reports/KLA-design.md` §12.5–§12.6 and the prover log
in §12.10.  `may_assume`: none.

Source: "`ldlQ_bits` (Bareiss)", COMPUTABLE-SIMPLIFIED §3 Step 2; old `Walks/SolveBits.lean`: "an
entry of a level with `q` earlier pivots is (minor of size `q+1`)/(minor of size `q`)".

## Proof (a reuse node)

The recursion levels of `ldlQ` are recursion levels of the old exact solver `Walks.Solve.solve`:
on `S 0 0 = 0` both pass to `S.submatrix Fin.succ Fin.succ`, on a nonzero pivot both pass to
`schur S` (the same `Walks.Solve.schur`).  The old invariant `Walks.Solve.ElimInv P Q n A y`
records `P` for every entry of every level, so

1. `ldlLev_bits_of_elimInv`: `ElimInv P Q n A y → (∀ x, P x → sizeQ x ≤ σ) → LDLLev σ n A`
   (induction generalising `y`; `0 < S 0 0` gives `S 0 0 ≠ 0`);
2. the old Bareiss bound `Walks.Solve.elimInv_size` at the right-hand side `y = 0`, cleared by the
   product of all denominators (`scaled_denProd`, `denProd_pos`), gives `ElimInv` with the bound
   `solveSize n (2^(s+1)·L) L`, `L = denProd (aug S 0)` (the entry `0` of the right-hand side has
   `sizeQ 0 = 1 ≤ s + 1`, `Walks.Cost.aug_size_le`);
3. `solveSize_le`, `size_denProd_le`, `size_mul_le`, `Nat.size_pow` bound it by the old
   `Walks.Cost.solSig n (s+1)` (the same computation as `Walks.Solve.solveM_time_input`), and
   `solSig_mono`, `size_le_self` bound that by `63 X⁴ ≤ X¹⁰`, `X = n + s + 2`;
4. `LDLLev.mono`.
-/

namespace CritFPTAS.KLA.N

open Matrix Finset
open CriticalCounting.Ising.Cost
open CriticalCounting.Walks.Solve (schur qf_cons qf_schur schur_posDef)

/-- **[PROVED]** The levels of `ldlQ` are levels of the old `solve`: the old elimination
invariant (any right-hand side) bounds every entry of every `ldlQ` level. -/
private theorem ldlLev_bits_of_elimInv {P Q : ℚ → Prop} {σ : ℕ} (hP : ∀ x, P x → sizeQ x ≤ σ) :
    ∀ {n : ℕ} {A : Matrix (Fin n) (Fin n) ℚ} {y : Fin n → ℚ},
      CriticalCounting.Walks.Solve.ElimInv P Q n A y → LDLLev σ n A
  | 0, _, _, _ => trivial
  | _ + 1, _, _, ⟨h1, _, _, h4, h5⟩ =>
    ⟨fun i j => hP _ (h1 i j), fun hz => ldlLev_bits_of_elimInv hP (h4 hz),
      fun hp => ldlLev_bits_of_elimInv hP (h5 (ne_of_gt hp)).2⟩

/-- **[PROVED]** The old bound `solSig N t` (the size bound of one exact solve with entries of size
`≤ t`) is at most `(N + t + 1)^10`. -/
private theorem ldlLev_bits_solSig_le (n s : ℕ) :
    CriticalCounting.Walks.Cost.solSig n (s + 1) ≤ (n + s + 2) ^ 10 := by
  set X := n + s + 2 with hXdef
  have hX2 : 2 ≤ X := by omega
  have hX1 : 1 ≤ X := by omega
  have hmono : CriticalCounting.Walks.Cost.solSig n (s + 1) ≤
      CriticalCounting.Walks.Cost.solSig X X :=
    CriticalCounting.Walks.Cost.solSig_mono (by omega) (by omega)
  have hsz : Nat.size X ≤ X := size_le_self X
  have hpoly : CriticalCounting.Walks.Cost.solSig X X ≤
      6 * X ^ 4 + 8 * X ^ 3 + 20 * X ^ 2 + 15 * X + 14 := by
    unfold CriticalCounting.Walks.Cost.solSig
    have e : 6 * X * (X + ((X * ((X + 1) * X + 1) + 1) + X + 1)) + X
        + 2 * (X * ((X + 1) * X + 1) + 1) + 12 =
        6 * X ^ 4 + 8 * X ^ 3 + 20 * X ^ 2 + 15 * X + 14 := by ring
    have m : 6 * X * (Nat.size X + ((X * ((X + 1) * X + 1) + 1) + X + 1)) ≤
        6 * X * (X + ((X * ((X + 1) * X + 1) + 1) + X + 1)) :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  have p1 : 1 ≤ X ^ 4 := Nat.one_le_pow _ _ (by omega)
  have p2 : X ≤ X ^ 4 := by
    calc X = X ^ 1 := (pow_one X).symm
      _ ≤ X ^ 4 := Nat.pow_le_pow_right hX1 (by norm_num)
  have p3 : X ^ 2 ≤ X ^ 4 := Nat.pow_le_pow_right hX1 (by norm_num)
  have p4 : X ^ 3 ≤ X ^ 4 := Nat.pow_le_pow_right hX1 (by norm_num)
  have p6 : 64 ≤ X ^ 6 := by
    calc 64 = 2 ^ 6 := by norm_num
      _ ≤ X ^ 6 := Nat.pow_le_pow_left hX2 6
  have h10 : X ^ 10 = X ^ 6 * X ^ 4 := by rw [← pow_add]
  have hm : 64 * X ^ 4 ≤ X ^ 6 * X ^ 4 := Nat.mul_le_mul_right _ p6
  omega

/-- **[PROVED] (v1, sub-node LEV of `ldlInv_bits`) Level entries** (source: "`ldlQ_bits`
(Bareiss)", COMPUTABLE-SIMPLIFIED §3 Step 2; old `Walks/SolveBits.lean`: "an entry of a level
with `q` earlier pivots is (minor of size `q+1`)/(minor of size `q`)"): every entry of every
recursion level of `ldlQ` (`LDLLev`) has polynomial size.  Frozen statement `KLANodes.lean:65`,
verbatim. -/
theorem ldlLev_bits_proof :
    ∃ C : ℕ, ∀ (n s : ℕ) (S : Matrix (Fin n) (Fin n) ℚ), (∀ i j, sizeQ (S i j) ≤ s) →
      LDLLev ((n + s + 2) ^ C) n S := by
  refine ⟨10, fun n s S hs => ?_⟩
  -- the augmented matrix `[S | 0]` has entries of size `≤ s + 1`
  have hs' : ∀ i c, sizeQ (CriticalCounting.Walks.Solve.aug S (0 : Fin n → ℚ) i c) ≤ s + 1 :=
    CriticalCounting.Walks.Cost.aug_size_le (fun i j => (hs i j).trans (Nat.le_succ s))
      (fun i => by simp)
  set L := CriticalCounting.Walks.Solve.denProd (CriticalCounting.Walks.Solve.aug S
    (0 : Fin n → ℚ)) with hLdef
  have hL : 0 < L := CriticalCounting.Walks.Solve.denProd_pos _
  have hsc := CriticalCounting.Walks.Solve.scaled_denProd
    (CriticalCounting.Walks.Solve.aug S (0 : Fin n → ℚ)) hs'
  have hB : 1 ≤ 2 ^ (s + 1) * L :=
    Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by positivity) hL.ne')
  have hE := CriticalCounting.Walks.Solve.elimInv_size S 0 hsc hB hL
  -- the old size bound is at most `solSig n (s + 1)` (as in `solveM_time_input`)
  have hSL : Nat.size L ≤ n * ((n + 1) * (s + 1) + 1) + 1 := by
    have := CriticalCounting.Walks.Solve.size_denProd_le
      (CriticalCounting.Walks.Solve.aug S (0 : Fin n → ℚ)) hs'
    simpa [Fintype.card_option, Fintype.card_fin] using this
  have hSB : Nat.size (2 ^ (s + 1) * L) ≤ (n * ((n + 1) * (s + 1) + 1) + 1) + (s + 1) + 1 := by
    have := size_mul_le (2 ^ (s + 1)) L
    rw [Nat.size_pow] at this
    omega
  have hsolve : CriticalCounting.Walks.Solve.solveSize n (2 ^ (s + 1) * L) L ≤
      CriticalCounting.Walks.Cost.solSig n (s + 1) := by
    refine (CriticalCounting.Walks.Solve.solveSize_le n _ L).trans ?_
    unfold CriticalCounting.Walks.Cost.solSig
    have := Nat.mul_le_mul_left (6 * n) (Nat.add_le_add_left hSB (Nat.size n))
    omega
  have hσ : CriticalCounting.Walks.Solve.solveSize n (2 ^ (s + 1) * L) L ≤ (n + s + 2) ^ 10 :=
    hsolve.trans (ldlLev_bits_solSig_le n s)
  exact ldlLev_bits_of_elimInv (fun x hx => hx.trans hσ) hE

/-- **[PROVED]** The node under its own name (node-file convention, report §12.5): the frozen
statement `KLANodes.lean:65` verbatim. -/
theorem ldlLev_bits :
    ∃ C : ℕ, ∀ (n s : ℕ) (S : Matrix (Fin n) (Fin n) ℚ), (∀ i j, sizeQ (S i j) ≤ s) →
      LDLLev ((n + s + 2) ^ C) n S :=
  ldlLev_bits_proof

end CritFPTAS.KLA.N
