import CritFPTAS.LOPercLemmas

/-!
# loperc node S2a `stepQ_bits` (one relaxation step stays on the grid)

Frozen statement: `LOPercNodes.lean:399` (`CritFPTAS.LOPerc.stepQ_bits`, v1 sub-node of S2 / M2c,
statement review 2026-12-23); design report `formalization/reports/LOPERC-design.md` §4, §12.
`may_assume`: none.

Source: COMPUTABLE-SIMPLIFIED §1.2 status, "iterates are grid-rounded with norm `≤ R + Kρ`"; the
frozen docstring: "an entry of `stepQ` moves by at most `3` (`|κ a| ≤ √2ρ` by `sqrtLoRel_bracket`,
rounding `≤ 1/Ng` by `shrinkRound_err`) and has the form `z/Ng`, hence size polynomial in
`Nat.size Ng` and the magnitude".

## Proof

* `stepQ o t ρ Ng H a j x y = ⌊(1 − 0)·(H_jxy + κ a_jxy)·Ng⌋ / Ng` with `κ = ρ/s`,
  `s = sqrtLoRel(nrm2 a, 1/2)` (definitional unfolding of `stepQ`, `shrinkRound`).
* **Step bound** (`stepB_entry_sq_le`, `stepB_kappa_abs_le`): `a_jxy² ≤ nrm2 a` (one term of a sum of squares,
  `Finset.single_le_sum` three times) and `nrm2 a / 2 ≤ s²` (`sqrtLoRel_bracket` with `τ = 1/2`),
  so `(κ a_jxy)² = ρ² a_jxy² / s² ≤ 2ρ² ≤ 2 ≤ 2²`, hence `|κ a_jxy| ≤ 2` (`abs_le_of_sq_le_sq`).
  (The frozen docstring's `√2ρ ≤ 3/2` is sharper; `2` suffices for the stated `+ 3`.)
* **Magnitude** (`stepB_abs_le`): `shrinkRound_err` with `γ = 0` gives `|entry − y| ≤ 1/Ng ≤ 1`, `y = H + κa`; so
  `|entry| ≤ |H| + 2 + 1`.
* **Bits** (`stepB_sizeQ_le`): `entry · Ng = z := ⌊(1−0)·y·Ng⌋ ∈ ℤ`, and
  `|z| = |entry|·Ng ≤ (⌈|H|⌉₊ + 3)·Ng`; `sizeQ_le_of_clear` gives
  `sizeQ entry ≤ size|z| + size Ng ≤ size(⌈|H|⌉₊ + 3) + 2·size Ng
  ≤ size⌈|H|⌉₊ + 3 + 2·size Ng ≤ (size Ng + size⌈|H|⌉₊ + 2)²` (`size_mul_le`, `size_add_le`).
  Hence `C = 2`.

Reused: `CritFPTAS.KLA.sqrtLoRel_bracket`, `CritFPTAS.KLA.shrinkRound_err` (klakitDefsLA, proved);
`CriticalCounting.Ising.Cost.sizeQ_le_of_clear`, `size_mul_le`, `size_add_le`, `size_mono`
(previous project, `Ising/Cost/TimeM.lean`); Mathlib `Finset.single_le_sum`, `abs_le_of_sq_le_sq`,
`Int.natCast_natAbs`, `Nat.le_ceil`.  The `natAbs` cast pattern is adapted from
`CritFPTAS.sizeQ_grid_le` (`LinOracleTDil.lean`), which needs `|z| ≤ N` and so does not apply
directly.

Helpers carry the prefix `stepB_` (no clash with the other node files of namespace
`CritFPTAS.LOPerc.N`).  No hypothesis beyond the frozen statement; no source input.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.LOPerc.N

open Matrix
open CritFPTAS.KLA
open CritFPTAS.LOPerc
open CriticalCounting.Ising.Cost

variable {V : Type} [DecidableEq V] {d : ℕ}

/-- **[PROVED] One squared entry is at most the squared Frobenius norm.** -/
theorem stepB_entry_sq_le (o : ObjRepT V d) (t : ℕ) (a : Pt o t) (j : Fin t)
    (x y : Fin (nH o)) : a j x y * a j x y ≤ nrm2 o t a := by
  unfold nrm2
  have h1 : a j x y * a j x y ≤ ∑ y', a j x y' * a j x y' :=
    Finset.single_le_sum (f := fun y' => a j x y' * a j x y')
      (fun i _ => mul_self_nonneg _) (Finset.mem_univ y)
  have h2 : ∑ y', a j x y' * a j x y' ≤ ∑ x', ∑ y', a j x' y' * a j x' y' :=
    Finset.single_le_sum (f := fun x' => ∑ y', a j x' y' * a j x' y')
      (fun i _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _) (Finset.mem_univ x)
  have h3 : ∑ x', ∑ y', a j x' y' * a j x' y' ≤ ∑ j', ∑ x', ∑ y', a j' x' y' * a j' x' y' :=
    Finset.single_le_sum (f := fun j' => ∑ x', ∑ y', a j' x' y' * a j' x' y')
      (fun i _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
      (Finset.mem_univ j)
  linarith

/-- **[PROVED] The step increment is at most `2` per entry**: with `s = sqrtLoRel(nrm2 a, 1/2)`,
`|(ρ/s)·a_jxy| ≤ 2` for `0 < ρ ≤ 1` and `nrm2 a > 0`. -/
theorem stepB_kappa_abs_le (o : ObjRepT V d) (t : ℕ) (ρ : ℚ) (a : Pt o t) (hρ : 0 < ρ)
    (hρ1 : ρ ≤ 1) (hn : 0 < nrm2 o t a) (j : Fin t) (x y : Fin (nH o)) :
    |ρ / sqrtLoRel (nrm2 o t a) (1 / 2) * a j x y| ≤ 2 := by
  set n := nrm2 o t a with hndef
  set s := sqrtLoRel n (1 / 2) with hsdef
  obtain ⟨hlo, -⟩ := sqrtLoRel_bracket (x := n) (τ := 1 / 2) hn (by norm_num) (by norm_num)
  have hs2 : 0 < s ^ 2 := by nlinarith
  have hs : s ≠ 0 := by
    intro h; rw [h] at hs2; norm_num at hs2
  have ha := stepB_entry_sq_le o t a j x y
  have hsq : (ρ / s * a j x y) ^ 2 ≤ 2 ^ 2 := by
    rw [div_mul_eq_mul_div, div_pow, div_le_iff₀ hs2]
    have hρ2 : ρ ^ 2 ≤ 1 := by nlinarith
    have : (ρ * a j x y) ^ 2 = ρ ^ 2 * (a j x y * a j x y) := by ring
    rw [this]
    have h0 : 0 ≤ a j x y * a j x y := mul_self_nonneg _
    nlinarith
  exact abs_le_of_sq_le_sq hsq (by norm_num)

/-- **[PROVED] The entry of `stepQ` in closed form**: `⌊(1−0)·(H + κ a)·Ng⌋ / Ng`. -/
theorem stepB_apply (o : ObjRepT V d) (t : ℕ) (ρ : ℚ) (Ng : ℕ) (H a : Pt o t) (j : Fin t)
    (x y : Fin (nH o)) :
    stepQ o t ρ Ng H a j x y =
      ((⌊(1 - 0) * (H j x y + ρ / sqrtLoRel (nrm2 o t a) (1 / 2) * a j x y) * Ng⌋ : ℤ) : ℚ)
        / (Ng : ℚ) := rfl

/-- **[PROVED] Magnitude of one step entry**: `|stepQ … j x y| ≤ |H_jxy| + 3`. -/
theorem stepB_abs_le (o : ObjRepT V d) (t : ℕ) (ρ : ℚ) (Ng : ℕ) (H a : Pt o t) (hρ : 0 < ρ)
    (hρ1 : ρ ≤ 1) (hNg : 1 ≤ Ng) (hn : 0 < nrm2 o t a) (j : Fin t) (x y : Fin (nH o)) :
    |stepQ o t ρ Ng H a j x y| ≤ |H j x y| + 3 := by
  set κa := ρ / sqrtLoRel (nrm2 o t a) (1 / 2) * a j x y with hκa
  have hk : |κa| ≤ 2 := stepB_kappa_abs_le o t ρ a hρ hρ1 hn j x y
  have herr := shrinkRound_err (0 : ℚ) hNg (fun x' y' => H j x' y' + ρ /
    sqrtLoRel (nrm2 o t a) (1 / 2) * a j x' y') x y
  have hNg' : (1 : ℚ) ≤ Ng := by exact_mod_cast hNg
  have h1N : (1 : ℚ) / Ng ≤ 1 := by
    rw [div_le_one (by linarith)]; exact hNg'
  have hst : stepQ o t ρ Ng H a j x y =
      shrinkRound 0 Ng (fun x' y' => H j x' y' + ρ / sqrtLoRel (nrm2 o t a) (1 / 2) * a j x' y')
        x y := rfl
  rw [hst]
  set e := shrinkRound 0 Ng (fun x' y' => H j x' y' + ρ / sqrtLoRel (nrm2 o t a) (1 / 2) *
    a j x' y') x y with he
  have herr' : |e - (H j x y + κa)| ≤ 1 := by
    have : (1 - (0 : ℚ)) * (H j x y + κa) = H j x y + κa := by ring
    rw [← this]; exact herr.trans h1N
  calc |e| = |(e - (H j x y + κa)) + H j x y + κa| := by ring_nf
    _ ≤ |e - (H j x y + κa)| + |H j x y| + |κa| := abs_add_three _ _ _
    _ ≤ 1 + |H j x y| + 2 := by gcongr
    _ = |H j x y| + 3 := by ring

/-- **[PROVED] Bits of a grid point of bounded magnitude**: if `q·Ng = z ∈ ℤ` and `|q| ≤ |h| + 3`,
then `sizeQ q ≤ (size Ng + size ⌈|h|⌉₊ + 2)²`. -/
theorem stepB_sizeQ_le {q h : ℚ} {Ng : ℕ} (hNg : 1 ≤ Ng) {z : ℤ} (hz : q * Ng = z)
    (hq : |q| ≤ |h| + 3) :
    sizeQ q ≤ (Nat.size Ng + Nat.size ⌈|h|⌉₊ + 2) ^ 2 := by
  have hc := sizeQ_le_of_clear (by omega : 0 < Ng) hz
  set c := ⌈|h|⌉₊ with hcdef
  have hNg0 : (0 : ℚ) ≤ Ng := by positivity
  have hzabs : z.natAbs ≤ (c + 3) * Ng := by
    have hzq : |(z : ℚ)| ≤ ((c : ℚ) + 3) * Ng := by
      rw [← hz, abs_mul, abs_of_nonneg hNg0]
      have hcle : |h| ≤ (c : ℚ) := Nat.le_ceil _
      gcongr
      linarith
    have : ((z.natAbs : ℤ) : ℚ) ≤ (((c + 3) * Ng : ℕ) : ℚ) := by
      rw [Int.natCast_natAbs]; push_cast; exact hzq
    exact_mod_cast this
  have h1 := size_mono hzabs
  have h2 := size_mul_le (c + 3) Ng
  have h3 := size_add_le c 3
  have h4 : Nat.size 3 = 2 := by decide
  have hsum : sizeQ q ≤ 2 * Nat.size Ng + Nat.size c + 3 := by omega
  refine hsum.trans ?_
  nlinarith [Nat.zero_le (Nat.size Ng), Nat.zero_le (Nat.size c)]

/-- **[PROVED] S2a. One relaxation step stays on the grid** (frozen statement
`CritFPTAS.LOPerc.stepQ_bits`, `LOPercNodes.lean:399`, verbatim; COMPUTABLE-SIMPLIFIED §1.2 status:
"iterates are grid-rounded with norm `≤ R + Kρ`").  `C = 2`. -/
theorem stepQ_bits_proof :
    ∃ C : ℕ, ∀ (V : Type) [DecidableEq V] (o : ObjRepT V d) (t : ℕ) (ρ : ℚ) (Ng : ℕ)
      (H a : Pt o t), 0 < ρ → ρ ≤ 1 → 1 ≤ Ng → 0 < nrm2 o t a → ∀ j x y,
        |stepQ o t ρ Ng H a j x y| ≤ |H j x y| + 3 ∧
          sizeQ (stepQ o t ρ Ng H a j x y) ≤ (Nat.size Ng + Nat.size ⌈|H j x y|⌉₊ + 2) ^ C := by
  refine ⟨2, fun V _ o t ρ Ng H a hρ hρ1 hNg hn j x y => ?_⟩
  have habs := stepB_abs_le o t ρ Ng H a hρ hρ1 hNg hn j x y
  refine ⟨habs, ?_⟩
  have hNg' : (Ng : ℚ) ≠ 0 := by exact_mod_cast (by omega : Ng ≠ 0)
  have hz : stepQ o t ρ Ng H a j x y * Ng =
      ((⌊(1 - 0) * (H j x y + ρ / sqrtLoRel (nrm2 o t a) (1 / 2) * a j x y) * Ng⌋ : ℤ) : ℚ) := by
    rw [stepB_apply, div_mul_cancel₀ _ hNg']
  exact stepB_sizeQ_le hNg hz habs

end CritFPTAS.LOPerc.N
