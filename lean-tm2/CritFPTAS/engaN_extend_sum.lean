import CritFPTAS.engaDefsEng

/-!
# enga node `extend_sum` (Node E-EXT: extension is exact)

Frozen statement: `lean/CritFPTAS/EngANodes.lean`, theorem `CritFPTAS.EngA.extend_sum` (v1);
its type is `P_extend_sum` (`engaDefsEng.lean`). Proved here as `N.extend_sum : P_extend_sum`,
with no assumed node; `N.extend_sum_proof` restates the frozen statement verbatim (binders
included) and is proved by `N.extend_sum`.

Source (contact.md §5.2, Theorem 2 proof step 2): "By consistency at `j` and at `j−1`,
`Σ_{𝓛'_j} m'⟨Φ_j(p'),Λ⟩ = Σ_{𝓛_{j−1}} m Σ_z π(z)Σ_x π(x)F(pzx) = V_{j−1}`. Dropped candidates
contribute zero." And "extension preserves the total mass" (here `≤`).

## Proof

`extend I j c` is `(List.finRange I.L).flatMap f` with `f ℓ` either `[]` (the arrival hits `c.E`,
or the new weight `c.w · wt j c.u ℓ` is `0`) or the singleton candidate
`(next c.u ℓ, ⟨c.E ++ ers c.u ℓ, c.w · wt, c.m / L⟩)`. A list sum over the `flatMap` is the
`Finset` sum over `Fin L` of the per-letter sums (`sum_map_flatMap_finRange`).

* Potential: one step of the backward recursion `exInt I j (r+1)` gives
  `c.m · c.w · (Σ_ℓ (if hit then 0 else wt) · exInt I (j+1) r (next) (E ++ ers)) / L`; pushed
  inside the sum, the letter terms agree case by case (a letter dropped for weight `0` has
  `c.m · (c.w · wt) · … / L = 0`).
* Mass: each letter contributes `0` or `c.m / L ≥ 0`, so the sum is `≤ L · (c.m / L) = c.m`.
* Bounds: `|c.w · wt| = |c.w| · |wt| ≤ 1` (`WtBd`), and `c.m / L ≥ 0`.

## Reuse

Core/Mathlib only: `List.map_flatMap`, `List.flatMap_def`, `List.sum_flatten`, `List.map_map`,
`Fin.sum_univ_def`, `List.mem_flatMap`, `Finset.sum_div`, `Finset.mul_sum`, `Finset.sum_congr`,
`Finset.sum_le_sum`, `Finset.sum_const`, `Finset.card_univ`, `Fintype.card_fin`, `nsmul_eq_mul`,
`abs_mul`, `mul_le_mul`, `div_nonneg`. Negative search: no `List.sum_flatMap` in this toolchain
(core `List.sum_flatten` used instead); no `extend`/`exInt` lemma exists elsewhere in the project.
-/

namespace CritFPTAS.EngA.N

open CritFPTAS.EngA

/-- A list sum over `(List.finRange n).flatMap f` is the `Finset` sum of the per-letter sums. -/
private theorem sum_map_flatMap_finRange {α β : Type} [AddCommMonoid β] {n : ℕ}
    (f : Fin n → List α) (g : α → β) :
    (((List.finRange n).flatMap f).map g).sum = ∑ ℓ : Fin n, ((f ℓ).map g).sum := by
  rw [List.map_flatMap, List.flatMap_def, List.sum_flatten, List.map_map, Fin.sum_univ_def]
  rfl

/-- **Node E-EXT.** -/
theorem extend_sum : P_extend_sum := by
  intro U X _ _ I hI j r c hc hL
  have hL0 : (I.L : ℚ) ≠ 0 := by exact_mod_cast hL.ne'
  refine ⟨?_, ?_, ?_⟩
  · -- the potential identity
    unfold extend
    rw [sum_map_flatMap_finRange]
    simp only [exInt]
    rw [Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    by_cases hh : hit (I.arr c.u ℓ) c.E = true
    · simp [hh]
    · by_cases hz : c.w * I.wt j c.u ℓ = 0
      · simp only [hh, hz, if_true, if_false, Bool.false_eq_true, List.map_nil, List.sum_nil]
        have : c.m * c.w * (I.wt j c.u ℓ * exInt I (j + 1) r (I.next c.u ℓ) (c.E ++ I.ers c.u ℓ) /
            (I.L : ℚ)) = c.m * (c.w * I.wt j c.u ℓ) *
              exInt I (j + 1) r (I.next c.u ℓ) (c.E ++ I.ers c.u ℓ) / I.L := by ring
        rw [this, hz]; simp
      · simp only [hh, hz, if_false, Bool.false_eq_true, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, add_zero]
        ring
  · -- the mass
    unfold extend
    rw [sum_map_flatMap_finRange]
    have hm : 0 ≤ c.m / (I.L : ℚ) := div_nonneg hc.2 (Nat.cast_nonneg _)
    calc _ ≤ ∑ _ℓ : Fin I.L, c.m / (I.L : ℚ) := by
          refine Finset.sum_le_sum fun ℓ _ => ?_
          split_ifs <;> simp [hm]
      _ = c.m := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp
  · -- the bounds
    intro p hp
    unfold extend at hp
    obtain ⟨ℓ, -, hpℓ⟩ := List.mem_flatMap.1 hp
    split_ifs at hpℓ with h1 h2
    · simp at hpℓ
    · simp at hpℓ
    · rw [List.mem_singleton] at hpℓ
      subst hpℓ
      refine ⟨?_, div_nonneg hc.2 (Nat.cast_nonneg _)⟩
      show |c.w * I.wt j c.u ℓ| ≤ 1
      rw [abs_mul]
      calc |c.w| * |I.wt j c.u ℓ| ≤ 1 * 1 :=
            mul_le_mul hc.1 (hI.1 j c.u ℓ) (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1

/-- The frozen statement of `extend_sum` (`EngANodes.lean`), verbatim. -/
theorem extend_sum_proof {U X : Type} [DecidableEq U] [DecidableEq X] (I : Inst U X) (hI : WtBd I)
    (j r : ℕ) (c : Rec U X) (hc : |c.w| ≤ 1 ∧ 0 ≤ c.m) (hL : 0 < I.L) :
    ((extend I j c).map fun p => p.2.m * p.2.w * exInt I (j + 1) r p.1 p.2.E).sum =
      c.m * c.w * exInt I j (r + 1) c.u c.E ∧
    ((extend I j c).map fun p => p.2.m).sum ≤ c.m ∧
    ∀ p ∈ extend I j c, |p.2.w| ≤ 1 ∧ 0 ≤ p.2.m :=
  extend_sum I hI j r c hc hL

end CritFPTAS.EngA.N
