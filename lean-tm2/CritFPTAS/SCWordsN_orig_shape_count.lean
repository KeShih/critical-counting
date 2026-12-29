import CritFPTAS.SCWordsDefs

/-!
# SC-WORDS node proof: ORIG-SHAPE-COUNT (`orig_shape_count`)

Frozen statement: `CritFPTAS/SCWordsNodes.lean:122` (`CritFPTAS.SC.Words.orig_shape_count`).
Source: `proof/pivots.md:131`.
Reused: `CritFPTAS.SC.Words.origShapes` (`SCWordsDefs`), Mathlib `Finset.card_biUnion_le`,
`Finset.card_image_le`, `Finset.card_product`, `Set.ncard_le_ncard`, `Set.ncard_coe_finset`,
`Nat.lt_two_pow_self`.
-/

namespace CritFPTAS.SC.Words

section OrigShapeCount

private def headFin (d c₁ j : ℕ) : Finset (ℕ × Bool × ℕ × Option (Fin (d - 1))) :=
  (Finset.range (c₁ * j)) ×ˢ
    ((Finset.univ : Finset Bool) ×ˢ
      (({j} : Finset ℕ) ×ˢ (Finset.univ : Finset (Option (Fin (d - 1))))))

private theorem headFin_card (d c₁ j : ℕ) :
    (headFin d c₁ j).card = 2 * ((d - 1) + 1) * c₁ * j := by
  unfold headFin
  simp only [Finset.card_product, Finset.card_range, Finset.card_univ, Fintype.card_bool,
    Finset.card_singleton, Fintype.card_option, Fintype.card_fin]
  ring

private theorem mem_headFin {d c₁ j : ℕ} {x : ℕ × Bool × ℕ × Option (Fin (d - 1))}
    (h1 : x.1 + 1 ≤ c₁ * j) (h2 : x.2.2.1 = j) : x ∈ headFin d c₁ j := by
  rcases x with ⟨s, b, deg, opt⟩
  simp only [headFin, Finset.mem_product, Finset.mem_range, Finset.mem_univ,
    Finset.mem_singleton, true_and, and_true]
  exact ⟨by omega, h2⟩

private def origShapesFin (d c₁ : ℕ) :
    ℕ → Finset (List (ℕ × Bool × ℕ × Option (Fin (d - 1))))
  | 0 => {[]}
  | k + 1 =>
    (Finset.range (k + 1)).biUnion fun i =>
      (headFin d c₁ (i + 1) ×ˢ origShapesFin d c₁ (k - i)).image fun p => p.1 :: p.2

private theorem origShapes_subset_fin (d c₁ : ℕ) :
    ∀ k : ℕ, origShapes d c₁ k ⊆ ↑(origShapesFin d c₁ k) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro L hL
    rcases hL with ⟨hsum, hmem⟩
    cases k with
    | zero =>
      cases L with
      | nil => simp [origShapesFin]
      | cons x t =>
        have hx := (hmem x List.mem_cons_self).1
        simp only [List.map_cons, List.sum_cons] at hsum
        omega
    | succ k =>
      cases L with
      | nil => simp at hsum
      | cons x t =>
        have hx := hmem x List.mem_cons_self
        simp only [List.map_cons, List.sum_cons] at hsum
        set i := x.2.2.1 - 1
        have hi_eq : i + 1 = x.2.2.1 := by omega
        have hi_lt : i < k + 1 := by omega
        have htsum : (t.map fun y => y.2.2.1).sum = k - i := by omega
        have ht_in : t ∈ origShapes d c₁ (k - i) :=
          ⟨htsum, fun y hy => hmem y (List.mem_cons_of_mem _ hy)⟩
        have ht_fin : t ∈ origShapesFin d c₁ (k - i) := ih (k - i) (by omega) ht_in
        have hx_fin : x ∈ headFin d c₁ (i + 1) :=
          mem_headFin (hi_eq ▸ hx.2) hi_eq.symm
        simp only [Finset.mem_coe, origShapesFin, Finset.mem_biUnion, Finset.mem_range,
          Finset.mem_image, Finset.mem_product]
        exact ⟨i, hi_lt, (x, t), ⟨hx_fin, ht_fin⟩, rfl⟩

private theorem geom_sum_two_add (M : ℕ) :
    ∀ k : ℕ, 2 ^ k + M * ∑ i ∈ Finset.range k, 2 ^ i * (M + 2) ^ (k - 1 - i) = (M + 2) ^ k
  | 0 => by simp
  | k + 1 => by
    have ih := geom_sum_two_add M k
    have hsum : ∑ i ∈ Finset.range (k + 1), 2 ^ i * (M + 2) ^ (k - i) =
        (M + 2) * (∑ i ∈ Finset.range k, 2 ^ i * (M + 2) ^ (k - 1 - i)) + 2 ^ k := by
      rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      have hik : i < k := Finset.mem_range.mp hi
      have hexp : k - i = k - 1 - i + 1 := by omega
      rw [hexp, pow_succ]
      ring
    simp only [Nat.add_sub_cancel]
    rw [hsum]
    calc 2 ^ (k + 1) + M * ((M + 2) * (∑ i ∈ Finset.range k, 2 ^ i * (M + 2) ^ (k - 1 - i)) + 2 ^ k)
        = (M + 2) * (2 ^ k + M * ∑ i ∈ Finset.range k, 2 ^ i * (M + 2) ^ (k - 1 - i)) := by ring
      _ = (M + 2) * (M + 2) ^ k := by rw [ih]
      _ = (M + 2) ^ (k + 1) := by ring

private theorem origShapesFin_card_le (d c₁ : ℕ) :
    ∀ k : ℕ, (origShapesFin d c₁ k).card ≤ (2 * ((d - 1) + 1) * c₁ + 2) ^ k := by
  set M := 2 * ((d - 1) + 1) * c₁
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => simp [origShapesFin]
    | succ k =>
      have hgeom : M * ∑ i ∈ Finset.range (k + 1), 2 ^ i * (M + 2) ^ (k - i) ≤ (M + 2) ^ (k + 1) := by
        have h := geom_sum_two_add M (k + 1)
        simp only [Nat.add_sub_cancel] at h
        exact le_trans (Nat.le_add_left _ _) h.le
      calc (origShapesFin d c₁ (k + 1)).card
          ≤ ∑ i ∈ Finset.range (k + 1),
              ((headFin d c₁ (i + 1) ×ˢ origShapesFin d c₁ (k - i)).image
                fun p => p.1 :: p.2).card := by
            rw [origShapesFin]
            exact Finset.card_biUnion_le
        _ ≤ ∑ i ∈ Finset.range (k + 1),
              (headFin d c₁ (i + 1) ×ˢ origShapesFin d c₁ (k - i)).card :=
            Finset.sum_le_sum fun _ _ => Finset.card_image_le
        _ = ∑ i ∈ Finset.range (k + 1),
              (M * (i + 1)) * (origShapesFin d c₁ (k - i)).card := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.card_product, headFin_card]
        _ ≤ ∑ i ∈ Finset.range (k + 1), M * (2 ^ i * (M + 2) ^ (k - i)) := by
            refine Finset.sum_le_sum fun i _ => ?_
            have h1 : i + 1 ≤ 2 ^ i := Nat.lt_two_pow_self
            have h2 : (origShapesFin d c₁ (k - i)).card ≤ (M + 2) ^ (k - i) :=
              ih (k - i) (by omega)
            calc M * (i + 1) * (origShapesFin d c₁ (k - i)).card
                ≤ M * 2 ^ i * (M + 2) ^ (k - i) := by gcongr
              _ = M * (2 ^ i * (M + 2) ^ (k - i)) := by rw [mul_assoc]
        _ = M * ∑ i ∈ Finset.range (k + 1), 2 ^ i * (M + 2) ^ (k - i) := by
            rw [Finset.mul_sum]
        _ ≤ (M + 2) ^ (k + 1) := hgeom

end OrigShapeCount

/-- **ORIG-SHAPE-COUNT** (`SCWordsNodes.lean:122`, `proof/pivots.md:131`): original-shape lists of
total degree `k` are finite and number at most `Cs^k`. -/
theorem orig_shape_count_proof (d c₁ : ℕ) :
    ∃ Cs : ℕ, 1 ≤ Cs ∧ ∀ k : ℕ,
      (origShapes d c₁ k).Finite ∧ (origShapes d c₁ k).ncard ≤ Cs ^ k := by
  refine ⟨2 * ((d - 1) + 1) * c₁ + 2, by omega, fun k => ?_⟩
  have hsub := origShapes_subset_fin d c₁ k
  refine ⟨(origShapesFin d c₁ k).finite_toSet.subset hsub, ?_⟩
  calc (origShapes d c₁ k).ncard
      ≤ (↑(origShapesFin d c₁ k) : Set _).ncard :=
        Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = (origShapesFin d c₁ k).card := Set.ncard_coe_finset _
    _ ≤ (2 * ((d - 1) + 1) * c₁ + 2) ^ k := origShapesFin_card_le d c₁ k

end CritFPTAS.SC.Words
