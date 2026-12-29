import CritFPTAS.engaDefsEng

/-!
# enga node `avoidRow_inv` (Node E-AVROW: the avoidance rows)

Frozen statement: `lean/CritFPTAS/EngANodes.lean`, theorem `CritFPTAS.EngA.avoidRow_inv` (v1);
its type is `P_avoidRow_inv` (`engaDefsEng.lean`). Proved here as `N.avoidRow_inv`, with no
assumed node, and restated verbatim as `N.avoidRow_inv_proof`.

Source (contact.md §5.3): "The probability is the avoidance dynamic program `h_s ≡ 1`,
`h_l(δ) = |L|^{-1} Σ_ℓ 1{y(δ,ℓ) ∉ F}·h_{l+1}(next(δ,ℓ))` … It has rational values with
denominator `|L|^{s−j}`."

## Proof

Induction on `r`. The row `0` is `[(u, 1)]`. A step maps every entry `(v, x)` to the moves
`(next v ℓ, x / L)` that do not hit `F` (at most `L` of them, so their total is `≤ x`), and merges
equal states (`mergeR`, a `groupK` followed by the group sums):

- a merged entry is a sum of move entries, each on the grid `L^r · L` (`OnGrid.div_nat`), so it is
  on that grid (`OnGrid.list_sum`); it is nonnegative and at most the total of the row
  (`List.single_le_sum` on the group sums, whose total is the row total by `sum_groupK`);
- the total of the merged row is the total of the moves (`sum_groupK`), `≤` the previous total;
- the merged row has one entry per distinct state (`keys_groupK`), so at most `|U|` entries
  (`List.Nodup.length_le_card`).

## Reuse

`CriticalCounting.Walks.HardCore.Sample.sum_groupK`, `mem_groupK`, `keys_groupK`;
`CriticalCounting.Walks.Cost.OnGrid.div_nat`, `OnGrid.list_sum`; Mathlib/core `List.nodup_dedup`,
`List.Nodup.length_le_card`, `List.single_le_sum`, `List.sum_le_sum`, `List.sum_nonneg`,
`List.mem_flatMap`, `List.map_const'`, `List.sum_replicate`, `List.length_finRange`,
`Fintype.card_pos_iff`, `mul_div_cancel₀`. The sum of the second components over a `flatMap` is a
3-line private induction (`avoidRow_inv_sum_snd_flatMap`; this toolchain has no `List.sum_flatMap`).
-/

namespace CritFPTAS.EngA.N

open CritFPTAS.EngA CriticalCounting.Walks.Cost
open CriticalCounting.Walks.HardCore.Sample (groupK sum_groupK mem_groupK keys_groupK)

section Helpers

variable {U X : Type} [DecidableEq U] [DecidableEq X]

omit [DecidableEq U] in
/-- The second components of a `flatMap` add up group by group. -/
private theorem avoidRow_inv_sum_snd_flatMap {α : Type} (l : List α) (f : α → List (U × ℚ)) :
    ((l.flatMap f).map Prod.snd).sum = (l.map fun a => ((f a).map Prod.snd).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

/-- Merging preserves the total. -/
private theorem avoidRow_inv_mergeR_sum (l : List (U × ℚ)) :
    ((mergeR l).map Prod.snd).sum = (l.map Prod.snd).sum := by
  have h := sum_groupK l (fun _ (x : ℚ) => x)
  simp only [List.map_id'] at h
  rw [mergeR, List.map_map]
  exact h

/-- A merged row has at most one entry per state. -/
private theorem avoidRow_inv_mergeR_length [Fintype U] (l : List (U × ℚ)) :
    (mergeR l).length ≤ Fintype.card U := by
  have h1 : (mergeR l).length = (l.map Prod.fst).dedup.length := by
    rw [mergeR, List.length_map, ← keys_groupK, List.length_map]
  rw [h1]
  exact (List.nodup_dedup _).length_le_card

/-- The entries of a merged row: on the grid, nonnegative, at most the total. -/
private theorem avoidRow_inv_mergeR_mem (l : List (U × ℚ)) (D : ℕ)
    (h : ∀ q ∈ l, (∃ z : ℤ, q.2 * D = z) ∧ 0 ≤ q.2) (hs : (l.map Prod.snd).sum ≤ 1) :
    ∀ p ∈ mergeR l, OnGrid D 1 p.2 ∧ 0 ≤ p.2 := by
  intro p hp
  rw [mergeR] at hp
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hp
  have hmem : ∀ y ∈ g.2, (∃ z : ℤ, y * D = z) ∧ 0 ≤ y := fun y hy => h _ (mem_groupK hg y hy)
  -- the group sum is nonnegative
  have hnn : ∀ g' ∈ groupK l, 0 ≤ g'.2.sum := fun g' hg' =>
    List.sum_nonneg fun y hy => (h _ (mem_groupK hg' y hy)).2
  have h0 : 0 ≤ g.2.sum := hnn g hg
  -- the group sum is at most the total
  have htot : ((groupK l).map fun g' => g'.2.sum).sum = (l.map Prod.snd).sum := by
    have e := sum_groupK l (fun _ (x : ℚ) => x)
    simp only [List.map_id'] at e
    exact e
  have hle : g.2.sum ≤ 1 := by
    have h2 := List.single_le_sum (l := (groupK l).map fun g' => g'.2.sum)
      (fun x hx => by obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hx; exact hnn g' hg')
      g.2.sum (List.mem_map_of_mem hg)
    rw [htot] at h2
    exact h2.trans hs
  -- the group sum is on the grid
  have hgrid : ∃ z : ℤ, g.2.sum * D = z := by
    have hg' : ∀ y ∈ g.2, OnGrid D (1 : ℕ) y := by
      intro y hy
      obtain ⟨⟨z, hz⟩, hy0⟩ := hmem y hy
      refine ⟨z, hz, ?_⟩
      rw [abs_of_nonneg hy0]
      have : y ≤ g.2.sum := List.single_le_sum (fun x hx => (hmem x hx).2) y hy
      push_cast
      exact this.trans hle
    obtain ⟨z, hz, -⟩ := OnGrid.list_sum hg'
    exact ⟨z, hz⟩
  obtain ⟨z, hz⟩ := hgrid
  refine ⟨⟨z, hz, ?_⟩, h0⟩
  rw [abs_of_nonneg h0]
  push_cast
  exact hle

omit [DecidableEq U] in
/-- The moves of one entry: value `x / L` (and then `0 < L`). -/
private theorem avoidRow_inv_mem_avoidMove (I : Inst U X) (F : List X) (p q : U × ℚ)
    (hq : q ∈ avoidMove I F p) : q.2 = p.2 / I.L ∧ 0 < I.L := by
  unfold avoidMove at hq
  obtain ⟨ℓ, -, hℓ⟩ := List.mem_flatMap.mp hq
  split_ifs at hℓ with hh
  · simp at hℓ
  · rw [List.mem_singleton] at hℓ
    subst hℓ
    exact ⟨rfl, ℓ.pos⟩

omit [DecidableEq U] in
/-- The moves of one nonnegative entry have total at most the entry. -/
private theorem avoidRow_inv_avoidMove_sum (I : Inst U X) (F : List X) (p : U × ℚ)
    (hp : 0 ≤ p.2) : ((avoidMove I F p).map Prod.snd).sum ≤ p.2 := by
  unfold avoidMove
  rw [avoidRow_inv_sum_snd_flatMap]
  have hc : (0 : ℚ) ≤ p.2 / I.L := div_nonneg hp (Nat.cast_nonneg _)
  have h1 : ((List.finRange I.L).map fun ℓ =>
        ((if hit (I.arr p.1 ℓ) F = true then ([] : List (U × ℚ))
          else [(I.next p.1 ℓ, p.2 / I.L)]).map Prod.snd).sum).sum ≤
      ((List.finRange I.L).map fun _ => p.2 / I.L).sum := by
    refine List.sum_le_sum fun ℓ _ => ?_
    split_ifs
    · simpa using hc
    · simp
  refine h1.trans ?_
  rw [List.map_const', List.sum_replicate, List.length_finRange, nsmul_eq_mul]
  rcases Nat.eq_zero_or_pos I.L with h0 | hpos
  · rw [h0]; simpa using hp
  · rw [mul_div_cancel₀ _ (by exact_mod_cast hpos.ne' : (I.L : ℚ) ≠ 0)]

end Helpers

/-- **Node E-AVROW (v1 sub-node: the avoidance rows).** contact.md §5.3: "The probability is the
avoidance dynamic program `h_s ≡ 1`, `h_l(δ) = |L|^{-1} Σ_ℓ 1{y(δ,ℓ) ∉ F}·h_{l+1}(next(δ,ℓ))` … It
has rational values with denominator `|L|^{s−j}`." The forward rows (merged by state) are
nonnegative, on the grid `1/L^r`, of total mass `≤ 1`, with at most one entry per state. -/
theorem avoidRow_inv : P_avoidRow_inv := by
  intro U X _ _ _ I F u r
  induction r with
  | zero =>
    refine ⟨fun p hp => ?_, ?_, ?_⟩
    · rw [avoidRow, List.mem_singleton] at hp
      subst hp
      exact ⟨⟨1, by simp, by simp⟩, zero_le_one⟩
    · simp [avoidRow]
    · simp only [avoidRow, List.length_singleton]
      exact Fintype.card_pos_iff.mpr ⟨u⟩
  | succ r ih =>
    obtain ⟨hg, hs, -⟩ := ih
    set row := avoidRow I F u r with hrow
    have hfl : ∀ q ∈ row.flatMap (avoidMove I F),
        (∃ z : ℤ, q.2 * ((I.L ^ (r + 1) : ℕ) : ℚ) = z) ∧ 0 ≤ q.2 := by
      intro q hq
      obtain ⟨p, hp, hqp⟩ := List.mem_flatMap.mp hq
      obtain ⟨e, hL⟩ := avoidRow_inv_mem_avoidMove I F p q hqp
      obtain ⟨hpg, hp0⟩ := hg p hp
      obtain ⟨z, hz, -⟩ := hpg.div_nat hL
      refine ⟨⟨z, ?_⟩, ?_⟩
      · rw [e, pow_succ]; exact hz
      · rw [e]; exact div_nonneg hp0 (Nat.cast_nonneg _)
    have hsum : ((row.flatMap (avoidMove I F)).map Prod.snd).sum ≤ 1 := by
      rw [avoidRow_inv_sum_snd_flatMap]
      refine le_trans ?_ hs
      exact List.sum_le_sum fun p hp => avoidRow_inv_avoidMove_sum I F p (hg p hp).2
    have e1 : avoidRow I F u (r + 1) = mergeR (row.flatMap (avoidMove I F)) := rfl
    rw [e1]
    refine ⟨avoidRow_inv_mergeR_mem _ _ hfl hsum, ?_, avoidRow_inv_mergeR_length _⟩
    rw [avoidRow_inv_mergeR_sum]
    exact hsum

/-- The frozen statement of `CritFPTAS.EngA.avoidRow_inv` (`EngANodes.lean:153`), verbatim. -/
theorem avoidRow_inv_proof {U X : Type} [DecidableEq U] [DecidableEq X] [Fintype U]
    (I : Inst U X) (F : List X) (u : U) (r : ℕ) :
    (∀ p ∈ avoidRow I F u r, OnGrid (I.L ^ r) 1 p.2 ∧ 0 ≤ p.2) ∧
    ((avoidRow I F u r).map Prod.snd).sum ≤ 1 ∧ (avoidRow I F u r).length ≤ Fintype.card U :=
  avoidRow_inv I F u r

end CritFPTAS.EngA.N
