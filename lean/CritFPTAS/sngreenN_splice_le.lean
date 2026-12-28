import CritFPTAS.SCGreenSplice

/-!
# SC-GREEN node [GA-SPLICE] `splice_le` (obligation `sngreen`, leaf node)

Frozen statement: `lean/CritFPTAS/SCGreenNodes.lean:65` (v2, sha256 `37140638…`), proved here as
`splice_le_proof` with the verbatim type of `splice_le`.

Source (clocks.md line 14; transport.md line 55): "In a product of two simple path kernels splice
at the first common vertex along the first path. The discarded portions to the middle vertex cost
at most the bubble in (C1), summed over the middle vertex. … A retained path of length `k` has at
most `j+1` choices of the splice along it."

Proof (the pattern of `Walks.splice_sq`, without the doubled weight). Given simple paths
`π : x → v` (length `≤ w`) and `σ : v → y` (length `≤ h`), let `z` be the first vertex of `π`
(along `π`) lying on `σ`: `π = A ++ z :: πr` with `A` disjoint from `σ`, `σ = Bl ++ z :: σr`.
The retained path is `ρ = A ++ z :: σr : x → y`; the splice position `i = |A|` satisfies `i ≤ w`
and `|ρ| - 1 - i = |σr| ≤ h` (so `|ρ| - 1 ≤ w + h` and there are at most `min(w,h)+1` positions,
`splice_le_card`); the discarded arms are `α = z :: πr : z → v` and `β = z :: rev Bl : z → v`.
The weights multiply exactly (`splice_le_weight`), the map `(ρ, i, α, β) ↦ (π, σ)` is onto the
pairs, and the discarded pairs sum to `Σ_v G(z,v)² ≤ B` (`sum_rows_le`). No hypothesis on `d`.

Reused (exact names): `SCGreen.greenLe_eq_gw`, `Walks.gw`, `Walks.pl`, `Walks.mem_pl`,
`Walks.pfrom`, `Walks.mem_pfrom`, `Walks.wd`, `Walks.wd_nonneg`, `Walks.dp`, `Walks.mem_dp`,
`Walks.sum_dp`, `Walks.sum_le_of_surj`, `Walks.first_hit`, `Walks.sum_pfrom'`,
`Walks.sum_rows_le`, `Walks.getLastD_eq_iff`, `Walks.ne_nil_of_head`,
`Walks.head?_append_cons_eq`, `Walks.getLast?_append_cons_eq`, `Walks.getD_append_cons`; the
surjectivity step is copied from `Walks.splice_sq` (WalksCycleB:120) with the length filters added.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS
namespace SCGreen

open Finset Walks SimpleGraph DeletionTree

section

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}

omit [Fintype V] [DecidableEq V] in
/-- The splice weights multiply exactly: `|π| + |σ| = |ρ| + |α| + |β|` (lengths in edges). -/
lemma splice_le_weight (ρ α β : List V) (t : ℕ) (ht : t < ρ.length) (hα : α ≠ [])
    (hβ : β ≠ []) :
    wd d (ρ.take t ++ α) * wd d (β.reverse ++ ρ.drop (t + 1)) =
      wd d ρ * (wd d α * wd d β) := by
  have hα1 := List.length_pos_iff.2 hα
  have hβ1 := List.length_pos_iff.2 hβ
  unfold wd
  rw [List.length_append, List.length_append, List.length_take, List.length_reverse,
    List.length_drop, min_eq_left ht.le, ← pow_add, ← pow_add, ← pow_add]
  congr 1
  omega

/-- At most `min(w,h)+1` splice positions `t < n` with `t ≤ w` and `n - 1 - t ≤ h`. -/
lemma splice_le_card (n w h : ℕ) :
    ((range n).filter (fun t => t ≤ w ∧ n - 1 - t ≤ h)).card ≤ min w h + 1 := by
  calc ((range n).filter (fun t => t ≤ w ∧ n - 1 - t ≤ h)).card
      ≤ (Finset.Icc (n - 1 - h) (min w (n - 1))).card := by
        apply Finset.card_le_card
        intro t ht
        simp only [Finset.mem_filter, Finset.mem_range] at ht
        simp only [Finset.mem_Icc]
        omega
    _ ≤ min w h + 1 := by
        rw [Nat.card_Icc]
        omega

/-- **[GA-SPLICE] Splice with length cutoffs** (verbatim type of the frozen `splice_le`,
`SCGreenNodes.lean:65`). -/
theorem splice_le_proof {B : ℝ} (hB : ∀ x, ∑ y, greenFn G d x y ^ 2 ≤ B) (w h : ℕ) (x y : V) :
    ∑ v, greenLe G d w x v * greenLe G d h v y ≤
      (((min w h : ℕ) : ℝ) + 1) * B * greenLe G d (w + h) x y := by
  have hB0 : 0 ≤ B := le_trans (sum_nonneg fun y _ => sq_nonneg _) (hB x)
  set S := dp ((pfrom G x).filter (fun π => π.length - 1 ≤ w))
    (fun π => (pl G (π.getLastD x) y).filter (fun σ => σ.length - 1 ≤ h))
  obtain ⟨T, hT⟩ : ∃ T, T = dp (dp (dp ((pl G x y).filter (fun ρ => ρ.length - 1 ≤ w + h))
      (fun ρ => (range ρ.length).filter (fun t => t ≤ w ∧ ρ.length - 1 - t ≤ h)))
      (fun q => pfrom G (q.1.getD q.2 x)))
      (fun q => pl G (q.1.1.getD q.1.2 x) (q.2.getLastD x)) :=
    ⟨_, rfl⟩
  have eL : ∑ v, greenLe G d w x v * greenLe G d h v y = ∑ p ∈ S, wd d p.1 * wd d p.2 := by
    rw [sum_dp, Finset.sum_filter,
      sum_pfrom' x x (fun v π => if π.length - 1 ≤ w then
        ∑ σ ∈ (pl G v y).filter (fun σ => σ.length - 1 ≤ h), wd d π * wd d σ else 0)]
    refine sum_congr rfl fun v _ => ?_
    rw [greenLe_eq_gw, greenLe_eq_gw]
    unfold gw
    rw [Finset.sum_mul, Finset.sum_filter]
    refine sum_congr rfl fun π _ => ?_
    split_ifs
    · rw [Finset.mul_sum]
    · rfl
  rw [eL, greenLe_eq_gw]
  refine (sum_le_of_surj (T := T) (g := fun q => wd d q.1.1.1 * (wd d q.1.2 * wd d q.2))
    (fun q => (q.1.1.1.take q.1.1.2 ++ q.1.2, q.2.reverse ++ q.1.1.1.drop (q.1.1.2 + 1)))
    (fun p => mul_nonneg (wd_nonneg d _) (wd_nonneg d _)) ?_ ?_).trans ?_
  · -- every pair is a splice
    intro p hp
    rw [mem_dp] at hp
    obtain ⟨hπ, hσ⟩ := hp
    obtain ⟨π, σ⟩ := p
    simp only at hπ hσ
    rw [mem_filter, mem_pfrom] at hπ
    obtain ⟨⟨hπ1, hπ2, hπ3⟩, hπw⟩ := hπ
    rw [mem_filter] at hσ
    obtain ⟨hσ0, hσh⟩ := hσ
    obtain ⟨hσ1, hσ2, hσ3, hσ4⟩ := mem_pl.1 hσ0
    have hvπ : π.getLastD x ∈ π :=
      List.mem_of_getLast? ((getLastD_eq_iff (ne_nil_of_head hπ1)).1 rfl)
    have hvσ : π.getLastD x ∈ σ := List.mem_of_mem_head? hσ1
    obtain ⟨A, z, πr, hπe, hzσ, hA⟩ := first_hit σ ⟨_, hvπ, hvσ⟩
    obtain ⟨Bl, z', σr, hσe, hz', hBl⟩ := first_hit [z] ⟨z, hzσ, List.mem_singleton_self z⟩
    rw [List.mem_singleton] at hz'
    subst hz' hπe hσe
    have hlast : (A ++ z' :: πr).getLastD x = (z' :: πr).getLastD x := by
      rw [List.getLastD_eq_getLast?, List.getLastD_eq_getLast?, getLast?_append_cons_eq]
    simp only [List.length_append, List.length_cons] at hπw hσh
    refine ⟨(((A ++ z' :: σr, A.length), z' :: πr), z' :: Bl.reverse), ?_, ?_⟩
    · rw [hT, mem_dp, mem_dp, mem_dp]
      simp only
      rw [getD_append_cons]
      have hπnd := hπ2
      rw [List.nodup_append] at hπnd
      have hσnd := hσ3
      rw [List.nodup_append] at hσnd
      refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
      · rw [mem_filter, mem_pl]
        refine ⟨⟨by rw [head?_append_cons_eq A z' σr πr]; exact hπ1, ?_, ?_, ?_⟩, ?_⟩
        · rw [getLast?_append_cons_eq, ← getLast?_append_cons_eq Bl]; exact hσ2
        · rw [List.nodup_append]
          refine ⟨hπnd.1, hσnd.2.1, fun b hb c hc => ?_⟩
          rintro rfl
          exact hA b hb (List.mem_append_right _ hc)
        · rw [List.isChain_append] at hπ3 hσ4 ⊢
          refine ⟨hπ3.1, hσ4.2.1, fun b hb c hc => ?_⟩
          exact hπ3.2.2 b hb c (by simpa using hc)
        · simp only [List.length_append, List.length_cons]
          omega
      · rw [mem_filter, mem_range]
        simp only [List.length_append, List.length_cons]
        omega
      · rw [mem_pfrom]
        exact ⟨rfl, hπnd.2.1, (List.isChain_append.1 hπ3).2.1⟩
      · rw [mem_pl]
        have hpre : (Bl ++ [z']).Nodup ∧ (Bl ++ [z']).IsChain G.Adj := by
          have e : Bl ++ z' :: σr = (Bl ++ [z']) ++ σr := by simp
          rw [e] at hσ3 hσ4
          exact ⟨hσ3.of_append_left, hσ4.left_of_append⟩
        have e2 : z' :: Bl.reverse = (Bl ++ [z']).reverse := by simp
        refine ⟨rfl, ?_, ?_, ?_⟩
        · rw [e2, List.getLast?_reverse, head?_append_cons_eq Bl z' [] σr, hσ1, hlast]
        · rw [e2]; exact List.nodup_reverse.2 hpre.1
        · rw [e2]; exact List.isChain_reverse.2 (hpre.2.imp fun _ _ h => h.symm)
    · simp only [Prod.mk.injEq]
      refine ⟨?_, ?_⟩
      · rw [List.take_left' rfl]
      · rw [show A ++ z' :: σr = (A ++ [z']) ++ σr by simp, List.drop_left' (by simp)]
        simp
  · -- the weights
    intro q hq
    rw [hT, mem_dp, mem_dp, mem_dp] at hq
    obtain ⟨⟨⟨_, ht⟩, hα⟩, hβ⟩ := hq
    rw [mem_filter, mem_range] at ht
    exact (splice_le_weight _ _ _ _ ht.1 (ne_nil_of_head (mem_pfrom.1 hα).1)
      (ne_nil_of_head (mem_pl.1 hβ).1)).le
  · -- the sum over splices
    rw [hT, sum_dp, sum_dp, sum_dp]
    unfold gw
    rw [Finset.mul_sum]
    refine sum_le_sum fun ρ _ => ?_
    calc ∑ t ∈ (range ρ.length).filter (fun t => t ≤ w ∧ ρ.length - 1 - t ≤ h),
          ∑ α ∈ pfrom G (ρ.getD t x), ∑ β ∈ pl G (ρ.getD t x) (α.getLastD x),
            wd d ρ * (wd d α * wd d β)
        ≤ ∑ t ∈ (range ρ.length).filter (fun t => t ≤ w ∧ ρ.length - 1 - t ≤ h),
            wd d ρ * B := by
          refine sum_le_sum fun t _ => ?_
          simp_rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left (sum_rows_le hB (ρ.getD t x) x) (wd_nonneg d ρ)
      _ = (((range ρ.length).filter (fun t => t ≤ w ∧ ρ.length - 1 - t ≤ h)).card : ℝ) *
            (wd d ρ * B) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ (((min w h : ℕ) : ℝ) + 1) * (wd d ρ * B) := by
          refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (wd_nonneg d ρ) hB0)
          exact_mod_cast splice_le_card ρ.length w h
      _ = (((min w h : ℕ) : ℝ) + 1) * B * wd d ρ := by ring

end

end SCGreen
end CritFPTAS
