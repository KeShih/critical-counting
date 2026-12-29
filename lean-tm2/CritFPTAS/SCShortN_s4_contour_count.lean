import CritFPTAS.SCShortDefs
import Mathlib.Combinatorics.Enumerative.Catalan.Basic

/-!
# Proof of `s4_contour_count` (`SCShortN_s4_contour_count`, sorry-free)

Source: `proof/shortening.md:136–138`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCShort

open Finset

mutual
/-- Every contour's node count equals its Taylor order (`proof/shortening.md:136`). -/
private theorem nodeCount_eq_order {N : ℕ} : ∀ c : TContour N, c.nodeCount = c.order
  | .reg _ cs => by
      simp only [TContour.nodeCount, TContour.order, nodeCountList_eq_orderList cs]

/-- List helper for `nodeCount_eq_order` (`proof/shortening.md:136`). -/
private theorem nodeCountList_eq_orderList {N : ℕ} :
    ∀ cs : List (Fin N × TContour N), TContour.nodeCountList cs = TContour.orderList cs
  | [] => rfl
  | (_, c) :: cs => by
      simp only [TContour.nodeCountList, TContour.orderList, nodeCount_eq_order c,
        nodeCountList_eq_orderList cs]
end

/-- Embedding for prepending one child node to a contour child list (`proof/shortening.md:136`). -/
private def consContourEmb (N : ℕ) :
    (Fin N × Finset (Fin N) × List (Fin N × TContour N) × List (Fin N × TContour N)) ↪
      List (Fin N × TContour N) where
  toFun x := (x.1, TContour.reg x.2.1 x.2.2.1) :: x.2.2.2
  inj' := by
    rintro ⟨i₁, m₁, c₁, d₁⟩ ⟨i₂, m₂, c₂, d₂⟩ h
    cases h
    rfl

private theorem consContourEmb_apply (N : ℕ)
    (x : Fin N × Finset (Fin N) × List (Fin N × TContour N) × List (Fin N × TContour N)) :
    consContourEmb N x = (x.1, TContour.reg x.2.1 x.2.2.1) :: x.2.2.2 := rfl

/-- Embedding for forming a root contour from a mask and child list (`proof/shortening.md:136`). -/
private def regContourEmb (N : ℕ) :
    (Finset (Fin N) × List (Fin N × TContour N)) ↪ TContour N where
  toFun x := TContour.reg x.1 x.2
  inj' := by
    rintro ⟨m₁, c₁⟩ ⟨m₂, c₂⟩ h
    cases h
    rfl

private theorem regContourEmb_apply (N : ℕ)
    (x : Finset (Fin N) × List (Fin N × TContour N)) :
    regContourEmb N x = TContour.reg x.1 x.2 := rfl

section Enumeration

open Classical

/-- All contour child lists of total Taylor order `m` (`proof/shortening.md:136`). -/
private def allLists (N : ℕ) : ℕ → Finset (List (Fin N × TContour N))
  | 0 => {[]}
  | m + 1 =>
    (antidiagonal m).attach.biUnion fun ijh =>
      ((univ : Finset (Fin N)) ×ˢ (univ : Finset (Finset (Fin N))) ×ˢ
        (allLists N ijh.1.1 ×ˢ allLists N ijh.1.2)).map (consContourEmb N)
  decreasing_by
    · simp_wf; have := mem_antidiagonal.mp ijh.2; omega
    · simp_wf; have := mem_antidiagonal.mp ijh.2; omega

private theorem allLists_zero (N : ℕ) : allLists N 0 = {[]} := by
  rw [allLists]

private theorem allLists_succ (N m : ℕ) :
    allLists N (m + 1) =
      (antidiagonal m).biUnion fun ij =>
        ((univ : Finset (Fin N)) ×ˢ (univ : Finset (Finset (Fin N))) ×ˢ
          (allLists N ij.1 ×ˢ allLists N ij.2)).map (consContourEmb N) := by
  rw [allLists]
  ext cs
  simp

private theorem mem_allLists {N m : ℕ} {cs : List (Fin N × TContour N)} :
    cs ∈ allLists N m ↔ TContour.orderList cs = m := by
  induction m using Nat.case_strong_induction_on generalizing cs with
  | zero =>
    rw [allLists_zero, mem_singleton]
    cases cs with
    | nil => simp [TContour.orderList]
    | cons p tl =>
      rcases p with ⟨idx, ⟨mask, sub⟩⟩
      simp [TContour.orderList, TContour.order]
  | succ m ih =>
    rw [allLists_succ, mem_biUnion]
    constructor
    · rintro ⟨⟨i, j⟩, hij, hmem⟩
      rw [mem_antidiagonal] at hij
      rw [mem_map] at hmem
      rcases hmem with ⟨⟨idx, mask, cs₁, cs₂⟩, hprod, rfl⟩
      simp only [mem_product, mem_univ, true_and] at hprod
      have h1 : TContour.orderList cs₁ = i := (ih i (by omega)).mp hprod.1
      have h2 : TContour.orderList cs₂ = j := (ih j (by omega)).mp hprod.2
      simp only [consContourEmb_apply, TContour.orderList, TContour.order, h1, h2]
      omega
    · intro hord
      cases cs with
      | nil => simp [TContour.orderList] at hord
      | cons p cs₂ =>
        rcases p with ⟨idx, ⟨mask, cs₁⟩⟩
        simp only [TContour.orderList, TContour.order] at hord
        refine ⟨(TContour.orderList cs₁, TContour.orderList cs₂),
          mem_antidiagonal.mpr (by omega), ?_⟩
        rw [mem_map]
        refine ⟨(idx, mask, cs₁, cs₂), ?_, rfl⟩
        simp only [mem_product, mem_univ, true_and]
        exact ⟨(ih _ (by omega)).mpr rfl, (ih _ (by omega)).mpr rfl⟩

private theorem card_allLists (N m : ℕ) :
    (allLists N m).card = (N * 2 ^ N) ^ m * catalan m := by
  induction m using Nat.case_strong_induction_on with
  | zero =>
    simp [allLists_zero]
  | succ m ih =>
    rw [allLists_succ, card_biUnion]
    · rw [catalan_succ', mul_sum]
      refine sum_congr rfl fun ij hij => ?_
      have hij' : ij.1 + ij.2 = m := mem_antidiagonal.mp hij
      rw [card_map, card_product, card_product, card_product, card_univ, card_univ,
        Fintype.card_fin, Fintype.card_finset, Fintype.card_fin,
        ih ij.1 (by omega), ih ij.2 (by omega)]
      have hpow : (N * 2 ^ N) ^ (m + 1) =
          (N * 2 ^ N) * ((N * 2 ^ N) ^ ij.1 * (N * 2 ^ N) ^ ij.2) := by
        rw [← pow_add, hij', pow_succ']
      calc N * (2 ^ N * ((N * 2 ^ N) ^ ij.1 * catalan ij.1 * ((N * 2 ^ N) ^ ij.2 * catalan ij.2)))
          = (N * 2 ^ N) * ((N * 2 ^ N) ^ ij.1 * (N * 2 ^ N) ^ ij.2) *
              (catalan ij.1 * catalan ij.2) := by ring
        _ = (N * 2 ^ N) ^ (m + 1) * (catalan ij.1 * catalan ij.2) := by rw [← hpow]
    · intro ij₁ _ ij₂ _ hne
      dsimp only [Function.onFun]
      rw [disjoint_left]
      intro cs h1 h2
      rw [mem_map] at h1 h2
      rcases h1 with ⟨⟨idx₁, mask₁, a₁, b₁⟩, ha₁, rfl⟩
      rcases h2 with ⟨⟨idx₂, mask₂, a₂, b₂⟩, ha₂, hEq⟩
      have hinj := (consContourEmb N).injective hEq
      simp only [Prod.mk.injEq] at hinj
      rcases hinj with ⟨_, _, ha, hb⟩
      simp only [mem_product, mem_univ, true_and] at ha₁ ha₂
      have hi1 : TContour.orderList a₁ = ij₁.1 := mem_allLists.mp ha₁.1
      have hi2 : TContour.orderList a₂ = ij₂.1 := mem_allLists.mp ha₂.1
      have hj1 : TContour.orderList b₁ = ij₁.2 := mem_allLists.mp ha₁.2
      have hj2 : TContour.orderList b₂ = ij₂.2 := mem_allLists.mp ha₂.2
      rw [ha] at hi2
      rw [hb] at hj2
      exact hne (Prod.ext (hi1.symm.trans hi2) (hj1.symm.trans hj2))

/-- All contours of Taylor order `m + 1` (`proof/shortening.md:136`). -/
private def allContours (N m : ℕ) : Finset (TContour N) :=
  ((univ : Finset (Finset (Fin N))) ×ˢ allLists N m).map (regContourEmb N)

private theorem mem_allContours {N m : ℕ} {c : TContour N} :
    c ∈ allContours N m ↔ c.order = m + 1 := by
  cases c with
  | reg mask cs =>
    simp only [allContours, mem_map, mem_product, mem_univ, true_and, regContourEmb_apply,
      TContour.reg.injEq, TContour.order]
    constructor
    · rintro ⟨⟨mask', cs'⟩, hmem, _, hcs⟩
      dsimp only at hmem hcs
      subst hcs
      have := mem_allLists.mp hmem
      omega
    · intro h
      have hcs : TContour.orderList cs = m := by omega
      exact ⟨(mask, cs), mem_allLists.mpr hcs, rfl, rfl⟩

private theorem card_allContours (N m : ℕ) :
    (allContours N m).card = (2 ^ N) ^ (m + 1) * N ^ m * catalan m := by
  rw [allContours, card_map, card_product, card_univ, Fintype.card_finset, Fintype.card_fin,
    card_allLists, mul_pow, pow_succ']
  ring

/-- Proof of node `s4_contour_count` (`proof/shortening.md:136–138`). -/
theorem s4_contour_count_proof : S4ContourCountStmt := by
  intro N k hN hk
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  refine ⟨(allContours N m).filter TContour.wellFormed, ?_, ?_, ?_⟩
  · intro c
    rw [mem_filter, mem_allContours, and_comm]
  · intro c hc
    have hord : c.order = m + 1 := mem_allContours.mp (mem_filter.mp hc).1
    have hnc : c.nodeCount = m + 1 := (nodeCount_eq_order c).trans hord
    exact ⟨hnc, by simp [TContour.testCount, hnc]⟩
  · have hcat : catalan m ≤ 4 ^ (m + 1) := by
      have h1 : catalan m ≤ (m + 1) * catalan m := Nat.le_mul_of_pos_left _ (Nat.succ_pos m)
      have h2 : (m + 1) * catalan m = m.centralBinom := succ_mul_catalan_eq_centralBinom m
      have h3 : m.centralBinom ≤ 4 ^ m := Nat.centralBinom_le_four_pow m
      have h4 : 4 ^ m ≤ 4 ^ (m + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ m)
      omega
    have hNpow : N ^ m ≤ N ^ (m + 1) := Nat.pow_le_pow_right hN (Nat.le_succ m)
    have hnat : ((allContours N m).filter TContour.wellFormed).card ≤ (4 * 2 ^ N * N) ^ (m + 1) :=
      calc ((allContours N m).filter TContour.wellFormed).card
          ≤ (allContours N m).card := card_filter_le _ _
        _ = (2 ^ N) ^ (m + 1) * N ^ m * catalan m := card_allContours N m
        _ ≤ (2 ^ N) ^ (m + 1) * N ^ (m + 1) * 4 ^ (m + 1) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ hNpow) hcat
        _ = (4 * 2 ^ N * N) ^ (m + 1) := by
            rw [mul_pow, mul_pow]
            ring
    exact_mod_cast hnat

end Enumeration

end CritFPTAS.SCShort
