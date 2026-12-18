import CriticalCounting.Walks.Prop31.Scale.Words

/-!
# Walks/Prop31/Scale/Lists: the lists of the words against the full list (B1 S7(d), S7(e))

Paper: *Critical Ising and hard-core counting by compressing walks* (December 2026), §4 "One scale"
(`paper/critical-counting-walks.tex`): "Its list `A_j` comprises the closed neighborhoods of its
vertices, including the predecessor and last vertex. Lists count multiplicities", and the
exponential chords use that a good legal witness bounds the lists of all words at once.

Blueprint `B1-sec4.md` S7(d), S7(e) (R-B1: "multiplicity 3 is attained").

## Results (for `u` and its boundary darts `b = bdry u`; `A_full` = list of the concatenation from
the query dart, with predecessor `u₀`)

* `posW j'`: position weights, `posW 0 = 𝟙_{N[u₀]}`, `posW (j+1) = 𝟙_{N[x_j]}`;
  `Afull_eq`: `A_full = Σ_{j' < t+2} posW j'`; `Aw_eq`: the list of block `a` is
  `Σ_{j' ∈ [p_a, p_{a+1} + 2)} posW j'` (its predecessor is the vertex before the block).
* **S7(d)** `Aw_le_Afull`: `A_a ≤ A_full`; `sum_Aw_le`: `Σ_a A_a ≤ 3 A_full` (`card_blk_le`: a
  position lies in at most three of the windows `[p_a, p_{a+1} + 2)`).
* **S7(e)** `one_le_Afull_of_mem_Dfix`: `D_fix(b) ⊆ {A_full ≥ 1}`.

These hold for every `u` (no legality needed).
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CriticalCounting.Walks.Prop31.Scale

open Finset CriticalCounting CriticalCounting.Walks.HardCore CriticalCounting.Walks.Prop31.Top
open CriticalCounting.HardCore.Geometry

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} (P : PortNumbering G d) {t : ℕ} (q : Part t) (st : HState V d) (u₀ : V)
  (u : ∀ a : Fin q.m, Word d (q.len a))

/-- Position weights of the full list: `posW 0 = 𝟙_{N[u₀]}`, `posW (j+1) = 𝟙_{N[x_j]}`. -/
def posW : ℕ → V → ℝ
  | 0, z => nbO G (some u₀) z
  | j + 1, z => nbO G (vtx P (some (st.x, st.inc)) (q.concat u) j) z

lemma posW_nonneg (j : ℕ) (z : V) : 0 ≤ posW P q st u₀ u j z := by
  cases j with
  | zero => exact nbO_nonneg (G := G) (some u₀) z
  | succ j => exact nbO_nonneg (G := G) (vtx P (some (st.x, st.inc)) (q.concat u) j) z

/-- The full list of the concatenation. -/
abbrev Afull (P : PortNumbering G d) (q : Part t) (st : HState V d)
    (u : ∀ a : Fin q.m, Word d (q.len a)) : V → ℝ :=
  nbhdList P (st.x, st.inc) (q.concat u)

lemma Afull_eq (hu : P.nbr st.x st.inc = some u₀) (z : V) :
    Afull P q st u z = ∑ j ∈ range (t + 2), posW P q st u₀ u j z := by
  rw [sum_range_succ']
  simp only [Afull, nbhdList, hu, posW]
  ring

lemma nbO_self (y : V) : nbO G (some y) y = 1 := by
  simp [nbO, indS, nbhd]

/-- The list of block `a` in position weights. -/
lemma Aw_eq (hu : P.nbr st.x st.inc = some u₀) (a : Fin q.m) {y : Dart V d}
    (hy : q.bdry P (some (st.x, st.inc)) u a.castSucc = some y) (z : V) :
    nbhdListO P (q.bdry P (some (st.x, st.inc)) u a.castSucc) (u a) z =
      ∑ j ∈ Ico (q.p a) (q.p ((a : ℕ) + 1) + 2), posW P q st u₀ u j z := by
  have hpred : nbO G (P.nbr y.1 y.2) z = posW P q st u₀ u (q.p a) z := by
    rcases Nat.eq_zero_or_pos (q.p a) with h0 | hpos
    · rw [q.bdry_castSucc, h0, drt_zero] at hy
      cases hy
      rw [h0, hu]; rfl
    · rw [q.bdry_castSucc] at hy
      have hlt : q.p a - 1 < t := by have := q.p_le a.isLt.le; omega
      obtain ⟨y₀, hy₀, hp, -⟩ := arrival_pred P (some (st.x, st.inc)) (q.concat u) hlt
        (show drt P (some (st.x, st.inc)) (q.concat u) (q.p a - 1 + 1) = some y by
          rw [show q.p a - 1 + 1 = q.p a by omega]; exact hy)
      rw [hp, show q.p a = q.p a - 1 + 1 by omega]
      simp [posW, vtx, hy₀]
  rw [hy]
  simp only [nbhdListO, nbhdList]
  rw [hpred, ← hy, sum_Ico_eq_sum_range, ← q.p_add_len a,
    show q.p a + q.len a + 2 - q.p a = q.len a + 1 + 1 by omega, sum_range_succ' _ (q.len a + 1)]
  simp only [add_zero]
  rw [add_comm]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  have hi' : i ≤ q.len a := by simp at hi; omega
  rw [show q.p a + (i + 1) = (q.p a + i) + 1 by omega]
  simp only [posW, vtx]
  rw [drt_blk P q (some (st.x, st.inc)) u a hi']

/-- A position lies in at most three of the windows `[p_a, p_{a+1} + 2)`. -/
lemma card_blk_le (j : ℕ) :
    (univ.filter fun a : Fin q.m => j ∈ Ico (q.p a) (q.p ((a : ℕ) + 1) + 2)).card ≤ 3 := by
  set S := univ.filter fun a : Fin q.m => j ∈ Ico (q.p a) (q.p ((a : ℕ) + 1) + 2)
  rcases S.eq_empty_or_nonempty with h | h
  · simp [h]
  · obtain ⟨a₀, ha₀⟩ : ∃ a₀, S.min' h = a₀ := ⟨_, rfl⟩
    have hmin : ∀ a ∈ S, a₀ ≤ a := fun a ha => ha₀ ▸ S.min'_le a ha
    have hmem0 : a₀ ∈ S := ha₀ ▸ S.min'_mem h
    have hmem : ∀ a ∈ S, (a₀ : ℕ) ≤ a ∧ (a : ℕ) ≤ a₀ + 2 := by
      intro a ha
      refine ⟨Fin.le_def.1 (hmin a ha), ?_⟩
      by_contra hc
      have h0 := mem_Ico.1 (mem_filter.1 hmem0).2
      have h1 := mem_Ico.1 (mem_filter.1 ha).2
      have h2 := q.p_le_p (a := (a₀ : ℕ) + 3) (b := a) (by omega) a.isLt.le
      have h3 := q.p_lt_p (a := (a₀ : ℕ) + 1) (b := (a₀ : ℕ) + 2) (by omega) (by omega)
      have h4 := q.p_lt_p (a := (a₀ : ℕ) + 2) (b := (a₀ : ℕ) + 3) (by omega) (by omega)
      omega
    calc S.card ≤ (Icc (a₀ : ℕ) (a₀ + 2)).card := by
          refine card_le_card_of_injOn (fun a => (a : ℕ)) ?_ ?_
          · intro a ha
            have := hmem a ha
            simp only [coe_Icc, Set.mem_Icc]
            exact this
          · intro a _ b _ hab; exact Fin.ext hab
      _ = 3 := by simp only [Nat.card_Icc]; omega

/-- **S7(d)**: each word's list is dominated by the full list. -/
lemma Aw_le_Afull (hu : P.nbr st.x st.inc = some u₀) (a : Fin q.m) (z : V) :
    nbhdListO P (q.bdry P (some (st.x, st.inc)) u a.castSucc) (u a) z ≤ Afull P q st u z := by
  rw [Afull_eq P q st u₀ u hu]
  rcases hb : q.bdry P (some (st.x, st.inc)) u a.castSucc with _ | y
  · exact sum_nonneg fun j _ => posW_nonneg P q st u₀ u j z
  · rw [← hb, Aw_eq P q st u₀ u hu a hb]
    refine sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) fun j _ _ => posW_nonneg P q st u₀ u j z
    have ha := a.isLt
    have := q.p_le (a := (a : ℕ) + 1) (by omega)
    simp only [mem_Ico, mem_range] at hj ⊢
    omega

/-- **S7(d)**: the lists of all words add up to at most three times the full list. -/
lemma sum_Aw_le (hu : P.nbr st.x st.inc = some u₀) (z : V) :
    ∑ a, nbhdListO P (q.bdry P (some (st.x, st.inc)) u a.castSucc) (u a) z ≤
      3 * Afull P q st u z := by
  classical
  have hle : ∀ a : Fin q.m, nbhdListO P (q.bdry P (some (st.x, st.inc)) u a.castSucc) (u a) z ≤
      ∑ j ∈ range (t + 2), if j ∈ Ico (q.p a) (q.p ((a : ℕ) + 1) + 2) then
        posW P q st u₀ u j z else 0 := by
    intro a
    rcases hb : q.bdry P (some (st.x, st.inc)) u a.castSucc with _ | y
    · exact sum_nonneg fun j _ => by split_ifs <;> [exact posW_nonneg P q st u₀ u j z; exact le_rfl]
    · rw [← hb, Aw_eq P q st u₀ u hu a hb, ← sum_filter]
      refine le_of_eq (sum_congr ?_ fun _ _ => rfl)
      ext j
      have ha := a.isLt
      have := q.p_le (a := (a : ℕ) + 1) (by omega)
      simp only [mem_filter, mem_Ico, mem_range]
      omega
  refine (sum_le_sum fun a _ => hle a).trans ?_
  rw [sum_comm, Afull_eq P q st u₀ u hu, mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_blk_le q j)
    (posW_nonneg P q st u₀ u j z)

/-- **S7(e)**: the fixed predecessors are covered by the full list. -/
lemma one_le_Afull_of_mem_Dfix (hu : P.nbr st.x st.inc = some u₀) {z : V}
    (hz : z ∈ Dfix P q u₀ (q.bdry P (some (st.x, st.inc)) u)) : 1 ≤ Afull P q st u z := by
  rw [Afull_eq P q st u₀ u hu]
  have key : ∃ j, j < t + 2 ∧ posW P q st u₀ u j z = 1 := by
    simp only [Dfix, mem_insert, mem_biUnion, mem_univ, true_and, Option.mem_toFinset,
      Option.mem_def] at hz
    rcases hz with rfl | ⟨a, ha⟩
    · exact ⟨0, by omega, nbO_self _⟩
    · simp only [predO, q.bdry_castSucc] at ha
      rcases hX : drt P (some (st.x, st.inc)) (q.concat u) (q.p a) with _ | y'
      · rw [hX] at ha; cases ha
      · rw [hX, Option.bind_some] at ha
        rcases Nat.eq_zero_or_pos (q.p a) with h0 | hpos
        · rw [h0, drt_zero] at hX
          cases hX
          rw [hu] at ha; cases ha
          exact ⟨0, by omega, nbO_self _⟩
        · have hlt : q.p a - 1 < t := by have := q.p_le a.isLt.le; omega
          obtain ⟨y₀, hy₀, hp, -⟩ := arrival_pred P _ (q.concat u) hlt
            (show drt P (some (st.x, st.inc)) (q.concat u) (q.p a - 1 + 1) = some y' by
              rw [show q.p a - 1 + 1 = q.p a by omega]; exact hX)
          rw [hp] at ha; cases ha
          refine ⟨q.p a - 1 + 1, by omega, ?_⟩
          simp [posW, vtx, hy₀, nbO_self]
  obtain ⟨j, hj, hjz⟩ := key
  rw [← hjz]
  exact single_le_sum (f := fun j => posW P q st u₀ u j z)
    (fun j _ => posW_nonneg P q st u₀ u j z) (mem_range.2 hj)

end CriticalCounting.Walks.Prop31.Scale
