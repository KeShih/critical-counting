import CriticalCounting.Walks.Prop31.Top.Nominal

/-!
# Walks/Prop31/Top/Tab: tabulating a function of few darts as a cylinder combination

Paper: *Critical Ising and hard-core counting by compressing walks* (December 2026), §4,
paragraph "The projections" (`paper/critical-counting-walks.tex`, l. 379):

> Tabulating each projection on these positions and summing over at most `(2n+4)^{O(1+LP)}`
> possible active sets gives the coefficient bound.

## Formalization

Let `h : Word d t → ℂ` depend only on the nominal darts at the positions of a finite set
`Q ⊆ {0, …, t}` (`DepOn`).  `tabC P st Q h` is the coefficient vector on cylinders (`Pat`) that
puts, on each pattern with support exactly `Q` that is compatible with some live word `w`, the
value `h w` (well defined), and `0` elsewhere.

* `tabC_order`: nonzero coefficients sit on patterns of order `|Q ∩ [0, t]| ≤ |Q|`;
* `sum_norm_tabC_le`: `∑_c |tabC c| ≤ #{c : order c ≤ |Q|} · sup |h|`;
* `linCylC_tabC`: on live words, `∑_c tabC c · φ_c = h`.

Positions where a nominal dart is the dummy never matter: on live words all nominal darts are
present and equal to the darts of the run (`ndart_eq_dart`), and the error is measured on live
words only.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CriticalCounting.Walks.Prop31.Top

open Finset CriticalCounting CriticalCounting.Walks.HardCore

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} (P : PortNumbering G d) (st : HState V d) {t : ℕ}

/-- The positions of `Q` among `0, …, t`. -/
def posF (t : ℕ) (Q : Finset ℕ) : Finset (Fin (t + 1)) := univ.filter (fun j => (j : ℕ) ∈ Q)

lemma card_posF_le (t : ℕ) (Q : Finset ℕ) : #(posF t Q) ≤ #Q :=
  card_le_card_of_injOn (fun j => (j : ℕ)) (fun j hj => by simpa [posF] using hj)
    (fun a _ b _ h => Fin.ext h)

open Classical in
/-- Tabulation of `h` on the patterns with support `Q`. -/
def tabC (Q : Finset ℕ) (h : Word d t → ℂ) (c : Pat V d t) : ℂ :=
  if hc : (∀ j, (c j).isSome ↔ j ∈ posF t Q) ∧
      ∃ w, (P.runF st t w).isSome ∧ Compat P st c w
  then h (Classical.choose hc.2) else 0

lemma tabC_support {Q : Finset ℕ} {h : Word d t → ℂ} {c : Pat V d t}
    (hc : tabC P st Q h c ≠ 0) : ∀ j, (c j).isSome ↔ j ∈ posF t Q := by
  unfold tabC at hc
  split_ifs at hc with h'
  · exact h'.1
  · exact absurd rfl hc

lemma tabC_order {Q : Finset ℕ} {h : Word d t → ℂ} {c : Pat V d t}
    (hc : tabC P st Q h c ≠ 0) : order c ≤ #Q := by
  have hs := tabC_support P st hc
  have : (univ.filter fun j => (c j).isSome) = posF t Q := by
    ext j; simp only [mem_filter, mem_univ, true_and]; exact hs j
  unfold order
  rw [this]
  exact card_posF_le t Q

lemma norm_tabC_le {Q : Finset ℕ} {h : Word d t → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hh : ∀ w, ‖h w‖ ≤ M) (c : Pat V d t) : ‖tabC P st Q h c‖ ≤ M := by
  unfold tabC
  split_ifs
  · exact hh _
  · simpa using hM

lemma sum_norm_tabC_le {Q : Finset ℕ} {h : Word d t → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hh : ∀ w, ‖h w‖ ≤ M) :
    ∑ c, ‖tabC P st Q h c‖ ≤ #(univ.filter fun c : Pat V d t => order c ≤ #Q) * M := by
  rw [← sum_filter_of_ne (p := fun c : Pat V d t => order c ≤ #Q) fun c _ hc =>
    tabC_order P st (fun h0 => hc (by rw [h0, norm_zero]))]
  calc ∑ c ∈ univ.filter (fun c : Pat V d t => order c ≤ #Q), ‖tabC P st Q h c‖
      ≤ ∑ _c ∈ univ.filter (fun c : Pat V d t => order c ≤ #Q), M :=
        sum_le_sum fun c _ => norm_tabC_le P st hM hh c
    _ = _ := by rw [sum_const, nsmul_eq_mul]

/-- On live words the tabulation reproduces `h`. -/
theorem linCylC_tabC {Q : Finset ℕ} (hQ : ∀ j ∈ Q, j ≤ t) {h : Word d t → ℂ}
    (hdep : (nomChain P st t).DepOn ↑Q h) {w : Word d t} (hw : (P.runF st t w).isSome) :
    linCylC P st (tabC P st Q h) w = h w := by
  classical
  set cw : Pat V d t := fun j => if j ∈ posF t Q then Hist.dart P st w j else none with hcw
  have hsupp : ∀ j, (cw j).isSome ↔ j ∈ posF t Q := by
    intro j
    simp only [hcw]
    split_ifs with hj
    · simp only [hj, iff_true]; exact Hist.dart_isSome P st hw j
    · simp [hj]
  have hcompat : Compat P st cw w := by
    intro j hj
    simp only [hcw] at hj ⊢
    split_ifs with hj'
    · rfl
    · rw [if_neg hj'] at hj; simp at hj
  have hterm : ∀ c : Pat V d t, tabC P st Q h c * (cyl P st c w : ℂ)
      = if c = cw then h w else 0 := by
    intro c
    by_cases hc : c = cw
    · subst hc
      rw [if_pos rfl]
      have hcyl : cyl P st cw w = 1 := by simp [cyl, hcompat]
      rw [hcyl, Complex.ofReal_one, mul_one]
      unfold tabC
      have hex : (∀ j, (cw j).isSome ↔ j ∈ posF t Q) ∧
          ∃ w', (P.runF st t w').isSome ∧ Compat P st cw w' := ⟨hsupp, w, hw, hcompat⟩
      rw [dif_pos hex]
      obtain ⟨hlive, hcomp⟩ := Classical.choose_spec hex.2
      set w' := Classical.choose hex.2
      apply hdep
      intro j hj
      have hjt : j ≤ t := hQ j hj
      set jf : Fin (t + 1) := ⟨j, Nat.lt_succ_of_le hjt⟩
      have hjQ : j ∈ Q := hj
      have hjf : jf ∈ posF t Q := by simp [posF, jf, hjQ]
      have e1 := hcomp jf ((hsupp jf).2 hjf)
      have e2 : cw jf = Hist.dart P st w jf := by simp only [hcw, if_pos hjf]
      change ndart P st w' jf = ndart P st w jf
      rw [ndart_eq_dart P st w' hlive, ndart_eq_dart P st w hw, ← e1, e2]
    · rw [if_neg hc]
      by_cases h0 : tabC P st Q h c = 0
      · rw [h0, zero_mul]
      · have hs := tabC_support P st h0
        have hcyl : cyl P st c w = 0 := by
          unfold cyl
          rw [if_neg]
          intro hcomp
          apply hc
          funext j
          by_cases hj : j ∈ posF t Q
          · rw [hcomp j ((hs j).2 hj)]; simp only [hcw, if_pos hj]
          · have : c j = none :=
              Option.not_isSome_iff_eq_none.1 fun h' => hj ((hs j).1 h')
            rw [this]
            simp only [hcw, if_neg hj]
        rw [hcyl, Complex.ofReal_zero, mul_zero]
  unfold linCylC
  rw [sum_congr rfl fun c _ => hterm c, sum_ite_eq' univ cw (fun _ => h w), if_pos (mem_univ _)]

/-- `linCylC` is additive in the coefficient vector. -/
lemma linCylC_sum {κ : Type*} (s : Finset κ) (α : κ → Pat V d t → ℂ) (w : Word d t) :
    linCylC P st (fun c => ∑ a ∈ s, α a c) w = ∑ a ∈ s, linCylC P st (α a) w := by
  unfold linCylC
  simp only [sum_mul]
  exact sum_comm

end CriticalCounting.Walks.Prop31.Top
