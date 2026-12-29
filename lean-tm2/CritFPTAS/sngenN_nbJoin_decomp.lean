import CritFPTAS.SCGenNBWordDefs

/-!
# SCGEN node NB-DECOMP `nbJoin_decomp` (obligation `sngen`, NB-WORD = merge M-22)

Leaf node of the template `SCGenNBWord.lean` (frozen v1, line 62; design log
`reports/SCGEN-design.md` §12.3). The theorem `nbJoin_decomp` below has, verbatim, the frozen
binders and conclusion (same `open` and `variable` lines as the `namespace CritFPTAS.SCGen.N` part
of the plan file `PlanSigs.lean`); `nbJoin_decomp_proof` is the same statement under the name
requested by the node task. No `may_assume` hypotheses.

## Sources (quoted)

* `proof/transport.md` (Q7) proof: "In this product reduce a closed concatenation of nonreversing
  words of lengths l,m,l by immediate cancellations at the first joint and then the second. Let
  p,q,s count canceled pairs … For a given reduced walk and p,q,s the middle length and the three
  surviving lengths are determined."
* `proof/overlap.md` (D1) proof: "Concatenate the leaf path with the reverse of the other path and
  cancel immediate reversals at their joint."

## Proof

Generalize to `nbRed r t` with `r = w₁.reverse = z :: r₀` and `t = w₂ = z :: t₀` sharing their head
`z` (the joint), and induct on `r₀` following the equations of `nbRed` (`nbJoin_decomp_nbRed`):

* `r₀ = []` or `t₀ = []`: nothing cancels; the reduced walk is `w₂` resp. `w₁`.
* `r₀ = y :: r₁`, `t₀ = y' :: t₁`, `y = y'`: one cancelled pair; the induction hypothesis at
  `(y :: r₁, y :: t₁)` gives `a, b, c, x`, and `c ++ [z]` is the new cancelled run.
* `y ≠ y'`: stop; `(z :: y :: r₁).reverse ++ y' :: t₁ = (y :: r₁).reverse ++ z :: y' :: t₁` is
  non-backtracking by the joint lemma `nbJoin_decomp_isNBW_join` (`IsNBW (L ++ [v])`,
  `IsNBW (v :: R)` and no reversal at `v`).

Lengths follow from `w₁ = a ++ x :: c`, `w₂ = c.reverse ++ x :: b` (`omega`); `x :: c` is NB as a
suffix of `w₁` (`nbJoin_decomp_isNBW_suffix`).

Reused: `CritFPTAS.IntersectionBound.IsNBW`, `isNBW_tail`, `isNBW_adj` (`InterWalk`, main line);
`CritFPTAS.SCGen.nbw`, `nbExt`, `nbRed` (with its equation lemmas `nbRed.eq_1`), `nbJoin`
(`SCGenNBWordDefs`); Mathlib/core `List.ofFn_getElem`-style extensionality (`List.ext_getElem`,
`List.getElem_ofFn`), `List.head?_append`, `List.head?_reverse`, `List.getLast?_reverse`,
`List.getLast?_cons_cons`, `List.reverse_cons`, `List.exists_cons_of_ne_nil`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCGen.N

open Finset CritFPTAS.IntersectionBound

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-! ## Helpers -/

/-- Membership in `nbw G l`: a non-backtracking walk with `l + 1` vertices. -/
theorem nbJoin_decomp_mem_nbw {l : ℕ} {L : List V} :
    L ∈ nbw G l ↔ L.length = l + 1 ∧ IsNBW G L := by
  classical
  unfold nbw
  simp only [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨f, -, rfl⟩, h⟩
    exact ⟨List.length_ofFn, h⟩
  · rintro ⟨hl, h⟩
    refine ⟨⟨fun i => L[i.1]'(by omega), Finset.mem_univ _, ?_⟩, h⟩
    apply List.ext_getElem
    · simp [hl]
    · intro n h1 h2
      rw [List.getElem_ofFn]

/-- Membership in `nbExt G o j`. -/
theorem nbJoin_decomp_mem_nbExt {o : Option V} {j : ℕ} {c : List V} :
    c ∈ nbExt G o j ↔ c.length = j + 1 ∧ IsNBW G c ∧ c.head? = o := by
  classical
  unfold nbExt
  simp only [Finset.mem_filter]
  rw [nbJoin_decomp_mem_nbw, and_assoc]

/-- One-step characterization of `IsNBW` on a list with two leading vertices. -/
theorem nbJoin_decomp_isNBW_cons_cons {a b : V} {l : List V} :
    IsNBW G (a :: b :: l) ↔ G.Adj a b ∧ l.head? ≠ some a ∧ IsNBW G (b :: l) := by
  cases l with
  | nil => simp [IsNBW]
  | cons c l =>
    simp only [IsNBW, List.head?_cons, ne_eq, Option.some.injEq]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, fun h => h2 h.symm, h3⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, fun h => h2 h.symm, h3⟩

/-- A nonempty prefix of a non-backtracking walk is non-backtracking. -/
theorem nbJoin_decomp_isNBW_prefix (M : List V) :
    ∀ L : List V, L ≠ [] → IsNBW G (L ++ M) → IsNBW G L
  | [], h, _ => absurd rfl h
  | [a], _, _ => by simp [IsNBW]
  | a :: b :: L, _, h => by
      rw [List.cons_append, List.cons_append, nbJoin_decomp_isNBW_cons_cons] at h
      rw [nbJoin_decomp_isNBW_cons_cons]
      refine ⟨h.1, fun h' => h.2.1 ?_,
        nbJoin_decomp_isNBW_prefix M (b :: L) (List.cons_ne_nil _ _) h.2.2⟩
      rw [List.head?_append, h']
      rfl

/-- A nonempty suffix of a non-backtracking walk is non-backtracking. -/
theorem nbJoin_decomp_isNBW_suffix (M : List V) (hM : M ≠ []) :
    ∀ L : List V, IsNBW G (L ++ M) → IsNBW G M
  | [], h => h
  | a :: L, h => by
      apply nbJoin_decomp_isNBW_suffix M hM L
      obtain ⟨b, R, hR⟩ := List.exists_cons_of_ne_nil (show L ++ M ≠ [] by simp [hM])
      rw [List.cons_append, hR] at h
      rw [hR]
      exact isNBW_tail h

/-- **Joint lemma.** `IsNBW (L ++ [v])`, `IsNBW (v :: R)` and no reversal at `v` (the vertex before
`v` differs from the vertex after it) give `IsNBW (L ++ v :: R)`. -/
theorem nbJoin_decomp_isNBW_join (v : V) (R : List V) (hR : IsNBW G (v :: R)) :
    ∀ L : List V, IsNBW G (L ++ [v]) →
      (∀ u w, L.getLast? = some u → R.head? = some w → u ≠ w) → IsNBW G (L ++ v :: R)
  | [], _, _ => hR
  | [u], h1, h3 => by
      rw [List.singleton_append] at h1 ⊢
      rw [nbJoin_decomp_isNBW_cons_cons]
      exact ⟨isNBW_adj h1, fun h => h3 u u rfl h rfl, hR⟩
  | u :: u' :: L, h1, h3 => by
      rw [List.cons_append, List.cons_append, nbJoin_decomp_isNBW_cons_cons] at h1 ⊢
      refine ⟨h1.1, fun h => h1.2.1 ?_, nbJoin_decomp_isNBW_join v R hR (u' :: L) h1.2.2 ?_⟩
      · cases L with
        | nil => simpa using h
        | cons c L => simpa using h
      · intro x w hx hw
        exact h3 x w (by rw [List.getLast?_cons_cons]; exact hx) hw

/-- **Generalized decomposition** along the equations of `nbRed`: for `r = z :: r₀` (the reversed
first walk) and `t = z :: t₀` (the second walk) sharing the joint `z`, the reduction splits
`r.reverse = a ++ x :: c`, `t = c.reverse ++ x :: b` with reduced walk `a ++ x :: b`, `|c|` the
number of cancelled pairs, and the reduced walk non-backtracking. -/
theorem nbJoin_decomp_nbRed : ∀ (r₀ : List V) (z : V) (t₀ : List V),
    IsNBW G (z :: r₀).reverse → IsNBW G (z :: t₀) →
    ∃ a b c : List V, ∃ x : V, (nbRed (z :: r₀) (z :: t₀)).1 = a ++ x :: b ∧
      (z :: r₀).reverse = a ++ x :: c ∧ z :: t₀ = c.reverse ++ x :: b ∧
      c.length = (nbRed (z :: r₀) (z :: t₀)).2 ∧ IsNBW G (nbRed (z :: r₀) (z :: t₀)).1
  | [], z, t₀, _, h₂ => by
      have e : nbRed [z] (z :: t₀) = (z :: t₀, 0) := by simp [nbRed]
      rw [e]
      exact ⟨[], t₀, [], z, rfl, rfl, rfl, rfl, h₂⟩
  | y :: r₁, z, [], h₁, _ => by
      have e : nbRed (z :: y :: r₁) [z] = ((z :: y :: r₁).reverse, 0) := by simp [nbRed]
      rw [e]
      refine ⟨(y :: r₁).reverse, [], [], z, ?_, ?_, rfl, rfl, h₁⟩
      · exact List.reverse_cons
      · exact List.reverse_cons
  | y :: r₁, z, y' :: t₁, h₁, h₂ => by
      rw [nbRed.eq_1]
      have h₁' : IsNBW G ((y :: r₁).reverse ++ [z]) := by rw [← List.reverse_cons]; exact h₁
      split_ifs with hy
      · subst hy
        obtain ⟨a, b, c, x, e1, e2, e3, e4, e5⟩ := nbJoin_decomp_nbRed r₁ y t₁
          (nbJoin_decomp_isNBW_prefix [z] _ (by simp) h₁') (isNBW_tail h₂)
        refine ⟨a, b, c ++ [z], x, e1, ?_, ?_, ?_, e5⟩
        · rw [List.reverse_cons, e2]
          simp
        · rw [e3]
          simp
        · simp [e4]
      · refine ⟨(y :: r₁).reverse, y' :: t₁, [], z, ?_, List.reverse_cons, rfl, rfl, ?_⟩
        · simp
        · have e : (z :: y :: r₁).reverse ++ y' :: t₁ = (y :: r₁).reverse ++ z :: y' :: t₁ := by
            simp
          rw [e]
          refine nbJoin_decomp_isNBW_join z (y' :: t₁) h₂ _ h₁' ?_
          intro u w hu hw
          rw [List.getLast?_reverse] at hu
          simp only [List.head?_cons, Option.some.injEq] at hu hw
          rw [← hu, ← hw]
          exact hy

/-! ## The node -/

/-- **NB-DECOMP** "For a given reduced walk and p,q,s the middle length and the three surviving
lengths are determined": a joined pair with `j` cancellations is `w₁ = a ++ x :: c`,
`w₂ = c.reverse ++ x :: b` with reduced walk `ρ = a ++ x :: b` (a non-backtracking walk of
`l₁ + l₂ − 2j` steps), `|c| = j`, `|a| = l₁ − j`, and `x :: c` non-backtracking. -/
theorem nbJoin_decomp {l₁ l₂ : ℕ} {w₁ w₂ : List V} (h₁ : w₁ ∈ nbw G l₁) (h₂ : w₂ ∈ nbw G l₂)
    (hj : w₁.getLast? = w₂.head?) :
    ∃ a b c : List V, ∃ x : V, (nbJoin w₁ w₂).1 = a ++ x :: b ∧ w₁ = a ++ x :: c ∧
      w₂ = c.reverse ++ x :: b ∧ c.length = (nbJoin w₁ w₂).2 ∧
      a.length + (nbJoin w₁ w₂).2 = l₁ ∧ b.length + (nbJoin w₁ w₂).2 = l₂ ∧
      (nbJoin w₁ w₂).1 ∈ nbw G (l₁ + l₂ - 2 * (nbJoin w₁ w₂).2) ∧ x :: c ∈ nbExt G (some x) c.length := by
  rw [nbJoin_decomp_mem_nbw] at h₁ h₂
  obtain ⟨hl₁, hn₁⟩ := h₁
  obtain ⟨hl₂, hn₂⟩ := h₂
  obtain ⟨z, r₀, hr⟩ := List.exists_cons_of_ne_nil (show w₁.reverse ≠ [] by
    intro h
    have := congrArg List.length h
    simp only [List.length_reverse, List.length_nil] at this
    omega)
  obtain ⟨z', t₀, ht⟩ := List.exists_cons_of_ne_nil (show w₂ ≠ [] by
    rintro rfl
    simp at hl₂)
  have hzz : z' = z := by
    have e1 : w₁.getLast? = some z := by rw [← List.head?_reverse, hr]; rfl
    have e2 : w₂.head? = some z' := by rw [ht]; rfl
    rw [e1, e2] at hj
    exact (Option.some.inj hj).symm
  rw [hzz] at ht
  have hw₁ : w₁ = (z :: r₀).reverse := by rw [← hr, List.reverse_reverse]
  have hJ : nbJoin w₁ w₂ = nbRed (z :: r₀) (z :: t₀) := by
    unfold nbJoin
    rw [hr, ht]
  obtain ⟨a, b, c, x, e1, e2, e3, e4, e5⟩ :=
    nbJoin_decomp_nbRed r₀ z t₀ (by rw [← hw₁]; exact hn₁) (by rw [← ht]; exact hn₂)
  rw [← hw₁] at e2
  rw [← ht] at e3
  rw [hJ]
  have la : w₁.length = a.length + c.length + 1 := by
    rw [e2]
    simp only [List.length_append, List.length_cons]
    omega
  have lb : w₂.length = c.length + b.length + 1 := by
    rw [e3]
    simp only [List.length_append, List.length_cons, List.length_reverse]
    omega
  refine ⟨a, b, c, x, e1, e2, e3, e4, by omega, by omega, ?_, ?_⟩
  · rw [nbJoin_decomp_mem_nbw]
    refine ⟨?_, e5⟩
    rw [e1]
    simp only [List.length_append, List.length_cons]
    omega
  · rw [nbJoin_decomp_mem_nbExt]
    refine ⟨rfl, nbJoin_decomp_isNBW_suffix (x :: c) (List.cons_ne_nil _ _) a ?_, rfl⟩
    rw [← e2]
    exact hn₁

/-- The node statement under the name requested by the node task (verbatim frozen type). -/
theorem nbJoin_decomp_proof {l₁ l₂ : ℕ} {w₁ w₂ : List V} (h₁ : w₁ ∈ nbw G l₁) (h₂ : w₂ ∈ nbw G l₂)
    (hj : w₁.getLast? = w₂.head?) :
    ∃ a b c : List V, ∃ x : V, (nbJoin w₁ w₂).1 = a ++ x :: b ∧ w₁ = a ++ x :: c ∧
      w₂ = c.reverse ++ x :: b ∧ c.length = (nbJoin w₁ w₂).2 ∧
      a.length + (nbJoin w₁ w₂).2 = l₁ ∧ b.length + (nbJoin w₁ w₂).2 = l₂ ∧
      (nbJoin w₁ w₂).1 ∈ nbw G (l₁ + l₂ - 2 * (nbJoin w₁ w₂).2) ∧ x :: c ∈ nbExt G (some x) c.length := by
  exact nbJoin_decomp h₁ h₂ hj

end CritFPTAS.SCGen.N
