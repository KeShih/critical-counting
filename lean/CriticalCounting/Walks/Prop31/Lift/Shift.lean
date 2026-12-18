import CriticalCounting.Walks.Prop31.Lift.Phi

/-!
# Walks Prop 3.1, lane L6: shift identities and the count of added words (blueprint B2 S6.10, S6.12)

Paper (*Critical Ising and hard-core counting by compressing walks*, §6, tex 505–515, proof of
Lemma 4.1 from Proposition 6.1):

> Put `D' = D ∪ U(χ_T)`; then `∂_Q f_D(T) = ∂_Q f_{D'}(∅)` [...] The added word joins the prior
> [...]; its empty input in (eq:blocks) gives (eq:mixed). Each `q`-set arises from `q` choices of
> the added word.

Blueprint B2 S6.10 (shift identities, ROUTINE) and the counting step of S6.12 Step 3.
A *vacancy-set function* `G : Finset V → ℂ` and a prior `D` give the assignment function
`c ↦ G(D ∪ U(c))` (`priorFn`).

## Main statements

* `mdiff_priorFn_shift` (S6.10(a)): `∂_{a'∖a} f^D(a) = ∂_{a'∖a} f^{D ∪ U(a)}(∅)`.
* `sum_sups_priorFn_le` (S6.10(a), summed form used to verify (eq:diag)).
* `mdiff_priorFn_update` (S6.10(b)): for `j ∉ T(a)`,
  `∂_{a ⊔ (j ↦ ω)} f^D(∅) = ∂_a f^{D ∪ D_j(ω)}(∅) − ∂_a f^D(∅)`.
* `sum_add_word` (S6.12 Step 3): `Σ_j Σ_ω ρ_j(ω) Σ_{|a| = q−1, j ∉ T(a)} π(a) H(a ⊔ (j ↦ ω))
  = q Σ_{|b| = q} π(b) H(b)`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset Function

namespace CriticalCounting.Walks.Prop31.Lift

open Asg

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*}
  [∀ j, DecidableEq (Ω j)] [∀ j, Fintype (Ω j)] {V : Type*} [DecidableEq V]

/-- The assignment function `c ↦ G(D ∪ U(c))` of a vacancy-set function `G` and a prior `D`. -/
def priorFn (Dw : ∀ j, Ω j → Finset V) (G : Finset V → ℂ) (D : Finset V) : Asg Ω → ℂ :=
  fun c => G (D ∪ U Dw c)

/-! ### Adding one word -/

lemma supp_update_some {a : Asg Ω} {j : ι} (ha : a j = none) (ω : Ω j) :
    supp (update a j (some ω)) = insert j (supp a) := by
  ext i
  rw [mem_insert, mem_supp, mem_supp]
  by_cases hij : i = j
  · subst hij; simp
  · rw [update_of_ne hij]; simp [hij]

lemma sz_update_some {a : Asg Ω} {j : ι} (ha : a j = none) (ω : Ω j) :
    sz (update a j (some ω)) = sz a + 1 := by
  rw [sz, supp_update_some ha, card_insert_of_notMem (not_mem_supp.mpr ha), sz]

lemma wt_update_some (ρ : ∀ j, Ω j → ℝ) {a : Asg Ω} {j : ι} (ha : a j = none) (ω : Ω j) :
    wt ρ (update a j (some ω)) = wt ρ a * ρ j ω := by
  rw [wt, wt, ← mul_prod_erase univ _ (mem_univ j), ← mul_prod_erase univ _ (mem_univ j),
    update_self, ha]
  have : ∏ x ∈ univ.erase j, optW ρ x (update a j (some ω) x) = ∏ x ∈ univ.erase j, optW ρ x (a x) :=
    prod_congr rfl fun i hi => by rw [update_of_ne (ne_of_mem_erase hi)]
  rw [this]; simp [optW]; ring

lemma U_update_some (Dw : ∀ j, Ω j → Finset V) {a : Asg Ω} {j : ι} (ha : a j = none) (ω : Ω j) :
    U Dw (update a j (some ω)) = U Dw a ∪ Dw j ω := by
  ext v
  simp only [U, mem_union, mem_biUnion, mem_univ, true_and]
  constructor
  · rintro ⟨i, hi⟩
    by_cases hij : i = j
    · subst hij; rw [update_self] at hi; exact Or.inr hi
    · rw [update_of_ne hij] at hi; exact Or.inl ⟨i, hi⟩
  · rintro (⟨i, hi⟩ | hv)
    · refine ⟨i, ?_⟩
      by_cases hij : i = j
      · subst hij; rw [ha] at hi; simp at hi
      · rwa [update_of_ne hij]
    · exact ⟨j, by rw [update_self]; exact hv⟩

/-- Sub-assignments of `a ⊔ (j ↦ ω)`: those of `a`, and those of `a` with `j ↦ ω` added. -/
lemma sum_subs_update {M : Type*} [AddCommMonoid M] {a : Asg Ω} {j : ι} (ha : a j = none)
    (ω : Ω j) (F : Asg Ω → M) :
    ∑ c ∈ subs (update a j (some ω)), F c
      = ∑ c ∈ subs a, F c + ∑ c ∈ subs a, F (update c j (some ω)) := by
  rw [← sum_filter_add_sum_filter_not _ (fun c => c j = none)]
  congr 1
  · refine sum_congr ?_ fun _ _ => rfl
    ext c
    simp only [mem_filter, mem_subs]
    constructor
    · rintro ⟨h1, h2⟩ i
      by_cases hij : i = j
      · subst hij; exact Or.inl h2
      · rcases h1 i with h | h
        · exact Or.inl h
        · right; rw [h, update_of_ne hij]
    · intro h
      have hcj : c j = none := by rcases h j with h' | h' <;> [exact h'; rw [h', ha]]
      refine ⟨fun i => ?_, hcj⟩
      by_cases hij : i = j
      · subst hij; exact Or.inl hcj
      · rcases h i with h' | h'
        · exact Or.inl h'
        · right; rw [h', update_of_ne hij]
  · refine sum_nbij' (fun c => update c j none) (fun c => update c j (some ω)) (fun c hc => ?_)
      (fun c hc => ?_) (fun c hc => ?_) (fun c hc => ?_) (fun c hc => ?_)
    · simp only [mem_filter, mem_subs] at hc
      rw [mem_subs]
      intro i
      by_cases hij : i = j
      · subst hij; left; rw [update_self]
      · rw [update_of_ne hij]
        rcases hc.1 i with h | h
        · exact Or.inl h
        · right; rw [h, update_of_ne hij]
    · rw [mem_subs] at hc
      simp only [mem_filter, mem_subs, update_self, reduceCtorEq, not_false_eq_true, and_true]
      intro i
      by_cases hij : i = j
      · subst hij; right; rw [update_self, update_self]
      · rw [update_of_ne hij, update_of_ne hij]; exact hc i
    · simp only [mem_filter, mem_subs] at hc
      have hcj : c j = some ω := by
        rcases hc.1 j with h | h
        · exact absurd h hc.2
        · rw [h, update_self]
      rw [update_idem, ← hcj, update_eq_self]
    · rw [mem_subs] at hc
      have hcj : c j = none := by rcases hc j with h' | h' <;> [exact h'; rw [h', ha]]
      rw [update_idem, ← hcj, update_eq_self]
    · simp only [mem_filter, mem_subs] at hc
      have hcj : c j = some ω := by
        rcases hc.1 j with h | h
        · exact absurd h hc.2
        · rw [h, update_self]
      rw [update_idem, ← hcj, update_eq_self]

lemma sub_none_of_sub {a c : Asg Ω} {j : ι} (ha : a j = none) (hc : Sub c a) : c j = none := by
  rcases hc j with h' | h' <;> [exact h'; rw [h', ha]]

/-- **S6.10(b)**: `∂_{a ⊔ (j↦ω)} f^D(∅) = ∂_a f^{D ∪ D_j(ω)}(∅) − ∂_a f^D(∅)` for `j ∉ T(a)`. -/
theorem mdiff_priorFn_update (Dw : ∀ j, Ω j → Finset V) (G : Finset V → ℂ) (D : Finset V)
    {a : Asg Ω} {j : ι} (ha : a j = none) (ω : Ω j) :
    mdiff (priorFn Dw G D) emp (update a j (some ω))
      = mdiff (priorFn Dw G (D ∪ Dw j ω)) emp a - mdiff (priorFn Dw G D) emp a := by
  simp only [mdiff, ivl_emp]
  rw [sum_subs_update ha, sz_update_some ha]
  have e2 : ∀ c ∈ subs a, (-1 : ℂ) ^ (sz a + 1 + sz (update c j (some ω)))
      * priorFn Dw G D (update c j (some ω))
      = (-1) ^ (sz a + sz c) * priorFn Dw G (D ∪ Dw j ω) c := by
    intro c hc
    have hcj := sub_none_of_sub ha (mem_subs.mp hc)
    rw [sz_update_some hcj, priorFn, priorFn, U_update_some Dw hcj,
      show sz a + 1 + (sz c + 1) = sz a + sz c + 2 by ring, pow_add, union_comm (U Dw c),
      ← union_assoc]
    simp
  have e1 : ∀ c ∈ subs a, (-1 : ℂ) ^ (sz a + 1 + sz c) * priorFn Dw G D c
      = -((-1) ^ (sz a + sz c) * priorFn Dw G D c) := by
    intro c _
    rw [show sz a + 1 + sz c = sz a + sz c + 1 by ring, pow_succ]; ring
  rw [sum_congr rfl e2, sum_congr rfl e1, sum_neg_distrib]
  ring

/-- **S6.10(a)**: `∂_{a'∖a} f^D(a) = ∂_{a'∖a} f^{D ∪ U(a)}(∅)` (for `a ≼ a'`). -/
theorem mdiff_priorFn_shift (Dw : ∀ j, Ω j → Finset V) (G : Finset V → ℂ) (D : Finset V)
    {a a' : Asg Ω} (h : Sub a a') :
    mdiff (priorFn Dw G D) a a' = mdiff (priorFn Dw G (D ∪ U Dw a)) emp (diff a' a) := by
  rw [mdiff, mdiff, ivl_emp, sum_ivl_shift h]
  refine sum_congr rfl fun e he => ?_
  have hd : Disj a e := disj_of_sub_diff (mem_subs.mp he)
  rw [priorFn, priorFn, U_union Dw hd, ← union_assoc, sz_union hd]
  congr 1
  conv_lhs => rw [sz_diff h]
  rw [show sz a + sz (diff a' a) + (sz a + sz e) = sz (diff a' a) + sz e + 2 * sz a by ring,
    pow_add, pow_mul]
  simp

/-- **S6.10(a), summed** (the form used to verify (eq:diag)). -/
theorem sum_sups_priorFn_le (ρ : ∀ j, Ω j → ℝ) (hρ : ∀ j ω, 0 < ρ j ω)
    (Dw : ∀ j, Ω j → Finset V) (G : Finset V → ℂ) (D : Finset V) (a : Asg Ω) (k : ℕ) :
    ∑ a' ∈ (sups a).filter (fun a' => sz a' = sz a + k),
        wt ρ a' * ‖mdiff (priorFn Dw G D) a a'‖ ^ 2
      ≤ wt ρ a * ∑ e ∈ univ.filter (fun e => sz e = k),
          wt ρ e * ‖mdiff (priorFn Dw G (D ∪ U Dw a)) emp e‖ ^ 2 := by
  rw [sum_filter, sum_sups_shift, mul_sum, ← sum_filter]
  rw [← sum_filter_add_sum_filter_not (univ.filter fun e => sz e = k) (fun e => Disj a e)]
  have h0 : 0 ≤ ∑ e ∈ (univ.filter fun e => sz e = k).filter (fun e => ¬ Disj a e),
      wt ρ a * (wt ρ e * ‖mdiff (priorFn Dw G (D ∪ U Dw a)) emp e‖ ^ 2) :=
    sum_nonneg fun e _ => mul_nonneg (wt_pos hρ a).le
      (mul_nonneg (wt_pos hρ e).le (sq_nonneg _))
  refine le_trans (le_of_eq ?_) (le_add_of_nonneg_right h0)
  simp only [filter_filter]
  rw [sum_filter, sum_filter]
  refine sum_congr rfl fun e _ => ?_
  by_cases hd : Disj a e
  · by_cases hk : sz e = k
    · have h1 : sz (union a e) = sz a + k := by rw [sz_union hd]; omega
      rw [if_pos ⟨hd, h1⟩, if_pos ⟨hk, hd⟩, wt_union ρ hd,
        mdiff_priorFn_shift Dw G D (sub_union a e), diff_union hd]
      ring
    · have h1 : ¬ (sz (union a e) = sz a + k) := by rw [sz_union hd]; omega
      rw [if_neg (fun h' => h1 h'.2), if_neg (fun h' => hk h'.1)]
  · rw [if_neg (fun h' => hd h'.1), if_neg (fun h' => hd h'.2)]

/-! ### Counting the added word (S6.12 Step 3) -/

/-- Each `q`-word assignment arises from `q` choices of the added word. -/
theorem sum_add_word (ρ : ∀ j, Ω j → ℝ) (q : ℕ) (H : Asg Ω → ℝ) :
    ∑ j, ∑ ω, ρ j ω * ∑ a ∈ univ.filter (fun a : Asg Ω => sz a + 1 = q ∧ a j = none),
        wt ρ a * H (update a j (some ω))
      = q * ∑ b ∈ univ.filter (fun b : Asg Ω => sz b = q), wt ρ b * H b := by
  have step : ∀ j, ∑ ω, ρ j ω * ∑ a ∈ univ.filter (fun a : Asg Ω => sz a + 1 = q ∧ a j = none),
      wt ρ a * H (update a j (some ω))
      = ∑ b ∈ univ.filter (fun b : Asg Ω => sz b = q ∧ b j ≠ none), wt ρ b * H b := by
    intro j
    simp only [mul_sum]
    rw [← sum_product']
    refine sum_bij' (fun x _ => update x.2 j (some x.1))
      (fun b hb => ((b j).get (Option.isSome_iff_ne_none.mpr (mem_filter.mp hb).2.2),
        update b j none)) (fun x hx => ?_) (fun b hb => ?_) (fun x hx => ?_) (fun b hb => ?_)
      (fun x hx => ?_)
    · simp only [mem_product, mem_filter, mem_univ, true_and] at hx
      simp only [mem_filter, mem_univ, true_and, update_self, ne_eq, reduceCtorEq,
        not_false_eq_true, and_true]
      rw [sz_update_some hx.2]; exact hx.1
    · simp only [mem_filter, mem_univ, true_and] at hb
      simp only [mem_product, mem_univ, mem_filter, true_and, update_self, and_true]
      have hj : j ∈ supp b := mem_supp.mpr hb.2
      have : supp (update b j none) = (supp b).erase j := by
        ext i
        rw [mem_erase, mem_supp, mem_supp]
        by_cases hij : i = j
        · subst hij; simp
        · rw [update_of_ne hij]; simp [hij]
      rw [sz, this, card_erase_of_mem hj, ← sz]
      have : 1 ≤ sz b := card_pos.mpr ⟨j, hj⟩
      omega
    · simp only [mem_product, mem_filter, mem_univ, true_and] at hx
      ext1
      · simp
      · simp only [update_idem]
        rw [← hx.2, update_eq_self]
    · simp only [mem_filter, mem_univ, true_and] at hb
      simp only [update_idem, Option.some_get, update_eq_self]
    · simp only [mem_product, mem_filter, mem_univ, true_and] at hx
      rw [wt_update_some ρ hx.2]; ring
  rw [sum_congr rfl fun j _ => step j]
  rw [sum_comm' (t' := univ.filter (fun b : Asg Ω => sz b = q)) (s' := fun b => supp b)]
  · rw [mul_sum]
    refine sum_congr rfl fun b hb => ?_
    rw [sum_const, nsmul_eq_mul, ← sz, (mem_filter.mp hb).2]
  · intro j b
    simp only [mem_univ, true_and, mem_filter, mem_supp]
    tauto

end CriticalCounting.Walks.Prop31.Lift
