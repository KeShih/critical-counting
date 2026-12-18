import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic

/-!
# Walks Prop 3.1, lane L6: assignments of independent words (blueprint B2, O4, O7)

Paper (*Critical Ising and hard-core counting by compressing walks*, §6, tex 474–480):

> Let `χ_j` be the independent words. Set `ℋ_s = ⊕_{|T| ≤ s} L²(χ_T)` with product probabilities
> on each summand. [...] Its components are mixed differences
> `∂_Q f(T) = Σ_{I ⊆ Q} (−1)^{|Q∖I|} f(T ∪ I)`.

Blueprint B2 O4: an *assignment* is `a ∈ Π_j (Ω_j ⊔ {none})`, its support `T(a)`, weight
`π(a) = Π_{j ∈ T(a)} ρ_j(a_j)`; O7: mixed differences.

## Representation (deviation in form only)

* `Asg Ω = (j : ι) → Option (Ω j)` with a general finite index type `ι` of word types.
* Instead of pairs `(b, q)` with disjoint supports we use the **sub-assignment order**
  `b ≼ a` (`Asg.Sub b a`: `b` agrees with `a` wherever `b` is present). Then
  `Σ_{I ⊆ T(a)} F(a|_I) = Σ_{b ≼ a} F(b)` (`sum_subs`), and the paper's `∂_q f(b)` (with `q`
  disjoint from `b`) is `mdiff f b (b ⊔ q)`, where for `b ≼ a`
  `mdiff f b a = Σ_{b ≼ c ≼ a} (−1)^{|a|+|c|} f(c)` (defined in `Phi.lean`).
* `Asg.U Dw a = ⋃_{j ∈ T(a)} Dw_j(a_j)`: the vacancies imposed by `a` (B2 O4).

## Main facts

`sum_subs` (sub-assignments ↔ subsets of the support), `sum_ivl` (intervals), `sum_ivl_sign`
(Möbius: `Σ_{b ≼ c ≼ a} (−1)^{|c|+|b|} = [b = a]`), `sum_subs_subs` (exchange of a double sum over
`c ≼ a`, `b ≼ c`), `card_subs_sz` (`#{b ≼ a : |b| + k = |a|} = C(|a|, k)`), `sum_sups_shift`
(`a' ≽ a` ↔ `e` disjoint from `a`, `a' = a ⊔ e`), `wt_union`, `U_union`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CriticalCounting.Walks.Prop31.Lift

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*}

/-- An assignment of values to (some of) the word types. -/
abbrev Asg (Ω : ι → Type*) := (j : ι) → Option (Ω j)

namespace Asg

/-- The support `T(a)`. -/
def supp (a : Asg Ω) : Finset ι := univ.filter fun j => (a j).isSome

/-- `|T(a)|`. -/
def sz (a : Asg Ω) : ℕ := (supp a).card

/-- The empty assignment. -/
def emp : Asg Ω := fun _ => none

/-- Sub-assignment: `b ≼ a`. -/
def Sub (b a : Asg Ω) : Prop := ∀ j, b j = none ∨ b j = a j

instance [∀ j, DecidableEq (Ω j)] (b a : Asg Ω) : Decidable (Sub b a) := by
  unfold Sub; infer_instance

/-- Restriction `a|_I`. -/
def restr (a : Asg Ω) (I : Finset ι) : Asg Ω := fun j => if j ∈ I then a j else none

/-- Union `b ⊔ q` (values of `b` take precedence; used for disjoint supports). -/
def union (b q : Asg Ω) : Asg Ω := fun j => if (b j).isSome then b j else q j

/-- Difference `a ∖ b`: the coordinates of `a` outside the support of `b`. -/
def diff (a b : Asg Ω) : Asg Ω := fun j => if (b j).isSome then none else a j

/-- Disjoint supports. -/
def Disj (b q : Asg Ω) : Prop := ∀ j, b j = none ∨ q j = none

instance [∀ j, DecidableEq (Ω j)] (b q : Asg Ω) : Decidable (Disj b q) := by
  unfold Disj; infer_instance

lemma mem_supp {a : Asg Ω} {j : ι} : j ∈ supp a ↔ a j ≠ none := by
  simp [supp, Option.isSome_iff_ne_none]

lemma not_mem_supp {a : Asg Ω} {j : ι} : j ∉ supp a ↔ a j = none := by
  rw [mem_supp, not_not]

@[simp] lemma supp_emp : supp (emp : Asg Ω) = ∅ := by
  ext j; simp [supp, emp]

@[simp] lemma sz_emp : sz (emp : Asg Ω) = 0 := by simp [sz]

lemma sub_refl (a : Asg Ω) : Sub a a := fun _ => Or.inr rfl

lemma sub_trans {a b c : Asg Ω} (h1 : Sub c b) (h2 : Sub b a) : Sub c a := by
  intro j
  rcases h1 j with h | h
  · exact Or.inl h
  · rcases h2 j with h' | h'
    · exact Or.inl (h.trans h')
    · exact Or.inr (h.trans h')

lemma emp_sub (a : Asg Ω) : Sub emp a := fun _ => Or.inl rfl

lemma supp_subset_of_sub {a b : Asg Ω} (h : Sub b a) : supp b ⊆ supp a := by
  intro j hj
  rw [mem_supp] at hj ⊢
  rcases h j with h' | h'
  · exact absurd h' hj
  · rwa [← h']

lemma sz_le_of_sub {a b : Asg Ω} (h : Sub b a) : sz b ≤ sz a :=
  card_le_card (supp_subset_of_sub h)

lemma eq_of_sub_of_supp {a b : Asg Ω} (h : Sub b a) (hs : supp a ⊆ supp b) : b = a := by
  funext j
  rcases h j with h' | h'
  · have : j ∉ supp b := not_mem_supp.mpr h'
    have : j ∉ supp a := fun ha => this (hs ha)
    rw [h', not_mem_supp.mp this]
  · exact h'

lemma eq_of_sub_of_sz {a b : Asg Ω} (h : Sub b a) (hs : sz a ≤ sz b) : b = a :=
  eq_of_sub_of_supp h (eq_of_subset_of_card_le (supp_subset_of_sub h) hs).symm.subset

lemma sub_antisymm {a b : Asg Ω} (h1 : Sub b a) (h2 : Sub a b) : b = a :=
  eq_of_sub_of_supp h1 (supp_subset_of_sub h2)

lemma sub_emp_iff {a : Asg Ω} : Sub a emp ↔ a = emp := by
  constructor
  · intro h; exact (sub_antisymm (emp_sub a) h).symm
  · rintro rfl; exact sub_refl _

/-! ### Restriction -/

lemma supp_restr (a : Asg Ω) (I : Finset ι) : supp (restr a I) = supp a ∩ I := by
  ext j
  rw [mem_inter, mem_supp, mem_supp]
  unfold restr
  by_cases hj : j ∈ I <;> simp [hj]

lemma restr_sub (a : Asg Ω) (I : Finset ι) : Sub (restr a I) a := by
  intro j; unfold restr; split_ifs <;> simp

lemma restr_supp {a b : Asg Ω} (h : Sub b a) : restr a (supp b) = b := by
  funext j
  unfold restr
  split_ifs with hj
  · rcases h j with h' | h'
    · exact absurd h' (mem_supp.mp hj)
    · exact h'.symm
  · exact (not_mem_supp.mp hj).symm

lemma sz_restr {a : Asg Ω} {I : Finset ι} (hI : I ⊆ supp a) : sz (restr a I) = I.card := by
  rw [sz, supp_restr, inter_eq_right.mpr hI]

/-! ### Sums over sub-assignments and intervals -/

variable [∀ j, DecidableEq (Ω j)] [∀ j, Fintype (Ω j)]

/-- The sub-assignments of `a`. -/
def subs (a : Asg Ω) : Finset (Asg Ω) := univ.filter fun b => Sub b a

/-- The super-assignments of `b`. -/
def sups (b : Asg Ω) : Finset (Asg Ω) := univ.filter fun a => Sub b a

/-- The interval `[b, a]`. -/
def ivl (b a : Asg Ω) : Finset (Asg Ω) := univ.filter fun c => Sub b c ∧ Sub c a

/-- Assignments with at most `s` words: the index set of `ℋ_s`. -/
def As (s : ℕ) : Finset (Asg Ω) := univ.filter fun a => sz a ≤ s

@[simp] lemma mem_subs {a b : Asg Ω} : b ∈ subs a ↔ Sub b a := by simp [subs]
@[simp] lemma mem_sups {a b : Asg Ω} : a ∈ sups b ↔ Sub b a := by simp [sups]
@[simp] lemma mem_ivl {a b c : Asg Ω} : c ∈ ivl b a ↔ Sub b c ∧ Sub c a := by simp [ivl]
@[simp] lemma mem_As {a : Asg Ω} {s : ℕ} : a ∈ As s ↔ sz a ≤ s := by simp [As]

lemma ivl_emp (a : Asg Ω) : ivl emp a = subs a := by
  ext c; simp [emp_sub]

/-- Sub-assignments of `a` ↔ subsets of its support. -/
lemma sum_subs {M : Type*} [AddCommMonoid M] (a : Asg Ω) (F : Asg Ω → M) :
    ∑ b ∈ subs a, F b = ∑ I ∈ (supp a).powerset, F (restr a I) := by
  refine sum_nbij' supp (restr a) (fun b hb => ?_) (fun I _ => ?_) (fun b hb => ?_)
    (fun I hI => ?_) (fun b hb => ?_)
  · exact mem_powerset.mpr (supp_subset_of_sub (mem_subs.mp hb))
  · exact mem_subs.mpr (restr_sub a I)
  · exact restr_supp (mem_subs.mp hb)
  · rw [supp_restr, inter_eq_right.mpr (mem_powerset.mp hI)]
  · rw [restr_supp (mem_subs.mp hb)]

/-- The interval `[b, a]` ↔ subsets of `T(a) ∖ T(b)`. -/
lemma sum_ivl {M : Type*} [AddCommMonoid M] {a b : Asg Ω} (h : Sub b a) (F : Asg Ω → M) :
    ∑ c ∈ ivl b a, F c = ∑ K ∈ (supp a \ supp b).powerset, F (restr a (supp b ∪ K)) := by
  have hba := supp_subset_of_sub h
  refine sum_nbij' (fun c => supp c \ supp b) (fun K => restr a (supp b ∪ K))
    (fun c hc => ?_) (fun K hK => ?_) (fun c hc => ?_) (fun K hK => ?_) (fun c hc => ?_)
  · rw [mem_ivl] at hc
    exact mem_powerset.mpr (sdiff_subset_sdiff (supp_subset_of_sub hc.2) le_rfl)
  · rw [mem_ivl]
    refine ⟨fun j => ?_, restr_sub _ _⟩
    rcases h j with h' | h'
    · exact Or.inl h'
    · by_cases hj : b j = none
      · exact Or.inl hj
      · right
        have : j ∈ supp b := mem_supp.mpr hj
        simp [restr, this, h']
  · rw [mem_ivl] at hc
    have : supp b ∪ (supp c \ supp b) = supp c :=
      union_sdiff_of_subset (supp_subset_of_sub hc.1)
    rw [this, restr_supp hc.2]
  · have hK' := mem_powerset.mp hK
    rw [supp_restr]
    ext j
    simp only [mem_sdiff, mem_inter, mem_union]
    constructor
    · rintro ⟨⟨_, h1 | h1⟩, h2⟩
      · exact absurd h1 h2
      · exact h1
    · intro hj
      have := hK' hj
      rw [mem_sdiff] at this
      exact ⟨⟨this.1, Or.inr hj⟩, this.2⟩
  · rw [mem_ivl] at hc
    have : supp b ∪ (supp c \ supp b) = supp c :=
      union_sdiff_of_subset (supp_subset_of_sub hc.1)
    rw [this, restr_supp hc.2]

lemma sz_restr_union {a b : Asg Ω} (h : Sub b a) {K : Finset ι} (hK : K ⊆ supp a \ supp b) :
    sz (restr a (supp b ∪ K)) = sz b + K.card := by
  have hba := supp_subset_of_sub h
  rw [sz_restr (union_subset hba (hK.trans sdiff_subset)), card_union_of_disjoint, sz]
  exact disjoint_left.mpr fun j hj hjK => (mem_sdiff.mp (hK hjK)).2 hj

/-- **Möbius** on intervals: `Σ_{b ≼ c ≼ a} (−1)^{|c| + |b|} = [b = a]`. -/
lemma sum_ivl_sign {R : Type*} [CommRing R] {a b : Asg Ω} (h : Sub b a) :
    ∑ c ∈ ivl b a, (-1 : R) ^ (sz c + sz b) = if b = a then 1 else 0 := by
  rw [sum_ivl h]
  have e1 : ∀ K ∈ (supp a \ supp b).powerset,
      (-1 : R) ^ (sz (restr a (supp b ∪ K)) + sz b) = ((-1 : ℤ) ^ K.card : ℤ) := by
    intro K hK
    rw [sz_restr_union h (mem_powerset.mp hK)]
    push_cast
    rw [show sz b + K.card + sz b = K.card + 2 * sz b by ring, pow_add, pow_mul]
    simp
  rw [sum_congr rfl e1, ← Int.cast_sum, sum_powerset_neg_one_pow_card]
  have : supp a \ supp b = ∅ ↔ b = a := by
    rw [sdiff_eq_empty_iff_subset]
    exact ⟨eq_of_sub_of_supp h, fun e => e ▸ subset_refl _⟩
  by_cases hab : b = a
  · rw [if_pos (this.mpr hab), if_pos hab]; simp
  · rw [if_neg (fun e => hab (this.mp e)), if_neg hab]; simp

/-- Exchange of the double sum over `b ≼ c ≼ a`. -/
lemma sum_subs_subs {M : Type*} [AddCommMonoid M] (a : Asg Ω) (F : Asg Ω → Asg Ω → M) :
    ∑ c ∈ subs a, ∑ b ∈ subs c, F b c = ∑ b ∈ subs a, ∑ c ∈ ivl b a, F b c := by
  refine sum_comm' fun c b => ?_
  simp only [mem_subs, mem_ivl]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨⟨h2, h1⟩, sub_trans h2 h1⟩
  · rintro ⟨⟨h1, h2⟩, _⟩; exact ⟨h2, h1⟩

/-- Exchange of a double sum over pairs `b ≼ a` inside `𝒜_s`. -/
lemma sum_As_sups {M : Type*} [AddCommMonoid M] (s : ℕ) (F : Asg Ω → Asg Ω → M) :
    ∑ b ∈ As s, ∑ a ∈ (sups b).filter (fun a => sz a ≤ s), F b a
      = ∑ a ∈ As s, ∑ b ∈ subs a, F b a := by
  refine sum_comm' fun b a => ?_
  simp only [mem_As, mem_filter, mem_sups, mem_subs]
  constructor
  · rintro ⟨_, h1, h2⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨(sz_le_of_sub h1).trans h2, h1, h2⟩

/-- `#{b ≼ a : |b| + k = |a|} = C(|a|, k)`. -/
lemma card_subs_sz (a : Asg Ω) {k : ℕ} (hk : k ≤ sz a) :
    ((subs a).filter fun b => sz b + k = sz a).card = (sz a).choose k := by
  rw [card_eq_sum_ones, sum_filter, sum_subs]
  have e : ∀ I ∈ (supp a).powerset, (if sz (restr a I) + k = sz a then 1 else 0)
      = if I.card = sz a - k then 1 else 0 := by
    intro I hI
    rw [sz_restr (mem_powerset.mp hI)]
    congr 1
    apply propext; omega
  rw [sum_congr rfl e, ← sum_filter, ← card_eq_sum_ones, ← powersetCard_eq_filter,
    card_powersetCard, sz, Nat.choose_symm (by rw [← sz]; exact hk)]

/-! ### Union, difference, disjointness -/

lemma sub_union (b q : Asg Ω) : Sub b (union b q) := by
  intro j
  by_cases h : (b j).isSome
  · right; simp [union, h]
  · left; simpa using h

lemma union_diff {a a' : Asg Ω} (h : Sub a a') : union a (diff a' a) = a' := by
  funext j
  unfold union diff
  by_cases hj : (a j).isSome
  · rw [if_pos hj]
    rcases h j with h' | h'
    · rw [h'] at hj; simp at hj
    · exact h'
  · rw [if_neg hj, if_neg hj]

lemma disj_diff (a a' : Asg Ω) : Disj a (diff a' a) := by
  intro j
  by_cases hj : (a j).isSome
  · right; simp [diff, hj]
  · left; simpa using hj

lemma diff_union {a e : Asg Ω} (h : Disj a e) : diff (union a e) a = e := by
  funext j
  simp only [union, diff]
  by_cases hj : (a j).isSome
  · rw [if_pos hj]
    rcases h j with h' | h'
    · rw [h'] at hj; simp at hj
    · exact h'.symm
  · rw [if_neg hj, if_neg hj]

lemma supp_union (a e : Asg Ω) : supp (union a e) = supp a ∪ supp e := by
  ext j
  simp only [mem_union, mem_supp]
  unfold union
  by_cases hj : (a j).isSome
  · rw [if_pos hj]; simp only [Option.isSome_iff_ne_none] at hj; tauto
  · rw [if_neg hj]; simp only [Option.isSome_iff_ne_none, not_not] at hj; simp [hj]

lemma sz_union {a e : Asg Ω} (h : Disj a e) : sz (union a e) = sz a + sz e := by
  rw [sz, supp_union a e, card_union_of_disjoint, sz, sz]
  exact disjoint_left.mpr fun j h1 h2 => by
    rw [mem_supp] at h1 h2
    rcases h j with h' | h'
    · exact h1 h'
    · exact h2 h'

/-- Super-assignments of `a` ↔ assignments disjoint from `a` (`a' = a ⊔ e`). -/
lemma sum_sups_shift {M : Type*} [AddCommMonoid M] (a : Asg Ω) (F : Asg Ω → M) :
    ∑ a' ∈ sups a, F a' = ∑ e ∈ univ.filter (fun e => Disj a e), F (union a e) := by
  refine sum_nbij' (fun a' => diff a' a) (fun e => union a e) (fun a' _ => ?_) (fun e _ => ?_)
    (fun a' ha' => ?_) (fun e he => ?_) (fun a' ha' => ?_)
  · simpa using disj_diff a a'
  · simpa using sub_union a e
  · exact union_diff (mem_sups.mp ha')
  · exact diff_union (by simpa using he)
  · rw [union_diff (mem_sups.mp ha')]

/-- The interval `[a, a']` ↔ sub-assignments of `a' ∖ a`. -/
lemma sum_ivl_shift {M : Type*} [AddCommMonoid M] {a a' : Asg Ω} (h : Sub a a')
    (F : Asg Ω → M) :
    ∑ c ∈ ivl a a', F c = ∑ e ∈ subs (diff a' a), F (union a e) := by
  refine sum_nbij' (fun c => diff c a) (fun e => union a e) (fun c hc => ?_) (fun e he => ?_)
    (fun c hc => ?_) (fun e he => ?_) (fun c hc => ?_)
  · rw [mem_ivl] at hc
    rw [mem_subs]
    intro j
    unfold diff
    by_cases hj : (a j).isSome
    · simp [hj]
    · rw [if_neg hj, if_neg hj]; exact hc.2 j
  · rw [mem_subs] at he
    rw [mem_ivl]
    refine ⟨sub_union a e, ?_⟩
    have := sub_trans he (show Sub (diff a' a) (diff a' a) from sub_refl _)
    intro j
    unfold union
    by_cases hj : (a j).isSome
    · rw [if_pos hj]; exact h j
    · rw [if_neg hj]
      rcases he j with h' | h'
      · exact Or.inl h'
      · right; rw [h']; simp [diff, hj]
  · rw [mem_ivl] at hc; exact union_diff hc.1
  · rw [mem_subs] at he
    refine diff_union fun j => ?_
    rcases he j with h' | h'
    · exact Or.inr h'
    · by_cases hj : (a j).isSome
      · right; rw [h']; simp [diff, hj]
      · left; simpa using hj
  · rw [mem_ivl] at hc; rw [union_diff hc.1]

lemma disj_of_sub_diff {a a' e : Asg Ω} (he : Sub e (diff a' a)) : Disj a e := by
  intro j
  rcases he j with h' | h'
  · exact Or.inr h'
  · by_cases hj : (a j).isSome
    · right; rw [h']; simp [diff, hj]
    · left; simpa using hj

lemma sz_diff {a a' : Asg Ω} (h : Sub a a') : sz a' = sz a + sz (diff a' a) := by
  conv_lhs => rw [← union_diff h]
  exact sz_union (disj_diff a a')

/-! ### Weights -/

/-- The weight of one coordinate: `1` if absent, `ρ_j(ω)` if present. -/
def optW (ρ : ∀ j, Ω j → ℝ) (j : ι) : Option (Ω j) → ℝ
  | none => 1
  | some ω => ρ j ω

/-- `π(a) = Π_{j ∈ T(a)} ρ_j(a_j)`. -/
def wt (ρ : ∀ j, Ω j → ℝ) (a : Asg Ω) : ℝ := ∏ j, optW ρ j (a j)

lemma wt_pos {ρ : ∀ j, Ω j → ℝ} (hρ : ∀ j ω, 0 < ρ j ω) (a : Asg Ω) : 0 < wt ρ a := by
  refine prod_pos fun j _ => ?_
  cases h : a j with
  | none => simp [optW]
  | some ω => simpa [optW] using hρ j ω

@[simp] lemma wt_emp (ρ : ∀ j, Ω j → ℝ) : wt ρ (emp : Asg Ω) = 1 := by
  simp [wt, emp, optW]

lemma wt_union (ρ : ∀ j, Ω j → ℝ) {a e : Asg Ω} (h : Disj a e) :
    wt ρ (union a e) = wt ρ a * wt ρ e := by
  rw [wt, wt, wt, ← prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  unfold union
  rcases h j with h' | h'
  · simp [h', optW]
  · by_cases hj : (a j).isSome
    · rw [if_pos hj, h']; simp [optW]
    · rw [if_neg hj]; simp only [Option.not_isSome_iff_eq_none] at hj; rw [hj]; simp [optW]

/-! ### Vacancies imposed by an assignment -/

section Vac

variable {V : Type*} [DecidableEq V]

/-- `U(a) = ⋃_{j ∈ T(a)} Dw_j(a_j)`. -/
def U (Dw : ∀ j, Ω j → Finset V) (a : Asg Ω) : Finset V :=
  univ.biUnion fun j => (a j).elim ∅ (Dw j)

@[simp] lemma U_emp (Dw : ∀ j, Ω j → Finset V) : U Dw (emp : Asg Ω) = ∅ := by
  ext v; simp [U, emp]

lemma U_union (Dw : ∀ j, Ω j → Finset V) {a e : Asg Ω} (h : Disj a e) :
    U Dw (union a e) = U Dw a ∪ U Dw e := by
  ext v
  simp only [U, mem_union, mem_biUnion, mem_univ, true_and]
  constructor
  · rintro ⟨j, hj⟩
    unfold union at hj
    by_cases ha : (a j).isSome
    · rw [if_pos ha] at hj; exact Or.inl ⟨j, hj⟩
    · rw [if_neg ha] at hj; exact Or.inr ⟨j, hj⟩
  · rintro (⟨j, hj⟩ | ⟨j, hj⟩)
    · refine ⟨j, ?_⟩
      unfold union
      by_cases ha : (a j).isSome
      · rw [if_pos ha]; exact hj
      · simp only [Option.not_isSome_iff_eq_none] at ha; rw [ha] at hj; simp at hj
    · refine ⟨j, ?_⟩
      unfold union
      rcases h j with h' | h'
      · rw [if_neg (by simp [h'])]; exact hj
      · rw [h'] at hj; simp at hj

lemma U_mono_sub (Dw : ∀ j, Ω j → Finset V) {a b : Asg Ω} (h : Sub b a) : U Dw b ⊆ U Dw a := by
  intro v hv
  simp only [U, mem_biUnion, mem_univ, true_and] at hv ⊢
  obtain ⟨j, hj⟩ := hv
  refine ⟨j, ?_⟩
  rcases h j with h' | h'
  · rw [h'] at hj; simp at hj
  · rwa [← h']

end Vac

end Asg

end CriticalCounting.Walks.Prop31.Lift
