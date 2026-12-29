import CriticalCounting.Ising.WalkNorm.Proposal
import CriticalCounting.Ising.WalkNorm.FirstReturn

/-!
# The cycle charges of the walk-norm estimate (3): classification and first returns

Section 1.3 of *Critical Ising and Hard-Core Counting: compact self-contained proof* proves (3),
`M(r_R) ≤ C_Δ (1 − M(R))^{−2}`, by charging, at every visited vertex `x` of the walk, the cycles
`C ∋ x` to events of the walk:

> First count, at a visited `x`, cycles avoiding its incoming edge. Either orientation has
> conditional following probability comparable to `w(C)`. Following a rooted oriented cycle
> specifies a first repeat from `x`, so different oriented choices are disjoint. If its other
> vertices avoid the older prefix, it specifies a first global repeat with earlier occurrence
> `x`, which can be charged only once. Otherwise, [...] (jump intervals). [...] The initial root
> is handled by its disjoint rooted first-return events. For a cycle using the incoming edge,
> slide backward [...].

For a start `p₀` and an alive history `fs` (current position `q`, current vertex `x`) an oriented
cycle `c` rooted at `x` falls into (at least) one of the classes

* `ClassF` (*first return*): `c` can be followed from `q` (its first dart does not reverse the
  incoming dart) and its other vertices avoid the whole history;
* `ClassC` (*meets the older prefix*): `q` is an incoming dart `a`, `c` avoids the edge of `a`
  (first dart `≠ rev a`, last dart `≠ a`) and some other vertex of `c` lies on the history;
* `ClassB` (*uses the incoming edge*): `fs ≠ []` and the last dart of `c` is the incoming dart;

or (`c` leaves `x` backwards along the incoming dart) its reversal is in `ClassF ∪ ClassB`
(`sum_OCyc_le`).  `chargeF`, `chargeC`, `chargeB` are the expected sums over the epoch of the
corresponding parts of `∑_{c ∋ x} wexp R c`.

## Main results

* `val_rR_le_charges`: `E ∑_{t<T} r_R(X_t) ≤ chargeF + chargeC/2 + chargeB` (classification;
  `r_R` is half the oriented sum).
* `chargeF_le`: **first-return charge**, `chargeF ≤ 3d · E e^{S} ≤ 3d (1 − M(R))^{−1}`
  (the loose root, the start dart and the avoid-incoming cycles avoiding the older prefix).

## Deviations

* The start dart `e₀` of a dart start is handled like the loose root: cycles through `e₀` are
  first-return events (the paper only mentions the loose root).
* Cycles leaving `x` backwards along the incoming dart are mapped to their reversals instead of
  being slid back directly.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CriticalCounting.Ising.WalkNorm

open CriticalCounting.Ising.Proposal WeightedMultigraph

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] {Δ : ℕ}
variable (H : WeightedMultigraph V E) (pf ps : E → Fin Δ) (hΔ : 2 ≤ Δ)
  (hinj : Function.Injective (H.endPort pf ps)) (U : Finset (V × Fin Δ))

local notation "K" => propChain H pf ps hΔ hinj U
local notation "N" => Fintype.card (V × Fin Δ)

/-! ### Classes of cycles at a history -/

/-- The other vertices of `c` (all but the root, which is the head of its last dart) avoid the
whole history `fs`. -/
def Fresh (p₀ : (V × Fin Δ) ⊕ XDart V E Δ) (fs c : List (XDart V E Δ)) : Prop :=
  ∀ v ∈ c.dropLast.map (dartHead (H.expand Δ pf ps)), v ∉ (K).trace p₀ fs

/-- First-return class. -/
def ClassF (p₀ : (V × Fin Δ) ⊕ XDart V E Δ) (fs c : List (XDart V E Δ)) : Prop :=
  Followable (endPos p₀ fs) c ∧ Fresh H pf ps hΔ hinj U p₀ fs c

/-- The class of cycles avoiding the incoming edge and meeting the older prefix (handled in the
paper by orientation coupling and jump intervals). -/
def ClassC (p₀ : (V × Fin Δ) ⊕ XDart V E Δ) (fs c : List (XDart V E Δ)) : Prop :=
  (∃ a, endPos p₀ fs = Sum.inr a ∧ (∀ f ∈ c.head?, f ≠ rev a) ∧ (∀ l ∈ c.getLast?, l ≠ a)) ∧
    ¬ Fresh H pf ps hΔ hinj U p₀ fs c

/-- The class of cycles using the incoming edge, entering the current vertex through it (handled
by sliding back). -/
def ClassB (fs c : List (XDart V E Δ)) : Prop := fs ≠ [] ∧ c.getLast? = fs.getLast?

open Classical in
/-- The expected sum over the epoch from `p₀` of the `wexp`-mass of the cycles at the current
vertex in the class `P`. -/
def charge (P : List (XDart V E Δ) → List (XDart V E Δ) → Prop) (p₀ : (V × Fin Δ) ⊕ XDart V E Δ)
    (R : V × Fin Δ → ℝ) : ℝ :=
  ∑ fs ∈ words (XDart V E Δ) N, if (K).Alive ∅ p₀ fs then (K).pathProb p₀ fs *
    ∑ c ∈ (OCyc H pf ps U ((K).vert (endPos p₀ fs))).filter (P fs), wexp H pf ps R c else 0

/-- First-return charge. -/
def chargeF (p₀ : (V × Fin Δ) ⊕ XDart V E Δ) (R : V × Fin Δ → ℝ) : ℝ :=
  charge H pf ps hΔ hinj U (ClassF H pf ps hΔ hinj U p₀) p₀ R

/-- Charge of the avoid-incoming cycles meeting the older prefix. -/
def chargeC (p₀ : (V × Fin Δ) ⊕ XDart V E Δ) (R : V × Fin Δ → ℝ) : ℝ :=
  charge H pf ps hΔ hinj U (ClassC H pf ps hΔ hinj U p₀) p₀ R

/-- Charge of the cycles entering the current vertex through the incoming dart. -/
def chargeB (p₀ : (V × Fin Δ) ⊕ XDart V E Δ) (R : V × Fin Δ → ℝ) : ℝ :=
  charge H pf ps hΔ hinj U ClassB p₀ R

lemma charge_nonneg (P : List (XDart V E Δ) → List (XDart V E Δ) → Prop)
    (p₀ : (V × Fin Δ) ⊕ XDart V E Δ) (R : V × Fin Δ → ℝ) :
    0 ≤ charge H pf ps hΔ hinj U P p₀ R := by
  classical
  unfold charge
  refine sum_nonneg fun fs _ => ?_
  split_ifs
  · exact mul_nonneg ((K).pathProb_nonneg _ _)
      (sum_nonneg fun c _ => wexp_nonneg H pf ps hΔ R c)
  · exact le_rfl

/-! ### Basic facts about the proposal chain -/

lemma vert_inl' (x : V × Fin Δ) : (K).vert (Sum.inl x) = x := rfl

lemma vert_inr' (e : XDart V E Δ) : (K).vert (Sum.inr e) = dartHead (H.expand Δ pf ps) e := rfl

/-- A step of positive probability leaves the current vertex and does not backtrack. -/
lemma tail_of_law_ne_zero {q : (V × Fin Δ) ⊕ XDart V E Δ} {f : XDart V E Δ}
    (hf : (K).law q f ≠ 0) :
    dartTail (H.expand Δ pf ps) f = (K).vert q ∧ ∀ e, q = Sum.inr e → f ≠ rev e := by
  rcases q with x | e
  · simp only [propChain_law_inl, rootLaw] at hf
    split_ifs at hf with h
    · exact ⟨h.1, fun e he => Sum.inl_ne_inr he |>.elim⟩
    · exact absurd rfl hf
  · simp only [propChain_law_inr, proposal] at hf
    split_ifs at hf with h
    · refine ⟨h.1, fun e' he => ?_⟩
      cases he
      exact h.2.1
    · exact absurd rfl hf

/-- The root of a cycle is not among its other vertices. -/
lemma root_not_mem_dropLast {x : V × Fin Δ} {c : List (XDart V E Δ)} (hc : IsOCyc H pf ps U x c) :
    x ∉ c.dropLast.map (dartHead (H.expand Δ pf ps)) := by
  intro hx
  have hnd := hc.nodup
  rw [← List.dropLast_append_getLast hc.ne_nil, List.map_append, List.nodup_append] at hnd
  exact hnd.2.2 _ hx _ (by simp [hc.head_getLast]) rfl

/-- At the start of the epoch every cycle is fresh. -/
lemma fresh_nil (p₀ : (V × Fin Δ) ⊕ XDart V E Δ) {c : List (XDart V E Δ)}
    (hc : IsOCyc H pf ps U ((K).vert (endPos p₀ [])) c) : Fresh H pf ps hΔ hinj U p₀ [] c := by
  intro v hv hvt
  simp only [Chain.trace, List.map_nil, List.mem_singleton] at hvt
  subst hvt
  exact root_not_mem_dropLast H pf ps U hc hv

/-! ### Classification -/

/-- If every element is in one of three classes, the sum is at most the sum of the three class
sums. -/
lemma sum_le_three {α : Type*} (S : Finset α) (g : α → ℝ) (hg : ∀ a ∈ S, 0 ≤ g a)
    (P₁ P₂ P₃ : α → Prop) [DecidablePred P₁] [DecidablePred P₂] [DecidablePred P₃]
    (h : ∀ a ∈ S, P₁ a ∨ P₂ a ∨ P₃ a) :
    ∑ a ∈ S, g a ≤ ∑ a ∈ S.filter P₁, g a + ∑ a ∈ S.filter P₂, g a + ∑ a ∈ S.filter P₃, g a := by
  rw [sum_filter, sum_filter, sum_filter, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun a ha => ?_
  have := hg a ha
  rcases h a ha with h1 | h2 | h3
  · rw [if_pos h1]; split_ifs <;> linarith
  · rw [if_pos h2]; split_ifs <;> linarith
  · rw [if_pos h3]; split_ifs <;> linarith

/-- Two-class version of `sum_le_three`. -/
lemma sum_le_two {α : Type*} (S : Finset α) (g : α → ℝ) (hg : ∀ a ∈ S, 0 ≤ g a)
    (P₁ P₂ : α → Prop) [DecidablePred P₁] [DecidablePred P₂] (h : ∀ a ∈ S, P₁ a ∨ P₂ a) :
    ∑ a ∈ S, g a ≤ ∑ a ∈ S.filter P₁, g a + ∑ a ∈ S.filter P₂, g a := by
  rw [sum_filter, sum_filter, ← sum_add_distrib]
  refine sum_le_sum fun a ha => ?_
  have := hg a ha
  rcases h a ha with h1 | h2
  · rw [if_pos h1]; split_ifs <;> linarith
  · rw [if_pos h2]; split_ifs <;> linarith

open Classical in
/-- **Classification of the cycles at a visited vertex**: for an alive history, the oriented
cycle sum is at most `2 (F-part) + (C-part) + 2 (B-part)`. -/
theorem sum_OCyc_le (p₀ : (V × Fin Δ) ⊕ XDart V E Δ) (fs : List (XDart V E Δ))
    (R : V × Fin Δ → ℝ) :
    ∑ c ∈ OCyc H pf ps U ((K).vert (endPos p₀ fs)), wexp H pf ps R c ≤
      2 * ∑ c ∈ (OCyc H pf ps U ((K).vert (endPos p₀ fs))).filter
          (ClassF H pf ps hΔ hinj U p₀ fs), wexp H pf ps R c +
        ∑ c ∈ (OCyc H pf ps U ((K).vert (endPos p₀ fs))).filter
          (ClassC H pf ps hΔ hinj U p₀ fs), wexp H pf ps R c +
        2 * ∑ c ∈ (OCyc H pf ps U ((K).vert (endPos p₀ fs))).filter (ClassB fs),
          wexp H pf ps R c := by
  classical
  set x := (K).vert (endPos p₀ fs)
  set S := OCyc H pf ps U x
  set g := wexp H pf ps R
  have hg : ∀ c ∈ S, 0 ≤ g c := fun c _ => wexp_nonneg H pf ps hΔ R c
  -- cycles leaving backwards along the incoming dart, and cycles entering through it
  let Rv : List (XDart V E Δ) → Prop := fun c =>
    ∃ a : XDart V E Δ, endPos p₀ fs = Sum.inr a ∧ c.head? = some (rev a)
  let Ls : List (XDart V E Δ) → Prop := fun c =>
    ∃ a : XDart V E Δ, endPos p₀ fs = Sum.inr a ∧ c.getLast? = some a
  -- entering through the incoming dart: first return or class B
  have hLs : ∀ c ∈ S, Ls c → ClassF H pf ps hΔ hinj U p₀ fs c ∨ ClassB fs c := by
    intro c hcS ⟨a, hq, hl⟩
    have hc := (mem_OCyc H pf ps).mp hcS
    rcases eq_or_ne fs [] with hfs | hfs
    · subst hfs
      left
      refine ⟨fun e he f hf => ?_, fresh_nil H pf ps hΔ hinj U p₀ hc⟩
      rw [hq] at he; cases he
      have hlink := hc.link_last_first
      have hl' : c.getLast hc.ne_nil = a :=
        Option.some.inj ((List.getLast?_eq_some_getLast hc.ne_nil).symm.trans hl)
      have hf' : c.head hc.ne_nil = f :=
        Option.some.inj ((List.head?_eq_some_head hc.ne_nil).symm.trans hf)
      rw [← hf', ← hl']
      exact hlink.2
    · right
      refine ⟨hfs, ?_⟩
      rw [hl, List.getLast?_eq_some_getLast hfs]
      rw [endPos_eq_inr_getLast p₀ hfs] at hq
      cases hq; rfl
  -- not leaving backwards: one of the three classes
  have hnot : ∀ c ∈ S, ¬ Rv c → ClassF H pf ps hΔ hinj U p₀ fs c ∨
      ClassC H pf ps hΔ hinj U p₀ fs c ∨ ClassB fs c := by
    intro c hcS hRv
    have hc := (mem_OCyc H pf ps).mp hcS
    have hfol : Followable (endPos p₀ fs) c := by
      intro e he f hf hfe
      exact hRv ⟨e, he, by rw [hf, hfe]⟩
    by_cases hfr : Fresh H pf ps hΔ hinj U p₀ fs c
    · exact Or.inl ⟨hfol, hfr⟩
    · -- not fresh: the position is a dart
      have hfs : fs ≠ [] := by
        rintro rfl; exact hfr (fresh_nil H pf ps hΔ hinj U p₀ hc)
      set a := fs.getLast hfs
      have hq : endPos p₀ fs = Sum.inr a := endPos_eq_inr_getLast p₀ hfs
      by_cases hla : ∀ l ∈ c.getLast?, l ≠ a
      · exact Or.inr (Or.inl ⟨⟨a, hq, fun f hf => hfol a hq f hf, hla⟩, hfr⟩)
      · push Not at hla
        obtain ⟨l, hl, rfl⟩ := hla
        rcases hLs c hcS ⟨_, hq, hl⟩ with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
  -- the reversal injection
  have hrev : ∑ c ∈ S.filter Rv, g c ≤ ∑ c ∈ S.filter Ls, g c := by
    refine sum_le_sum_of_injOn' _ _ (fun c => (c.map rev).reverse) ?_ ?_ _ _ ?_ ?_
    · intro c _ c' _ h
      have := congrArg (fun l => (l.reverse.map rev)) h
      simpa [List.map_map, Function.comp_def] using this
    · intro c hc
      obtain ⟨hcS, a, hq, hh⟩ := mem_filter.mp hc
      have hc' := (mem_OCyc H pf ps).mp hcS
      refine mem_filter.mpr ⟨(mem_OCyc H pf ps).mpr hc'.reverse, a, hq, ?_⟩
      rw [List.getLast?_reverse, List.head?_map, hh]
      simp
    · intro c hc
      have hc' := (mem_OCyc H pf ps).mp (mem_filter.mp hc).1
      show wexp H pf ps R c ≤ wexp H pf ps R ((c.map rev).reverse)
      rw [wexp_reverse H pf ps hc' R]
    · intro c _; exact wexp_nonneg H pf ps hΔ R c
  -- assemble
  have mono : ∀ (P Q : List (XDart V E Δ) → Prop) [DecidablePred P] [DecidablePred Q],
      ∑ c ∈ (S.filter Q).filter P, g c ≤ ∑ c ∈ S.filter P, g c := fun P Q _ _ =>
    sum_le_sum_of_subset_of_nonneg
      (fun c hc => by simp only [mem_filter] at hc ⊢; exact ⟨hc.1.1, hc.2⟩)
      (fun c hc _ => hg c (mem_filter.mp hc).1)
  have hsplit : ∑ c ∈ S, g c = ∑ c ∈ S.filter Rv, g c + ∑ c ∈ S.filter (fun c => ¬ Rv c), g c :=
    (sum_filter_add_sum_filter_not S Rv g).symm
  have h1 : ∑ c ∈ S.filter (fun c => ¬ Rv c), g c ≤
      ∑ c ∈ S.filter (ClassF H pf ps hΔ hinj U p₀ fs), g c +
        ∑ c ∈ S.filter (ClassC H pf ps hΔ hinj U p₀ fs), g c +
        ∑ c ∈ S.filter (ClassB fs), g c := by
    calc ∑ c ∈ S.filter (fun c => ¬ Rv c), g c
        ≤ ∑ c ∈ (S.filter (fun c => ¬ Rv c)).filter (ClassF H pf ps hΔ hinj U p₀ fs), g c +
          ∑ c ∈ (S.filter (fun c => ¬ Rv c)).filter (ClassC H pf ps hΔ hinj U p₀ fs), g c +
          ∑ c ∈ (S.filter (fun c => ¬ Rv c)).filter (ClassB fs), g c :=
          sum_le_three _ g (fun c hc => hg c (mem_filter.mp hc).1) _ _ _
            (fun c hc => hnot c (mem_filter.mp hc).1 (mem_filter.mp hc).2)
      _ ≤ _ := add_le_add (add_le_add (mono _ _) (mono _ _)) (mono _ _)
  have h2 : ∑ c ∈ S.filter Ls, g c ≤
      ∑ c ∈ S.filter (ClassF H pf ps hΔ hinj U p₀ fs), g c + ∑ c ∈ S.filter (ClassB fs), g c := by
    calc ∑ c ∈ S.filter Ls, g c
        ≤ ∑ c ∈ (S.filter Ls).filter (ClassF H pf ps hΔ hinj U p₀ fs), g c +
          ∑ c ∈ (S.filter Ls).filter (ClassB fs), g c :=
          sum_le_two _ g (fun c hc => hg c (mem_filter.mp hc).1) _ _
            (fun c hc => hLs c (mem_filter.mp hc).1 (mem_filter.mp hc).2)
      _ ≤ _ := add_le_add (mono _ _) (mono _ _)
  have hF0 : 0 ≤ ∑ c ∈ S.filter (ClassF H pf ps hΔ hinj U p₀ fs), g c :=
    sum_nonneg fun c hc => hg c (mem_filter.mp hc).1
  have hB0 : 0 ≤ ∑ c ∈ S.filter (ClassB fs), g c := sum_nonneg fun c hc => hg c (mem_filter.mp hc).1
  linarith

open Classical in
/-- **Decomposition of the walk norm of `r_R`**: `E ∑_{t<T} r_R(X_t) ≤ chargeF + chargeC/2 +
chargeB`. -/
theorem val_rR_le_charges (p₀ : (V × Fin Δ) ⊕ XDart V E Δ) (R : V × Fin Δ → ℝ) :
    (K).val (rR H pf ps U R) N ∅ p₀ ≤
      chargeF H pf ps hΔ hinj U p₀ R + chargeC H pf ps hΔ hinj U p₀ R / 2 +
        chargeB H pf ps hΔ hinj U p₀ R := by
  classical
  rw [Chain.val_eq_sum, chargeF, chargeC, chargeB, charge, charge, charge, sum_div,
    ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun fs _ => ?_
  split_ifs with ha
  · have hp := (K).pathProb_nonneg p₀ fs
    have := sum_OCyc_le H pf ps hΔ hinj U p₀ fs R
    rw [rR]
    calc (K).pathProb p₀ fs * (1 / 2 * ∑ c ∈ OCyc H pf ps U ((K).vert (endPos p₀ fs)),
          wexp H pf ps R c)
        ≤ (K).pathProb p₀ fs * (1 / 2 * (2 * ∑ c ∈ (OCyc H pf ps U ((K).vert (endPos p₀ fs))).filter
          (ClassF H pf ps hΔ hinj U p₀ fs), wexp H pf ps R c +
        ∑ c ∈ (OCyc H pf ps U ((K).vert (endPos p₀ fs))).filter
          (ClassC H pf ps hΔ hinj U p₀ fs), wexp H pf ps R c +
        2 * ∑ c ∈ (OCyc H pf ps U ((K).vert (endPos p₀ fs))).filter (ClassB fs),
          wexp H pf ps R c)) := by gcongr
      _ = _ := by ring
  · simp

/-! ### The first-return charge -/

lemma alive_append_dropLast {p₀ : (V × Fin Δ) ⊕ XDart V E Δ} {fs c : List (XDart V E Δ)}
    (ha : (K).Alive ∅ p₀ fs) {x : V × Fin Δ} (hc : IsOCyc H pf ps U x c)
    (hfr : Fresh H pf ps hΔ hinj U p₀ fs c) : (K).Alive ∅ p₀ (fs ++ c.dropLast) := by
  refine ⟨?_, fun v _ => Finset.notMem_empty v⟩
  rw [Chain.trace_append, List.nodup_append]
  refine ⟨ha.1, ?_, ?_⟩
  · have := hc.nodup
    rw [← List.dropLast_append_getLast hc.ne_nil, List.map_append] at this
    exact (List.nodup_append.mp this).1
  · intro v hv w hw hvw
    subst hvw
    exact hfr v hw hv

/-- **First-return charge** (loose root, start dart, and avoid-incoming cycles avoiding the older
prefix): `chargeF ≤ 3d · E e^{S}`, the exponential moment of the first epoch. -/
theorem chargeF_le_expM (p₀ : (V × Fin Δ) ⊕ XDart V E Δ) (R : V × Fin Δ → ℝ)
    (hR : ∀ v, 0 ≤ R v) :
    chargeF H pf ps hΔ hinj U p₀ R ≤ 3 * dR Δ * (K).expM R N ∅ p₀ := by
  classical
  have hd := dR_pos hΔ
  set Γ : List (XDart V E Δ) → Finset (List (XDart V E Δ)) := fun fs =>
    (OCyc H pf ps U ((K).vert (endPos p₀ fs))).filter (ClassF H pf ps hΔ hinj U p₀ fs)
  have hΓ : ∀ fs, (K).Alive ∅ p₀ fs → ∀ c ∈ Γ fs, c ≠ [] ∧ (K).Alive ∅ p₀ (fs ++ c.dropLast) ∧
      ∀ l ∈ c.getLast?, (K).head l = (K).vert (endPos p₀ fs) := by
    intro fs ha c hcΓ
    obtain ⟨hcS, hcF⟩ := mem_filter.mp hcΓ
    have hc := (mem_OCyc H pf ps).mp hcS
    exact ⟨hc.ne_nil, alive_append_dropLast H pf ps hΔ hinj U ha hc hcF.2, hc.root⟩
  have key := (K).firstReturn_le R p₀ Γ hΓ
  rw [chargeF, charge, mul_comm, ← div_le_iff₀ (by positivity)]
  refine le_trans ?_ key
  rw [sum_div]
  refine sum_le_sum fun fs _ => ?_
  split_ifs with ha
  · rw [mul_sum, sum_div]
    refine sum_le_sum fun c hcΓ => ?_
    obtain ⟨hcS, hcF⟩ := mem_filter.mp hcΓ
    have hc := (mem_OCyc H pf ps).mp hcS
    have hpr := inv_three_d_mul_le_pathProb H pf ps hΔ hinj U hc rfl hcF.1
    have hp := (K).pathProb_nonneg p₀ fs
    -- the exponential factor
    have hexp : Real.exp ((c.map fun f => R (dartHead (H.expand Δ pf ps) f)).sum) ≤
        Real.exp (((K).trace p₀ (fs ++ c.dropLast)).map R).sum := by
      apply Real.exp_le_exp.mpr
      rw [Chain.trace_append, List.map_append, List.sum_append]
      conv_lhs => rw [← List.dropLast_append_getLast hc.ne_nil]
      rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
        hc.head_getLast, add_comm]
      have hx : R ((K).vert (endPos p₀ fs)) ≤ (((K).trace p₀ fs).map R).sum :=
        List.single_le_sum (fun y hy => by
          obtain ⟨v, -, rfl⟩ := List.mem_map.mp hy; exact hR v) _
          (List.mem_map_of_mem ((K).vert_endPos_mem_trace p₀ fs))
      have : ((c.dropLast.map fun f => R (dartHead (H.expand Δ pf ps) f))).sum =
          ((c.dropLast.map (K).head).map R).sum := by
        rw [List.map_map]; rfl
      rw [this]
      linarith
    rw [wexp]
    have hW := wordWeight_nonneg hΔ c
    have hE := Real.exp_pos ((c.map fun f => R (dartHead (H.expand Δ pf ps) f)).sum)
    calc (K).pathProb p₀ fs * (wordWeight c *
          Real.exp ((c.map fun f => R (dartHead (H.expand Δ pf ps) f)).sum)) / (3 * dR Δ)
        = (K).pathProb p₀ fs * (wordWeight c / (3 * dR Δ)) *
          Real.exp ((c.map fun f => R (dartHead (H.expand Δ pf ps) f)).sum) := by ring
      _ ≤ (K).pathProb p₀ fs * (K).pathProb (endPos p₀ fs) c *
          Real.exp (((K).trace p₀ (fs ++ c.dropLast)).map R).sum := by
          have := (K).pathProb_nonneg (endPos p₀ fs) c
          gcongr
  · simp

/-- **First-return charge, final form**: `chargeF ≤ 3d (1 − M(R))^{−1}` for every valid start. -/
theorem chargeF_le (p₀ : (V × Fin Δ) ⊕ XDart V E Δ) (hp₀ : (K).valid p₀) (R : V × Fin Δ → ℝ)
    (hR : ∀ v, 0 ≤ R v) (hM : (K).M R < 1) :
    chargeF H pf ps hΔ hinj U p₀ R ≤ 3 * dR Δ * (1 - (K).M R)⁻¹ := by
  have hd := dR_pos hΔ
  calc chargeF H pf ps hΔ hinj U p₀ R ≤ 3 * dR Δ * (K).expM R N ∅ p₀ :=
        chargeF_le_expM H pf ps hΔ hinj U p₀ R hR
    _ ≤ 3 * dR Δ * (1 - (K).M R)⁻¹ := by
        gcongr
        exact (K).expM_le_inv hR hM le_rfl ∅ hp₀

end CriticalCounting.Ising.WalkNorm
