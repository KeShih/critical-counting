import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.List.Forall2
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Ordered child lists: geometric majorization and the marked child (§1.4)

Combinatorial core of the stability step in §1.4 of *Critical Ising and Hard-Core Counting:
compact self-contained proof* (paper lines 175–209):

> The unrestricted component has an ordered list of specified child shapes, which it places
> along its internal sites. [...] The extra inverse factors majorize arbitrary ordered child
> lists, so all child masses are bounded by `T`.

> Inserting a loss `a(v)` at one child costs at most a constant times
> `∑_{C∋x} w(C) e^{2∑_C T} ∑_C a`, by placing the marked child and summing all the other ordered
> placements.

This file contains the graph-free part: masses of finite families of ordered lists of children
(one list per site), with arbitrary repetitions and arbitrary list lengths.

## Main results

* `sum_lprod_le`: if every finite family of admissible children has total mass `≤ s < 1`, then
  every finite family of ordered lists of admissible children has total product mass
  `≤ (1 − s)⁻¹` ("the inverse factor majorizes arbitrary ordered child lists").
* `sum_lprod_sub_le`: if the children's masses are lowered from `f` to `g` (`0 ≤ g ≤ f`) with
  total loss `≤ β` over every finite admissible family, the ordered lists lose at most
  `β (1 − s)⁻²` (the marked child is placed at any position of the list; the others are summed).
* `sum_kprod_le`, `sum_kprod_sub_le`: the same for one ordered list at each site of a list of
  sites `vs`: mass `≤ ∏_{v ∈ vs} (1 − T v)⁻¹`, loss
  `≤ (∑_{v ∈ vs} a v (1 − T v)⁻¹) ∏_{v ∈ vs} (1 − T v)⁻¹`.

## Deviations

* Masses of infinite families are not used: every statement is for an arbitrary *finite* family
  (`Finset`); this is equivalent to the bound for the (nonnegative) infinite sum.
* Admissibility of a child at a site is an arbitrary predicate `Q v`; the graph-level file
  `Stability/Trees.lean` instantiates it with "valid tree of cycles rooted at `v`".
-/

noncomputable section

open Finset

namespace CriticalCounting.Ising.Stability

variable {α W : Type*}

/-- The product of `f` along an ordered list of children. -/
def lprod (f : α → ℝ) (l : List α) : ℝ := (l.map f).prod

/-- The product over the sites of the products of the ordered child lists. -/
def kprod (f : α → ℝ) (k : List (List α)) : ℝ := (k.map (lprod f)).prod

@[simp] lemma lprod_nil (f : α → ℝ) : lprod f [] = 1 := by simp [lprod]

@[simp] lemma lprod_cons (f : α → ℝ) (a : α) (l : List α) :
    lprod f (a :: l) = f a * lprod f l := by simp [lprod]

@[simp] lemma kprod_nil (f : α → ℝ) : kprod f [] = 1 := by simp [kprod]

@[simp] lemma kprod_cons (f : α → ℝ) (l : List α) (k : List (List α)) :
    kprod f (l :: k) = lprod f l * kprod f k := by simp [kprod]

lemma lprod_nonneg {f : α → ℝ} {l : List α} (h : ∀ a ∈ l, 0 ≤ f a) : 0 ≤ lprod f l := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [lprod_cons]
    exact mul_nonneg (h a List.mem_cons_self) (ih fun b hb => h b (List.mem_cons_of_mem _ hb))

lemma lprod_le_lprod {f g : α → ℝ} {l : List α} (h : ∀ a ∈ l, 0 ≤ g a ∧ g a ≤ f a) :
    lprod g l ≤ lprod f l := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h' : ∀ b ∈ l, 0 ≤ g b ∧ g b ≤ f b := fun b hb => h b (List.mem_cons_of_mem _ hb)
    rw [lprod_cons, lprod_cons]
    exact mul_le_mul (h a List.mem_cons_self).2 (ih h') (lprod_nonneg fun b hb => (h' b hb).1)
      ((h a List.mem_cons_self).1.trans (h a List.mem_cons_self).2)

lemma lprod_nonneg' {f : α → ℝ} (hf : ∀ a, 0 ≤ f a) (l : List α) : 0 ≤ lprod f l :=
  lprod_nonneg fun a _ => hf a

lemma kprod_nonneg' {f : α → ℝ} (hf : ∀ a, 0 ≤ f a) (k : List (List α)) : 0 ≤ kprod f k := by
  induction k with
  | nil => simp
  | cons l k ih => rw [kprod_cons]; exact mul_nonneg (lprod_nonneg' hf l) ih

lemma lprod_map {β : Type*} (f : α → ℝ) (φ : β → α) (l : List β) :
    lprod f (l.map φ) = lprod (f ∘ φ) l := by
  simp [lprod, List.map_map]

lemma kprod_map {β : Type*} (f : α → ℝ) (φ : β → α) (k : List (List β)) :
    kprod f (k.map (List.map φ)) = kprod (f ∘ φ) k := by
  induction k with
  | nil => simp
  | cons l k ih => rw [List.map_cons, kprod_cons, kprod_cons, ih, lprod_map]

section Sites

variable {Q : W → α → Prop}

lemma kprod_nonneg {f : α → ℝ} {vs : List W} {k : List (List α)}
    (hf : ∀ v ∈ vs, ∀ a, Q v a → 0 ≤ f a)
    (hk : List.Forall₂ (fun v l => ∀ a ∈ l, Q v a) vs k) : 0 ≤ kprod f k := by
  induction hk with
  | nil => simp
  | @cons v l vs k hl _ ih =>
    rw [kprod_cons]
    exact mul_nonneg (lprod_nonneg fun a ha => hf v List.mem_cons_self a (hl a ha))
      (ih fun u hu => hf u (List.mem_cons_of_mem _ hu))

lemma kprod_le_kprod {f g : α → ℝ} {vs : List W} {k : List (List α)}
    (hfg : ∀ v ∈ vs, ∀ a, Q v a → 0 ≤ g a ∧ g a ≤ f a)
    (hk : List.Forall₂ (fun v l => ∀ a ∈ l, Q v a) vs k) : kprod g k ≤ kprod f k := by
  induction hk with
  | nil => simp
  | @cons v l vs k hl hk ih =>
    have hfg' : ∀ u ∈ vs, ∀ a, Q u a → 0 ≤ g a ∧ g a ≤ f a :=
      fun u hu => hfg u (List.mem_cons_of_mem _ hu)
    have hv : ∀ a ∈ l, 0 ≤ g a ∧ g a ≤ f a := fun a ha => hfg v List.mem_cons_self a (hl a ha)
    rw [kprod_cons, kprod_cons]
    exact mul_le_mul (lprod_le_lprod hv) (ih hfg')
      (kprod_nonneg (fun u hu a ha => (hfg' u hu a ha).1) hk)
      (lprod_nonneg fun a ha => (hv a ha).1.trans (hv a ha).2)

end Sites

/-! ### Splitting a finite family of lists into first element and rest -/

/-- A finite family of nonempty lists, whose first elements lie in `F` and whose tails lie in
`L'`, has sum at most the sum over all pairs `F ×ˢ L'`. -/
lemma sum_le_cons {β : Type*} {h : List β → ℝ} {L : Finset (List β)} {F : Finset β}
    {L' : Finset (List β)} (hL : ∀ a l, a :: l ∈ L → a ∈ F ∧ l ∈ L') (hnil : [] ∉ L)
    (hpos : ∀ a ∈ F, ∀ l ∈ L', 0 ≤ h (a :: l)) :
    ∑ l ∈ L, h l ≤ ∑ p ∈ F ×ˢ L', h (p.1 :: p.2) := by
  classical
  have hsub : L ⊆ (F ×ˢ L').image (fun p => p.1 :: p.2) := by
    intro l hl
    cases l with
    | nil => exact absurd hl hnil
    | cons a l =>
      obtain ⟨ha, hl'⟩ := hL a l hl
      exact mem_image.mpr ⟨(a, l), mem_product.mpr ⟨ha, hl'⟩, rfl⟩
  have hinj : Set.InjOn (fun p : β × List β => p.1 :: p.2) ↑(F ×ˢ L') := by
    intro p _ q _ hpq
    simp only [List.cons.injEq] at hpq
    exact Prod.ext hpq.1 hpq.2
  calc ∑ l ∈ L, h l
      ≤ ∑ l ∈ (F ×ˢ L').image (fun p => p.1 :: p.2), h l := by
        refine sum_le_sum_of_subset_of_nonneg hsub fun l hl _ => ?_
        obtain ⟨p, hp, rfl⟩ := mem_image.mp hl
        exact hpos p.1 (mem_product.mp hp).1 p.2 (mem_product.mp hp).2
    _ = ∑ p ∈ F ×ˢ L', h (p.1 :: p.2) := sum_image hinj

/-- As `sum_le_cons`, allowing the empty list (counted once). -/
lemma sum_le_nil_add_cons {β : Type*} {h : List β → ℝ} {L : Finset (List β)} {F : Finset β}
    {L' : Finset (List β)} (hL : ∀ a l, a :: l ∈ L → a ∈ F ∧ l ∈ L') (h0 : 0 ≤ h [])
    (hpos : ∀ a ∈ F, ∀ l ∈ L', 0 ≤ h (a :: l)) :
    ∑ l ∈ L, h l ≤ h [] + ∑ p ∈ F ×ˢ L', h (p.1 :: p.2) := by
  classical
  have hcons := sum_le_cons (L := L.erase []) (h := h)
    (fun a l hal => hL a l (mem_of_mem_erase hal)) (notMem_erase _ _) hpos
  by_cases hn : [] ∈ L
  · rw [← add_sum_erase L h hn]
    exact add_le_add le_rfl hcons
  · rw [erase_eq_of_notMem hn] at hcons
    linarith

/-! ### One site: ordered lists of children -/

/-- **The inverse factor majorizes arbitrary ordered child lists.** If every finite family of
admissible children has total mass `≤ s < 1`, then every finite family of ordered lists of
admissible children has total product mass `≤ (1 − s)⁻¹`. -/
theorem sum_lprod_le (P : α → Prop) (f : α → ℝ) (hf : ∀ a, P a → 0 ≤ f a) {s : ℝ} (hs : s < 1)
    (hF : ∀ F : Finset α, (∀ a ∈ F, P a) → ∑ a ∈ F, f a ≤ s)
    (L : Finset (List α)) (hL : ∀ l ∈ L, ∀ a ∈ l, P a) :
    ∑ l ∈ L, lprod f l ≤ (1 - s)⁻¹ := by
  classical
  have hs0 : 0 ≤ s := by simpa using hF ∅ (by simp)
  have h1s : 0 < 1 - s := by linarith
  have hu1 : 1 ≤ (1 - s)⁻¹ := (one_le_inv₀ h1s).mpr (by linarith)
  suffices H : ∀ J : ℕ, ∀ L : Finset (List α), (∀ l ∈ L, l.length ≤ J ∧ ∀ a ∈ l, P a) →
      ∑ l ∈ L, lprod f l ≤ (1 - s)⁻¹ from
    H (L.sup List.length) L fun l hl => ⟨le_sup (f := List.length) hl, hL l hl⟩
  intro J
  induction J with
  | zero =>
    intro L hL
    have := sum_le_nil_add_cons (h := lprod f) (L := L) (F := ∅) (L' := ∅)
      (fun a l hal => absurd (hL _ hal).1 (by simp)) (by simp) (by simp)
    simp only [lprod_nil, empty_product, sum_empty, add_zero] at this
    linarith
  | succ J ih =>
    intro L hL
    set F := L.biUnion fun l => l.toFinset with hFdef
    set L' := L.image List.tail with hL'def
    have hFP : ∀ a ∈ F, P a := by
      intro a ha
      obtain ⟨l, hl, hal⟩ := mem_biUnion.mp ha
      exact (hL l hl).2 a (List.mem_toFinset.mp hal)
    have hL' : ∀ l ∈ L', l.length ≤ J ∧ ∀ a ∈ l, P a := by
      intro l hl
      obtain ⟨m, hm, rfl⟩ := mem_image.mp hl
      refine ⟨?_, fun a ha => (hL m hm).2 a (List.mem_of_mem_tail ha)⟩
      have := (hL m hm).1
      rw [List.length_tail]
      omega
    have hsplit := sum_le_nil_add_cons (h := lprod f) (L := L) (F := F) (L' := L')
      (fun a l hal => ⟨mem_biUnion.mpr ⟨a :: l, hal, by simp⟩, mem_image.mpr ⟨a :: l, hal, rfl⟩⟩)
      (by simp) (fun a ha l hl => by
        rw [lprod_cons]
        exact mul_nonneg (hf a (hFP a ha)) (lprod_nonneg fun b hb => hf b ((hL' l hl).2 b hb)))
    have hprod : ∑ p ∈ F ×ˢ L', lprod f (p.1 :: p.2) =
        (∑ a ∈ F, f a) * ∑ l ∈ L', lprod f l := by
      rw [sum_product, sum_mul_sum]
      simp only [lprod_cons]
    have hL'0 : 0 ≤ ∑ l ∈ L', lprod f l :=
      sum_nonneg fun l hl => lprod_nonneg fun b hb => hf b ((hL' l hl).2 b hb)
    have hmul : (∑ a ∈ F, f a) * ∑ l ∈ L', lprod f l ≤ s * (1 - s)⁻¹ :=
      mul_le_mul (hF F hFP) (ih L' hL') hL'0 hs0
    rw [hprod, lprod_nil] at hsplit
    have hid : 1 + s * (1 - s)⁻¹ = (1 - s)⁻¹ := by
      field_simp
      ring
    linarith

/-- **The marked child at one site.** If the children's masses are lowered from `f` to `g`
(`0 ≤ g ≤ f` on admissible children), every finite admissible family has `f`-mass `≤ s < 1` and
loss `∑ (f − g) ≤ β`, then the ordered lists lose at most `β (1 − s)⁻²`: the loss of a list is
at most the sum over the position of one marked child of its loss times the `f`-masses of the
other children. -/
theorem sum_lprod_sub_le (P : α → Prop) (f g : α → ℝ) (hfg : ∀ a, P a → 0 ≤ g a ∧ g a ≤ f a)
    {s β : ℝ} (hs : s < 1)
    (hF : ∀ F : Finset α, (∀ a ∈ F, P a) → ∑ a ∈ F, f a ≤ s)
    (hD : ∀ F : Finset α, (∀ a ∈ F, P a) → ∑ a ∈ F, (f a - g a) ≤ β)
    (L : Finset (List α)) (hL : ∀ l ∈ L, ∀ a ∈ l, P a) :
    ∑ l ∈ L, (lprod f l - lprod g l) ≤ β * ((1 - s)⁻¹) ^ 2 := by
  classical
  have hf : ∀ a, P a → 0 ≤ f a := fun a ha => (hfg a ha).1.trans (hfg a ha).2
  have hs0 : 0 ≤ s := by simpa using hF ∅ (by simp)
  have hβ0 : 0 ≤ β := by simpa using hD ∅ (by simp)
  have h1s : 0 < 1 - s := by linarith
  suffices H : ∀ J : ℕ, ∀ L : Finset (List α), (∀ l ∈ L, l.length ≤ J ∧ ∀ a ∈ l, P a) →
      ∑ l ∈ L, (lprod f l - lprod g l) ≤ β * ((1 - s)⁻¹) ^ 2 from
    H (L.sup List.length) L fun l hl => ⟨le_sup (f := List.length) hl, hL l hl⟩
  intro J
  induction J with
  | zero =>
    intro L hL
    have := sum_le_nil_add_cons (h := fun l => lprod f l - lprod g l) (L := L) (F := ∅) (L' := ∅)
      (fun a l hal => absurd (hL _ hal).1 (by simp)) (by simp) (by simp)
    simp only [lprod_nil, sub_self, empty_product, sum_empty, add_zero] at this
    exact this.trans (by positivity)
  | succ J ih =>
    intro L hL
    set F := L.biUnion fun l => l.toFinset with hFdef
    set L' := L.image List.tail with hL'def
    have hFP : ∀ a ∈ F, P a := by
      intro a ha
      obtain ⟨l, hl, hal⟩ := mem_biUnion.mp ha
      exact (hL l hl).2 a (List.mem_toFinset.mp hal)
    have hL' : ∀ l ∈ L', l.length ≤ J ∧ ∀ a ∈ l, P a := by
      intro l hl
      obtain ⟨m, hm, rfl⟩ := mem_image.mp hl
      refine ⟨?_, fun a ha => (hL m hm).2 a (List.mem_of_mem_tail ha)⟩
      have := (hL m hm).1
      rw [List.length_tail]
      omega
    have hle : ∀ l ∈ L', lprod g l ≤ lprod f l :=
      fun l hl => lprod_le_lprod fun b hb => hfg b ((hL' l hl).2 b hb)
    have hfl : ∀ l ∈ L', 0 ≤ lprod f l :=
      fun l hl => lprod_nonneg fun b hb => hf b ((hL' l hl).2 b hb)
    have hsplit := sum_le_nil_add_cons (h := fun l => lprod f l - lprod g l) (L := L) (F := F)
      (L' := L')
      (fun a l hal => ⟨mem_biUnion.mpr ⟨a :: l, hal, by simp⟩, mem_image.mpr ⟨a :: l, hal, rfl⟩⟩)
      (by simp) (fun a ha l hl => by
        have : ∀ b ∈ a :: l, 0 ≤ g b ∧ g b ≤ f b := by
          intro b hb
          rcases List.mem_cons.mp hb with rfl | hb
          · exact hfg b (hFP b ha)
          · exact hfg b ((hL' l hl).2 b hb)
        exact sub_nonneg.mpr (lprod_le_lprod this))
    simp only [lprod_nil, sub_self, zero_add] at hsplit
    -- the marked child is the first one, or it lies in the rest of the list
    have hpt : ∀ p ∈ F ×ˢ L', lprod f (p.1 :: p.2) - lprod g (p.1 :: p.2) ≤
        (f p.1 - g p.1) * lprod f p.2 + f p.1 * (lprod f p.2 - lprod g p.2) := by
      intro p hp
      have hp1 := hfg p.1 (hFP p.1 (mem_product.mp hp).1)
      have hp2 := hle p.2 (mem_product.mp hp).2
      have hg0 : 0 ≤ lprod g p.2 :=
        lprod_nonneg fun b hb => (hfg b ((hL' p.2 (mem_product.mp hp).2).2 b hb)).1
      rw [lprod_cons, lprod_cons]
      nlinarith [mul_le_mul_of_nonneg_left hp2 (sub_nonneg.mpr hp1.2)]
    have hsum : ∑ p ∈ F ×ˢ L', ((f p.1 - g p.1) * lprod f p.2 +
        f p.1 * (lprod f p.2 - lprod g p.2)) =
        (∑ a ∈ F, (f a - g a)) * (∑ l ∈ L', lprod f l) +
          (∑ a ∈ F, f a) * ∑ l ∈ L', (lprod f l - lprod g l) := by
      rw [sum_add_distrib, sum_product, sum_product, sum_mul_sum, sum_mul_sum]
    have hA := sum_lprod_le P f hf hs hF L' fun l hl => (hL' l hl).2
    have hB := ih L' hL'
    have hD0 : 0 ≤ ∑ l ∈ L', (lprod f l - lprod g l) :=
      sum_nonneg fun l hl => sub_nonneg.mpr (hle l hl)
    have h1 : (∑ a ∈ F, (f a - g a)) * (∑ l ∈ L', lprod f l) ≤ β * (1 - s)⁻¹ :=
      mul_le_mul (hD F hFP) hA (sum_nonneg hfl) hβ0
    have h2 : (∑ a ∈ F, f a) * ∑ l ∈ L', (lprod f l - lprod g l) ≤
        s * (β * ((1 - s)⁻¹) ^ 2) :=
      mul_le_mul (hF F hFP) hB hD0 hs0
    have hid : β * (1 - s)⁻¹ + s * (β * ((1 - s)⁻¹) ^ 2) = β * ((1 - s)⁻¹) ^ 2 := by
      field_simp
      ring
    calc ∑ l ∈ L, (lprod f l - lprod g l)
        ≤ ∑ p ∈ F ×ˢ L', (lprod f (p.1 :: p.2) - lprod g (p.1 :: p.2)) := hsplit
      _ ≤ ∑ p ∈ F ×ˢ L', ((f p.1 - g p.1) * lprod f p.2 +
          f p.1 * (lprod f p.2 - lprod g p.2)) := sum_le_sum hpt
      _ ≤ β * ((1 - s)⁻¹) ^ 2 := by rw [hsum]; linarith

/-! ### Several sites: one ordered list of children at each site -/

section Sites

variable (Q : W → α → Prop)

/-- Admissible child lists along the sites `vs`: one ordered list at each site, every child of
the list at `v` admissible at `v`. -/
abbrev SiteLists (vs : List W) (k : List (List α)) : Prop :=
  List.Forall₂ (fun v l => ∀ a ∈ l, Q v a) vs k

lemma siteLists_cons_iff {v : W} {vs : List W} {k : List (List α)} :
    SiteLists Q (v :: vs) k ↔ ∃ l k', (∀ a ∈ l, Q v a) ∧ SiteLists Q vs k' ∧ k = l :: k' :=
  List.forall₂_cons_left_iff

/-- **Mass of the child lists along a cycle**: with site masses bounded by `T v < 1`, every
finite family of admissible site lists has total mass `≤ ∏_{v ∈ vs} (1 − T v)⁻¹`. -/
theorem sum_kprod_le (f : α → ℝ) (T : W → ℝ) (vs : List W)
    (hf : ∀ v ∈ vs, ∀ a, Q v a → 0 ≤ f a) (hT : ∀ v ∈ vs, T v < 1)
    (hF : ∀ v ∈ vs, ∀ F : Finset α, (∀ a ∈ F, Q v a) → ∑ a ∈ F, f a ≤ T v)
    (K : Finset (List (List α))) (hK : ∀ k ∈ K, SiteLists Q vs k) :
    ∑ k ∈ K, kprod f k ≤ (vs.map fun v => (1 - T v)⁻¹).prod := by
  classical
  induction vs generalizing K with
  | nil =>
    have := sum_le_nil_add_cons (h := kprod f) (L := K) (F := ∅) (L' := ∅)
      (fun l k hlk => absurd (hK _ hlk) (by simp [SiteLists])) (by simp) (by simp)
    simpa using this
  | cons v vs ih =>
    set Lh := K.image fun k => k.headD [] with hLh
    set Kt := K.image List.tail with hKt
    have hLhQ : ∀ l ∈ Lh, ∀ a ∈ l, Q v a := by
      intro l0 hl0
      obtain ⟨k, hk, rfl⟩ := mem_image.mp hl0
      obtain ⟨l, k', hl, -, rfl⟩ := (siteLists_cons_iff Q).mp (hK k hk)
      exact hl
    have hKtQ : ∀ k ∈ Kt, SiteLists Q vs k := by
      intro k0 hk0
      obtain ⟨k, hk, rfl⟩ := mem_image.mp hk0
      obtain ⟨l, k', -, hk', rfl⟩ := (siteLists_cons_iff Q).mp (hK k hk)
      exact hk'
    have hf' : ∀ u ∈ vs, ∀ a, Q u a → 0 ≤ f a := fun u hu => hf u (List.mem_cons_of_mem _ hu)
    have hfv : ∀ a, Q v a → 0 ≤ f a := hf v List.mem_cons_self
    have hsplit := sum_le_cons (h := kprod f) (L := K) (F := Lh) (L' := Kt)
      (fun l k hlk => ⟨mem_image.mpr ⟨l :: k, hlk, rfl⟩, mem_image.mpr ⟨l :: k, hlk, rfl⟩⟩)
      (fun h0 => by simpa [SiteLists] using hK _ h0)
      (fun l hl k hk => by
        rw [kprod_cons]
        exact mul_nonneg (lprod_nonneg fun a ha => hfv a (hLhQ l hl a ha))
          (kprod_nonneg hf' (hKtQ k hk)))
    have hprod : ∑ p ∈ Lh ×ˢ Kt, kprod f (p.1 :: p.2) =
        (∑ l ∈ Lh, lprod f l) * ∑ k ∈ Kt, kprod f k := by
      rw [sum_product, sum_mul_sum]
      simp only [kprod_cons]
    have hA := sum_lprod_le (Q v) f hfv (hT v List.mem_cons_self) (hF v List.mem_cons_self) Lh hLhQ
    have hB := ih hf' (fun u hu => hT u (List.mem_cons_of_mem _ hu))
      (fun u hu => hF u (List.mem_cons_of_mem _ hu)) Kt hKtQ
    have hB0 : 0 ≤ ∑ k ∈ Kt, kprod f k := sum_nonneg fun k hk => kprod_nonneg hf' (hKtQ k hk)
    have hv0 : 0 ≤ (1 - T v)⁻¹ := inv_nonneg.mpr (by linarith [hT v List.mem_cons_self])
    rw [hprod] at hsplit
    rw [List.map_cons, List.prod_cons]
    exact hsplit.trans (mul_le_mul hA hB hB0 hv0)

/-- **The marked child along a cycle**: lowering the children's masses from `f` to `g`
(`0 ≤ g ≤ f`) with total loss `≤ a v` at each site `v` (over every finite admissible family)
lowers the mass of every finite family of site lists by at most
`(∑_{v ∈ vs} a v (1 − T v)⁻¹) ∏_{v ∈ vs} (1 − T v)⁻¹`. -/
theorem sum_kprod_sub_le (f g : α → ℝ) (T a : W → ℝ) (vs : List W)
    (hfg : ∀ v ∈ vs, ∀ t, Q v t → 0 ≤ g t ∧ g t ≤ f t) (hT : ∀ v ∈ vs, T v < 1)
    (hF : ∀ v ∈ vs, ∀ F : Finset α, (∀ t ∈ F, Q v t) → ∑ t ∈ F, f t ≤ T v)
    (hD : ∀ v ∈ vs, ∀ F : Finset α, (∀ t ∈ F, Q v t) → ∑ t ∈ F, (f t - g t) ≤ a v)
    (K : Finset (List (List α))) (hK : ∀ k ∈ K, SiteLists Q vs k) :
    ∑ k ∈ K, (kprod f k - kprod g k) ≤
      (vs.map fun v => a v * (1 - T v)⁻¹).sum * (vs.map fun v => (1 - T v)⁻¹).prod := by
  classical
  have hf : ∀ v ∈ vs, ∀ t, Q v t → 0 ≤ f t :=
    fun v hv t ht => (hfg v hv t ht).1.trans (hfg v hv t ht).2
  induction vs generalizing K with
  | nil =>
    have := sum_le_nil_add_cons (h := fun k => kprod f k - kprod g k) (L := K) (F := ∅) (L' := ∅)
      (fun l k hlk => absurd (hK _ hlk) (by simp [SiteLists])) (by simp) (by simp)
    simpa using this
  | cons v vs ih =>
    set Lh := K.image fun k => k.headD [] with hLh
    set Kt := K.image List.tail with hKt
    have hLhQ : ∀ l ∈ Lh, ∀ t ∈ l, Q v t := by
      intro l0 hl0
      obtain ⟨k, hk, rfl⟩ := mem_image.mp hl0
      obtain ⟨l, k', hl, -, rfl⟩ := (siteLists_cons_iff Q).mp (hK k hk)
      exact hl
    have hKtQ : ∀ k ∈ Kt, SiteLists Q vs k := by
      intro k0 hk0
      obtain ⟨k, hk, rfl⟩ := mem_image.mp hk0
      obtain ⟨l, k', -, hk', rfl⟩ := (siteLists_cons_iff Q).mp (hK k hk)
      exact hk'
    have hfg' : ∀ u ∈ vs, ∀ t, Q u t → 0 ≤ g t ∧ g t ≤ f t :=
      fun u hu => hfg u (List.mem_cons_of_mem _ hu)
    have hf' : ∀ u ∈ vs, ∀ t, Q u t → 0 ≤ f t := fun u hu => hf u (List.mem_cons_of_mem _ hu)
    have hfgv : ∀ t, Q v t → 0 ≤ g t ∧ g t ≤ f t := hfg v List.mem_cons_self
    have hfv : ∀ t, Q v t → 0 ≤ f t := hf v List.mem_cons_self
    have hTv := hT v List.mem_cons_self
    have hT' : ∀ u ∈ vs, T u < 1 := fun u hu => hT u (List.mem_cons_of_mem _ hu)
    have hF' : ∀ u ∈ vs, ∀ F : Finset α, (∀ t ∈ F, Q u t) → ∑ t ∈ F, f t ≤ T u :=
      fun u hu => hF u (List.mem_cons_of_mem _ hu)
    have hD' : ∀ u ∈ vs, ∀ F : Finset α, (∀ t ∈ F, Q u t) → ∑ t ∈ F, (f t - g t) ≤ a u :=
      fun u hu => hD u (List.mem_cons_of_mem _ hu)
    have hlle : ∀ l ∈ Lh, lprod g l ≤ lprod f l :=
      fun l hl => lprod_le_lprod fun t ht => hfgv t (hLhQ l hl t ht)
    have hkle : ∀ k ∈ Kt, kprod g k ≤ kprod f k :=
      fun k hk => kprod_le_kprod hfg' (hKtQ k hk)
    have hsplit := sum_le_cons (h := fun k => kprod f k - kprod g k) (L := K) (F := Lh) (L' := Kt)
      (fun l k hlk => ⟨mem_image.mpr ⟨l :: k, hlk, rfl⟩, mem_image.mpr ⟨l :: k, hlk, rfl⟩⟩)
      (fun h0 => by simpa [SiteLists] using hK _ h0)
      (fun l hl k hk => by
        have h1 := hlle l hl
        have h2 := hkle k hk
        have h3 : 0 ≤ lprod g l := lprod_nonneg fun t ht => (hfgv t (hLhQ l hl t ht)).1
        have h4 : 0 ≤ kprod g k := kprod_nonneg (fun u hu t ht => (hfg' u hu t ht).1) (hKtQ k hk)
        simp only [kprod_cons]
        exact sub_nonneg.mpr (mul_le_mul h1 h2 h4 (h3.trans h1)))
    have hpt : ∀ p ∈ Lh ×ˢ Kt, kprod f (p.1 :: p.2) - kprod g (p.1 :: p.2) ≤
        (lprod f p.1 - lprod g p.1) * kprod f p.2 + lprod f p.1 * (kprod f p.2 - kprod g p.2) := by
      intro p hp
      have h1 := hlle p.1 (mem_product.mp hp).1
      have h2 := hkle p.2 (mem_product.mp hp).2
      have h3 : 0 ≤ lprod g p.1 :=
        lprod_nonneg fun t ht => (hfgv t (hLhQ p.1 (mem_product.mp hp).1 t ht)).1
      simp only [kprod_cons]
      nlinarith [mul_le_mul_of_nonneg_left (sub_nonneg.mpr h2) (sub_nonneg.mpr h1)]
    have hsum : ∑ p ∈ Lh ×ˢ Kt, ((lprod f p.1 - lprod g p.1) * kprod f p.2 +
        lprod f p.1 * (kprod f p.2 - kprod g p.2)) =
        (∑ l ∈ Lh, (lprod f l - lprod g l)) * (∑ k ∈ Kt, kprod f k) +
          (∑ l ∈ Lh, lprod f l) * ∑ k ∈ Kt, (kprod f k - kprod g k) := by
      rw [sum_add_distrib, sum_product, sum_product, sum_mul_sum, sum_mul_sum]
    set u := (1 - T v)⁻¹ with hu
    set S := (vs.map fun v => a v * (1 - T v)⁻¹).sum with hS
    set Pr := (vs.map fun v => (1 - T v)⁻¹).prod with hPr
    have hu0 : 0 ≤ u := inv_nonneg.mpr (by linarith)
    have hav : 0 ≤ a v := by simpa using hD v List.mem_cons_self ∅ (by simp)
    have hA := sum_lprod_le (Q v) f hfv hTv (hF v List.mem_cons_self) Lh hLhQ
    have hAd := sum_lprod_sub_le (Q v) f g hfgv hTv (hF v List.mem_cons_self)
      (hD v List.mem_cons_self) Lh hLhQ
    have hB := sum_kprod_le Q f T vs hf' hT' hF' Kt hKtQ
    have hBd := ih hfg' hT' hF' hD' Kt hKtQ hf'
    have hB0 : 0 ≤ ∑ k ∈ Kt, kprod f k := sum_nonneg fun k hk => kprod_nonneg hf' (hKtQ k hk)
    have hBd0 : 0 ≤ ∑ k ∈ Kt, (kprod f k - kprod g k) :=
      sum_nonneg fun k hk => sub_nonneg.mpr (hkle k hk)
    have h1 : (∑ l ∈ Lh, (lprod f l - lprod g l)) * (∑ k ∈ Kt, kprod f k) ≤ a v * u ^ 2 * Pr :=
      mul_le_mul hAd hB hB0 (by positivity)
    have h2 : (∑ l ∈ Lh, lprod f l) * ∑ k ∈ Kt, (kprod f k - kprod g k) ≤ u * (S * Pr) :=
      mul_le_mul hA hBd hBd0 hu0
    rw [List.map_cons, List.map_cons, List.sum_cons, List.prod_cons]
    calc ∑ k ∈ K, (kprod f k - kprod g k)
        ≤ ∑ p ∈ Lh ×ˢ Kt, (kprod f (p.1 :: p.2) - kprod g (p.1 :: p.2)) := hsplit
      _ ≤ ∑ p ∈ Lh ×ˢ Kt, ((lprod f p.1 - lprod g p.1) * kprod f p.2 +
          lprod f p.1 * (kprod f p.2 - kprod g p.2)) := sum_le_sum hpt
      _ ≤ a v * u ^ 2 * Pr + u * (S * Pr) := by rw [hsum]; linarith
      _ = (a v * u + S) * (u * Pr) := by ring

end Sites

end CriticalCounting.Ising.Stability

end
