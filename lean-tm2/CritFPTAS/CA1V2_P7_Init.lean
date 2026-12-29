import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P7_Matching

/-!
# P7. The restricted start of a block

At the start of every source, the words visible in a block are those of
the start rebuilt from the restricted source and the block's blockers, up
to collapsing runs of obstacles. A free word of the full start, or a span
of support carrying a W9 wall, lies in a single block, so the restricted
support is the full support cut to the block.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P7.Shuffle
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words D2 D4 P3 P3.Barrier

open private P4.Has P4.region P4.Apart P4.contains_of_cover P4.apart_spans P4.accounts
  P4.Account P4.Ob P4.at_ob P4.cover_spans P4.restrict_raw P4.restricted P4.loc P4.has_loc
  P4.Account.cover P4.Account.paid
  from CritFPTAS.CA1V2_P4

set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-! ## Packing two sorted lists with the same words -/

namespace Sequence
variable {α : Type}

theorem pack_nones {l : List (Option α)} (h : ∀ x ∈ l, x = none) :
    pack l = if l = [] then [] else [none] := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [h x List.mem_cons_self,pack_cons,ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]
    by_cases hl : l = [] <;> simp [hl,push]

abbrev Sp := ℕ × ℕ

theorem pw_cases {R : Sp → Sp → Prop} {l : List Sp} (h : l.Pairwise R) {u y : Sp}
    (hu : u ∈ l) (hy : y ∈ l) : u = y ∨ R u y ∨ R y u := by
  obtain ⟨a,rfl⟩ := List.mem_iff_get.mp hu
  obtain ⟨b,rfl⟩ := List.mem_iff_get.mp hy
  rcases lt_trichotomy a b with h'|rfl|h'
  · exact .inr (.inl (h.rel_get_of_lt h'))
  · exact .inl rfl
  · exact .inr (.inr (h.rel_get_of_lt h'))

theorem after {l : List Sp} (h : l.Pairwise (fun a b => a.2 < b.1))
    (ho : ∀ y ∈ l, y.1 ≤ y.2) {u y : Sp} (hu : u ∈ l) (hy : y ∈ l) {q : ℕ}
    (hq : y.1 ≤ q ∧ q ≤ y.2) (hl : u.2 < q) : u.2 < y.1 := by
  rcases pw_cases h hu hy with rfl|e|e
  · omega
  · exact e
  · have := ho u hu
    omega

theorem split_sorted {l : List Sp} (hs : l.Pairwise (fun a b => a.2 < b.1))
    (ho : ∀ y ∈ l, y.1 ≤ y.2) (lb : ℕ → Bool) (hm : ∀ i j, lb i = true → i ≤ j → lb j = true)
    {v : Sp} (hv : v ∈ l) (hl : lb v.1 = true) :
    l.filter (fun y => lb y.1) =
      l.filter (fun y => lb y.1 && decide (y.1 < v.1)) ++
        v :: l.filter (fun y => decide (v.2 < y.1)) := by
  obtain ⟨l₁,l₂,rfl⟩ := List.append_of_mem hv
  rw [List.pairwise_append,List.pairwise_cons] at hs
  obtain ⟨_,⟨h₂,_⟩,h₄⟩ := hs
  have hv' := ho v (by simp)
  have hA : ∀ a ∈ l₁, a.1 < v.1 ∧ a.2 < v.1 :=
    fun a ha => ⟨lt_of_le_of_lt (ho a (by simp [ha])) (h₄ a ha v (by simp)),h₄ a ha v (by simp)⟩
  have hB : ∀ c ∈ l₂, v.2 < c.1 := h₂
  have e₁ : l₁.filter (fun y => lb y.1 && decide (y.1 < v.1)) = l₁.filter (fun y => lb y.1) :=
    List.filter_congr fun a ha => by simp [(hA a ha).1]
  have e₂ : l₂.filter (fun y => lb y.1 && decide (y.1 < v.1)) = [] :=
    List.filter_eq_nil_iff.mpr fun c hc => by have := hB c hc; simp; omega
  have e₃ : l₁.filter (fun y => decide (v.2 < y.1)) = [] :=
    List.filter_eq_nil_iff.mpr fun a ha => by have := hA a ha; simp; omega
  have e₄ : l₂.filter (fun y => decide (v.2 < y.1)) = l₂ :=
    List.filter_eq_self.mpr fun c hc => by simpa using hB c hc
  have e₅ : l₂.filter (fun y => lb y.1) = l₂ :=
    List.filter_eq_self.mpr fun c hc => hm _ _ hl (by have := hB c hc; omega)
  simp only [List.filter_append,List.filter_cons,hl,e₁,e₂,e₃,e₄,e₅]
  have : decide (v.1 < v.1) = false := by simp
  have h' : decide (v.2 < v.1) = false := by simp; omega
  simp [this,h']

variable (l1 l2 : List Sp) (f1 f2 : Sp → Option α)

/-- Two sorted lists of spans with the same words, the same occupied
gaps between words, and a placeholder at both ends. -/
structure Sync : Prop where
  sort1 : l1.Pairwise (fun a b => a.2 < b.1)
  sort2 : l2.Pairwise (fun a b => a.2 < b.1)
  ord1 : ∀ y ∈ l1, y.1 ≤ y.2
  ord2 : ∀ y ∈ l2, y.1 ≤ y.2
  ab : ∀ y ∈ l1, (f1 y).isSome → y ∈ l2 ∧ f2 y = f1 y
  ba : ∀ y ∈ l2, (f2 y).isSome → y ∈ l1 ∧ f1 y = f2 y
  gap : ∀ u ∈ l1, (f1 u).isSome → ∀ v ∈ l1, (f1 v).isSome → u.2 < v.1 →
    ((∃ y ∈ l1, u.2 < y.1 ∧ y.1 < v.1) ↔ (∃ y ∈ l2, u.2 < y.1 ∧ y.1 < v.1))
  start : ∀ v ∈ l1, (f1 v).isSome → (∃ y ∈ l1, y.1 < v.1) ∧ (∃ y ∈ l2, y.1 < v.1)
  stop : ∀ v ∈ l1, (f1 v).isSome → (∃ y ∈ l1, v.2 < y.1) ∧ (∃ y ∈ l2, v.2 < y.1)
  ne1 : l1 ≠ []
  ne2 : l2 ≠ []

variable {l1 l2 f1 f2}

theorem Sync.block (H : Sync l1 l2 f1 f2) (lb : ℕ → Bool)
    (hm : ∀ i j, lb i = true → i ≤ j → lb j = true)
    (hgap : ∀ v ∈ l1, (f1 v).isSome → lb v.1 = true →
      ((∃ y ∈ l1, lb y.1 = true ∧ y.1 < v.1) ↔ (∃ y ∈ l2, lb y.1 = true ∧ y.1 < v.1)))
    (hne : (∃ y ∈ l1, lb y.1 = true) ∧ (∃ y ∈ l2, lb y.1 = true))
    (ih : ∀ v ∈ l1, (f1 v).isSome → lb v.1 = true →
      pack ((l1.filter (fun y => decide (v.2 < y.1))).map f1) =
        pack ((l2.filter (fun y => decide (v.2 < y.1))).map f2)) :
    pack ((l1.filter (fun y => lb y.1)).map f1) = pack ((l2.filter (fun y => lb y.1)).map f2) := by
  cases hF : l1.filter (fun y => lb y.1 && (f1 y).isSome) with
  | nil =>
    have n1 : ∀ y ∈ l1, lb y.1 = true → f1 y = none := by
      intro y hy hl
      have := List.filter_eq_nil_iff.mp hF y hy
      simpa [hl] using this
    have n2 : ∀ y ∈ l2, lb y.1 = true → f2 y = none := by
      intro y hy hl
      by_contra hn
      have hs : (f2 y).isSome := Option.ne_none_iff_isSome.mp hn
      obtain ⟨hy',he⟩ := H.ba y hy hs
      have := n1 y hy' hl
      rw [he] at this
      exact hn this
    rw [pack_nones (by
        intro o ho
        obtain ⟨y,hy,rfl⟩ := List.mem_map.mp ho
        exact n1 y (List.mem_of_mem_filter hy) (by simpa using (List.mem_filter.mp hy).2)),
      pack_nones (by
        intro o ho
        obtain ⟨y,hy,rfl⟩ := List.mem_map.mp ho
        exact n2 y (List.mem_of_mem_filter hy) (by simpa using (List.mem_filter.mp hy).2))]
    obtain ⟨⟨y,hy,hl⟩,⟨y',hy',hl'⟩⟩ := hne
    have a1 : (l1.filter (fun y => lb y.1)).map f1 ≠ [] := by
      simp only [ne_eq,List.map_eq_nil_iff,List.filter_eq_nil_iff,not_forall]
      exact ⟨y,hy,by simp [hl]⟩
    have a2 : (l2.filter (fun y => lb y.1)).map f2 ≠ [] := by
      simp only [ne_eq,List.map_eq_nil_iff,List.filter_eq_nil_iff,not_forall]
      exact ⟨y',hy',by simp [hl']⟩
    rw [if_neg a1,if_neg a2]
  | cons v F =>
    have hvF : v ∈ l1.filter (fun y => lb y.1 && (f1 y).isSome) := by rw [hF]; simp
    obtain ⟨hv,hvl⟩ := List.mem_filter.mp hvF
    simp only [Bool.and_eq_true] at hvl
    obtain ⟨hl,hs⟩ := hvl
    have hpw : (v :: F).Pairwise (fun a b => a.2 < b.1) := by
      rw [← hF]
      exact List.Pairwise.sublist List.filter_sublist H.sort1
    have least : ∀ y ∈ l1, lb y.1 = true → (f1 y).isSome → v.1 ≤ y.1 := by
      intro y hy hl' hs'
      have hm : y ∈ v :: F := by rw [← hF]; exact List.mem_filter.mpr ⟨hy,by simp [hl',hs']⟩
      rcases List.mem_cons.mp hm with rfl|hm
      · exact le_rfl
      · have := (List.pairwise_cons.mp hpw).1 y hm
        have := H.ord1 v hv
        omega
    obtain ⟨hv2,he⟩ := H.ab v hv hs
    obtain ⟨w,hw⟩ := Option.isSome_iff_exists.mp hs
    rw [split_sorted H.sort1 H.ord1 lb hm hv hl,split_sorted H.sort2 H.ord2 lb hm hv2 hl,
      List.map_append,List.map_append,List.map_cons,List.map_cons,he,hw,split_word,split_word,
      ih v hv hs hl]
    congr 1
    have n1 : ∀ o ∈ (l1.filter (fun y => lb y.1 && decide (y.1 < v.1))).map f1, o = none := by
      intro o ho
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp ho
      obtain ⟨hy,hc⟩ := List.mem_filter.mp hy
      simp only [Bool.and_eq_true,decide_eq_true_eq] at hc
      by_contra hn
      have := least y hy hc.1 (Option.ne_none_iff_isSome.mp hn)
      omega
    have n2 : ∀ o ∈ (l2.filter (fun y => lb y.1 && decide (y.1 < v.1))).map f2, o = none := by
      intro o ho
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp ho
      obtain ⟨hy,hc⟩ := List.mem_filter.mp hy
      simp only [Bool.and_eq_true,decide_eq_true_eq] at hc
      by_contra hn
      obtain ⟨hy',he'⟩ := H.ba y hy (Option.ne_none_iff_isSome.mp hn)
      have := least y hy' hc.1 (by rw [he']; exact Option.ne_none_iff_isSome.mp hn)
      omega
    rw [pack_nones n1,pack_nones n2]
    have hg := hgap v hv hs hl
    have q1 : (l1.filter (fun y => lb y.1 && decide (y.1 < v.1))).map f1 = [] ↔
        ¬ ∃ y ∈ l1, lb y.1 = true ∧ y.1 < v.1 := by
      simp [List.filter_eq_nil_iff]
    have q2 : (l2.filter (fun y => lb y.1 && decide (y.1 < v.1))).map f2 = [] ↔
        ¬ ∃ y ∈ l2, lb y.1 = true ∧ y.1 < v.1 := by
      simp [List.filter_eq_nil_iff]
    by_cases h1 : ∃ y ∈ l1, lb y.1 = true ∧ y.1 < v.1
    · rw [if_neg (fun h => q1.mp h h1),if_neg (fun h => q2.mp h (hg.mp h1))]
    · rw [if_pos (q1.mpr h1),if_pos (q2.mpr (fun h => h1 (hg.mpr h)))]

theorem Sync.after_word (H : Sync l1 l2 f1 f2) :
    ∀ n, ∀ u ∈ l1, (f1 u).isSome → (l1.filter (fun y => decide (u.2 < y.1))).length ≤ n →
      pack ((l1.filter (fun y => decide (u.2 < y.1))).map f1) =
        pack ((l2.filter (fun y => decide (u.2 < y.1))).map f2) := by
  intro n
  induction n with
  | zero =>
    intro u hu hs hn
    obtain ⟨y,hy,hl⟩ := (H.stop u hu hs).1
    have : y ∈ l1.filter (fun y => decide (u.2 < y.1)) := List.mem_filter.mpr ⟨hy,by simpa using hl⟩
    have := List.length_pos_of_mem this
    omega
  | succ n ih =>
    intro u hu hs hn
    refine H.block (fun i => decide (u.2 < i)) (fun i j hi hij => by simp at hi ⊢; omega)
      ?_ ?_ ?_
    · intro v hv hv' hl
      simp only [decide_eq_true_eq] at hl ⊢
      exact H.gap u hu hs v hv hv' hl
    · obtain ⟨⟨y,hy,hl⟩,⟨y',hy',hl'⟩⟩ := H.stop u hu hs
      exact ⟨⟨y,hy,by simpa using hl⟩,⟨y',hy',by simpa using hl'⟩⟩
    · intro v hv hv' hl
      simp only [decide_eq_true_eq] at hl
      apply ih v hv hv'
      have hle := H.ord1 v hv
      have hsub : l1.filter (fun y => decide (v.2 < y.1)) =
          (l1.filter (fun y => decide (u.2 < y.1))).filter (fun y => decide (v.2 < y.1)) := by
        rw [List.filter_filter]
        exact List.filter_congr fun y _ => by
          by_cases h : v.2 < y.1
          · simp [h]; omega
          · simp [h]
      have hlt : ((l1.filter (fun y => decide (u.2 < y.1))).filter
          (fun y => decide (v.2 < y.1))).length < (l1.filter (fun y => decide (u.2 < y.1))).length :=
        List.length_filter_lt_length_iff_exists.mpr
          ⟨v,List.mem_filter.mpr ⟨hv,by simpa using hl⟩,by simp; omega⟩
      rw [hsub]
      omega

theorem Sync.pack_eq (H : Sync l1 l2 f1 f2) : pack (l1.map f1) = pack (l2.map f2) := by
  have h := H.block (fun _ => true) (fun _ _ _ _ => rfl) ?_ ?_ ?_
  · simpa using h
  · intro v hv hs _
    obtain ⟨⟨y,hy,hl⟩,⟨y',hy',hl'⟩⟩ := H.start v hv hs
    exact iff_of_true ⟨y,hy,rfl,hl⟩ ⟨y',hy',rfl,hl'⟩
  · obtain ⟨y,hy⟩ := List.exists_mem_of_ne_nil _ H.ne1
    obtain ⟨y',hy'⟩ := List.exists_mem_of_ne_nil _ H.ne2
    exact ⟨⟨y,hy,rfl⟩,⟨y',hy',rfl⟩⟩
  · intro v hv hs _
    exact H.after_word _ v hv hs le_rfl

end Sequence

/-! ## Runs of the full and the cut support -/

section Runs
variable {g t : ℕ} {U S A' S' : Finset ℕ} {z : ℕ × ℕ} {xs : List (ℕ × ℕ)}

theorem cl_mem {A : Finset ℕ} {i : ℕ} (hi : i ∈ A) (ht : i ≤ t) : i ∈ closeSet g t A :=
  mem_filter.mpr ⟨mem_range.mpr (by omega),i,hi,i,hi,le_rfl,le_rfl,by omega⟩

theorem cl_le {A : Finset ℕ} {i : ℕ} (hi : i ∈ closeSet g t A) : i ≤ t :=
  Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hi).1)

theorem cl_mono {A B : Finset ℕ} (h : A ⊆ B) : closeSet g t A ⊆ closeSet g t B := by
  intro i hi
  obtain ⟨hi,a,ha,b,hb,h'⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨hi,a,h ha,b,h hb,h'⟩

theorem iv_witness {A : Finset ℕ} {y : ℕ × ℕ} (h : Interval g t A y) (hu : ∀ x ∈ A, x ≤ t)
    {i : ℕ} (hi : i ∈ Icc y.1 y.2) :
    ∃ a ∈ A, ∃ b ∈ A, a ≤ i ∧ i ≤ b ∧ b ≤ a + g ∧ y.1 ≤ a ∧ b ≤ y.2 := by
  obtain ⟨a,ha,b,hb,h₁,h₂,h₃⟩ := (mem_filter.mp (h.fill hi)).2
  refine ⟨a,ha,b,hb,h₁,h₂,h₃,h.contains hi (mem_Icc.mpr ⟨h₁,h₂⟩) ?_⟩
  intro j hj
  rw [mem_Icc] at hj
  exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hj.2.trans (hu b hb))),
    a,ha,b,hb,hj.1,hj.2,h₃⟩

/-- A run all of whose generators lie in `B` is inside `closeSet B`. -/
theorem iv_close {A B : Finset ℕ} {y : ℕ × ℕ} (h : Interval g t A y) (hu : ∀ x ∈ A, x ≤ t)
    (hb : ∀ a ∈ A, a ∈ Icc y.1 y.2 → a ∈ B) : Icc y.1 y.2 ⊆ closeSet g t B := by
  intro i hi
  obtain ⟨a,ha,b,hb',h₁,h₂,h₃,h₄,h₅⟩ := iv_witness h hu hi
  have ht := cl_le (h.fill hi)
  exact mem_filter.mpr ⟨mem_range.mpr (by omega),a,hb a ha (mem_Icc.mpr ⟨h₄,by omega⟩),
    b,hb b hb' (mem_Icc.mpr ⟨by omega,h₅⟩),h₁,h₂,h₃⟩

theorem wit_spec {a : ℕ × ℕ} {o : ℕ} (h : witOf g S a = some o) : o ∈ S ∧ InEnl g a o := by
  unfold witOf at h
  split at h
  · rename_i h'
    obtain rfl := Option.some.inj h
    exact mem_filter.mp (min'_mem _ h')
  · contradiction

variable (hg : 1 ≤ g) (hsep : xs.Pairwise (P4.Apart g)) (hz : z ∈ xs)
  (h0 : 0 ∈ S) (ht : t ∈ S) (hSt : ∀ i ∈ S, i ≤ t) (hUt : ∀ i ∈ U, i ≤ t)
  (hA' : ∀ i, i ∈ A' ↔ i = 0 ∨ i = t ∨ (i ∈ U ∪ S ∧ i ∈ Icc z.1 z.2))
  (hS' : ∀ i, i ∈ S' ↔ i = 0 ∨ i = t ∨ (i ∈ S ∧ i ∈ Icc z.1 z.2))
  (hfree : ∀ y ∈ spans g t (U ∪ S), Disjoint S (Icc y.1 y.2) →
    ∀ i ∈ Icc y.1 y.2, P4.Has xs i)
  (hwall : ∀ a ∈ spans g t (insert 0 (insert t U)), ∀ o, witOf g S a = some o →
    ¬ Disjoint U (Icc a.1 a.2) → ∀ i ∈ Icc (min a.1 o) (max a.2 o), P4.Has xs i)
include hg hsep hz h0 ht hSt hUt hA' hS'

theorem bound_A : ∀ i ∈ U ∪ S, i ≤ t := fun i hi => (mem_union.mp hi).elim (hUt i) (hSt i)

theorem bound_A' : ∀ i ∈ A', i ≤ t := by
  intro i hi
  rcases (hA' i).mp hi with rfl|rfl|⟨h,_⟩
  · exact Nat.zero_le _
  · exact le_rfl
  · exact bound_A hg hsep hz h0 ht hSt hUt hA' hS' i h

theorem sub_A' : A' ⊆ U ∪ S := by
  intro i hi
  rcases (hA' i).mp hi with rfl|rfl|⟨h,_⟩
  · exact mem_union_right _ h0
  · exact mem_union_right _ ht
  · exact h

theorem sub_S' : S' ⊆ S := by
  intro i hi
  rcases (hS' i).mp hi with rfl|rfl|⟨h,_⟩
  · exact h0
  · exact ht
  · exact h

include hfree in
/-- A visible free word of the full start is a free word of the cut start. -/
theorem key_visible {y : ℕ × ℕ} (hy : y ∈ spans g t (U ∪ S)) (hd : Disjoint S (Icc y.1 y.2))
    (hl : y.1 ∈ Icc z.1 z.2) :
    (z.1 ≤ y.1 ∧ y.2 ≤ z.2) ∧ y ∈ spans g t A' ∧ Disjoint S' (Icc y.1 y.2) := by
  have hI := mem_spans.mp hy
  have hc := P4.contains_of_cover hg hsep hz hl (u := y) (mem_Icc.mpr ⟨le_rfl,hI.ord⟩)
    (hfree y hy hd)
  have hsub := sub_A' hg hsep hz h0 ht hSt hUt hA' hS'
  refine ⟨hc,mem_spans.mpr ⟨hI.ord,?_,?_,?_⟩,
    disjoint_of_subset_left (sub_S' hg hsep hz h0 ht hSt hUt hA' hS') hd⟩
  · refine iv_close hI (bound_A hg hsep hz h0 ht hSt hUt hA' hS') fun a ha hay => ?_
    rw [mem_Icc] at hay
    exact (hA' a).mpr (Or.inr (Or.inr ⟨ha,mem_Icc.mpr ⟨by omega,by omega⟩⟩))
  · exact hI.pred.imp_right fun hn hx => hn (cl_mono hsub hx)
  · exact fun hx => hI.succ (cl_mono hsub hx)

include hfree hwall in
/-- Every free word of the cut start is a visible free word of the full start. -/
theorem key_word {y : ℕ × ℕ} (hy : y ∈ spans g t A') (hd : Disjoint S' (Icc y.1 y.2)) :
    y ∈ spans g t (U ∪ S) ∧ Disjoint S (Icc y.1 y.2) ∧ (z.1 ≤ y.1 ∧ y.2 ≤ z.2) := by
  have hAt := bound_A' hg hsep hz h0 ht hSt hUt hA' hS'
  have hI := mem_spans.mp hy
  have hyy : y.1 ∈ Icc y.1 y.2 := mem_Icc.mpr ⟨le_rfl,hI.ord⟩
  obtain ⟨e1,e2⟩ := hI.ends hAt
  have inU : ∀ i ∈ A', i ∈ Icc y.1 y.2 → i ∈ U ∧ i ∈ Icc z.1 z.2 := by
    intro i hi hiy
    have hni : i ∉ S' := fun h => disjoint_left.mp hd h hiy
    rcases (hA' i).mp hi with h|h|⟨h,hz'⟩
    · exact absurd ((hS' _).mpr (Or.inl h)) hni
    · exact absurd ((hS' _).mpr (Or.inr (Or.inl h))) hni
    · rcases mem_union.mp h with h|h
      · exact ⟨h,hz'⟩
      · exact absurd ((hS' _).mpr (Or.inr (Or.inr ⟨h,hz'⟩))) hni
  have c1 := inU _ e1 hyy
  have c2 := inU _ e2 (mem_Icc.mpr ⟨hI.ord,le_rfl⟩)
  have hyz : z.1 ≤ y.1 ∧ y.2 ≤ z.2 := ⟨(mem_Icc.mp c1.2).1,(mem_Icc.mp c2.2).2⟩
  let B := insert 0 (insert t U)
  have hBt : ∀ i ∈ B, i ≤ t := by
    simp only [B,mem_insert]
    rintro i (rfl|rfl|h)
    · exact Nat.zero_le _
    · exact le_rfl
    · exact hUt i h
  have hBS : B ∪ S = U ∪ S := by
    ext i
    simp only [B,mem_union,mem_insert]
    constructor
    · rintro ((rfl|rfl|h)|h)
      · exact Or.inr h0
      · exact Or.inr ht
      · exact Or.inl h
      · exact Or.inr h
    · rintro (h|h)
      · exact Or.inl (Or.inr (Or.inr h))
      · exact Or.inr h
  obtain ⟨a,ha,hya⟩ := exists_interval (cl_mem (g := g) (show y.1 ∈ B from
    mem_insert_of_mem (mem_insert_of_mem c1.1)) (hAt _ e1))
  have hIa := mem_spans.mp ha
  -- y lies in the support run a
  have hyB : Icc y.1 y.2 ⊆ closeSet g t B :=
    iv_close hI hAt fun i hi hiy => mem_insert_of_mem (mem_insert_of_mem (inU i hi hiy).1)
  have s1 := hIa.contains hya hyy hyB
  -- the run a lies in the block
  have haz : z.1 ≤ a.1 ∧ a.2 ≤ z.2 := by
    cases hw : witOf g S a with
    | some o =>
      have hnd : ¬ Disjoint U (Icc a.1 a.2) := fun h => disjoint_left.mp h c1.1 hya
      have hc := P4.contains_of_cover hg hsep hz c1.2 (u := (min a.1 o,max a.2 o))
        (by rw [mem_Icc] at hya ⊢; exact ⟨min_le_of_left_le hya.1,le_max_of_le_left hya.2⟩)
        (hwall a ha o hw hnd)
      exact ⟨le_trans hc.1 (min_le_left _ _),le_trans (le_max_left _ _) hc.2⟩
    | none =>
      have hf := (free_iff hg hBt hSt).mpr ⟨ha,by simp [hw]⟩
      rw [hBS] at hf
      exact P4.contains_of_cover hg hsep hz c1.2 hya (hfree a hf.1 hf.2)
  have haA : Icc a.1 a.2 ⊆ closeSet g t A' := by
    refine iv_close hIa hBt fun i hi hia => ?_
    rw [mem_Icc] at hia
    have hiz : i ∈ Icc z.1 z.2 := mem_Icc.mpr ⟨by omega,by omega⟩
    simp only [B,mem_insert] at hi
    rcases hi with rfl|rfl|h
    · exact (hA' _).mpr (Or.inl rfl)
    · exact (hA' _).mpr (Or.inr (Or.inl rfl))
    · exact (hA' _).mpr (Or.inr (Or.inr ⟨mem_union_left _ h,hiz⟩))
  have s2 := hI.contains hyy hya haA
  have hay : a = y := Prod.ext (le_antisymm s1.1 s2.1) (le_antisymm s2.2 s1.2)
  subst hay
  -- the run carries no permanent witness
  have hnw : ¬ (witOf g S a).isSome := by
    intro hs
    obtain ⟨o,hw⟩ := Option.isSome_iff_exists.mp hs
    obtain ⟨ho,hn⟩ := wit_spec hw
    have hnd : ¬ Disjoint U (Icc a.1 a.2) := fun h => disjoint_left.mp h c1.1 hya
    have hc := P4.contains_of_cover hg hsep hz c1.2 (u := (min a.1 o,max a.2 o))
      (by rw [mem_Icc] at hya ⊢; exact ⟨min_le_of_left_le hya.1,le_max_of_le_left hya.2⟩)
      (hwall a ha o hw hnd)
    have hoz : o ∈ Icc z.1 z.2 := mem_Icc.mpr
      ⟨le_trans hc.1 (min_le_right _ _),le_trans (le_max_right _ _) hc.2⟩
    have hoy := hI.gap hAt ((hA' o).mpr (Or.inr (Or.inr ⟨mem_union_right _ ho,hoz⟩))) hn
    exact disjoint_left.mp hd ((hS' o).mpr (Or.inr (Or.inr ⟨ho,hoz⟩))) hoy
  have hf := (free_iff hg hBt hSt).mpr ⟨ha,hnw⟩
  rw [hBS] at hf
  exact ⟨hf.1,hf.2,hyz⟩

end Runs

/-! ## The cut source -/

section Source
variable {d t g R : ℕ} {s : Source d t} {z : ℕ × ℕ} {xs : List (ℕ × ℕ)}

theorem arm_sub {k i : ℕ} {f : Option ℕ} (h : i ∈ armSites k f) :
    i ≤ k ∧ ∀ j ∈ Icc i k, j ∈ armSites k f := by
  rcases f with _ | (_ | _ | r)
  · simp [armSites] at h
  · simp only [armSites,mem_singleton] at h ⊢
    subst h
    exact ⟨le_rfl,fun j hj => by rw [mem_Icc] at hj; omega⟩
  · simp only [armSites,mem_singleton] at h ⊢
    subst h
    exact ⟨le_rfl,fun j hj => by rw [mem_Icc] at hj; omega⟩
  · simp only [armSites,mem_Icc] at h ⊢
    exact ⟨h.2,fun j hj => by omega⟩

theorem row_restrict (s : Source d t) (z : ℕ × ℕ) (k : Fin t) :
    row (D4.restrictSource s z) k = if D4.inside z k.val then row s k else fun _ => (false,none) := by
  unfold D4.restrictSource
  rw [row_source]

theorem mem_lab {c : Prop} [Decidable c] {i k : ℕ} :
    i ∈ (if c then ({k} : Finset ℕ) else ∅) ↔ c ∧ i = k := by
  split <;> simp_all

theorem support_restrict (hs : s ∈ sources d t) (hg : 1 ≤ g) (h : xs.Pairwise (P4.Apart g))
    (hc : ∀ i ∈ support R s, P4.Has xs i) (hz : z ∈ xs) (i : ℕ) :
    i ∈ support R (D4.restrictSource s z) ↔ i ∈ support R s ∧ i ∈ Icc z.1 z.2 := by
  have hraw := P4.restrict_raw hs hg h hc hz
  have hrow := row_restrict (d := d) s z
  have arm_in (k : Fin t) (hk : i ∈ armSites k.val (s.transition k)) :
      k.val ∈ Icc z.1 z.2 ↔ i ∈ Icc z.1 z.2 := by
    obtain ⟨hik,hsub⟩ := arm_sub hk
    have all (j : ℕ) (hj : j ∈ Icc i k.val) : P4.Has xs j :=
      hc j (mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨k,mem_univ _,hsub j hj⟩)))
    constructor
    · intro hkz
      have := P4.contains_of_cover hg h hz hkz (u := (i,k.val)) (mem_Icc.mpr ⟨hik,le_rfl⟩) all
      rw [mem_Icc] at hkz ⊢
      exact ⟨this.1,by omega⟩
    · intro hiz
      have := P4.contains_of_cover hg h hz hiz (u := (i,k.val)) (mem_Icc.mpr ⟨le_rfl,hik⟩) all
      rw [mem_Icc] at hiz ⊢
      exact ⟨by omega,this.2⟩
  have hin (k : ℕ) : D4.inside z k = true ↔ k ∈ Icc z.1 z.2 := by
    simp [D4.inside]
  have htr (k : Fin t) : (D4.restrictSource s z).transition k =
      if D4.inside z k.val then s.transition k else none := rfl
  have hini : (D4.restrictSource s z).initial = (s.initial && D4.inside z 0) := rfl
  simp only [support,mem_union,mem_image,mem_biUnion,mem_univ,true_and,hraw,mem_filter,mem_lab,
    D2.optional,hrow,hini,htr]
  constructor
  · rintro (((h1|⟨q,⟨hq,hqz⟩,rfl⟩)|⟨k,hk⟩)|⟨k,hk⟩)
    · obtain ⟨hb,rfl⟩ := h1
      simp only [Bool.and_eq_true] at hb
      exact ⟨Or.inl (Or.inl (Or.inl ⟨hb.1,rfl⟩)),(hin 0).mp hb.2⟩
    · exact ⟨Or.inl (Or.inl (Or.inr ⟨q,hq,rfl⟩)),hqz⟩
    · split at hk
      · rename_i hkz
        exact ⟨Or.inl (Or.inr ⟨k,hk⟩),(arm_in k hk).mp ((hin _).mp hkz)⟩
      · simp [armSites] at hk
    · split at hk
      · obtain ⟨hl,rfl⟩ := hk
        rename_i hkz
        exact ⟨Or.inr ⟨k,hl,rfl⟩,(hin _).mp hkz⟩
      · obtain ⟨hl,_⟩ := hk
        simp [D2.labels,selected] at hl
  · rintro ⟨(((h1|⟨q,hq,rfl⟩)|⟨k,hk⟩)|⟨k,hl,rfl⟩),hiz⟩
    · obtain ⟨hb,rfl⟩ := h1
      exact Or.inl (Or.inl (Or.inl ⟨by simp [hb,(hin 0).mpr hiz],rfl⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨q,⟨hq,hiz⟩,rfl⟩))
    · refine Or.inl (Or.inr ⟨k,?_⟩)
      rw [if_pos ((hin _).mpr ((arm_in k hk).mpr hiz))]
      exact hk
    · refine Or.inr ⟨k,?_⟩
      rw [if_pos ((hin _).mpr hiz)]
      exact ⟨hl,rfl⟩

theorem freeWord_restrict (hs : s ∈ sources d t) (hg : 1 ≤ g) (h : xs.Pairwise (P4.Apart g))
    (hc : ∀ i ∈ support R s, P4.Has xs i) (hz : z ∈ xs) {y : ℕ × ℕ}
    (hy : z.1 ≤ y.1 ∧ y.2 ≤ z.2) (ho : y.1 ≤ y.2) :
    freeWord R (D4.restrictSource s z) y = freeWord R s y := by
  have hdeg := (P4.restricted hs hg h hc hz).2 y (fun i hi => by
    rw [mem_Icc] at hi ⊢; omega)
  have hst : lastState (D4.restrictSource s z) y.2 = lastState s y.2 := by
    unfold lastState
    split
    · rename_i hlt
      rw [row_restrict,if_pos (by simp [D4.inside]; omega)]
    · rfl
  have hm : (∃ k ∈ (D4.restrictSource s z).centered, k.val ∈ Icc y.1 y.2) ↔
      (∃ k ∈ s.centered, k.val ∈ Icc y.1 y.2) := by
    change (∃ k ∈ s.centered.filter (fun k => D4.inside z k.val), _) ↔ _
    constructor
    · rintro ⟨k,hk,hk'⟩
      exact ⟨k,(mem_filter.mp hk).1,hk'⟩
    · rintro ⟨k,hk,hk'⟩
      refine ⟨k,mem_filter.mpr ⟨hk,?_⟩,hk'⟩
      rw [mem_Icc] at hk'
      simp [D4.inside]
      omega
  unfold freeWord
  simp only [hdeg,hst]
  congr 1
  exact decide_eq_decide.mpr hm

theorem blockers_begin (g R : ℕ) (Pi : Finset ℕ) (s : Source d t) :
    D4.blockers (D2.beginReplay g R Pi s) = insert 0 (insert t Pi) := by
  simp [D4.blockers,D2.beginReplay,List.take_append]

theorem blockers_restrict (g R : ℕ) (a : Replay d t) (b : Block d) :
    D4.blockers (D4.restrictTo g R a b) = (D4.blockers a).filter fun i => D4.inside b.span i := by
  simp [D4.blockers,D4.restrictTo,D4.boundary,List.take_append]

theorem item_lo (R : ℕ) (s : Source d t) (P : Finset ℕ) (y : ℕ × ℕ) : (item R s P y).lo = y.1 := by
  unfold item
  split <;> rfl

theorem face_item (R : ℕ) (s : Source d t) (P : Finset ℕ) (y : ℕ × ℕ) :
    face (item R s P y) = if Disjoint P (Icc y.1 y.2) then some (freeWord R s y) else none := by
  unfold item
  split <;> rfl

end Source

/-! ## The restricted start tracks the visible words -/

section Start
open Sequence
variable {d : ℕ} {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}

theorem init_tracks (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    {bs : List (Block d)} {b : Block d}
    (hsep : (bs.map Block.span).Pairwise (P4.Apart L.block.g)) (hb : b ∈ bs)
    {s : Source d x.t} (hs : s ∈ D2.sources d x.t)
    (hcov : Covers bs (D2.beginReplay L.block.g p.R (permanents x.P w) s)) :
    Tracks b (D2.beginReplay L.block.g p.R (permanents x.P w) s).work
      (D2.beginReplay L.block.g p.R (blockers (restrictTo L.block.g p.R
        (D2.beginReplay L.block.g p.R (permanents x.P w) s) b))
        (restrictSource s b.span)).work := by
  have hg1 : 1 ≤ L.block.g := by omega
  have hz : b.span ∈ bs.map Block.span := List.mem_map_of_mem hb
  have hacc : P4.Account p.R (D2.beginReplay L.block.g p.R (permanents x.P w) s) :=
    P4.accounts hd p x L w hr hg (n := 0) (List.mem_map.mpr ⟨s,hs,rfl⟩)
  have hPt := perm_bound x w
  -- abbreviations
  generalize hS : insert 0 (insert x.t (permanents x.P w)) = S
  have h0 : 0 ∈ S := hS ▸ mem_insert_self ..
  have ht : x.t ∈ S := hS ▸ mem_insert_of_mem (mem_insert_self ..)
  have hSt : ∀ i ∈ S, i ≤ x.t := by
    rw [← hS]
    simp only [mem_insert]
    rintro i (rfl|rfl|h)
    · exact Nat.zero_le _
    · exact le_rfl
    · exact hPt i h
  have hUt : ∀ i ∈ support p.R s, i ≤ x.t := support_bound hs
  have hwork : (D2.beginReplay L.block.g p.R (permanents x.P w) s).work =
      (spans L.block.g x.t (support p.R s ∪ S)).map (item p.R s S) := by
    rw [← hS]; rfl
  have hwalls : (D2.beginReplay L.block.g p.R (permanents x.P w) s).walls =
      paidWalls L.block.g x.t S (support p.R s) (fixedSpans L.block.g x.t S (support p.R s)) := by
    rw [← hS]; rfl
  have hbl : blockers (restrictTo L.block.g p.R (D2.beginReplay L.block.g p.R (permanents x.P w) s) b) =
      S.filter fun i => D4.inside b.span i := by
    rw [blockers_restrict,blockers_begin,hS]
  -- every support site is in a block
  have hc : ∀ i ∈ support p.R s, P4.Has (bs.map Block.span) i := by
    intro i hi
    obtain ⟨_,hm,hiy⟩ := P4.Account.cover hacc i hi
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hm
    cases y with
    | wd v => exact hcov.free v hy i hiy
    | ob lo hi' att =>
      exact hcov.paid i (P4.Account.paid hacc i hi ⟨_,hy,(P4.at_ob).mpr ⟨rfl,hiy⟩⟩)
  have hfree : ∀ y ∈ spans L.block.g x.t (support p.R s ∪ S), Disjoint S (Icc y.1 y.2) →
      ∀ i ∈ Icc y.1 y.2, P4.Has (bs.map Block.span) i := by
    intro y hy hd i hi
    apply hcov.free (freeWord p.R s y) _ i hi
    rw [hwork]
    exact List.mem_map.mpr ⟨y,hy,by simp [item,hd]⟩
  have hwall : ∀ a ∈ spans L.block.g x.t (insert 0 (insert x.t (support p.R s))), ∀ o,
      witOf L.block.g S a = some o → ¬ Disjoint (support p.R s) (Icc a.1 a.2) →
      ∀ i ∈ Icc (min a.1 o) (max a.2 o), P4.Has (bs.map Block.span) i := by
    intro a ha o hw hn i hi
    apply hcov.paid i
    rw [hwalls]
    unfold paidWalls
    have hat := (mem_spans.mp ha).le
    have hot := hSt o (wit_spec hw).1
    refine P4.cover_spans _ (mem_biUnion.mpr ⟨a,List.mem_toFinset.mpr
      (List.mem_filter.mpr ⟨ha,by simp [hw]⟩),?_⟩) ?_
    · rw [if_neg hn,hw]
      exact hi
    · rw [mem_Icc] at hi
      omega
  -- the cut start
  generalize hz' : b.span = z at hz hbl
  generalize hs' : restrictSource s z = s'
  generalize hS' : insert 0 (insert x.t (S.filter fun i => D4.inside z i)) = S'
  have hU' : ∀ i, i ∈ support p.R s' ↔ i ∈ support p.R s ∧ i ∈ Icc z.1 z.2 := by
    rw [← hs']
    exact support_restrict hs hg1 hsep hc hz
  have hS'm : ∀ i, i ∈ S' ↔ i = 0 ∨ i = x.t ∨ (i ∈ S ∧ i ∈ Icc z.1 z.2) := by
    intro i
    rw [← hS']
    simp [D4.inside]
  have hA'm : ∀ i, i ∈ support p.R s' ∪ S' ↔
      i = 0 ∨ i = x.t ∨ (i ∈ support p.R s ∪ S ∧ i ∈ Icc z.1 z.2) := by
    intro i
    rw [mem_union,hU',hS'm,mem_union]
    tauto
  have hwork' : (D2.beginReplay L.block.g p.R (S.filter fun i => D4.inside z i) s').work =
      (spans L.block.g x.t (support p.R s' ∪ S')).map (item p.R s' S') := by
    rw [← hS']; rfl
  have hfw : ∀ y : ℕ × ℕ, z.1 ≤ y.1 ∧ y.2 ≤ z.2 → y.1 ≤ y.2 →
      freeWord p.R s' y = freeWord p.R s y := by
    intro y hy ho
    rw [← hs']
    exact freeWord_restrict hs hg1 hsep hc hz hy ho
  unfold Tracks
  rw [hbl,hwork,hwork',List.map_map,List.map_map]
  -- the two lists of spans
  set l1 := spans L.block.g x.t (support p.R s ∪ S)
  set l2 := spans L.block.g x.t (support p.R s' ∪ S')
  have KV := @key_visible L.block.g x.t (support p.R s) S (support p.R s' ∪ S') S' z
    (bs.map Block.span) hg1 hsep hz h0 ht hSt hUt hA'm hS'm hfree
  have KW := @key_word L.block.g x.t (support p.R s) S (support p.R s' ∪ S') S' z
    (bs.map Block.span) hg1 hsep hz h0 ht hSt hUt hA'm hS'm hfree hwall
  have hAt := bound_A hg1 hsep hz h0 ht hSt hUt hA'm hS'm
  have hA't := bound_A' hg1 hsep hz h0 ht hSt hUt hA'm hS'm
  have f1_eq (y : ℕ × ℕ) : (visible b ∘ item p.R s S) y =
      if z.1 ≤ y.1 ∧ y.1 ≤ z.2 ∧ Disjoint S (Icc y.1 y.2) then some (freeWord p.R s y) else none := by
    simp only [Function.comp_apply,visible,item_lo,face_item,hz',D4.inside]
    by_cases h₁ : z.1 ≤ y.1 ∧ y.1 ≤ z.2 <;> by_cases h₂ : Disjoint S (Icc y.1 y.2) <;>
      simp [h₁,h₂] <;> omega
  have f2_eq (y : ℕ × ℕ) : (face ∘ item p.R s' S') y =
      if Disjoint S' (Icc y.1 y.2) then some (freeWord p.R s' y) else none := by
    simp only [Function.comp_apply,face_item]
  have some1 {y : ℕ × ℕ} (h : ((visible b ∘ item p.R s S) y).isSome) :
      (z.1 ≤ y.1 ∧ y.1 ≤ z.2) ∧ Disjoint S (Icc y.1 y.2) := by
    rw [f1_eq] at h
    split at h
    · rename_i h'
      exact ⟨⟨h'.1,h'.2.1⟩,h'.2.2⟩
    · simp at h
  have some2 {y : ℕ × ℕ} (h : ((face ∘ item p.R s' S') y).isSome) : Disjoint S' (Icc y.1 y.2) := by
    rw [f2_eq] at h
    split at h
    · assumption
    · simp at h
  have sort1 : l1.Pairwise (fun a b => a.2 < b.1) :=
    (P4.apart_spans _ _ _ hAt).imp fun h => by unfold P4.Apart at h; omega
  have sort2 : l2.Pairwise (fun a b => a.2 < b.1) :=
    (P4.apart_spans _ _ _ hA't).imp fun h => by unfold P4.Apart at h; omega
  have ord1 : ∀ y ∈ l1, y.1 ≤ y.2 := fun y hy => (mem_spans.mp hy).ord
  have ord2 : ∀ y ∈ l2, y.1 ≤ y.2 := fun y hy => (mem_spans.mp hy).ord
  have ab : ∀ y ∈ l1, ((visible b ∘ item p.R s S) y).isSome →
      y ∈ l2 ∧ (face ∘ item p.R s' S') y = (visible b ∘ item p.R s S) y := by
    intro y hy hs₁
    obtain ⟨hl,hd⟩ := some1 hs₁
    obtain ⟨hyz,hy2,hd'⟩ := KV hy hd (mem_Icc.mpr hl)
    refine ⟨hy2,?_⟩
    rw [f1_eq,f2_eq,if_pos hd',if_pos ⟨hl.1,hl.2,hd⟩,hfw y hyz (ord1 y hy)]
  have ba : ∀ y ∈ l2, ((face ∘ item p.R s' S') y).isSome →
      y ∈ l1 ∧ (visible b ∘ item p.R s S) y = (face ∘ item p.R s' S') y := by
    intro y hy hs₂
    have hd' := some2 hs₂
    obtain ⟨hy1,hd,hyz⟩ := KW hy hd'
    refine ⟨hy1,?_⟩
    have ho := ord1 y hy1
    rw [f1_eq,f2_eq,if_pos hd',if_pos ⟨hyz.1,by omega,hd⟩,hfw y hyz ho]
  -- a permanent site between two words, in either list
  have mid1 : ∀ q ∈ support p.R s ∪ S, ∃ y ∈ l1, q ∈ Icc y.1 y.2 := fun q hq =>
    exists_interval (cl_mem hq (hAt q hq))
  have mid2 : ∀ q ∈ support p.R s' ∪ S', ∃ y ∈ l2, q ∈ Icc y.1 y.2 := fun q hq =>
    exists_interval (cl_mem hq (hA't q hq))
  refine Sync.pack_eq ⟨sort1,sort2,ord1,ord2,ab,ba,?_,?_,?_,?_,?_⟩
  · intro u hu hsu v hv hsv huv
    obtain ⟨hlu,hdu⟩ := some1 hsu
    obtain ⟨hlv,hdv⟩ := some1 hsv
    have hv2 := (ab v hv hsv).1
    have hu2 := (ab u hu hsu).1
    have hvt := ord1 v hv
    have hut := ord1 u hu
    have hvz := (KV hv hdv (mem_Icc.mpr hlv)).1
    constructor
    · rintro ⟨y,hy,h₁,h₂⟩
      by_cases hsy : ((visible b ∘ item p.R s S) y).isSome
      · exact ⟨y,(ab y hy hsy).1,h₁,h₂⟩
      have hyv : y.2 < v.1 := by
        rcases pw_cases sort1 hy hv with rfl|e|e
        · omega
        · exact e
        · have := ord1 y hy; omega
      have hob : ¬ Disjoint S (Icc y.1 y.2) := by
        intro hd
        apply hsy
        rw [f1_eq,if_pos ⟨by omega,by omega,hd⟩]
        rfl
      obtain ⟨q,hq,hqy⟩ := not_disjoint_iff.mp hob
      rw [mem_Icc] at hqy
      have hqz : q ∈ Icc z.1 z.2 := mem_Icc.mpr ⟨by omega,by omega⟩
      obtain ⟨y',hy',hqy'⟩ := mid2 q (mem_union_right _ ((hS'm q).mpr (Or.inr (Or.inr ⟨hq,hqz⟩))))
      rw [mem_Icc] at hqy'
      exact ⟨y',hy',after sort2 ord2 hu2 hy' hqy' (by omega),by omega⟩
    · rintro ⟨y',hy',h₁,h₂⟩
      by_cases hsy : ((face ∘ item p.R s' S') y').isSome
      · exact ⟨y',(ba y' hy' hsy).1,h₁,h₂⟩
      have hyv : y'.2 < v.1 := by
        rcases pw_cases sort2 hy' hv2 with rfl|e|e
        · omega
        · exact e
        · have := ord2 y' hy'; omega
      have hob : ¬ Disjoint S' (Icc y'.1 y'.2) := by
        intro hd
        apply hsy
        rw [f2_eq,if_pos hd]
        rfl
      obtain ⟨q,hq,hqy⟩ := not_disjoint_iff.mp hob
      rw [mem_Icc] at hqy
      have hvt' := (mem_spans.mp hv).le
      have hqS : q ∈ S := by
        rcases (hS'm q).mp hq with h|h|⟨h,_⟩
        · omega
        · omega
        · exact h
      obtain ⟨y,hy,hqy₁⟩ := mid1 q (mem_union_right _ hqS)
      rw [mem_Icc] at hqy₁
      exact ⟨y,hy,after sort1 ord1 hu hy hqy₁ (by omega),by omega⟩
  · intro v hv hsv
    obtain ⟨_,hdv⟩ := some1 hsv
    have hv0 : 0 < v.1 := by
      by_contra hn
      exact disjoint_left.mp hdv h0 (mem_Icc.mpr ⟨by omega,Nat.zero_le _⟩)
    obtain ⟨y,hy,hy0⟩ := mid1 0 (mem_union_right _ h0)
    obtain ⟨y',hy',hy0'⟩ := mid2 0 ((hA'm 0).mpr (Or.inl rfl))
    rw [mem_Icc] at hy0 hy0'
    exact ⟨⟨y,hy,by omega⟩,⟨y',hy',by omega⟩⟩
  · intro v hv hsv
    obtain ⟨_,hdv⟩ := some1 hsv
    have hvl := (mem_spans.mp hv).le
    have hvt : v.2 < x.t := by
      by_contra hn
      exact disjoint_left.mp hdv ht (mem_Icc.mpr ⟨by have := ord1 v hv; omega,by omega⟩)
    obtain ⟨y,hy,hyt⟩ := mid1 x.t (mem_union_right _ ht)
    obtain ⟨y',hy',hyt'⟩ := mid2 x.t ((hA'm x.t).mpr (Or.inr (Or.inl rfl)))
    rw [mem_Icc] at hyt hyt'
    exact ⟨⟨y,hy,after sort1 ord1 hv hy hyt hvt⟩,
      ⟨y',hy',after sort2 ord2 (ab v hv hsv).1 hy' hyt' hvt⟩⟩
  · obtain ⟨y,hy,_⟩ := mid1 0 (mem_union_right _ h0)
    exact List.ne_nil_of_mem hy
  · obtain ⟨y,hy,_⟩ := mid2 0 ((hA'm 0).mpr (Or.inl rfl))
    exact List.ne_nil_of_mem hy

end Start

end CritFPTAS.CA1V2J.P7.Shuffle
