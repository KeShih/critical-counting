import Mathlib.Data.List.Perm.Subperm
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Forall2
import Mathlib.Data.Set.Function

/-!
# CA-1 v2, P22K-A1_3t. Landing of lists with multiplicities (generic)

Status report: `scratch/p7k-status/P22-A1_3t.md`.

`Lands R A B` says that the list `A` is related elementwise, in order, to a sub-multiset of
`B`. It is equivalent to an injection of positions of `A` into positions of `B` that relates
the entries (`lands_iff_inject`). Unlike the position form it composes through `flatMap`
and `filter` (`Lands.flatMap`, `Lands.filter`), so an occurrence-list injection can be built
level by level from the list construction of the occurrences.

All results are generic. No piece is assumed inside a definition.
-/

namespace CritFPTAS.CA1V2J.P22.K.A1.P2.T3

universe u₁ u₂ u₃ u₄

/-- `A` lands in `B` through `R`: a sub-multiset of `B` is related to `A` in order. -/
def Lands {α : Type u₁} {β : Type u₂} (R : α → β → Prop) (A : List α) (B : List β) : Prop :=
  ∃ l : List β, l.Subperm B ∧ List.Forall₂ R A l

section Positions
variable {α : Type u₁} {β : Type u₂}

private theorem forall₂_get' {R : α → β → Prop} {A : List α} {l : List β}
    (h : List.Forall₂ R A l) :
    ∃ e : A.length = l.length, ∀ i : Fin A.length, R (A.get i) (l.get (i.cast e)) := by
  obtain ⟨e, hR⟩ := List.forall₂_iff_get.mp h
  exact ⟨e, fun i => hR i.val i.isLt (e ▸ i.isLt)⟩

private theorem get_of_getElem? {l l' : List β} {i : Fin l.length} {j : Fin l'.length}
    (h : l[i.val]? = l'[j.val]?) : l.get i = l'.get j := by
  rw [List.getElem?_eq_getElem i.isLt, List.getElem?_eq_getElem j.isLt] at h
  simpa using h

/-- A sub-multiset gives an injection of positions preserving the entries. -/
theorem subperm_inject {l B : List β} (h : l.Subperm B) :
    ∃ σ : Fin l.length → Fin B.length, Function.Injective σ ∧ ∀ i, B.get (σ i) = l.get i := by
  classical
  induction l generalizing B with
  | nil => exact ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | cons b l ih =>
    have hb : b ∈ B := h.subset List.mem_cons_self
    obtain ⟨B₁, B₂, -, rfl, he⟩ := List.exists_erase_eq hb
    have ht : l.Subperm (B₁ ++ B₂) := by
      have h' := h.erase b
      rwa [List.erase_cons_head, he] at h'
    obtain ⟨σ, hσ, hget⟩ := ih ht
    have emb_lt : ∀ j : Fin (B₁ ++ B₂).length,
        (if j.val < B₁.length then j.val else j.val + 1) < (B₁ ++ b :: B₂).length := by
      intro j
      have hj := j.isLt
      simp only [List.length_append, List.length_cons] at hj ⊢
      split_ifs <;> omega
    let emb : Fin (B₁ ++ B₂).length → Fin (B₁ ++ b :: B₂).length := fun j =>
      ⟨if j.val < B₁.length then j.val else j.val + 1, emb_lt j⟩
    have emb_get : ∀ j, (B₁ ++ b :: B₂).get (emb j) = (B₁ ++ B₂).get j := by
      intro j
      apply get_of_getElem?
      by_cases h₁ : j.val < B₁.length
      · simp only [emb, if_pos h₁]
        rw [List.getElem?_append_left h₁, List.getElem?_append_left h₁]
      · simp only [emb, if_neg h₁]
        rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega),
          show j.val + 1 - B₁.length = (j.val - B₁.length) + 1 by omega,
          List.getElem?_cons_succ]
    have emb_ne : ∀ j, (emb j).val ≠ B₁.length := by
      intro j
      simp only [emb]
      split_ifs <;> omega
    have emb_inj : Function.Injective emb := by
      intro i j hij
      apply Fin.ext
      have e := congrArg Fin.val hij
      simp only [emb] at e
      split_ifs at e <;> omega
    let τ : Fin (b :: l).length → Fin (B₁ ++ b :: B₂).length := fun i =>
      Fin.cases ⟨B₁.length, by simp⟩ (fun j => emb (σ j)) i
    refine ⟨τ, ?_, ?_⟩
    · intro i j hij
      induction i using Fin.cases with
      | zero =>
        induction j using Fin.cases with
        | zero => rfl
        | succ j =>
          simp only [τ, Fin.cases_zero, Fin.cases_succ] at hij
          exact absurd (congrArg Fin.val hij).symm (emb_ne _)
      | succ i =>
        induction j using Fin.cases with
        | zero =>
          simp only [τ, Fin.cases_zero, Fin.cases_succ] at hij
          exact absurd (congrArg Fin.val hij) (emb_ne _)
        | succ j =>
          simp only [τ, Fin.cases_succ] at hij
          exact congrArg Fin.succ (hσ (emb_inj hij))
    · intro i
      induction i using Fin.cases with
      | zero =>
        simp only [τ, Fin.cases_zero]
        apply get_of_getElem?
        rw [List.getElem?_append_right (le_refl _), Nat.sub_self]
        rfl
      | succ j =>
        simp only [τ, Fin.cases_succ]
        rw [emb_get, hget]
        rfl

/-- **Landing is an injection of positions.** -/
theorem lands_iff_inject (R : α → β → Prop) (A : List α) (B : List β) :
    Lands R A B ↔ ∃ τ : Fin A.length → Fin B.length,
      Function.Injective τ ∧ ∀ i, R (A.get i) (B.get (τ i)) := by
  constructor
  · rintro ⟨l, hl, hf⟩
    obtain ⟨e, hR⟩ := forall₂_get' hf
    obtain ⟨σ, hσ, hget⟩ := subperm_inject hl
    refine ⟨fun i => σ (i.cast e), ?_, fun i => ?_⟩
    · intro i j hij
      have h₁ := hσ hij
      exact Fin.ext (by simpa using congrArg Fin.val h₁)
    · simp only
      rw [hget]
      exact hR i
  · rintro ⟨τ, hτ, hR⟩
    refine ⟨(List.finRange A.length).map (fun i => B.get (τ i)), ?_, ?_⟩
    · have hs : ((List.finRange A.length).map τ).Subperm (List.finRange B.length) :=
        List.Nodup.subperm ((List.nodup_finRange _).map hτ) (fun j _ => List.mem_finRange j)
      obtain ⟨m, hm, hs'⟩ := hs
      have h₂ : (((List.finRange A.length).map τ).map B.get).Subperm
          ((List.finRange B.length).map B.get) := ⟨m.map B.get, hm.map _, hs'.map _⟩
      rw [List.map_map, List.map_get_finRange] at h₂
      exact h₂
    · rw [List.forall₂_iff_get]
      refine ⟨by simp, fun i h₁ h₂ => ?_⟩
      simpa using hR ⟨i, h₁⟩

end Positions

/-! ## Composition -/

section Compose
variable {α : Type u₁} {β : Type u₂} {γ : Type u₃} {δ : Type u₄}

theorem Lands.of_forall₂ {R : α → β → Prop} {A : List α} {B : List β}
    (h : List.Forall₂ R A B) : Lands R A B :=
  ⟨B, List.Subperm.refl B, h⟩

theorem Lands.subperm_right {R : α → β → Prop} {A : List α} {B C : List β}
    (h : Lands R A B) (hBC : B.Subperm C) : Lands R A C := by
  obtain ⟨l, hl, hf⟩ := h
  exact ⟨l, hl.trans hBC, hf⟩

/-- A landing may record that the related entries are members. -/
theorem Lands.mem {R : α → β → Prop} {A : List α} {B : List β} (h : Lands R A B) :
    Lands (fun a b => R a b ∧ a ∈ A ∧ b ∈ B) A B := by
  obtain ⟨l, hl, hf⟩ := h
  refine ⟨l, hl, ?_⟩
  have hsub : ∀ z ∈ l, z ∈ B := fun z hz => hl.subset hz
  have aux : ∀ {A' : List α} {l' : List β}, List.Forall₂ R A' l' → (∀ a ∈ A', a ∈ A) →
      (∀ z ∈ l', z ∈ B) → List.Forall₂ (fun a b => R a b ∧ a ∈ A ∧ b ∈ B) A' l' := by
    intro A' l' hf' hA hB
    induction hf' with
    | nil => exact .nil
    | cons hab _ ih =>
      exact .cons ⟨hab, hA _ List.mem_cons_self, hB _ List.mem_cons_self⟩
        (ih (fun a ha => hA a (List.mem_cons_of_mem _ ha))
          (fun z hz => hB z (List.mem_cons_of_mem _ hz)))
  exact aux hf (fun a ha => ha) hsub

/-- An injective relating map from a duplicate-free list lands it in any list containing the
images. -/
theorem lands_of_injOn {R : α → β → Prop} {A : List α} {B : List β} (hA : A.Nodup)
    (T : α → β) (hT : ∀ a ∈ A, T a ∈ B ∧ R a (T a)) (hinj : Set.InjOn T {a | a ∈ A}) :
    Lands R A B := by
  refine ⟨A.map T, List.Nodup.subperm (hA.map_on fun a ha b hb e => hinj ha hb e) ?_, ?_⟩
  · intro z hz
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hz
    exact (hT a ha).1
  · rw [List.forall₂_map_right_iff]
    clear hinj
    induction A with
    | nil => exact .nil
    | cons a A ih =>
      exact .cons (hT a List.mem_cons_self).2
        (ih hA.of_cons (fun b hb => hT b (List.mem_cons_of_mem _ hb)))

private theorem sublist_flatMap {l l' : List β} (g : β → List γ) (h : l.Sublist l') :
    (l.flatMap g).Sublist (l'.flatMap g) := by
  induction h with
  | slnil => exact List.Sublist.refl _
  | cons a _ ih =>
    rw [List.flatMap_cons]
    exact ih.trans (List.sublist_append_right _ _)
  | cons_cons a _ ih =>
    rw [List.flatMap_cons, List.flatMap_cons]
    exact (List.Sublist.refl _).append ih

private theorem subperm_flatMap_left {l l' : List β} (g : β → List γ) (h : l.Subperm l') :
    (l.flatMap g).Subperm (l'.flatMap g) := by
  obtain ⟨m, hm, hs⟩ := h
  exact ⟨m.flatMap g, hm.flatMap_right g, sublist_flatMap g hs⟩

private theorem lands_flatMap_aux {R : α → β → Prop} {S : γ → δ → Prop}
    {f : α → List γ} {g : β → List δ}
    (hfg : ∀ a b, R a b → Lands S (f a) (g b)) {A : List α} {l : List β}
    (hf : List.Forall₂ R A l) : Lands S (A.flatMap f) (l.flatMap g) := by
  induction hf with
  | nil => exact ⟨[], List.nil_subperm, .nil⟩
  | @cons a b A' l' hab _ ih =>
    obtain ⟨m₁, hm₁, hf₁⟩ := hfg a b hab
    obtain ⟨m₂, hm₂, hf₂⟩ := ih
    refine ⟨m₁ ++ m₂, ?_, ?_⟩
    · rw [List.flatMap_cons]
      exact hm₁.append hm₂
    · rw [List.flatMap_cons]
      exact List.rel_append hf₁ hf₂

/-- **Landing through `flatMap`.** -/
theorem Lands.flatMap {R : α → β → Prop} {S : γ → δ → Prop} {A : List α} {B : List β}
    {f : α → List γ} {g : β → List δ} (h : Lands R A B)
    (hfg : ∀ a b, R a b → Lands S (f a) (g b)) : Lands S (A.flatMap f) (B.flatMap g) := by
  obtain ⟨l, hl, hf⟩ := h
  exact (lands_flatMap_aux hfg hf).subperm_right (subperm_flatMap_left g hl)

/-- **Landing through `filter`.** -/
theorem Lands.filter {R : α → β → Prop} {A : List α} {B : List β} (P : α → Bool)
    (Q : β → Bool) (h : Lands R A B) (hPQ : ∀ a b, R a b → P a = true → Q b = true) :
    Lands R (A.filter P) (B.filter Q) := by
  obtain ⟨l, hl, hf⟩ := h
  have aux : ∃ m : List β, m.Sublist (l.filter Q) ∧ List.Forall₂ R (A.filter P) m := by
    clear hl
    induction hf with
    | nil => exact ⟨[], List.nil_sublist _, .nil⟩
    | @cons a b A' l' hab _ ih =>
      obtain ⟨m, hm, hfm⟩ := ih
      by_cases hp : P a = true
      · have hq := hPQ a b hab hp
        refine ⟨b :: m, ?_, ?_⟩
        · rw [List.filter_cons_of_pos hq]
          exact hm.cons_cons b
        · rw [List.filter_cons_of_pos hp]
          exact .cons hab hfm
      · refine ⟨m, hm.trans ((List.sublist_cons_self b l').filter Q), ?_⟩
        rwa [List.filter_cons_of_neg hp]
  obtain ⟨m, hm, hfm⟩ := aux
  exact ⟨m, hm.subperm.trans (hl.filter Q), hfm⟩

end Compose

end CritFPTAS.CA1V2J.P22.K.A1.P2.T3
