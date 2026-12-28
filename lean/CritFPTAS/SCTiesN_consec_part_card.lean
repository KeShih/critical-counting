import CritFPTAS.SCTiesDefs

/-!
# SC-TIES node proof: `consec_part_card` (`ties.md:67`; Claude line cl-design-scties)
-/

noncomputable section

namespace CritFPTAS.SCTies.N

open Finset

section Aux

variable {Tm : Type} [LinearOrder Tm]

/-- Membership in a `foldr` union of blocks (`ties.md:67`). -/
private theorem mem_foldr_union_iff (r : List (Finset Tm)) (x : Tm) :
    x ∈ r.foldr (· ∪ ·) ∅ ↔ ∃ c ∈ r, x ∈ c := by
  induction r with
  | nil => simp
  | cons c r ih => simp [List.foldr_cons, Finset.mem_union, ih]

/-- `partStarts` of a cons with a nonempty head (`ties.md:67`). -/
private theorem partStarts_cons (b : Finset Tm) (hb : b.Nonempty) (r : List (Finset Tm)) :
    partStarts (b :: r) = insert (b.min' hb) (partStarts r) := by
  unfold partStarts
  rw [List.filterMap_cons_some (b := b.min' hb) (by simp [hb]), List.toFinset_cons]

private theorem partStarts_nil : partStarts ([] : List (Finset Tm)) = ∅ := by
  classical
  unfold partStarts
  simp

/-- Every start is the minimum of a nonempty block of the list (`ties.md:67`). -/
private theorem mem_partStarts {r : List (Finset Tm)} {s : Tm} (hs : s ∈ partStarts r) :
    ∃ c ∈ r, ∃ h : c.Nonempty, s = c.min' h := by
  classical
  unfold partStarts at hs
  rw [List.mem_toFinset, List.mem_filterMap] at hs
  obtain ⟨c, hc, hcs⟩ := hs
  by_cases h : c.Nonempty
  · simp only [dif_pos h, Option.some.injEq] at hcs
    exact ⟨c, hc, h, hcs.symm⟩
  · simp [h] at hcs

/-- The minimum of a nonempty block is a start (`ties.md:67`). -/
private theorem min_mem_partStarts {r : List (Finset Tm)} {c : Finset Tm} (hc : c ∈ r) (hcn : c.Nonempty) :
    c.min' hcn ∈ partStarts r := by
  unfold partStarts
  rw [List.mem_toFinset, List.mem_filterMap]
  exact ⟨c, hc, by simp [hcn]⟩

/-- Splitting a consecutive partition at its head block (`ties.md:67`). -/
private theorem consec_cons {T : Finset Tm} {b : Finset Tm} {r : List (Finset Tm)}
    (h : IsConsecPart T (b :: r)) :
    b.Nonempty ∧ IsConsecPart (r.foldr (· ∪ ·) ∅) r ∧
      (∀ x ∈ b, ∀ y ∈ r.foldr (· ∪ ·) ∅, x < y) ∧ T = b ∪ r.foldr (· ∪ ·) ∅ := by
  obtain ⟨hne, hpw, hU⟩ := h
  rw [List.pairwise_cons] at hpw
  refine ⟨hne b (List.mem_cons_self ..), ⟨fun c hc => hne c (List.mem_cons_of_mem _ hc), hpw.2, rfl⟩,
    ?_, ?_⟩
  · intro x hx y hy
    obtain ⟨c, hc, hyc⟩ := (mem_foldr_union_iff r y).1 hy
    exact hpw.1 c hc x hx y hyc
  · rw [← hU]; rfl

/-- Every start of a consecutive partition lies in `T` (`ties.md:67`). -/
private theorem partStarts_subset {T : Finset Tm} {B : List (Finset Tm)} (h : IsConsecPart T B) :
    partStarts B ⊆ T := by
  intro s hs
  obtain ⟨c, hc, hcn, rfl⟩ := mem_partStarts hs
  rw [← h.2.2, mem_foldr_union_iff]
  exact ⟨c, hc, Finset.min'_mem c hcn⟩

/-- The head block is cut out of `T` by the start set (`ties.md:67`). -/
private theorem head_eq_filter {T : Finset Tm} {b : Finset Tm} {r : List (Finset Tm)}
    (h : IsConsecPart T (b :: r)) (hb : b.Nonempty) :
    b = T.filter (fun x => ∀ s ∈ partStarts (b :: r), s ≤ x → s = b.min' hb) := by
  classical
  obtain ⟨-, hr, hlt, hT⟩ := consec_cons h
  ext x
  rw [Finset.mem_filter, partStarts_cons b hb r]
  constructor
  · intro hx
    refine ⟨hT ▸ Finset.mem_union_left _ hx, fun s hs hsx => ?_⟩
    rcases Finset.mem_insert.1 hs with rfl | hs
    · rfl
    · have hsT := partStarts_subset hr hs
      exact absurd hsx (not_le.2 (hlt x hx s hsT))
  · rintro ⟨hxT, hmin⟩
    rw [hT, Finset.mem_union] at hxT
    rcases hxT with hx | hx
    · exact hx
    · exfalso
      obtain ⟨c, hc, hxc⟩ := (mem_foldr_union_iff r x).1 hx
      have hcn : c.Nonempty := hr.1 c hc
      have hcs : c.min' hcn ∈ partStarts r := min_mem_partStarts hc hcn
      have hcU : c.min' hcn ∈ r.foldr (· ∪ ·) ∅ :=
        (mem_foldr_union_iff r _).2 ⟨c, hc, Finset.min'_mem c hcn⟩
      have heq := hmin (c.min' hcn) (Finset.mem_insert_of_mem hcs) (Finset.min'_le c x hxc)
      have hlt' := hlt (b.min' hb) (Finset.min'_mem b hb) (c.min' hcn) hcU
      rw [heq] at hlt'
      exact lt_irrefl _ hlt'

/-- The head start is not a later start (`ties.md:67`). -/
private theorem head_start_not_mem {T : Finset Tm} {b : Finset Tm} {r : List (Finset Tm)}
    (h : IsConsecPart T (b :: r)) (hb : b.Nonempty) : b.min' hb ∉ partStarts r := by
  obtain ⟨-, hr, hlt, -⟩ := consec_cons h
  intro hs
  have := hlt (b.min' hb) (Finset.min'_mem b hb) _ (partStarts_subset hr hs)
  exact lt_irrefl _ this

/-- The head start is the minimum of all starts (`ties.md:67`). -/
private theorem head_start_eq_min {T : Finset Tm} {b : Finset Tm} {r : List (Finset Tm)}
    (h : IsConsecPart T (b :: r)) (hb : b.Nonempty) :
    ∀ s ∈ partStarts (b :: r), b.min' hb ≤ s := by
  classical
  obtain ⟨-, hr, hlt, -⟩ := consec_cons h
  intro s hs
  rw [partStarts_cons b hb r, Finset.mem_insert] at hs
  rcases hs with rfl | hs
  · exact le_refl _
  · exact (hlt _ (Finset.min'_mem b hb) s (partStarts_subset hr hs)).le

/-- Clause 1: a consecutive partition is determined by its start set (`ties.md:67`). -/
private theorem consec_eq_of_starts :
    ∀ (B₁ : List (Finset Tm)) (T : Finset Tm) (B₂ : List (Finset Tm)),
      IsConsecPart T B₁ → IsConsecPart T B₂ → partStarts B₁ = partStarts B₂ → B₁ = B₂ := by
  classical
  intro B₁
  induction B₁ with
  | nil =>
    intro T B₂ _ h₂ hs
    cases B₂ with
    | nil => rfl
    | cons b₂ r₂ =>
      exfalso
      have hb₂ : b₂.Nonempty := h₂.1 b₂ (List.mem_cons_self ..)
      have : b₂.min' hb₂ ∈ partStarts (b₂ :: r₂) := by
        rw [partStarts_cons b₂ hb₂ r₂]; exact Finset.mem_insert_self _ _
      rw [← hs, partStarts_nil] at this
      exact absurd this (Finset.notMem_empty _)
  | cons b₁ r₁ ih =>
    intro T B₂ h₁ h₂ hs
    have hb₁ : b₁.Nonempty := h₁.1 b₁ (List.mem_cons_self ..)
    cases B₂ with
    | nil =>
      exfalso
      have : b₁.min' hb₁ ∈ partStarts (b₁ :: r₁) := by
        rw [partStarts_cons b₁ hb₁ r₁]; exact Finset.mem_insert_self _ _
      rw [hs, partStarts_nil] at this
      exact absurd this (Finset.notMem_empty _)
    | cons b₂ r₂ =>
      have hb₂ : b₂.Nonempty := h₂.1 b₂ (List.mem_cons_self ..)
      -- the two head starts agree: both are the minimum of the common start set
      have hm : b₁.min' hb₁ = b₂.min' hb₂ := by
        have hm1 : b₁.min' hb₁ ∈ partStarts (b₂ :: r₂) := by
          rw [← hs, partStarts_cons b₁ hb₁ r₁]; exact Finset.mem_insert_self _ _
        have hm2 : b₂.min' hb₂ ∈ partStarts (b₁ :: r₁) := by
          rw [hs, partStarts_cons b₂ hb₂ r₂]; exact Finset.mem_insert_self _ _
        exact le_antisymm (head_start_eq_min h₁ hb₁ _ hm2) (head_start_eq_min h₂ hb₂ _ hm1)
      have hbb : b₁ = b₂ := by
        rw [head_eq_filter h₁ hb₁, head_eq_filter h₂ hb₂, hs, hm]
      subst hbb
      obtain ⟨-, hr₁, -, hT₁⟩ := consec_cons h₁
      obtain ⟨-, hr₂, -, hT₂⟩ := consec_cons h₂
      -- the tails partition the same set `T \ b₁`
      have hU : r₁.foldr (· ∪ ·) ∅ = r₂.foldr (· ∪ ·) ∅ := by
        obtain ⟨-, -, hlt₁, -⟩ := consec_cons h₁
        obtain ⟨-, -, hlt₂, -⟩ := consec_cons h₂
        have e1 : r₁.foldr (· ∪ ·) ∅ = T \ b₁ := by
          ext y
          constructor
          · intro hy
            refine Finset.mem_sdiff.2 ⟨hT₁ ▸ Finset.mem_union_right _ hy, fun hyb => ?_⟩
            exact lt_irrefl _ (hlt₁ y hyb y hy)
          · intro hy
            obtain ⟨hyT, hyb⟩ := Finset.mem_sdiff.1 hy
            rw [hT₁, Finset.mem_union] at hyT
            exact hyT.resolve_left hyb
        have e2 : r₂.foldr (· ∪ ·) ∅ = T \ b₁ := by
          ext y
          constructor
          · intro hy
            refine Finset.mem_sdiff.2 ⟨hT₂ ▸ Finset.mem_union_right _ hy, fun hyb => ?_⟩
            exact lt_irrefl _ (hlt₂ y hyb y hy)
          · intro hy
            obtain ⟨hyT, hyb⟩ := Finset.mem_sdiff.1 hy
            rw [hT₂, Finset.mem_union] at hyT
            exact hyT.resolve_left hyb
        rw [e1, e2]
      have hst : partStarts r₁ = partStarts r₂ := by
        have n1 := head_start_not_mem h₁ hb₁
        have n2 := head_start_not_mem h₂ hb₂
        have e := hs
        rw [partStarts_cons b₁ hb₁ r₁, partStarts_cons b₁ hb₂ r₂] at e
        rw [← Finset.erase_insert n1, e, Finset.erase_insert n2]
      rw [ih _ r₂ hr₁ (hU ▸ hr₂) hst]

end Aux

/-- Consecutive ordered partitions of `T` inject into `T.powerset`, giving cardinality `≤ 2^|T|` (`ties.md:67`). -/
theorem consec_part_card_proof : ConsecPartCardStmt := by
  refine ⟨?_, ?_, ?_⟩
  · intro Tm _ _ T B₁ B₂ h₁ h₂ hs
    exact consec_eq_of_starts B₁ T B₂ h₁ h₂ hs
  · intro Tm _ _ T F hF
    classical
    have hle : F.card ≤ T.powerset.card := by
      refine Finset.card_le_card_of_injOn partStarts ?_ ?_
      · intro B hB
        exact Finset.mem_powerset.2 (partStarts_subset (hF B hB))
      · intro B₁ hB₁ B₂ hB₂ hs
        exact consec_eq_of_starts B₁ T B₂ (hF B₁ hB₁) (hF B₂ hB₂) hs
    rwa [Finset.card_powerset] at hle
  · intro ws hne hpw
    refine ⟨?_, ?_, rfl⟩
    · intro b hb
      obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hb
      exact (hne w hw).1
    · rw [List.pairwise_map]
      refine hpw.imp_of_mem fun {w₁ w₂} hw₁ hw₂ hlt x hx y hy => ?_
      have h1 : x ≤ w₁.2.2 := ((hne w₁ hw₁).2 x hx).2
      have h2 : w₂.2.1 ≤ y := ((hne w₂ hw₂).2 y hy).1
      have h3 : w₁.2.2 < w₂.2.1 := hlt
      omega

end CritFPTAS.SCTies.N
