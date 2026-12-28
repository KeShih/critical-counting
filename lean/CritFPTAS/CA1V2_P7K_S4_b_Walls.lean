import CritFPTAS.CA1V2_P7K_S4_b_Parts

/-!
# CA-1 v2, P7K, Step 4 (piece 4b, walls). Wall slices of a grouping

* `wall_terminal`: the terminal of a wall block of `D4.group` is a slice `D4.sliceItem att₀ z`
  of an obstacle `ob lo hi att₀` of the work list, `z ∈ D4.wallSpans g a lo hi stop`; its
  attachments are those of `att₀` enclosed in `z` (CA1V2_D4.lean:62).
* `wallSpans_hi`: a wall slice ends inside its obstacle.
* `item_eq_of_meet`: two items of a gapped work list that share a site are equal.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P7K.S4
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {d : ℕ}

section Walls
variable {t g : ℕ} {a : Replay d t}

/-- **The terminal of a wall block** is a slice of an obstacle of the input list. -/
theorem wall_terminal : ∀ (xs : List (Item d)) (ws : List (WWord d)) (bs : List (D4.Block d)),
    bs ∈ D4.group g a xs ws → ∀ B ∈ bs, ∀ f e (att : List (Rec d)), B.terminal = .ob f e att →
      ∃ lo hi att₀ stop, Item.ob lo hi att₀ ∈ xs ∧ (f, e) ∈ D4.wallSpans g a lo hi stop ∧
        att = att₀.filter (fun ra => D4.enclosed (f, e) (ra.s, ra.e))
  | [], ws, bs, hbs => by
    rw [D4.group] at hbs
    split at hbs
    · rcases List.mem_singleton.mp hbs with rfl
      simp
    · simp at hbs
  | .ob lo hi att₀ :: rest, ws, bs, hbs => by
    rw [D4.group] at hbs
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hbs
    intro B hB f e att hB'
    rcases List.mem_append.mp hB with hB | hB
    · unfold D4.wallBlocks at hB
      split at hB
      · simp at hB
      · rename_i z zs hz
        have hsl : ∀ u ∈ D4.wallSpans g a lo hi (!ws.isEmpty),
            (D4.sliceItem att₀ u = .ob f e att) →
            ∃ lo' hi' att₀' stop, Item.ob lo' hi' att₀' ∈ Item.ob lo hi att₀ :: rest ∧
              (f, e) ∈ D4.wallSpans g a lo' hi' stop ∧
              att = att₀'.filter (fun ra => D4.enclosed (f, e) (ra.s, ra.e)) := by
          intro u hu hsu
          unfold D4.sliceItem at hsu
          cases hsu
          exact ⟨lo, hi, att₀, !ws.isEmpty, List.mem_cons_self, hu, rfl⟩
        rcases List.mem_cons.mp hB with rfl | hB
        · exact hsl z (by rw [hz]; exact List.mem_cons_self) hB'
        · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hB
          exact hsl u (by rw [hz]; exact List.mem_cons_of_mem _ hu) hB'
    · obtain ⟨lo', hi', att₀', stop, hm, hw, he⟩ := wall_terminal rest [] l hl B hB f e att hB'
      exact ⟨lo', hi', att₀', stop, List.mem_cons_of_mem _ hm, hw, he⟩
  | .wd v :: rest, ws, bs, hbs => by
    rw [D4.group] at hbs
    split at hbs
    · simp at hbs
    have hclose : ∀ bs' ∈ (D4.group g a rest []).map (⟨ws, .wd v⟩ :: ·), ∀ B ∈ bs',
        ∀ f e (att : List (Rec d)), B.terminal = .ob f e att →
          ∃ lo hi att₀ stop, Item.ob lo hi att₀ ∈ Item.wd v :: rest ∧
            (f, e) ∈ D4.wallSpans g a lo hi stop ∧
            att = att₀.filter (fun ra => D4.enclosed (f, e) (ra.s, ra.e)) := by
      intro bs' hbs' B hB f e att hB'
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hbs'
      rcases List.mem_cons.mp hB with rfl | hB
      · cases hB'
      · obtain ⟨lo', hi', att₀', stop, hm, hw, he⟩ := wall_terminal rest [] l hl B hB f e att hB'
        exact ⟨lo', hi', att₀', stop, List.mem_cons_of_mem _ hm, hw, he⟩
    split at hbs
    · rcases List.mem_append.mp hbs with hbs | hbs
      · exact hclose bs hbs
      · intro B hB f e att hB'
        obtain ⟨lo', hi', att₀', stop, hm, hw, he⟩ :=
          wall_terminal rest (ws ++ [v]) bs hbs B hB f e att hB'
        exact ⟨lo', hi', att₀', stop, List.mem_cons_of_mem _ hm, hw, he⟩
    · exact hclose bs hbs

/-- **A wall slice ends inside its obstacle.** -/
theorem wallSpans_hi {lo hi : ℕ} {stop : Bool} {z : D2.Span} (hz : z ∈ D4.wallSpans g a lo hi stop)
    (hlh : lo ≤ hi) (ht : hi ≤ t) : z.2 ≤ hi := by
  classical
  unfold D4.wallSpans at hz
  dsimp only at hz
  set paid := (a.walls.filter (D4.enclosed (lo, hi))).toFinset.biUnion fun z => Icc z.1 z.2
  have hpaid : ∀ x ∈ paid, x ≤ hi := by
    intro x hx
    obtain ⟨u, hu, hxu⟩ := Finset.mem_biUnion.mp hx
    have he := (List.mem_filter.mp (List.mem_toFinset.mp hu)).2
    simp only [D4.enclosed, decide_eq_true_eq] at he
    exact (mem_Icc.mp hxu).2.trans he.2
  have hU : ∀ x ∈ (if stop then insert lo paid else paid), x ≤ hi := by
    intro x hx
    split at hx
    · rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hlh
      · exact hpaid x hx
    · exact hpaid x hx
  have hI := P3.mem_spans.mp hz
  exact hU _ (hI.ends fun x hx => (hU x hx).trans ht).2

end Walls

/-- **Items of a gapped list sharing a site are equal.** -/
theorem item_eq_of_meet {g : ℕ} {l : List (Item d)} (hgap : l.Pairwise (fun a b => a.hi + g < b.lo))
    {y₁ y₂ : Item d} (h₁ : y₁ ∈ l) (h₂ : y₂ ∈ l) {i : ℕ} (hi₁ : y₁.lo ≤ i ∧ i ≤ y₁.hi)
    (hi₂ : y₂.lo ≤ i ∧ i ≤ y₂.hi) : y₁ = y₂ := by
  obtain ⟨j₁, rfl⟩ := List.mem_iff_get.mp h₁
  obtain ⟨j₂, rfl⟩ := List.mem_iff_get.mp h₂
  rcases lt_trichotomy j₁ j₂ with hlt | rfl | hlt
  · have := hgap.rel_get_of_lt hlt
    omega
  · rfl
  · have := hgap.rel_get_of_lt hlt
    omega

end CritFPTAS.CA1V2J.P7K.S4
end
