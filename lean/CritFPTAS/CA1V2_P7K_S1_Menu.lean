import CritFPTAS.CA1V2_P7K_S1_Defs

/-!
# CA-1 v2, P7K, Step 1. The term and face menus of one row

Facts about `rowMenu` (CA1V2_P7K_S1_Defs.lean): every entry has the label of the row
(`er_of_mem`), carries its arrow fields, has its edge count recomputed and a face window
inside the path; the menu is free of repetitions (`rowMenu_nodup`), commutes with the arrow
fields (`rowMenu_setW`) and is the menu of `D4.atSlot` (`atSlot_swap`).
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P7K.S1
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {d : ℕ}

/-! ## Arrow fields of a row -/

/-- The arrow fields set by `D4.matchInput` and `D4.land`. -/
def wf (r : RowD) : Option ℕ × Option ℕ × Option ℕ := (r.tgt, r.decl, r.wit)

/-- Set the arrow fields of a row. -/
def setW (r : RowD) (z : Option ℕ × Option ℕ × Option ℕ) : RowD :=
  {r with tgt := z.1, decl := z.2.1, wit := z.2.2}

theorem setW_wf (r : RowD) : setW r (wf r) = r := rfl
theorem setW_setW (r : RowD) (z z') : setW (setW r z) z' = setW r z' := rfl
theorem wf_setW (r : RowD) (z) : wf (setW r z) = z := rfl
theorem er_setW (r : RowD) (z) : er (setW r z) = setW (er r) z := rfl
theorem wf_er (r : RowD) : wf (er r) = wf r := rfl
theorem er_er (r : RowD) : er (er r) = er r := rfl
theorem er_alt (r : RowD) (a) : er {r with alt := a} = er r := rfl
theorem er_traj (r : RowD) (n : ℕ) : er {r with traj := n} = er r := rfl

/-- The fields kept by `er`. -/
theorem er_fields {r r' : RowD} (h : er r = er r') :
    r.pos = r'.pos ∧ r.ch = r'.ch ∧ r.slot = r'.slot ∧ r.site = r'.site ∧ r.phase = r'.phase ∧
      r.matIO = r'.matIO ∧ r.legs = r'.legs ∧ r.tag = r'.tag ∧ wf r = wf r' := by
  have h1 := congrArg RowD.pos h
  have h2 := congrArg RowD.ch h
  have h3 := congrArg RowD.slot h
  have h4 := congrArg RowD.site h
  have h5 := congrArg RowD.phase h
  have h6 := congrArg RowD.matIO h
  have h7 := congrArg RowD.legs h
  have h8 := congrArg RowD.tag h
  have h9 := congrArg wf h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

theorem er_setW_wf {r t : RowD} (h : er t = er r) : setW t (wf r) = t := by
  have := (er_fields h).2.2.2.2.2.2.2.2
  rw [← this]; rfl

theorem short_of_er {r r' : RowD} (h : er r = er r') : D4.short r = D4.short r' := by
  unfold D4.short; rw [(er_fields h).2.1]

theorem demand_of_er {r r' : RowD} (h : er r = er r') : D4.demand r = D4.demand r' := by
  unfold D4.demand; rw [(er_fields h).2.1]

theorem tagOf_of_er (x : Instc d) {r r' : RowD} (h : er r = er r') :
    D4.tagOf x r = D4.tagOf x r' := by
  obtain ⟨-, hc, -, hs, hp, -⟩ := er_fields h
  unfold D4.tagOf; rw [hc, hs, hp]

/-! ## Faces and terms -/

theorem mem_alternatives {N : ℕ} {dir : Bool} {r v : RowD} (h : v ∈ D4.alternatives N dir r) :
    ∃ a, v = {r with alt := a} ∧ (a = r.alt ∨ (dir = true ∧ D4.short r = true ∧
      ∃ hh b, a = some (hh, b) ∧ 1 ≤ hh ∧ r.pos + hh ≤ N)) := by
  unfold D4.alternatives at h
  rcases List.mem_cons.mp h with rfl | h
  · exact ⟨v.alt, rfl, Or.inl rfl⟩
  split at h
  · rename_i hc
    obtain ⟨hh, hm, hv⟩ := List.mem_flatMap.mp h
    have hr := List.mem_range'_1.mp hm
    simp only [Bool.and_eq_true] at hc
    rcases List.mem_cons.mp hv with rfl | hv
    · exact ⟨_, rfl, Or.inr ⟨hc.1, hc.2, hh, true, rfl, hr.1, by omega⟩⟩
    · rcases List.mem_singleton.mp hv with rfl
      exact ⟨_, rfl, Or.inr ⟨hc.1, hc.2, hh, false, rfl, hr.1, by omega⟩⟩
  · simp at h

theorem mem_terms {L : Plan d} {x : Instc d} {w : Word d x.t} {s : Fin d} {dir : Bool}
    {gap : ℕ} {raw u : RowD} (h : u ∈ D4.terms L x w s dir gap raw) :
    ∃ T ρ q, u = {raw with traj := legsEdgeCount raw, term := T, rho := ρ, qry := q} := by
  unfold D4.terms at h
  cases hc : raw.ch <;> cases dir <;> simp [hc] at h <;> aesop

theorem er_of_mem_terms {L : Plan d} {x : Instc d} {w : Word d x.t} {s : Fin d} {dir : Bool}
    {gap : ℕ} {raw u : RowD} (h : u ∈ D4.terms L x w s dir gap raw) :
    er u = er {raw with alt := u.alt} := by
  obtain ⟨T, ρ, q, rfl⟩ := mem_terms h
  rfl

theorem alt_of_mem_terms {L : Plan d} {x : Instc d} {w : Word d x.t} {s : Fin d} {dir : Bool}
    {gap : ℕ} {raw u : RowD} (h : u ∈ D4.terms L x w s dir gap raw) : u.alt = raw.alt := by
  obtain ⟨T, ρ, q, rfl⟩ := mem_terms h
  rfl

theorem traj_of_mem_terms {L : Plan d} {x : Instc d} {w : Word d x.t} {s : Fin d} {dir : Bool}
    {gap : ℕ} {raw u : RowD} (h : u ∈ D4.terms L x w s dir gap raw) :
    u.traj = legsEdgeCount u := by
  obtain ⟨T, ρ, q, rfl⟩ := mem_terms h
  rfl

theorem ch_of_mem_terms {L : Plan d} {x : Instc d} {w : Word d x.t} {s : Fin d} {dir : Bool}
    {gap : ℕ} {raw u : RowD} (h : u ∈ D4.terms L x w s dir gap raw) : u.ch = raw.ch := by
  obtain ⟨T, ρ, q, rfl⟩ := mem_terms h
  rfl

theorem terms_traj (L : Plan d) (x : Instc d) (w : Word d x.t) (s : Fin d) (dir : Bool) (gap : ℕ)
    (r : RowD) (n : ℕ) : D4.terms L x w s dir gap {r with traj := n} = D4.terms L x w s dir gap r :=
  rfl

theorem terms_setW (L : Plan d) (x : Instc d) (w : Word d x.t) (s : Fin d) (dir : Bool) (gap : ℕ)
    (r : RowD) (z : Option ℕ × Option ℕ × Option ℕ) :
    D4.terms L x w s dir gap (setW r z) = (D4.terms L x w s dir gap r).map (setW · z) := by
  unfold D4.terms
  cases dir <;> cases hc : r.ch <;>
    simp [setW, hc, D4.lowRange, List.map_flatMap, Function.comp_def, legsEdgeCount]

theorem alternatives_setW (N : ℕ) (dir : Bool) (r : RowD) (z : Option ℕ × Option ℕ × Option ℕ) :
    D4.alternatives N dir (setW r z) = (D4.alternatives N dir r).map (setW · z) := by
  unfold D4.alternatives
  have hs : D4.short (setW r z) = D4.short r := rfl
  rw [hs]
  split
  · simp [List.map_flatMap, setW]
  · simp

theorem alternatives_traj (N : ℕ) (dir : Bool) (r : RowD) (n : ℕ) :
    D4.alternatives N dir {r with traj := n} =
      (D4.alternatives N dir r).map fun v => {v with traj := n} := by
  unfold D4.alternatives
  have hs : D4.short {r with traj := n} = D4.short r := rfl
  rw [hs]
  split
  · simp [List.map_flatMap]
  · simp

/-! ## The menu of a row -/

section Menu
variable (L : Plan d) (x : Instc d) (w : Word d x.t)

theorem rowMenu_congr (s : Fin d) (dir : Bool) {r r' : RowD} (h : er r = er r') :
    rowMenu L x w s dir r = rowMenu L x w s dir r' := by
  unfold rowMenu; rw [h]

theorem rowMenu_setW (s : Fin d) (dir : Bool) (r : RowD) (z : Option ℕ × Option ℕ × Option ℕ) :
    rowMenu L x w s dir (setW r z) = (rowMenu L x w s dir r).map (setW · z) := by
  unfold rowMenu
  rw [er_setW, alternatives_setW, List.flatMap_map, List.map_flatMap]
  exact congrArg (fun f => List.flatMap f _) (funext fun v => terms_setW L x w s dir 0 v z)

variable {L x w}

theorem er_of_mem {s : Fin d} {dir : Bool} {r u : RowD} (h : u ∈ rowMenu L x w s dir r) :
    er u = er r := by
  obtain ⟨v, hv, hu⟩ := List.mem_flatMap.mp h
  obtain ⟨a, rfl, -⟩ := mem_alternatives hv
  rw [er_of_mem_terms hu, er_alt, er_alt, er_er]

theorem traj_of_mem {s : Fin d} {dir : Bool} {r u : RowD} (h : u ∈ rowMenu L x w s dir r) :
    u.traj = legsEdgeCount u := by
  obtain ⟨v, -, hu⟩ := List.mem_flatMap.mp h
  exact traj_of_mem_terms hu

theorem alt_of_mem {s : Fin d} {dir : Bool} {r u : RowD} (h : u ∈ rowMenu L x w s dir r) :
    u.alt = none ∨ (dir = true ∧ D4.short r = true ∧
      ∃ hh b, u.alt = some (hh, b) ∧ 1 ≤ hh ∧ u.pos + hh ≤ x.t) := by
  obtain ⟨v, hv, hu⟩ := List.mem_flatMap.mp h
  obtain ⟨a, rfl, ha⟩ := mem_alternatives hv
  rw [alt_of_mem_terms hu]
  have hp : u.pos = r.pos := (er_fields (er_of_mem h)).1
  rcases ha with rfl | ⟨h1, h2, hh, b, rfl, h3, h4⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨h1, by rw [← short_of_er (er_er r)]; exact h2, hh, b, rfl, h3, by
      rw [hp]; exact h4⟩

theorem mem_rowMenu_of_label {s : Fin d} {dir : Bool} {ℓ u : RowD}
    (hℓ : ℓ.term = .static ∧ ℓ.alt = none ∧ ℓ.rho = 0 ∧ ℓ.qry = 0)
    (hu : u ∈ (D4.alternatives x.t dir ℓ).flatMap (D4.terms L x w s dir 0)) :
    rowMenu L x w s dir u = (D4.alternatives x.t dir ℓ).flatMap (D4.terms L x w s dir 0) ∧
      u ∈ rowMenu L x w s dir u := by
  have hl : rowMenu L x w s dir ℓ =
      (D4.alternatives x.t dir ℓ).flatMap (D4.terms L x w s dir 0) := by
    unfold rowMenu
    have he : er ℓ = {ℓ with traj := legsEdgeCount ℓ} := by
      obtain ⟨h1, h2, h3, h4⟩ := hℓ
      cases ℓ; simp_all [er]
    rw [he, alternatives_traj, List.flatMap_map]
    exact congrArg (fun f => List.flatMap f _) (funext fun v => terms_traj L x w s dir 0 v _)
  have hm : rowMenu L x w s dir u = rowMenu L x w s dir ℓ := by
    obtain ⟨v, hv, hu'⟩ := List.mem_flatMap.mp hu
    obtain ⟨a, rfl, -⟩ := mem_alternatives hv
    apply rowMenu_congr
    rw [er_of_mem_terms hu', er_alt, er_alt]
  rw [hm, hl]
  exact ⟨rfl, hu⟩

/-! ## No repetitions -/

private theorem nodup_pairs {β : Type} (l : List ℕ) (hl : l.Nodup) (f g : ℕ → β)
    (hf : Function.Injective f) (hg : Function.Injective g) (hfg : ∀ a b, f a ≠ g b) :
    (l.flatMap fun a => [f a, g a]).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons]
    have hl' := List.nodup_cons.mp hl
    refine List.Nodup.append ?_ (ih hl'.2) ?_
    · simp [List.nodup_cons, hfg a a]
    · intro y hy hy'
      obtain ⟨b, hb, hy'⟩ := List.mem_flatMap.mp hy'
      have hab : a ≠ b := fun h => hl'.1 (h ▸ hb)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy hy'
      rcases hy with rfl | rfl <;> rcases hy' with h | h
      · exact hab (hf h)
      · exact hfg a b h
      · exact hfg b a h.symm
      · exact hab (hg h)

theorem terms_nodup (s : Fin d) (dir : Bool) (gap : ℕ) (raw : RowD)
    (ht : raw.term = .static) : (D4.terms L x w s dir gap raw).Nodup := by
  apply List.Nodup.of_map (fun u => (u.term, u.rho))
  unfold D4.terms
  cases dir <;> cases hc : raw.ch <;>
    simp [ht, List.nodup_append, List.nodup_cons, List.map_flatMap, Function.comp_def] <;>
    and_intros <;>
    first
    | exact (List.nodup_range).map (fun a b h => by simpa using h)
    | exact (List.nodup_range').map (fun a b h => by simpa using h)
    | exact nodup_pairs _ List.nodup_range _ _ (fun a b h => by simpa using h)
        (fun a b h => by simpa using h) (fun a b => by simp)
    | (intros; simp_all)

theorem rowMenu_nodup (s : Fin d) (dir : Bool) (r : RowD) : (rowMenu L x w s dir r).Nodup := by
  unfold rowMenu
  have halt : ((D4.alternatives x.t dir (er r)).map RowD.alt).Nodup := by
    unfold D4.alternatives
    split
    · rw [List.map_cons, List.map_flatMap]
      refine List.nodup_cons.mpr ⟨?_, ?_⟩
      · simp [er]
      · simp only [List.map_cons, List.map_nil]
        exact nodup_pairs _ List.nodup_range' _ _ (fun a b h => by simpa using h)
          (fun a b h => by simpa using h) (fun a b => by simp)
    · simp
  rw [List.nodup_flatMap]
  refine ⟨fun v hv => ?_, ?_⟩
  · obtain ⟨a, rfl, -⟩ := mem_alternatives hv
    exact terms_nodup s dir 0 _ rfl
  · exact (List.pairwise_map.mp halt).imp fun hne u hu hu' =>
      hne (by rw [← alt_of_mem_terms hu, alt_of_mem_terms hu'])

end Menu

end CritFPTAS.CA1V2J.P7K.S1
end
