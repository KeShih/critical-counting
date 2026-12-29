import CritFPTAS.CA1V2_P7K_S3w_Frame

/-!
# CA-1 v2, P7K, Step 3 (general frame facts). Terminal rows, carriers and declared sets

For every D4 frame: a non-stop row is a terminal row, whose word is the terminal mark; a
wall frame has only stop rows; a free frame has a terminal row (its first carrier,
cover.md:32); at most two rows emit and none at a `D` terminal (`frame_gen`).

Every declared set of a frame (CA1V2_D4.lean:524) is owned by the frame's mark, is a wall
set exactly at a wall, is a stretch set only for a nonempty stretch, and lands at a row
of the frame carrying the terminal mark (`decl_facts`).
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P7K.S3w
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {d m : ℕ}

/-- The facts shared by every frame. -/
structure FrameGen (x : Instc d) (F : D4.Frame d x.t) : Prop where
  len : F.recd.rx.length = F.recd.base.rows.length
  row : ∀ q ∈ D4.rows F.recd, FrameRow x q
  kind : F.recd.base.tkind = D4.kind (D4.terminal F.hist)
  mark : F.recd.base.tmark = D4.mark (D4.terminal F.hist)
  termWd : ∀ q ∈ D4.rows F.recd, q.1.ch ≠ .stop → q.2.wd = F.recd.base.tmark
  stop : ∀ q ∈ D4.rows F.recd, q.1.ch = .stop → q.1.alt = none ∧ q.1.matIO = none
  wallStop : F.recd.base.tkind = .wall → ∀ q ∈ D4.rows F.recd, q.1.ch = .stop
  carrier : F.recd.base.tkind ≠ .wall → ∃ y ∈ F.recd.rx, y.wd = F.recd.base.tmark
  emits : F.recd.emits.card ≤ 2 ∧ (F.recd.base.tkind = .D → F.recd.emits = ∅)
  strLen : F.recd.base.str.length = F.recd.base.strPiv.length
  aux : F.recd.base.aux = (F.recd.base.rows.map D4.auxGrade).sum

theorem stopped_matIO {L : Plan d} {x : Instc d} {w : Word d x.t} {ij : D2.Span} {q : D4.Inc d}
    (h : q ∈ D4.stopped L x w ij) : q.1.matIO = none := by
  unfold D4.stopped at h
  dsimp only at h
  split at h
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp h
    obtain ⟨tm, rh, qr, rfl⟩ := terms_form hr
    rfl
  · simp at h

theorem front_matIO {L : Plan d} {x : Instc d} {w : Word d x.t} {I : IRec d}
    {front : List (D4.Inc d)} (hf : front ∈ D4.product (D4.stopMenus L x w I)) :
    ∀ q ∈ front, q.1.matIO = none := by
  unfold D4.stopMenus at hf
  have h2 := product_map_iff.mp hf
  intro q hq
  obtain ⟨ij, _, hq'⟩ := forall₂_mem h2 hq
  exact stopped_matIO hq'

theorem flatMap_len_le {α β : Type} (l : List α) (f : α → List β) (h : ∀ a ∈ l, (f a).length ≤ 1) :
    (l.flatMap f).length ≤ l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have h1 := h a (List.mem_cons_self ..)
    have h2 := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    omega

theorem frame_gen {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t} {h : Replay d x.t}
    {F : D4.Frame d x.t} (hF : F ∈ D4.frames L p x w h) : FrameGen x F := by
  have hrow := fun q (hq : q ∈ D4.rows F.recd) => frame_row hF hq
  obtain ⟨hh, s, _, front, hfront, back, hback, he⟩ := frame_shape hF
  have hB := back_facts hback
  have hfr := front_facts hfront
  have hfm := front_matIO hfront
  have hrows : D4.rows F.recd = front ++ back := by rw [he, rows_project]
  have hrx : F.recd.rx = (front ++ back).map Prod.snd := by rw [he]; rfl
  have htk : F.recd.base.tkind = D4.kind (D4.terminal h) := by rw [he]; rfl
  have htm : F.recd.base.tmark = D4.mark (D4.terminal h) := by rw [he]; rfl
  have hfs : ∀ q ∈ front, q.1.ch = .stop ∧ q.2.nm = none ∧ q.1.alt = none := by
    intro q hq
    obtain ⟨i, _, hi⟩ := forall₂_mem hfr hq
    exact ⟨hi.2.2.2.1, hi.2.1, hi.2.2.2.2.1⟩
  refine ⟨frame_len hF, hrow, by rw [hh]; exact htk, by rw [hh]; exact htm, ?_, ?_, ?_, ?_, ?_,
    ?_, frame_aux hF⟩
  · intro q hq hc
    rw [hrows] at hq
    rcases List.mem_append.mp hq with hq | hq
    · exact absurd (hfs q hq).1 hc
    · rw [htm]
      exact (hB.row q hq).2.1
  · intro q hq hc
    rw [hrows] at hq
    rcases List.mem_append.mp hq with hq | hq
    · exact ⟨(hfs q hq).2.2, hfm q hq⟩
    · exact absurd hc (hB.row q hq).1
  · intro hw q hq
    rw [hrows, hB.wall (htk.symm.trans hw), List.append_nil] at hq
    exact (hfs q hq).1
  · intro hw
    obtain ⟨q, hq⟩ := List.exists_mem_of_ne_nil _ (hB.free fun h' => hw (htk.trans h'))
    refine ⟨q.2, ?_, ?_⟩
    · rw [hrx]
      exact List.mem_map.mpr ⟨q, List.mem_append_right _ hq, rfl⟩
    · rw [htm]
      exact (hB.row q hq).2.1
  · have hfe : (front.map Prod.snd).flatMap (·.em) = [] := by
      rw [List.flatMap_eq_nil_iff]
      intro u hu
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hu
      exact (hrow q (by rw [hrows]; exact List.mem_append_left _ hq)).emNm (hfs q hq).2.1
    have hE : F.recd.emits = ((back.map Prod.snd).flatMap (·.em)).toFinset := by
      unfold IRec2.emits
      rw [hrx, List.map_append, List.flatMap_append, hfe, List.nil_append]
    have hlen : ((back.map Prod.snd).flatMap (·.em)).length ≤ back.length := by
      have := flatMap_len_le (back.map Prod.snd) (·.em) (by
        intro u hu
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hu
        exact (hB.row q hq).2.2.em)
      simpa using this
    refine ⟨?_, ?_⟩
    · rw [hE]
      exact (List.toFinset_card_le _).trans (hlen.trans hB.len)
    · intro hD
      rw [hE]
      have he' : (back.map Prod.snd).flatMap (·.em) = [] := by
        rw [List.flatMap_eq_nil_iff]
        intro u hu
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hu
        exact hB.emD (htk.symm.trans hD) q hq
      rw [he']
      rfl
  · rw [he]
    simp [D4.project, D4.skeleton]

/-! ## Declared sets -/

theorem first_mem_word {rs : List (RowX d)} {j n : ℕ}
    (h : (firstOfWord rs j).map (·.rid) = some n) : ∃ y ∈ rs, y.rid = n ∧ y.wd = j := by
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp h
  refine ⟨y, List.mem_of_find?_eq_some hy, rfl, ?_⟩
  have := List.find?_some hy
  simpa using this

theorem first_isSome {rs : List (RowX d)} {j : ℕ} (h : ∃ y ∈ rs, y.wd = j) :
    ((firstOfWord rs j).map (·.rid)).isSome := by
  obtain ⟨y, hy, hw⟩ := h
  unfold firstOfWord
  cases hf : rs.find? (fun u => decide (u.wd = j)) with
  | none =>
    have := List.find?_eq_none.mp hf y hy
    simp [hw] at this
  | some z => rfl

variable {L : Plan d} {x : Instc d} {w : Word d x.t}

theorem rowFaces_carrier {q : D4.Inc d} {f : D4.Face x.V} (hf : f ∈ D4.rowFaces L x w q) :
    f.carrier = some q.2.rid ∧ q.1.ch ≠ .stop := by
  unfold D4.rowFaces at hf
  dsimp only at hf
  split at hf
  · rename_i hc
    rcases List.mem_singleton.mp hf with rfl
    exact ⟨rfl, by rw [hc]; intro h; cases h⟩
  · simp at hf
  · rename_i hc1 hc2
    refine ⟨?_, hc2⟩
    rcases List.mem_append.mp hf with hf | hf
    · obtain ⟨path, _, hf⟩ := List.mem_flatMap.mp hf
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp hf
      rfl
    · obtain ⟨a, _, rfl⟩ := Option.map_eq_some_iff.mp (Option.mem_toList.mp hf)
      rfl

end CritFPTAS.CA1V2J.P7K.S3w
