import CritFPTAS.CA1V2_P7K_S2w_Frame

/-!
# P7K Step 2, the declared sets of a record

`D4.declarations` (CA1V2_D4.lean:526) is a stretch declaration (index 0, if the stretch is
nonempty) followed by either the single set of a terminal word (index 1) or the stars of a
wall. All declarations of a record are owned by its mark; their indices are distinct; only the
terminal set of a word has demands, and they lie in its union. Every carrier of a face is a
row of the record with the terminal mark as word. The declarations only read the unwired rows.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P7K.S2w
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words
open ConcreteC (vEnc vDec)

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {d : ℕ}

section Decl
variable (L : Plan d) (x : Instc d) (w : Word d x.t)

/-- The stretch declaration (CA1V2_D4.lean:533). -/
def frontD (I : IRec2 d) : List (D4.Declaration x.V) :=
  match I.base.strPiv with
  | [] => []
  | i :: _ => [⟨I.base.tmark, Nat.pair I.base.tmark 0, decide (I.base.tkind = .wall), true, [0, i, I.base.tmark], D4.stretchFaces L x w ((firstOfWord I.rx I.base.tmark).map (·.rid)) i I.base.tmark, ∅⟩]

/-- The set of a terminal word (CA1V2_D4.lean:541). -/
def backW (I : IRec2 d) (u : WWord d) : D4.Declaration x.V :=
  ⟨I.base.tmark, Nat.pair I.base.tmark 1, decide (I.base.tkind = .wall), false, [1, u.s, u.e], D4.terminalFaces L x w I, (I.base.rows.filterMap (D4.tagOf x)).toFinset⟩

/-- The terminal declarations (CA1V2_D4.lean:536). -/
def backD (h : Replay d x.t) (I : IRec2 d) : List (D4.Declaration x.V) :=
  match D4.terminal h with
  | .ob _ _ att =>
    let spans := (h.fixed.map (2, ·)) ++ (att.map fun a => (3, a.s, a.e))
    spans.zipIdx.map fun ⟨(k,z),n⟩ =>
      (⟨I.base.tmark, Nat.pair I.base.tmark (n+1), decide (I.base.tkind = .wall), false, [k,z.1,z.2], D4.stars x w none z, ∅⟩ : D4.Declaration x.V)
  | .wd u => [backW L x w I u]

theorem decls_eq (h : Replay d x.t) (I : IRec2 d) :
    D4.declarations L x w h I = frontD L x w I ++ backD L x w h I := by
  unfold D4.declarations frontD backD
  rfl

theorem backD_wd {h : Replay d x.t} {u : WWord d} (ht : D4.terminal h = .wd u) (I : IRec2 d) :
    backD L x w h I = [backW L x w I u] := by
  unfold backD
  rw [ht]

structure FrontFacts (I : IRec2 d) (D : D4.Declaration x.V) : Prop where
  str : D.str = true
  dem : D.demands = ∅
  owner : D.owner = I.base.tmark
  id : D.id = Nat.pair I.base.tmark 0
  wall : D.wall = decide (I.base.tkind = .wall)
  ne : I.base.strPiv ≠ []
  faces : ∃ i, D.faces = D4.stretchFaces L x w ((firstOfWord I.rx I.base.tmark).map (·.rid)) i I.base.tmark

theorem front_facts {I : IRec2 d} {D : D4.Declaration x.V} (hD : D ∈ frontD L x w I) :
    FrontFacts L x w I D := by
  unfold frontD at hD
  split at hD
  · simp at hD
  · rename_i i rest hs
    rcases List.mem_singleton.mp hD with rfl
    exact ⟨rfl, rfl, rfl, rfl, rfl, by rw [hs]; simp, ⟨i, rfl⟩⟩

theorem frontD_length (I : IRec2 d) : (frontD L x w I).length ≤ 1 := by
  unfold frontD
  split <;> simp

structure WallFacts (I : IRec2 d) (D : D4.Declaration x.V) : Prop where
  str : D.str = false
  dem : D.demands = ∅
  owner : D.owner = I.base.tmark
  wall : D.wall = decide (I.base.tkind = .wall)
  faces : ∃ z, D.faces = D4.stars x w none z

theorem backD_ob {h : Replay d x.t} {lo hi : ℕ} {att : List (Rec d)} (ht : D4.terminal h = .ob lo hi att)
    {I : IRec2 d} {D : D4.Declaration x.V} (hD : D ∈ backD L x w h I) : WallFacts x w I D := by
  unfold backD at hD
  rw [ht] at hD
  obtain ⟨⟨⟨k, z⟩, n⟩, _, rfl⟩ := List.mem_map.mp hD
  exact ⟨rfl, rfl, rfl, rfl, ⟨z, rfl⟩⟩

theorem backD_ids (h : Replay d x.t) (I : IRec2 d) :
    (∀ D ∈ backD L x w h I, D.id.unpair.1 = I.base.tmark ∧ 1 ≤ D.id.unpair.2) ∧
      ((backD L x w h I).map fun D => D.id.unpair.2).Nodup := by
  unfold backD
  split
  · rename_i lo hi att ht
    refine ⟨?_, ?_⟩
    · intro D hD
      obtain ⟨⟨⟨k, z⟩, n⟩, _, rfl⟩ := List.mem_map.mp hD
      dsimp only
      rw [Nat.unpair_pair]
      exact ⟨rfl, by omega⟩
    · rw [List.map_map]
      have he : ((fun D : D4.Declaration x.V => D.id.unpair.2) ∘
          (fun (p : (ℕ × ℕ × ℕ) × ℕ) => match p with
            | ((k, z), n) => (⟨I.base.tmark, Nat.pair I.base.tmark (n+1), decide (I.base.tkind = .wall), false, [k,z.1,z.2], D4.stars x w none z, ∅⟩ : D4.Declaration x.V))) =
          (fun n => n + 1) ∘ Prod.snd := by
        funext p
        obtain ⟨⟨k, z⟩, n⟩ := p
        simp [Nat.unpair_pair]
      rw [he, ← List.map_map, List.zipIdx_map_snd]
      exact (List.nodup_range' ..).map (fun a b h => by omega)
  · refine ⟨?_, by simp⟩
    intro D hD
    rcases List.mem_singleton.mp hD with rfl
    simp [backW, Nat.unpair_pair]

/-- The declarations of a record are owned by its mark and have distinct indices. -/
theorem decls_ids (h : Replay d x.t) (I : IRec2 d) :
    (∀ D ∈ D4.declarations L x w h I, D.owner = I.base.tmark ∧ D.id.unpair.1 = I.base.tmark ∧
      D.wall = decide (I.base.tkind = .wall)) ∧
    ((D4.declarations L x w h I).map fun D => D.id).Nodup := by
  rw [decls_eq]
  have hb := backD_ids L x w h I
  refine ⟨?_, ?_⟩
  · intro D hD
    rcases List.mem_append.mp hD with hD | hD
    · have hf := front_facts L x w hD
      exact ⟨hf.owner, by rw [hf.id, Nat.unpair_pair], hf.wall⟩
    · refine ⟨?_, (hb.1 D hD).1, ?_⟩
      · unfold backD at hD
        split at hD
        · obtain ⟨⟨⟨k, z⟩, n⟩, _, rfl⟩ := List.mem_map.mp hD
          rfl
        · rcases List.mem_singleton.mp hD with rfl
          rfl
      · unfold backD at hD
        split at hD
        · obtain ⟨⟨⟨k, z⟩, n⟩, _, rfl⟩ := List.mem_map.mp hD
          rfl
        · rcases List.mem_singleton.mp hD with rfl
          rfl
  · have hn : ((frontD L x w I ++ backD L x w h I).map fun D => D.id.unpair.2).Nodup := by
      rw [List.map_append, List.nodup_append]
      refine ⟨?_, hb.2, ?_⟩
      · unfold frontD
        split <;> simp
      · intro a ha b hb' hab
        obtain ⟨D, hD, rfl⟩ := List.mem_map.mp ha
        obtain ⟨D', hD', rfl⟩ := List.mem_map.mp hb'
        have h1 := (front_facts L x w hD).id
        have h2 := (hb.1 D' hD').2
        rw [h1, Nat.unpair_pair] at hab
        omega
    refine List.Nodup.of_map (fun n => n.unpair.2) ?_
    rwa [List.map_map]

/-! ## Carriers -/

theorem stretchFaces_carrier {rcv : Option ℕ} {i j : ℕ} {f : D4.Face x.V}
    (hf : f ∈ D4.stretchFaces L x w rcv i j) : f.carrier = rcv := by
  unfold D4.stretchFaces at hf
  rcases List.mem_append.mp hf with hf | hf
  · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hf
    rfl
  · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hf
    rfl

theorem stars_carrier {rcv : Option ℕ} {z : D4.Span} {f : D4.Face x.V}
    (hf : f ∈ D4.stars x w rcv z) : f.carrier = rcv := by
  unfold D4.stars at hf
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp hf
  rfl

theorem rowFaces_carrier {q : D4.Inc d} {f : D4.Face x.V} (hf : f ∈ D4.rowFaces L x w q) :
    f.carrier = some q.2.rid ∧ q.1.ch ≠ .stop := by
  unfold D4.rowFaces at hf
  dsimp only at hf
  split at hf
  · rename_i hc
    rcases List.mem_singleton.mp hf with rfl
    refine ⟨rfl, ?_⟩
    rw [hc]; intro h; cases h
  · simp at hf
  · rename_i hc1 hc2
    refine ⟨?_, hc2⟩
    rcases List.mem_append.mp hf with hf | hf
    · obtain ⟨path, _, hp⟩ := List.mem_flatMap.mp hf
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp hp
      rfl
    · rw [Option.mem_toList, Option.map_eq_some_iff] at hf
      obtain ⟨a, _, rfl⟩ := hf
      rfl

theorem terminalFaces_carrier {I : IRec2 d} {f : D4.Face x.V} (hf : f ∈ D4.terminalFaces L x w I) :
    (∃ q ∈ D4.rows I, q.1.ch ≠ .stop ∧ f.carrier = some q.2.rid) ∨
      f.carrier = (firstOfWord I.rx I.base.tmark).map (·.rid) := by
  unfold D4.terminalFaces at hf
  dsimp only at hf
  rcases List.mem_append.mp hf with hf | hf
  · obtain ⟨q, hq, hfq⟩ := List.mem_flatMap.mp hf
    obtain ⟨h1, h2⟩ := rowFaces_carrier L x w hfq
    exact .inl ⟨q, hq, h2, h1⟩
  · right
    split at hf
    · exact stars_carrier x w hf
    · exact stars_carrier x w hf
    · simp at hf

theorem firstOfWord_some {rs : List (RowX d)} {j r : ℕ}
    (h : (firstOfWord rs j).map (·.rid) = some r) : ∃ y ∈ rs, y.rid = r ∧ y.wd = j := by
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp h
  refine ⟨y, List.mem_of_find?_eq_some hy, rfl, ?_⟩
  have := List.find?_some hy
  simpa using this

theorem rows_mem_rx {I : IRec2 d} {q : D4.Inc d} (hq : q ∈ D4.rows I) : q.2 ∈ I.rx :=
  (List.of_mem_zip hq).2

/-- Every carrier is a row of the record with the terminal mark as word. -/
theorem decls_carrier {h : Replay d x.t} {I : IRec2 d}
    (hwd : ∀ q ∈ D4.rows I, q.1.ch ≠ .stop → q.2.wd = I.base.tmark)
    {D : D4.Declaration x.V} (hD : D ∈ D4.declarations L x w h I) {f : D4.Face x.V}
    (hf : f ∈ D.faces) {r : ℕ} (hr : f.carrier = some r) :
    ∃ y ∈ I.rx, y.rid = r ∧ y.wd = I.base.tmark := by
  rw [decls_eq] at hD
  rcases List.mem_append.mp hD with hD | hD
  · obtain ⟨i, hfa⟩ := (front_facts L x w hD).faces
    rw [hfa] at hf
    rw [stretchFaces_carrier L x w hf] at hr
    exact firstOfWord_some hr
  · unfold backD at hD
    split at hD
    · obtain ⟨⟨⟨k, z⟩, n⟩, _, rfl⟩ := List.mem_map.mp hD
      rw [stars_carrier x w hf] at hr
      cases hr
    · rcases List.mem_singleton.mp hD with rfl
      rcases terminalFaces_carrier L x w hf with ⟨q, hq, hc, hfq⟩ | hfq
      · rw [hfq] at hr
        cases hr
        exact ⟨q.2, rows_mem_rx hq, rfl, hwd q hq hc⟩
      · rw [hfq] at hr
        exact firstOfWord_some hr

theorem firstOfWord_isSome {rs : List (RowX d)} {j : ℕ} (h : ∃ y ∈ rs, y.wd = j) :
    ((firstOfWord rs j).map (·.rid)).isSome := by
  obtain ⟨y, hy, hyj⟩ := h
  unfold firstOfWord
  cases hf : rs.find? (fun x => decide (x.wd = j)) with
  | none =>
    have := List.find?_eq_none.mp hf y hy
    simp [hyj] at this
  | some z => rfl

/-- On a word terminal every face has a carrier. -/
theorem decls_carrier_some {h : Replay d x.t} {I : IRec2 d} {u : WWord d}
    (ht : D4.terminal h = .wd u) (hfree : ∃ y ∈ I.rx, y.wd = I.base.tmark)
    {D : D4.Declaration x.V} (hD : D ∈ D4.declarations L x w h I) {f : D4.Face x.V}
    (hf : f ∈ D.faces) : f.carrier.isSome := by
  have hs := firstOfWord_isSome hfree
  rw [decls_eq, backD_wd L x w ht] at hD
  rcases List.mem_append.mp hD with hD | hD
  · obtain ⟨i, hfa⟩ := (front_facts L x w hD).faces
    rw [hfa] at hf
    rw [stretchFaces_carrier L x w hf]
    exact hs
  · rcases List.mem_singleton.mp hD with rfl
    rcases terminalFaces_carrier L x w hf with ⟨q, _, _, hfq⟩ | hfq
    · rw [hfq]; rfl
    · rw [hfq]; exact hs

/-! ## Demands -/

theorem mem_whole {D : D4.Declaration x.V} {a : Key x.V} :
    a ∈ D.whole ↔ ∃ f ∈ D.faces, a ∈ f.tags := by
  unfold D4.Declaration.whole
  simp only [mem_biUnion, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨S, ⟨f, hf, rfl⟩, ha⟩
    exact ⟨f, hf, ha⟩
  · rintro ⟨f, hf, ha⟩
    exact ⟨f.tags, ⟨f, hf, rfl⟩, ha⟩

theorem rowFaces_tag {q : D4.Inc d} {a : Key x.V} (ha : D4.tagOf x q.1 = some a) :
    ∃ f ∈ D4.rowFaces L x w q, a ∈ f.tags := by
  have hd := tagOf_some_demand ha
  have hch : q.1.ch = .phys ∨ q.1.ch = .aux := by simpa [D4.demand] using hd
  unfold D4.rowFaces
  dsimp only
  split
  · rename_i hc; rcases hch with h | h <;> rw [h] at hc <;> cases hc
  · rename_i hc; rcases hch with h | h <;> rw [h] at hc <;> cases hc
  · split
    · rename_i hc; rcases hch with h | h <;> rw [h] at hc <;> cases hc
    · rw [ha]
      exact ⟨_, List.mem_append_right _ (List.mem_singleton.mpr rfl), Finset.mem_singleton_self a⟩

theorem rows_fst {I : IRec2 d} (hl : I.rx.length = I.base.rows.length) :
    (D4.rows I).map Prod.fst = I.base.rows := by
  unfold D4.rows
  rw [List.map_fst_zip]
  omega

theorem rows_snd {I : IRec2 d} (hl : I.rx.length = I.base.rows.length) :
    (D4.rows I).map Prod.snd = I.rx := by
  unfold D4.rows
  rw [List.map_snd_zip]
  omega

/-- The demands of a declaration lie in its union. -/
theorem decls_demands {h : Replay d x.t} {I : IRec2 d} (hl : I.rx.length = I.base.rows.length)
    {D : D4.Declaration x.V} (hD : D ∈ D4.declarations L x w h I) : D.demands ⊆ D.whole := by
  rw [decls_eq] at hD
  rcases List.mem_append.mp hD with hD | hD
  · rw [(front_facts L x w hD).dem]; exact Finset.empty_subset _
  · unfold backD at hD
    split at hD
    · obtain ⟨⟨⟨k, z⟩, n⟩, _, rfl⟩ := List.mem_map.mp hD
      exact Finset.empty_subset _
    · rcases List.mem_singleton.mp hD with rfl
      intro a ha
      simp only [backW, List.mem_toFinset, List.mem_filterMap] at ha
      obtain ⟨r, hr, hra⟩ := ha
      rw [← rows_fst hl] at hr
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
      obtain ⟨f, hf, haf⟩ := rowFaces_tag L x w hra
      exact (mem_whole x).mpr ⟨f, List.mem_append_left _ (List.mem_flatMap.mpr ⟨q, hq, hf⟩), haf⟩

/-! ## Congruence: declarations read only the unwired rows -/

theorem firstOfWord_unw {l : List (D4.Inc d)} {j : ℕ} :
    (firstOfWord (l.map Prod.snd) j).map (·.rid) =
      (firstOfWord ((l.map unw).map Prod.snd) j).map (·.rid) := by
  unfold firstOfWord
  induction l with
  | nil => rfl
  | cons q l ih =>
    simp only [List.map_cons, List.find?_cons]
    have hw : (unw q).2.wd = q.2.wd := rfl
    rw [hw]
    split
    · rfl
    · exact ih

theorem decls_congr {h : Replay d x.t} {I J : IRec2 d}
    (hI : I.rx.length = I.base.rows.length) (hJ : J.rx.length = J.base.rows.length)
    (h1 : I.base.tmark = J.base.tmark) (h2 : I.base.tkind = J.base.tkind)
    (h3 : I.base.strPiv = J.base.strPiv) (h4 : I.base.term = J.base.term)
    (hu : (D4.rows I).map unw = (D4.rows J).map unw) :
    D4.declarations L x w h I = D4.declarations L x w h J := by
  have hA : I.base.rows.filterMap (D4.tagOf x) = J.base.rows.filterMap (D4.tagOf x) := by
    rw [← rows_fst hI, ← rows_fst hJ, List.filterMap_map, List.filterMap_map]
    have e1 : (D4.rows I).filterMap (D4.tagOf x ∘ Prod.fst) =
        ((D4.rows I).map unw).filterMap (D4.tagOf x ∘ Prod.fst) := by
      rw [List.filterMap_map]; rfl
    have e2 : (D4.rows J).filterMap (D4.tagOf x ∘ Prod.fst) =
        ((D4.rows J).map unw).filterMap (D4.tagOf x ∘ Prod.fst) := by
      rw [List.filterMap_map]; rfl
    rw [e1, e2, hu]
  have hB : (D4.rows I).flatMap (D4.rowFaces L x w) = (D4.rows J).flatMap (D4.rowFaces L x w) := by
    have e1 : (D4.rows I).flatMap (D4.rowFaces L x w) =
        ((D4.rows I).map unw).flatMap (D4.rowFaces L x w) := by
      rw [List.flatMap_map]; rfl
    have e2 : (D4.rows J).flatMap (D4.rowFaces L x w) =
        ((D4.rows J).map unw).flatMap (D4.rowFaces L x w) := by
      rw [List.flatMap_map]; rfl
    rw [e1, e2, hu]
  have hC : (firstOfWord I.rx J.base.tmark).map (·.rid) =
      (firstOfWord J.rx J.base.tmark).map (·.rid) := by
    rw [← rows_snd hI, ← rows_snd hJ, firstOfWord_unw, @firstOfWord_unw _ (D4.rows J), hu]
  have hF : D4.terminalFaces L x w I = D4.terminalFaces L x w J := by
    unfold D4.terminalFaces
    dsimp only
    rw [hB, h1, hC, h2, h4]
  unfold D4.declarations
  dsimp only
  rw [hF, h1, hC, h2, h3, hA]

end Decl

end CritFPTAS.CA1V2J.P7K.S2w
