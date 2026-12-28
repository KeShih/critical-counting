import CritFPTAS.CA1V2_P7K_S4_b_N2
import CritFPTAS.CA1V2_P7K_S3w_Struct
import CritFPTAS.CA1V2_P7K_S5

/-!
# CA-1 v2, P7K, Step 4 (piece 4b, parts). Frames, declarations and side rows of a part

Structural facts used by `LocalityTables` (CA1V2_P7K_S4_b.lean):

* `part_data`: every part of a pre-placement is an emitted frame of its history; its terminal
  mark, kind and record are those of the terminal of the history, its demand rows are rows of
  the terminal menu `back`, and its resolved slots are those of `back`.
* `tmark_inj`: on a pre-placement of a residual grouping distinct parts have distinct
  terminal marks (`S3w.residual_ctx`).
* `decl_word`, `decl_fixed`, `decl_att`, `uncov_stars`: the declared sets of a part contain
  the closed stars of its `O`/`P` terminal (`D4.terminalFaces`), of its fixed spans and of its
  attachments (`D4.declarations`), and an uncovered demand avoids all stars declared by
  another part (cover.md:30–32).
* `own_side`, `side_index`, `request_some`: the demand row of a side terminal is the row of
  one of its kept sides, whose resolved slot is the image of that side, and its index is the
  side window of the terminal word.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P7K.S4
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words
open ConcreteC (vEnc vDec)

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {d m : ℕ}

/-- The resolved slot of a named row (`D8.resolved`). -/
def namedSlot (q : D4.Inc d) : Option ℕ := if q.2.nm.isSome then q.1.slot else none

theorem namedSlot_arrowsPre {rs : List (D4.Inc d)} {q q' : D4.Inc d}
    (hq : q' ∈ arrowsPre rs q) : namedSlot q' = namedSlot q := by
  unfold arrowsPre at hq
  split at hq
  · obtain ⟨y, _, hy⟩ := List.mem_filterMap.mp hq
    unfold D4.matchInput at hy
    cases hqm : q.1.matIO with
    | none => simp [hqm] at hy
    | some qe =>
      cases hym : y.1.matIO with
      | none => simp [hqm, hym] at hy
      | some ya =>
        simp only [hqm, hym] at hy
        by_cases hg : q.2.wd ≠ y.2.wd ∧ qe.2 = ya.1
        · simp [hg] at hy
          rw [← hy]
          rfl
        · simp [hg] at hy
  · rcases List.mem_singleton.mp hq with rfl
    rfl

section Parts
variable (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)

theorem rows_signed (ms : List (D4.Inc d)) (I : IRec2 d) :
    D4.rows (D4.signed ms I) = D4.rows I := rfl

/-- **A part of a pre-placement and its frame.** -/
theorem part_data {hs : List (Replay d x.t)} {e : List (Part d x.t)}
    (he : e ∈ decoratePre L p x w hs) {J : Part d x.t} (hJ : J ∈ e) :
    J.hist ∈ hs ∧ ∃ s : Fin d,
      ∃ back ∈ D4.terminalRows L x w J.hist s,
        J.recd.base.tmark = D4.mark (D4.terminal J.hist) ∧
        J.recd.base.tkind = D4.kind (D4.terminal J.hist) ∧
        J.recd.base.term = D4.termRec p.R J.hist.src (D4.terminal J.hist) ∧
        (∀ q ∈ D4.rows J.recd, D4.demand q.1 = true → q ∈ back) ∧
        D8.resolved J = back.filterMap namedSlot := by
  classical
  obtain ⟨fs, hfs, wired, hw, rfl⟩ := decoratePre_mem L p x w he
  obtain ⟨G, hG, rfl⟩ := List.mem_map.mp hJ
  obtain ⟨F, hF, hGF⟩ := P7.component_mem hw hG
  obtain ⟨h0, hh, hFh⟩ := P7.component_mem hfs hF
  obtain ⟨hFh', s, -, front, hfront, back, hback, hrec⟩ := S3w.frame_shape hFh
  unfold wirePre at hGF
  obtain ⟨qs, hqs, rfl⟩ := List.mem_map.mp hGF
  have hhist : (D4.emit L x w (D4.matrix wired) { F with recd := D4.project F.recd.base qs }).hist
      = h0 := hFh'
  have hrows : D4.rows (D4.emit L x w (D4.matrix wired)
      { F with recd := D4.project F.recd.base qs }).recd = qs := by
    change D4.rows (D4.project F.recd.base qs) = qs
    exact rows_project _ _
  have hFr : D4.rows F.recd = front ++ back := by rw [hrec, rows_project]
  have hb0 : (D4.emit L x w (D4.matrix wired) { F with recd := D4.project F.recd.base qs }).recd =
      D4.signed (D4.matrix wired) (D4.project F.recd.base qs) := rfl
  rw [hhist]
  refine ⟨hh, s, back, hback, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hb0, hrec]; rfl
  · rw [hb0, hrec]; rfl
  · rw [hb0, hrec]; rfl
  · intro q hq hdq
    rw [hrows] at hq
    obtain ⟨l0, hl0, hql0⟩ := mem_product hqs q hq
    obtain ⟨q0, hq0, rfl⟩ := List.mem_map.mp hl0
    have hqq := arrowsPre_demand hql0 hdq
    subst hqq
    rw [hFr] at hq0
    rcases List.mem_append.mp hq0 with hq0 | hq0
    · obtain ⟨l1, hl1, hql1⟩ := mem_product hfront q hq0
      unfold D4.stopMenus at hl1
      obtain ⟨ij, -, rfl⟩ := List.mem_map.mp hl1
      rw [stopped_not_demand L x w hql1] at hdq
      cases hdq
    · exact hq0
  · change (D4.rows (D4.emit L x w (D4.matrix wired)
        { F with recd := D4.project F.recd.base qs }).recd).filterMap namedSlot = _
    rw [hrows]
    have hm := forall₂_map (u := namedSlot) (v := namedSlot)
      (fun q q' hq => namedSlot_arrowsPre hq) (product_forall₂ hqs)
    calc qs.filterMap namedSlot = (qs.map namedSlot).filterMap id := by
          rw [List.filterMap_map]; rfl
      _ = ((D4.rows F.recd).map namedSlot).filterMap id := by rw [hm]
      _ = (D4.rows F.recd).filterMap namedSlot := by rw [List.filterMap_map]; rfl
      _ = back.filterMap namedSlot := by
          rw [hFr, List.filterMap_append]
          have hf : front.filterMap namedSlot = [] := by
            refine List.filterMap_eq_nil_iff.mpr fun q hq => ?_
            unfold D4.stopMenus at hfront
            obtain ⟨ij, _, hq'⟩ := P7.component_mem hfront hq
            simp [namedSlot, stopped_nm L x w hq']
          rw [hf, List.nil_append]

/-- **Distinct parts have distinct terminal marks** (residual groupings). -/
theorem tmark_inj (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) {r : Replay d x.t}
    (hres : r ∈ P7.residual L p x w) {bs : List (D4.Block d)}
    (hbs : bs ∈ D4.group L.block.g r r.work [])
    {e : List (Part d x.t)} (he : e ∈ decoratePre L p x w (bs.map (D4.restrictTo L.block.g p.R r)))
    {J I : Part d x.t} (hJ : J ∈ e) (hI : I ∈ e)
    (h : J.recd.base.tmark = I.recd.base.tmark) : J = I := by
  classical
  obtain ⟨fs, hfs, wired, hw, rfl⟩ := decoratePre_mem L p x w he
  have hc := S3w.residual_ctx hd hr hg hres hbs hfs
  have hmap : (wired.map (D4.emit L x w (D4.matrix wired))).map (fun J => J.recd.base.tmark) =
      fs.map (fun F => F.recd.base.tmark) := by
    rw [List.map_map]
    exact forall₂_map (u := fun F : D4.Frame d x.t => F.recd.base.tmark)
      (v := fun G => (D4.emit L x w (D4.matrix wired) G).recd.base.tmark)
      (fun F G hG => by
        unfold wirePre at hG
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hG
        rfl) (product_forall₂ hw)
  have hnd : (fs.map fun F => F.recd.base.tmark).Nodup := by
    refine List.Nodup.map_on (fun F hF F' hF' hFF => S3w.Ctx.tmarkInj hc hF hF' hFF) ?_
    refine List.nodup_iff_injective_get.mpr fun i j hij => ?_
    exact S3w.Ctx.tmarkIdx hc (by rw [hij])
  rw [← hmap] at hnd
  exact List.inj_on_of_nodup_map hnd hJ hI h

/-! ## Declared stars -/

theorem physical_mem {S : Finset x.V} {y : x.V} :
    D4.physical y ∈ D4.physicalSet S ↔ y ∈ S := by
  unfold D4.physicalSet D4.physical
  constructor
  · intro h
    obtain ⟨z, hz, hzy⟩ := Finset.mem_image.mp h
    rw [Prod.mk.injEq] at hzy
    exact hzy.1 ▸ hz
  · intro h
    exact Finset.mem_image.mpr ⟨y, h, rfl⟩

theorem star_mem {rcv : Option ℕ} {z : D2.Span} {k : ℕ} (hk : k ∈ Icc z.1 z.2) :
    (⟨D4.physicalSet (SC.Cover.declBalls x.P.GS 1 [SCB25.bareVtx x.P w k]), k, true, true,
      rcv, []⟩ : D4.Face x.V) ∈ D4.stars x w rcv z := by
  unfold D4.stars
  refine List.mem_map.mpr ⟨k, ?_, rfl⟩
  rw [List.mem_range'_1]
  have := mem_Icc.mp hk
  omega

/-- A failed landing with an admissible owner meets no face of the declaration. -/
theorem land_none_faces {q : D4.Inc d} {a : Key x.V} {D : D4.Declaration x.V}
    (h : D4.land x w q a D = none) (hg : q.2.wd ≠ D.owner) : ∀ f ∈ D.faces, a ∉ f.tags := by
  classical
  intro f hf ha
  have hfind : (D.faces.zipIdx.find? fun z => decide (a ∈ z.1.tags)).isSome := by
    rw [List.find?_isSome]
    obtain ⟨n, hn⟩ := List.mem_iff_getElem?.mp hf
    exact ⟨(f, n), List.mem_zipIdx_iff_getElem?.mpr hn, by simp [ha]⟩
  obtain ⟨⟨f', n'⟩, hfn⟩ := Option.isSome_iff_exists.mp hfind
  unfold D4.land at h
  simp [hg, hfn] at h

/-- **An uncovered demand avoids the stars declared by another part.** -/
theorem uncov_stars {e : List (Part d x.t)} {I : Part d x.t} {q : D4.Inc d} {y : x.V}
    (hU : Uncov L x w e I q (D4.physical y)) {D : D4.Declaration x.V}
    (hD : D ∈ decls L x w e) (hg : q.2.wd ≠ D.owner) {rcv : Option ℕ} {z : D2.Span}
    (hf : ∀ f ∈ D4.stars x w rcv z, f ∈ D.faces) :
    ∀ k ∈ Icc z.1 z.2, y ∉ SC.Cover.declBalls x.P.GS 1 [SCB25.bareVtx x.P w k] := by
  intro k hk hy
  have h0 := land_none_faces x w (hU.2.2.2.2 D hD) hg _ (hf _ (star_mem x w hk))
  exact h0 ((physical_mem x).mpr hy)

theorem decls_mem {e : List (Part d x.t)} {J : Part d x.t} (hJ : J ∈ e)
    {D : D4.Declaration x.V} (hD : D ∈ D4.declarations L x w J.hist J.recd) :
    D ∈ decls L x w e :=
  List.mem_flatMap.mpr ⟨J, hJ, hD⟩

/-- The terminal declaration of a word terminal. -/
theorem decl_word {h : Replay d x.t} {I : IRec2 d} {u : WWord d} (ht : D4.terminal h = .wd u) :
    ∃ D ∈ D4.declarations L x w h I, D.owner = I.base.tmark ∧
      D.faces = D4.terminalFaces L x w I := by
  unfold D4.declarations
  rw [ht]
  exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), rfl, rfl⟩

theorem terminalFaces_stars {I : IRec2 d} (hk : I.base.tkind = .O ∨ I.base.tkind = .P) :
    ∀ f ∈ D4.stars x w ((firstOfWord I.rx I.base.tmark).map (·.rid))
      (I.base.term.s, I.base.term.e), f ∈ D4.terminalFaces L x w I := by
  intro f hf
  unfold D4.terminalFaces
  refine List.mem_append_right _ ?_
  rcases hk with hk | hk <;> simp only [hk] <;> exact hf

/-- The declaration of a fixed span of a wall terminal. -/
theorem decl_fixed {h : Replay d x.t} {I : IRec2 d} {lo hi : ℕ} {att : List (Rec d)}
    (ht : D4.terminal h = .ob lo hi att) {u : D2.Span} (hu : u ∈ h.fixed) :
    ∃ D ∈ D4.declarations L x w h I, D.owner = I.base.tmark ∧ D.faces = D4.stars x w none u := by
  unfold D4.declarations
  rw [ht]
  dsimp only
  have hm : ((2 : ℕ), u) ∈ (h.fixed.map ((2 : ℕ), ·)) ++ (att.map fun a => ((3 : ℕ), a.s, a.e)) :=
    List.mem_append_left _ (List.mem_map.mpr ⟨u, hu, rfl⟩)
  obtain ⟨n, hn⟩ := List.mem_iff_getElem?.mp hm
  refine ⟨_, List.mem_append_right _ (List.mem_map.mpr ⟨((2, u), n),
    List.mem_zipIdx_iff_getElem?.mpr hn, rfl⟩), rfl, rfl⟩

/-- The declaration of an attachment of a wall terminal. -/
theorem decl_att {h : Replay d x.t} {I : IRec2 d} {lo hi : ℕ} {att : List (Rec d)}
    (ht : D4.terminal h = .ob lo hi att) {a : Rec d} (ha : a ∈ att) :
    ∃ D ∈ D4.declarations L x w h I, D.owner = I.base.tmark ∧
      D.faces = D4.stars x w none (a.s, a.e) := by
  unfold D4.declarations
  rw [ht]
  dsimp only
  have hm : ((3 : ℕ), a.s, a.e) ∈ (h.fixed.map ((2 : ℕ), ·)) ++
      (att.map fun a => ((3 : ℕ), a.s, a.e)) :=
    List.mem_append_right _ (List.mem_map.mpr ⟨a, ha, rfl⟩)
  obtain ⟨n, hn⟩ := List.mem_iff_getElem?.mp hm
  refine ⟨_, List.mem_append_right _ (List.mem_map.mpr ⟨((3, a.s, a.e), n),
    List.mem_zipIdx_iff_getElem?.mpr hn, rfl⟩), rfl, rfl⟩

/-! ## The side row of a side terminal -/

theorem sideMenu_data {h : Replay d x.t} {u : WWord d} {role : Role} {c : Side d}
    {q : D4.Inc d} (hq : q ∈ D4.sideMenu L x w h u role c) :
    q.1.pos = c.piv ∧ c.piv < x.t ∧ (∃ nm, q.2.nm = some nm ∧ nm.role = role) ∧
      ∃ l : Fin (d - 1), q.1.slot = some (D2.sideSlot (AH.N.RD8S.slotL
        (letterAt w ⟨c.piv, by unfold D4.sideMenu at hq; split at hq <;> simp_all⟩)) l).val := by
  unfold D4.sideMenu at hq
  split at hq
  · rename_i hi
    obtain ⟨l, -, hq⟩ := List.mem_flatMap.mp hq
    obtain ⟨hnm, hsl⟩ := atSlot_mem L x w hq
    have hpos : q.1.pos = c.piv := by
      unfold D4.atSlot at hq
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
      obtain ⟨v, hv, hv'⟩ := List.mem_flatMap.mp hr
      obtain ⟨u', hu, hu'⟩ := List.mem_flatMap.mp hv
      have h1 := (terms_same L x w hv')
      have h2 := alternatives_same hu'
      change r.pos = c.piv
      have hp1 : r.pos = v.pos := by
        unfold D4.terms at hv'
        dsimp only at hv'
        rcases List.mem_cons.mp hv' with rfl | hv'
        · rfl
        rcases List.mem_append.mp hv' with hv' | hv'
        · cases hc : v.ch <;> simp only [hc] at hv' <;> aesop
        · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hv'
          rfl
      have hp2 : v.pos = u'.pos := by
        unfold D4.alternatives at hu'
        rcases List.mem_cons.mp hu' with rfl | hu'
        · rfl
        split at hu'
        · obtain ⟨k, _, hk⟩ := List.mem_flatMap.mp hu'
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
          rcases hk with rfl | rfl <;> rfl
        · simp at hu'
      have hp3 : u'.pos = c.piv := by
        rcases List.mem_cons.mp hu with rfl | hu
        · rfl
        unfold D4.outputs at hu
        obtain ⟨path, _, hu⟩ := List.mem_flatMap.mp hu
        rcases List.mem_cons.mp hu with rfl | hu
        · rfl
        obtain ⟨q', _, hu⟩ := List.mem_flatMap.mp hu
        rcases List.mem_cons.mp hu with rfl | hu
        · rfl
        obtain ⟨⟨e', test⟩, _, hu⟩ := List.mem_filterMap.mp hu
        dsimp only at hu
        split at hu
        · cases hu
        · cases hu
          rfl
      rw [hp1, hp2, hp3]
    exact ⟨hpos, hi, ⟨_, hnm, rfl⟩, l, hsl⟩
  · simp at hq

/-- The demand row of a side terminal is the row of a kept side whose resolved slot is the
image of that side under every joint assignment of the kept sides. -/
theorem own_side {h : Replay d x.t} {s : Fin d} {back : List (D4.Inc d)}
    (hb : back ∈ D4.terminalRows L x w h s) {u : WWord d} (ht : D4.terminal h = .wd u)
    {q : D4.Inc d} (hq : q ∈ back) (hnc : ∀ i, u.st ≠ .CD i) :
    ∃ c ∈ D3.keptSides u.st, (∃ role, q ∈ D4.sideMenu L x w h u role c) ∧
      ∀ f : Side d → Option ℕ,
        (D3.keptSides u.st).map f = (back.filterMap namedSlot).map some → f c = q.1.slot := by
  classical
  unfold D4.terminalRows at hb
  rw [ht] at hb
  dsimp only at hb
  have hns : ∀ {role c} {r : D4.Inc d}, r ∈ D4.sideMenu L x w h u role c →
      namedSlot r = r.1.slot ∧ r.1.slot.isSome := by
    intro role c r hr
    obtain ⟨h1, h2⟩ := sideMenu_mem L x w h u role c hr
    exact ⟨by simp [namedSlot, h1], h2⟩
  cases hst : u.st with
  | U1 _ => rw [hst] at hb; simp at hb
  | U2 _ _ => rw [hst] at hb; simp at hb
  | U3 _ _ => rw [hst] at hb; simp at hb
  | CD i => exact absurd hst (hnc i)
  | CP c =>
    rw [hst] at hb
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hb
    rcases List.mem_singleton.mp hq with rfl
    refine ⟨c, by simp [D3.keptSides], ⟨_, hr⟩, ?_⟩
    intro f hf
    obtain ⟨h1, h2⟩ := hns hr
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp h2
    simp only [D3.keptSides, List.map_cons, List.map_nil, List.filterMap_cons, h1, hk,
      List.filterMap_nil, List.cons.injEq, and_true] at hf
    rw [hf, hk]
  | CO c1 c2 =>
    rw [hst] at hb
    obtain ⟨r, hr, hm⟩ := List.mem_flatMap.mp hb
    obtain ⟨r', hr', he⟩ := List.mem_filterMap.mp hm
    split at he
    · cases he
      obtain ⟨h1, h2⟩ := hns hr
      obtain ⟨h1', h2'⟩ := hns hr'
      obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp h2
      obtain ⟨k', hk'⟩ := Option.isSome_iff_exists.mp h2'
      have hfm : ([r, r'].filterMap namedSlot).map some = [some k, some k'] := by
        simp [h1, hk, h1', hk']
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · refine ⟨c1, by simp [D3.keptSides], ⟨_, hr⟩, fun f hf => ?_⟩
        rw [hfm] at hf
        simp only [D3.keptSides, List.map_cons, List.map_nil, List.cons.injEq] at hf
        rw [hf.1, hk]
      · refine ⟨c2, by simp [D3.keptSides], ⟨_, hr'⟩, fun f hf => ?_⟩
        rw [hfm] at hf
        simp only [D3.keptSides, List.map_cons, List.map_nil, List.cons.injEq] at hf
        rw [hf.2.1, hk']
    · cases he

end Parts

/-! ## The side window of a named row -/

section Index
variable (x : Instc d) (w : Word d x.t)

theorem atFin_val {n k : ℕ} {f : Fin n} (h : D6.atFin n k = some f) : f.val = k := by
  unfold D6.atFin at h
  split at h
  · cases h
    rfl
  · cases h

/-- The index of a named row is the side window of its terminal word. -/
theorem side_index {I : IRec2 d} {q : D4.Inc d} {i : D6.Index d x.t}
    (hi : D6.index x I q = some i) {nm : TieName d} (hnm : q.2.nm = some nm) {k : ℕ}
    (hk : q.1.slot = some k) :
    ∃ win : D6.Window d x.t, i = .inl win ∧ win.1.val = I.base.term.s ∧
      win.2.1.val = I.base.term.span ∧ win.2.2.1.val = q.1.pos - I.base.term.s ∧
      win.2.2.2.val = D4.roleNo nm.role * (d + 2) + k := by
  unfold D6.index at hi
  rw [hk] at hi
  simp only [Option.bind_eq_bind, Option.bind_some, hnm] at hi
  obtain ⟨a1, ha1, hi⟩ := Option.bind_eq_some_iff.mp hi
  obtain ⟨a2, ha2, hi⟩ := Option.bind_eq_some_iff.mp hi
  obtain ⟨a3, ha3, hi⟩ := Option.bind_eq_some_iff.mp hi
  obtain ⟨a4, ha4, hi⟩ := Option.bind_eq_some_iff.mp hi
  cases hi
  exact ⟨(a1, a2, a3, a4), rfl, atFin_val ha1, atFin_val ha2, atFin_val ha3, atFin_val ha4⟩

/-- The label requested by a side window. -/
theorem request_some {win : D6.Window d x.t} {a : D6.Label d}
    (h : D6.request x w win = some a) :
    a.1 = win.1.val + win.2.2.1.val ∧ a.2.val = win.2.2.2.val % (d + 2) := by
  unfold D6.request at h
  dsimp only at h
  split_ifs at h
  obtain ⟨k, hk, h⟩ := Option.bind_eq_some_iff.mp h
  split_ifs at h
  cases h
  exact ⟨rfl, atFin_val hk⟩

theorem sideSlot_inj {n : ℕ} (J : Fin n) : Function.Injective (D2.sideSlot J) := by
  cases n with
  | zero => exact Fin.elim0 J
  | succ n => exact Fin.succAbove_right_injective

end Index

end CritFPTAS.CA1V2J.P7K.S4
end
