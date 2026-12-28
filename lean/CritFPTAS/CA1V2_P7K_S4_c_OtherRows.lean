import CritFPTAS.CA1V2_P7K_S4_c_StopDepth

/-!
# CA-1 v2, P7K, Step 4 (piece 4c, physical half: the terminal rows of the other parts)

A terminal row of another part (a different terminal mark) declares its forecast ball `N₁[v_k]` or
the balls of radius `D₀` around its legs in its terminal declaration (`other_fore`, `other_leg`).
Its spin reads are the vacancy at its pivot and the direct pin at its slot root (a forecast,
`fore_before_eq`, `fore_atDepth_eq`), or its heat-bath values (an output, `other_heat`). Hence its
row value is unchanged by flipping an uncovered active site (`other_terminal_row`). The labels of
the rows (`term_row_physical`): the physical label of an index is the pivot of the row
(`index_inr`, `index_inl`, `request_some`).
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P7K.S4c
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words
open ConcreteC (vEnc vDec)
open P7K.S4 (rowValue flipTo Uncov decls PreOf PairCtx)

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {d m : ℕ}

section Index
variable (x : Instc d) (w : Word d x.t)

/-- A named row has a side-window index of its terminal word. -/
theorem index_inl {I : IRec2 d} {q : D4.Inc d} {i : D6.Index d x.t} (h : D6.index x I q = some i)
    {nm : TieName d} (hnm : q.2.nm = some nm) :
    ∃ (pw : D6.Window d x.t) (k : ℕ), i = .inl pw ∧ q.1.slot = some k ∧
      pw.1.val = I.base.term.s ∧ pw.2.1.val = I.base.term.span ∧
      pw.2.2.1.val = q.1.pos - I.base.term.s ∧ pw.2.2.2.val = D4.roleNo nm.role * (d + 2) + k := by
  unfold D6.index at h
  cases hs : q.1.slot with
  | none => simp [hs] at h
  | some k =>
    simp only [hs, hnm, Option.bind_some, bind, pure] at h
    obtain ⟨a1, ha1, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a2, ha2, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a3, ha3, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a4, ha4, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    exact ⟨(a1, a2, a3, a4), k, rfl, rfl, atFin_some ha1, atFin_some ha2, atFin_some ha3, atFin_some ha4⟩

/-- A side request names the pivot `start + offset` and a real side (CA1V2_D6.lean:192). -/
theorem request_some {pw : D6.Window d x.t} {a : D6.Label d} (h : D6.request x w pw = some a) :
    a.1 = pw.1.val + pw.2.2.1.val ∧ a.2.val = pw.2.2.2.val % (d + 2) ∧ a.2 ∈ D6.sides x w a.1 ∧
      a.1 < x.t ∧ pw.2.2.1.val < pw.2.1.val := by
  unfold D6.request at h
  dsimp only at h
  split_ifs at h with h1
  · obtain ⟨k, hk, h⟩ := Option.bind_eq_some_iff.mp h
    split_ifs at h with h2
    cases h
    exact ⟨rfl, atFin_some hk, h2, h1.1, h1.2.1⟩

end Index

section Rows
variable (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)

theorem sideMenu_slot {h : Replay d x.t} {u : WWord d} {role : Role} {a : Side d}
    {q : D4.Inc d} (hq : q ∈ D4.sideMenu L x w h u role a) : ∃ s' : Fin d, q.1.slot = some s'.val := by
  unfold D4.sideMenu at hq
  split at hq
  · obtain ⟨l, -, hl⟩ := List.mem_flatMap.mp hq
    exact ⟨_, (P7K.atSlot_mem L x w hl).2⟩
  · simp at hq

/-- Terminal rows carry a slot of their pivot. -/
theorem back_slot {h : Replay d x.t} {s : Fin d} {back : List (D4.Inc d)}
    (hb : back ∈ D4.terminalRows L x w h s) {q : D4.Inc d} (hq : q ∈ back) :
    ∃ s' : Fin d, q.1.slot = some s'.val := by
  unfold D4.terminalRows at hb
  split at hb
  · rcases List.mem_singleton.mp hb with rfl
    simp at hq
  · split at hb
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hb
      rcases List.mem_singleton.mp hq with rfl
      exact ⟨_, (P7K.atSlot_mem L x w hr).2⟩
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hb
      rcases List.mem_singleton.mp hq with rfl
      exact sideMenu_slot L x w hr
    · obtain ⟨r, hr, hm⟩ := List.mem_flatMap.mp hb
      obtain ⟨q', hq', he⟩ := List.mem_filterMap.mp hm
      split at he
      · cases he
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl
        · exact sideMenu_slot L x w hr
        · exact sideMenu_slot L x w hq'
      · contradiction
    · simp at hb

/-- **The physical label of a terminal row is at its pivot.** -/
theorem term_row_physical (hd : 2 ≤ d) (hR : 1 ≤ p.R) (hg : 2 ≤ L.block.g) {r : Replay d x.t}
    (hres : r ∈ P7.residual L p x w) {bs : List (D4.Block d)}
    (hbs : bs ∈ D4.group L.block.g r r.work [])
    {e : List (Part d x.t)} (he : e ∈ decoratePre L p x w (bs.map (D4.restrictTo L.block.g p.R r)))
    {J : Part d x.t} (hJ : J ∈ e) {q : D4.Inc d} (hq : q ∈ D4.rows J.recd) (hc : q.1.ch ≠ .stop)
    {i : D6.Index d x.t} (hi : D6.index x J.recd q = some i) {a : D6.Label d}
    (ha : D6.physical x w i = some a) :
    a.1 = q.1.pos ∧ q.1.slot = some a.2.val ∧ ∃ u : WWord d, D4.terminal J.hist = .wd u ∧
      u.s ≤ q.1.pos ∧ q.1.pos ≤ u.e ∧ u.e + L.block.g < x.t ∧ u.StPos := by
  obtain ⟨h, hh, F, hF, rs, ms, qs, hqs, rfl⟩ := part_frame L p x w he hJ
  rw [rows_emit_project] at hq
  obtain ⟨s, front, hfront, back, hback, hrows, hFh, hFrec⟩ := frame_rows hF
  obtain ⟨q0, hq0, hsame⟩ := S3w.forall₂_mem (product_forall₂ hqs) hq
  have hsm := wired_same hsame
  have hq0b : q0 ∈ back := by
    rw [hrows] at hq0
    refine (List.mem_append.mp hq0).resolve_left fun hm => hc ?_
    rw [hsm.ch]
    exact front_stop hfront hm
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hh
  obtain ⟨hblk, -⟩ := S3w.residual_blocks hd hR hg hres hbs
  obtain ⟨u, hu⟩ := back_terminal hback hq0b
  have hterm : D4.terminal (D4.restrictTo L.block.g p.R r b) = b.terminal := S3w.restrict_terminal _ _ _ _
  have hbt : b.terminal = .wd u := by rw [← hterm]; exact hu
  have hmem : Item.wd u ∈ b.work := by rw [D4.Block.work, ← hbt]; simp
  obtain ⟨-, hpos⟩ := (hblk b hb).words u hmem
  have hte := (hblk b hb).termT u hbt
  obtain ⟨hl, hr⟩ := (S3w.back_facts hback).pos u hu hpos q0 hq0b
  have hposeq : q.1.pos = q0.1.pos := hsm.pos
  have hslot : q.1.slot = q0.1.slot := hsm.slot
  have hnm : q.2.nm = q0.2.nm := hsm.nm
  have hrecterm : (D4.emit L x w ms { F with recd := D4.project F.recd.base qs }).recd.base.term =
      u.toRec := by
    change F.recd.base.term = _
    rw [hFrec]
    change D4.termRec p.R (D4.restrictTo L.block.g p.R r b).src (D4.terminal (D4.restrictTo L.block.g p.R r b)) = _
    rw [hu]
    rfl
  have hhist : (D4.emit L x w ms { F with recd := D4.project F.recd.base qs }).hist =
      D4.restrictTo L.block.g p.R r b := hFh
  refine ⟨?_, ?_, u, by rw [hhist]; exact hu, by rw [hposeq]; exact hl, by rw [hposeq]; exact hr, hte, hpos⟩
  · cases hn : q.2.nm with
    | none =>
      obtain ⟨a', b', rfl, ha', -⟩ := index_inr x hi hn
      simp only [D6.physical, Option.some.injEq] at ha
      rw [← ha]
      exact ha'
    | some nm =>
      obtain ⟨pw, k, rfl, -, h1, -, h3, -⟩ := index_inl x hi hn
      obtain ⟨hj, -⟩ := request_some x w ha
      rw [hj, h1, h3, hrecterm]
      change u.s + (q.1.pos - u.s) = q.1.pos
      omega
  · cases hn : q.2.nm with
    | none =>
      obtain ⟨a', b', rfl, -, hk⟩ := index_inr x hi hn
      simp only [D6.physical, Option.some.injEq] at ha
      rw [hk, ← ha]
    | some nm =>
      obtain ⟨pw, k, rfl, hk, -, -, -, h4⟩ := index_inl x hi hn
      obtain ⟨-, h2, -⟩ := request_some x w ha
      rw [hk, h2, h4]
      have hk' : k < d := by
        obtain ⟨s', hs'⟩ := back_slot L x w hback hq0b
        rw [hslot, hs'] at hk
        rw [← Option.some.inj hk]
        exact s'.isLt
      congr 1
      rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]


theorem back_terminal_of_row {hs : List (Replay d x.t)} {e : List (Part d x.t)}
    (he : e ∈ decoratePre L p x w hs) {J : Part d x.t} (hJ : J ∈ e) {q : D4.Inc d}
    (hq : q ∈ D4.rows J.recd) (hc : q.1.ch ≠ .stop) : ∃ u, D4.terminal J.hist = .wd u := by
  obtain ⟨h, hh, F, hF, rs, ms, qs, hqs, rfl⟩ := part_frame L p x w he hJ
  rw [rows_emit_project] at hq
  obtain ⟨s, front, hfront, back, hback, hrows, hFh, -⟩ := frame_rows hF
  obtain ⟨q0, hq0, hsame⟩ := S3w.forall₂_mem (product_forall₂ hqs) hq
  have hsm := wired_same hsame
  have hq0b : q0 ∈ back := by
    rw [hrows] at hq0
    refine (List.mem_append.mp hq0).resolve_left fun hm => hc ?_
    rw [hsm.ch]
    exact front_stop hfront hm
  obtain ⟨u, hu⟩ := back_terminal hback hq0b
  exact ⟨u, by change D4.terminal F.hist = _; rw [hFh]; exact hu⟩

/-- The terminal rows of a part carry its terminal mark as word. -/
theorem term_row_wd {hs : List (Replay d x.t)} {e : List (Part d x.t)}
    (he : e ∈ decoratePre L p x w hs) {J : Part d x.t} (hJ : J ∈ e) {q : D4.Inc d}
    (hq : q ∈ D4.rows J.recd) (hc : q.1.ch ≠ .stop) : q.2.wd = J.recd.base.tmark := by
  obtain ⟨h, hh, F, hF, rs, ms, qs, hqs, rfl⟩ := part_frame L p x w he hJ
  rw [rows_emit_project] at hq
  obtain ⟨q0, hq0, hsame⟩ := S3w.forall₂_mem (product_forall₂ hqs) hq
  have hsm := wired_same hsame
  rw [hsm.wd]
  exact (S3w.frame_gen hF).termWd q0 hq0 (by rw [← hsm.ch]; exact hc)

end Rows

section Terminal
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)

/-- The admissible heat statuses differ from the actual ones only at fractional darts. -/
theorem adm_frac {w : Word d x.t} {η : Ω L₀ p x} {i : D6.Index d x.t} {pm' : D8.Dart x → Bool}
    (hadm : pm' = D8.status L₀ p x w η i ∨ ∃ e b,
      deriv (D6.Grid L₀ p x).hProm (D8.cube L₀ p x η e) ≠ 0 ∧
        pm' = Function.update (D8.status L₀ p x w η i) e b) :
    ∀ q : D8.Dart x, x.P.G.Adj q.1 q.2 →
      pm' q ≠ D6.promote x w (D6.statusOf x (D6.hidden x L₀ p)
        (Hid2.status (D6.Grid L₀ p x) (D6.hidden x L₀ p).toV2 η.1)) (D6.physical x w i) q.1 q.2 →
      (D6.Grid L₀ p x).hProm (Hid2.cube (D6.Grid L₀ p x) (D6.hidden x L₀ p).toV2 η.1 q) ≠ 0 ∧
        (D6.Grid L₀ p x).hProm (Hid2.cube (D6.Grid L₀ p x) (D6.hidden x L₀ p).toV2 η.1 q) ≠ 1 := by
  intro q _ hne
  rcases hadm with rfl | ⟨e, b, hder, rfl⟩
  · exact absurd rfl hne
  · by_cases hqe : q = e
    · subst hqe
      exact hProm_frac_of_deriv (P6.grid hd Q ε h p x).2.1 rfl hder
    · exact absurd (Function.update_of_ne hqe _ _) hne

/-- **A terminal row of another part does not read an active uncovered site.** -/
theorem other_terminal_row (hx : OK (L₀).K ε p x) {w : Word d x.t} (hw : x.P.live w)
    {e : List (Part d x.t)} (he : PreOf hd Q ε h p x w e) {I : Part d x.t} {q : D4.Inc d}
    {y : x.V} (hU : Uncov L₀ x w e I q (D4.physical y))
    {J : Part d x.t} (hJ : J ∈ e) (htm : J.recd.base.tmark ≠ I.recd.base.tmark)
    {q' : D4.Inc d} (hq' : q' ∈ D4.rows J.recd) (hc : q'.1.ch ≠ .stop)
    {η : Ω L₀ p x} (hctx : PairCtx L₀ p x y η.1) :
    rowValue L₀ p x w e (J.recd, q') (flipTo L₀ p x (insert y η.1.1) η) =
      rowValue L₀ p x w e (J.recd, q') η := by
  obtain ⟨r, hr, bs, hbs, hpre⟩ := he
  have hdec := S4.pre_mem L₀ p x w hpre
  have hR : 1 ≤ p.R := hx.1
  have hg := S3w.plan_gap_two hd Q ε h
  have hK : (D6.Grid L₀ p x).Ok := (P6.grid hd Q ε h p x).2.1
  have hqI : q.1.ch ≠ .stop := by
    have := demand_of_tag x hU.2.2.2.1
    intro h0; simp [D4.demand, h0] at this
  have hwdq : q.2.wd = I.recd.base.tmark := term_row_wd L₀ p x w hdec hU.1 hU.2.1 hqI
  have hwd : q.2.wd ≠ J.recd.base.tmark := by rw [hwdq]; exact fun h0 => htm h0.symm
  have hstat := pairCtx_status hd Q ε h p x hctx
  refine rowValue_flip L₀ p x w _ η e J.recd q' fun i hi => ?_
  have hphys_pos : ∀ a, D6.physical x w i = some a → a.1 = q'.1.pos :=
    fun a ha => (term_row_physical L₀ p x w hd hR hg hr hbs hdec hJ hq' hc hi ha).1
  by_cases hfore : q'.1.ch = .fore
  · -- a forecast of another part
    obtain ⟨u, hu⟩ := back_terminal_of_row L₀ p x w hdec hJ hq' hc
    have hball := other_fore hU hJ hwd hu hq' hfore
    have hyv : y ≠ D6.vertex x w q'.1.pos := by
      intro h0
      apply hball
      rw [mem_declBalls1, h0]
      simp
    have hv : D8.vacancy L₀ p x w (flipTo L₀ p x (insert y η.1.1) η) q'.1.pos =
        D8.vacancy L₀ p x w η q'.1.pos := by
      unfold D8.vacancy
      change ((1 - spinV (insert y η.1.1) (D6.vertex x w q'.1.pos) : ℝ) : ℂ) =
        ((1 - spinV η.1.1 (D6.vertex x w q'.1.pos) : ℝ) : ℂ)
      unfold spinV
      simp [Finset.mem_insert, Ne.symm hyv]
    have hdir : ∀ a, D6.physical x w i = some a →
        D6.direct x w (insert y η.1.1) a = D6.direct x w η.1.1 a := by
      intro a ha
      refine direct_eq x w fun u' hu' => ?_
      have ha1 := hphys_pos a ha
      have hadj : x.P.GS.Adj (D6.vertex x w q'.1.pos) u' := by
        have hbare := SCB25.bare_path_props x.P w ((SC.KID.bare_path_simple x.P w).1 hw)
        have hpt := (term_row_physical L₀ p x w hd hR hg hr hbs hdec hJ hq' hc hi ha).2.2
        obtain ⟨u, -, -, hle, hlt, -⟩ := hpt
        have hvS : D6.vertex x w q'.1.pos ∈ x.P.S := hbare.1 _ (by omega)
        unfold D4.slotRoot at hu'
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hu'
        obtain ⟨u'', hu1, hu2⟩ := hu'
        split_ifs at hu2 with huS
        cases hu2
        rw [ha1] at hu1
        exact ⟨(x.P.slot_adj _ _ _ _ hu1).1, hvS, huS⟩
      have hne : u' ≠ y := by
        intro h0
        apply hball
        rw [mem_declBalls1, ← h0]
        exact SimpleGraph.edist_le (SimpleGraph.Walk.cons hadj .nil) |>.trans (by simp)
      simp [Finset.mem_insert, hne]
    exact ⟨⟨fun n => fore_atDepth_eq L₀ p x w _ η J.recd hfore i hv hdir n none,
      fun B v => fore_atDepth_eq L₀ p x w _ η J.recd hfore i hv hdir _ _⟩, fun _ => ⟨hv, hdir⟩⟩
  · -- an output row of another part
    obtain ⟨u, hu⟩ := back_terminal_of_row L₀ p x w hdec hJ hq' hc
    have hball : ∀ path : List x.V, path.map vEnc ∈ q'.1.legs → ∀ k, 1 ≤ k → k ≤ path.length →
        y ∉ SC.Cover.declBalls x.P.GS ((D6.Grid L₀ p x).Dc - 1)
          [(path.take k).getLast?.getD x.P.root] :=
      fun path hp k hk1 hk2 => other_leg hU hJ hwd hu hq' ⟨hfore, hc⟩ hp hk1 hk2
    have hdepth : ∀ n (s : D8.Deform d), (∀ sp v, s = some (sp, v) →
        SCShort.StopRootsOK (D6.Grid L₀ p x).Lblk (D6.Grid L₀ p x).bblk
          (D8.T0D (D8.slot x w i n)) sp) →
        D8.atDepth L₀ p x w (flipTo L₀ p x (insert y η.1.1) η) J.recd q'.1 i n s =
          D8.atDepth L₀ p x w η J.recd q'.1 i n s := by
      intro n s hs
      refine out_atDepth_eq L₀ p x w _ η J.recd ⟨hfore, hc⟩ i n s ?_
      intro z hz harm g pm' hadm
      exact other_heat L₀ p x w hd hK hw hs hz harm η.1.1
        (Hid2.cube (D6.Grid L₀ p x) (D6.hidden x L₀ p).toV2 η.1)
        (Hid2.status (D6.Grid L₀ p x) (D6.hidden x L₀ p).toV2 η.1) hctx.2.2.2.1
        (ne_of_gt hstat) hball pm' (adm_frac hd Q ε h p x hadm) g
    refine ⟨⟨fun n => hdepth n none (fun _ _ h0 => by cases h0), fun B v => hdepth _ _ ?_⟩,
      fun h0 => absurd h0 hfore⟩
    intro sp v' hsv
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj hsv)
    exact P7.altAgy.stopRootsOK_stopped L₀ x ⟨w, J.recd, q', i⟩ B

end Terminal

end CritFPTAS.CA1V2J.P7K.S4c
end
