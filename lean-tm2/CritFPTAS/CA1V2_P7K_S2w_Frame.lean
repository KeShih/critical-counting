import CritFPTAS.CA1V2_P7K_S2w_Rows

/-!
# P7K Step 2, the rows of a frame

Every row of a frame is unwired, has copy `false` and records its tag (`RowOK`).
A row that is not a stopped scalar is a terminal row of a completed word, whose word
code is the terminal mark (`FrameOK`). At most one row of a frame has a given tag.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P7K.S2w
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words
open ConcreteC (vEnc vDec)

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {d : ℕ}

/-- The physical or incidence tag of a demand row is recorded in `tag`. -/
structure TagOK (x : Instc d) (r : RowD) : Prop where
  phys : r.ch = .phys → ∃ z : x.V, r.site = some (vEnc z) ∧ r.tag = some (Nat.pair 0 (vEnc z))
  aux : r.ch = .aux → ∃ e : D4.Dart x.V, r.phase = some (D4.dart e) ∧ r.tag = some (Nat.pair 1 (D4.dart e))

theorem undart_dart (x : Instc d) (e : D4.Dart x.V) : D4.undart x (D4.dart e) = e := by
  obtain ⟨a, b⟩ := e
  simp only [D4.undart, D4.dart, Nat.unpair_pair, ConcreteC.vDec_vEnc]

theorem vEnc_inj (x : Instc d) {a b : x.V} (h : vEnc a = vEnc b) : a = b := by
  rw [← ConcreteC.vDec_vEnc x.P a, ← ConcreteC.vDec_vEnc x.P b, h]

/-- Two demand rows with the same `tagOf` have the same recorded tag. -/
theorem tag_inj {x : Instc d} {r s : RowD} {a : Key x.V} (hr : TagOK x r) (hs : TagOK x s)
    (ha : D4.tagOf x r = some a) (hb : D4.tagOf x s = some a) : r.tag = s.tag := by
  unfold D4.tagOf at ha hb
  cases hrc : r.ch <;> cases hsc : s.ch <;> simp only [hrc, hsc, reduceCtorEq] at ha hb
  · obtain ⟨z, hz, hzt⟩ := hr.1 hrc
    obtain ⟨z', hz', hzt'⟩ := hs.1 hsc
    rw [hz] at ha
    rw [hz'] at hb
    simp only [Option.map_some, Option.some.injEq, D4.physical, ConcreteC.vDec_vEnc] at ha hb
    have hzz : z = z' := (Prod.mk.inj (ha.trans hb.symm)).1
    rw [hzt, hzt', hzz]
  · obtain ⟨z, hz, -⟩ := hr.1 hrc
    obtain ⟨e', he', -⟩ := hs.2 hsc
    rw [hz] at ha
    rw [he'] at hb
    simp only [Option.map_some, Option.some.injEq, D4.physical, D4.phase, undart_dart] at ha hb
    rw [← hb] at ha
    simp at ha
  · obtain ⟨e, he, -⟩ := hr.2 hrc
    obtain ⟨z', hz', -⟩ := hs.1 hsc
    rw [he] at ha
    rw [hz'] at hb
    simp only [Option.map_some, Option.some.injEq, D4.physical, D4.phase, undart_dart] at ha hb
    rw [← hb] at ha
    simp at ha
  · obtain ⟨e, he, het⟩ := hr.2 hrc
    obtain ⟨e', he', het'⟩ := hs.2 hsc
    rw [he] at ha
    rw [he'] at hb
    simp only [Option.map_some, Option.some.injEq, D4.phase, undart_dart] at ha hb
    rw [← hb] at ha
    simp only [Prod.mk.injEq, List.cons.injEq, and_true] at ha
    have : e = e' := Prod.ext ha.1 (vEnc_inj x ha.2)
    rw [het, het', this]

/-- The data of a row of a frame. -/
structure RowOK (x : Instc d) (q : D4.Inc d) : Prop where
  bare : unw q = q
  cp : q.2.cp = false
  tag : TagOK x q.1

theorem unw_eq_self {q : D4.Inc d} (h1 : q.1.tgt = none) (h2 : q.1.decl = none)
    (h3 : q.1.wit = none) (h4 : q.2.out = .none) (h5 : q.2.rcv = none) : unw q = q := by
  obtain ⟨r, u⟩ := q
  cases r
  cases u
  simp only at h1 h2 h3 h4 h5
  subst h1 h2 h3 h4 h5
  rfl

/-! ## Menus -/

theorem terms_form {L : Plan d} {x : Instc d} {w : Word d x.t} {s : Fin d} {dir : Bool}
    {gap : ℕ} {raw r : RowD} (h : r ∈ D4.terms L x w s dir gap raw) :
    ∃ tm rh qr, r = {raw with traj := legsEdgeCount raw, term := tm, rho := rh, qry := qr} := by
  unfold D4.terms at h
  rcases List.mem_cons.mp h with rfl | h
  · exact ⟨raw.term, raw.rho, raw.qry, rfl⟩
  rcases List.mem_append.mp h with h | h
  · split at h
    · rcases List.mem_append.mp h with h | h
      · split at h
        · simp at h
        · rcases List.mem_singleton.mp h with rfl
          exact ⟨_, _, _, rfl⟩
      · obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp h
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
        rcases hj with rfl | rfl <;> exact ⟨_, _, _, rfl⟩
    · obtain ⟨j, _, rfl⟩ := List.mem_map.mp h
      exact ⟨_, _, _, rfl⟩
    · rcases List.mem_cons.mp h with rfl | h
      · exact ⟨_, _, _, rfl⟩
      · obtain ⟨j, _, rfl⟩ := List.mem_map.mp h
        exact ⟨_, _, _, rfl⟩
  · obtain ⟨k, _, rfl⟩ := List.mem_map.mp h
    exact ⟨_, _, _, rfl⟩

theorem alternatives_form {N : ℕ} {dir : Bool} {r q : RowD} (h : q ∈ D4.alternatives N dir r) :
    q = r ∨ ∃ k b, q = {r with alt := some (k, b)} := by
  unfold D4.alternatives at h
  rcases List.mem_cons.mp h with rfl | h
  · exact .inl rfl
  split at h
  · obtain ⟨k, _, hq⟩ := List.mem_flatMap.mp h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    right
    rcases hq with rfl | rfl
    · exact ⟨_, true, rfl⟩
    · exact ⟨_, false, rfl⟩
  · simp at h

/-- The fields of a raw label that the menus keep. -/
structure LabOK (x : Instc d) (r : RowD) : Prop where
  tgt : r.tgt = none
  decl : r.decl = none
  wit : r.wit = none
  tag : TagOK x r

theorem labOK_terms {L : Plan d} {x : Instc d} {w : Word d x.t} {s : Fin d} {dir : Bool}
    {gap : ℕ} {raw r : RowD} (h : r ∈ D4.terms L x w s dir gap raw) (hr : LabOK x raw) :
    LabOK x r ∧ r.ch = raw.ch := by
  obtain ⟨tm, rh, qr, rfl⟩ := terms_form h
  exact ⟨⟨hr.tgt, hr.decl, hr.wit, ⟨hr.tag.1, hr.tag.2⟩⟩, rfl⟩

theorem labOK_alternatives {N : ℕ} {dir : Bool} {x : Instc d} {r q : RowD}
    (h : q ∈ D4.alternatives N dir r) (hr : LabOK x r) : LabOK x q ∧ q.ch = r.ch := by
  rcases alternatives_form h with rfl | ⟨k, b, rfl⟩
  · exact ⟨hr, rfl⟩
  · exact ⟨⟨hr.tgt, hr.decl, hr.wit, ⟨hr.tag.1, hr.tag.2⟩⟩, rfl⟩

theorem outputs_facts {x : Instc d} {w : Word d x.t} {i : ℕ} {s : Fin d} {r : RowD}
    (h : r ∈ D4.outputs x w i s) : LabOK x r ∧ r.ch ≠ .stop := by
  obtain ⟨path, _, ha⟩ := List.mem_flatMap.mp h
  rcases List.mem_cons.mp ha with rfl | ha
  · exact ⟨⟨rfl, rfl, rfl, ⟨fun _ => ⟨_, rfl, rfl⟩, (fun hc => by cases hc)⟩⟩, (by intro hc; cases hc)⟩
  obtain ⟨u, _, hu⟩ := List.mem_flatMap.mp ha
  rcases List.mem_cons.mp hu with rfl | hu
  · exact ⟨⟨rfl, rfl, rfl, ⟨(fun hc => by cases hc), fun _ => ⟨u, rfl, rfl⟩⟩⟩, (by intro hc; cases hc)⟩
  obtain ⟨⟨e, t⟩, _, he⟩ := List.mem_filterMap.mp hu
  dsimp only at he
  split at he
  · contradiction
  cases he
  exact ⟨⟨rfl, rfl, rfl, ⟨(fun hc => by cases hc), (fun hc => by cases hc)⟩⟩, (by intro hc; cases hc)⟩

theorem annotate_ok (x : Instc d) (wd : ℕ) (name : Option (TieName d)) (r : RowD)
    (hr : LabOK x r) : RowOK x (D4.annotate wd name r) ∧ (D4.annotate wd name r).2.wd = wd ∧
      (D4.annotate wd name r).1 = r :=
  ⟨⟨unw_eq_self hr.tgt hr.decl hr.wit rfl rfl, rfl, hr.tag⟩, rfl, rfl⟩

theorem atSlot_facts {L : Plan d} {x : Instc d} {w : Word d x.t} {wd i : ℕ}
    {name : Option (TieName d)} {s : Fin d} {q : D4.Inc d} (h : q ∈ D4.atSlot L x w wd i name s) :
    RowOK x q ∧ q.2.wd = wd ∧ q.1.ch ≠ .stop := by
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp h
  obtain ⟨v, hv, hrv⟩ := List.mem_flatMap.mp hr
  obtain ⟨u, hu, hvu⟩ := List.mem_flatMap.mp hv
  have hu' : LabOK x u ∧ u.ch ≠ .stop := by
    rcases List.mem_cons.mp hu with rfl | hu
    · exact ⟨⟨rfl, rfl, rfl, ⟨(fun hc => by cases hc), (fun hc => by cases hc)⟩⟩, (by intro hc; cases hc)⟩
    · exact outputs_facts hu
  obtain ⟨hv1, hv2⟩ := labOK_alternatives hvu hu'.1
  obtain ⟨hr1, hr2⟩ := labOK_terms hrv hv1
  obtain ⟨g1, g2, g3⟩ := annotate_ok x wd name r hr1
  refine ⟨g1, g2, ?_⟩
  rw [g3, hr2, hv2]
  exact hu'.2

theorem stopped_facts {L : Plan d} {x : Instc d} {w : Word d x.t} {ij : D2.Span} {q : D4.Inc d}
    (h : q ∈ D4.stopped L x w ij) : RowOK x q ∧ q.1.ch = .stop := by
  unfold D4.stopped at h
  dsimp only at h
  split at h
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp h
    obtain ⟨hr1, hr2⟩ := labOK_terms hr ⟨rfl, rfl, rfl, ⟨(fun hc => by cases hc), (fun hc => by cases hc)⟩⟩
    obtain ⟨g1, -, g3⟩ := annotate_ok x _ none r hr1
    refine ⟨g1, ?_⟩
    rw [g3, hr2]
    rfl
  · simp at h

theorem sideMenu_facts {L : Plan d} {x : Instc d} {w : Word d x.t} {h : Replay d x.t} {u : WWord d}
    {role : Role} {a : Side d} {q : D4.Inc d} (hq : q ∈ D4.sideMenu L x w h u role a) :
    RowOK x q ∧ q.2.wd = u.s ∧ q.1.ch ≠ .stop := by
  unfold D4.sideMenu at hq
  split at hq
  · obtain ⟨l, _, hl⟩ := List.mem_flatMap.mp hq
    exact atSlot_facts hl
  · simp at hq

/-! ## The terminal rows -/

structure BackOK (x : Instc d) (h : Replay d x.t) (back : List (D4.Inc d)) : Prop where
  row : ∀ q ∈ back, RowOK x q ∧ q.1.ch ≠ .stop ∧ q.2.wd = D4.mark (D4.terminal h)
  wall : back ≠ [] → D4.kind (D4.terminal h) ≠ .wall
  term : back ≠ [] → ∃ u, D4.terminal h = .wd u
  free : D4.kind (D4.terminal h) ≠ .wall → back ≠ []
  tag : ∀ a, back.countP (fun q => decide (D4.tagOf x q.1 = some a)) ≤ 1

theorem back_ok {L : Plan d} {x : Instc d} {w : Word d x.t} {h : Replay d x.t} {s : Fin d}
    {back : List (D4.Inc d)} (hb : back ∈ D4.terminalRows L x w h s) : BackOK x h back := by
  unfold D4.terminalRows at hb
  split at hb
  · rename_i lo hi att ht
    rcases List.mem_singleton.mp hb with rfl
    refine ⟨by simp, fun h => absurd rfl h, fun h => absurd rfl h, ?_, by simp⟩
    intro hk
    exact absurd (by rw [ht]; rfl) hk
  · rename_i u ht
    have hmk : D4.mark (D4.terminal h) = u.st.cdPiv.getD u.s := by rw [ht]; rfl
    have hkd : D4.kind (D4.terminal h) = kindOf u.st := by rw [ht]; rfl
    split at hb
    · rename_i i hst
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hb
      obtain ⟨h1, h2, h3⟩ := atSlot_facts hr
      refine ⟨?_, ?_, fun _ => ⟨u, ht⟩, fun _ => by simp, ?_⟩
      · intro q hq
        rcases List.mem_singleton.mp hq with rfl
        refine ⟨h1, h3, ?_⟩
        rw [hmk, hst, h2]
        rfl
      · intro _ hk
        rw [hkd, hst] at hk
        cases hk
      · intro a
        simp only [List.countP_cons, List.countP_nil]
        split <;> omega
    · rename_i a hst
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hb
      obtain ⟨h1, h2, h3⟩ := sideMenu_facts hr
      refine ⟨?_, ?_, fun _ => ⟨u, ht⟩, fun _ => by simp, ?_⟩
      · intro q hq
        rcases List.mem_singleton.mp hq with rfl
        refine ⟨h1, h3, ?_⟩
        rw [hmk, hst, h2]
        rfl
      · intro _ hk
        rw [hkd, hst] at hk
        cases hk
      · intro a
        simp only [List.countP_cons, List.countP_nil]
        split <;> omega
    · rename_i a b hst
      obtain ⟨r, hr, hm⟩ := List.mem_flatMap.mp hb
      obtain ⟨q', hq', he⟩ := List.mem_filterMap.mp hm
      split at he
      · rename_i hpair
        cases he
        obtain ⟨h1, h2, h3⟩ := sideMenu_facts hr
        obtain ⟨g1, g2, g3⟩ := sideMenu_facts hq'
        refine ⟨?_, ?_, fun _ => ⟨u, ht⟩, fun _ => by simp, ?_⟩
        · intro q hq
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl
          · refine ⟨h1, h3, ?_⟩
            rw [hmk, hst, h2]
            rfl
          · refine ⟨g1, g3, ?_⟩
            rw [hmk, hst, g2]
            rfl
        · intro _ hk
          rw [hkd, hst] at hk
          cases hk
        · intro a'
          simp only [List.countP_cons, List.countP_nil]
          by_cases hra : D4.tagOf x r.1 = some a'
          · by_cases hqa : D4.tagOf x q'.1 = some a'
            · exfalso
              have htag := tag_inj h1.tag g1.tag hra hqa
              exact hpair.2.1 (tagOf_some_demand hra) (tagOf_some_demand hqa) htag
            · simp [hra, hqa]
          · simp only [hra, decide_false, Bool.false_eq_true, ↓reduceIte]
            split <;> omega
      · contradiction
    · simp at hb

/-! ## Frames -/

theorem rows_project (I : IRec d) (qs : List (D4.Inc d)) : D4.rows (D4.project I qs) = qs := by
  change (qs.map Prod.fst).zip (qs.map Prod.snd) = qs
  induction qs with
  | nil => rfl
  | cons q qs ih => rw [List.map_cons, List.map_cons, List.zip_cons_cons, ih]

theorem front_ok {L : Plan d} {x : Instc d} {w : Word d x.t} {I : IRec d} {front : List (D4.Inc d)}
    (h : front ∈ D4.product (D4.stopMenus L x w I)) : ∀ q ∈ front, RowOK x q ∧ q.1.ch = .stop := by
  intro q hq
  obtain ⟨l, hl, hql⟩ := exists_of_forall₂ (mem_product.mp h) q hq
  unfold D4.stopMenus at hl
  obtain ⟨ij, _, rfl⟩ := List.mem_map.mp hl
  exact stopped_facts hql

/-- The data of a frame (CA1V2_D4.lean:420). -/
structure FrameOK (x : Instc d) (F : D4.Frame d x.t) : Prop where
  row : ∀ q ∈ D4.rows F.recd, RowOK x q
  wd : ∀ q ∈ D4.rows F.recd, q.1.ch ≠ .stop → q.2.wd = F.recd.base.tmark
  dem : ∀ q ∈ D4.rows F.recd, q.1.ch ≠ .stop → F.recd.base.tkind ≠ .wall
  term : ∀ q ∈ D4.rows F.recd, q.1.ch ≠ .stop → ∃ u, D4.terminal F.hist = .wd u
  free : F.recd.base.tkind ≠ .wall → ∃ q ∈ D4.rows F.recd, q.1.ch ≠ .stop
  tag : ∀ a, (D4.rows F.recd).countP (fun q => decide (D4.tagOf x q.1 = some a)) ≤ 1
  len : F.recd.rx.length = F.recd.base.rows.length
  tmark : F.recd.base.tmark = D4.mark (D4.terminal F.hist)
  tkind : F.recd.base.tkind = D4.kind (D4.terminal F.hist)
  str : F.recd.base.strPiv = [] ↔ F.recd.base.str = []

theorem frame_mem {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t} {h : Replay d x.t}
    {F : D4.Frame d x.t} (hF : F ∈ D4.frames L p x w h) :
    F.hist = h ∧ ∃ s ∈ D4.slots h, ∃ front ∈ D4.product (D4.stopMenus L x w (D4.skeleton p.R h s)),
      ∃ back ∈ D4.terminalRows L x w h s,
        F.recd = D4.project (D4.skeleton p.R h s) (front ++ back) := by
  obtain ⟨s, hs, hF⟩ := List.mem_flatMap.mp hF
  obtain ⟨front, hfront, hF⟩ := List.mem_flatMap.mp hF
  obtain ⟨back, hback, rfl⟩ := List.mem_map.mp hF
  exact ⟨rfl, s, hs, front, hfront, back, hback, rfl⟩

/-- A frame is the projection of its skeleton at its own slot. -/
theorem frame_shape {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t} {h : Replay d x.t}
    {F : D4.Frame d x.t} (hF : F ∈ D4.frames L p x w h) :
    F = ⟨h, D4.project (D4.skeleton p.R h F.recd.base.tslot) (D4.rows F.recd)⟩ := by
  obtain ⟨hh, s, -, front, -, back, -, he⟩ := frame_mem hF
  obtain ⟨Fh, Fr⟩ := F
  simp only at hh he
  subst hh he
  rw [rows_project]
  rfl

theorem frame_ok {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t} {h : Replay d x.t}
    {F : D4.Frame d x.t} (hF : F ∈ D4.frames L p x w h) : FrameOK x F := by
  obtain ⟨hh, s, -, front, hfront, back, hback, he⟩ := frame_mem hF
  have hfo := front_ok hfront
  have hbo := back_ok hback
  have hrows : D4.rows F.recd = front ++ back := by rw [he, rows_project]
  have htm : F.recd.base.tmark = D4.mark (D4.terminal h) := by rw [he]; rfl
  have htk : F.recd.base.tkind = D4.kind (D4.terminal h) := by rw [he]; rfl
  have hmem : ∀ q ∈ D4.rows F.recd, q.1.ch ≠ .stop → q ∈ back := by
    intro q hq hc
    rw [hrows] at hq
    rcases List.mem_append.mp hq with hq | hq
    · exact absurd (hfo q hq).2 hc
    · exact hq
  subst hh
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, htm, htk, ?_⟩
  · intro q hq
    rw [hrows] at hq
    rcases List.mem_append.mp hq with hq | hq
    · exact (hfo q hq).1
    · exact (hbo.row q hq).1
  · intro q hq hc
    rw [htm]
    exact (hbo.row q (hmem q hq hc)).2.2
  · intro q hq hc
    rw [htk]
    exact hbo.wall (List.ne_nil_of_mem (hmem q hq hc))
  · intro q hq hc
    exact hbo.term (List.ne_nil_of_mem (hmem q hq hc))
  · intro hk
    rw [htk] at hk
    obtain ⟨q, hq⟩ := List.exists_mem_of_ne_nil _ (hbo.free hk)
    exact ⟨q, by rw [hrows]; exact List.mem_append_right _ hq, (hbo.row q hq).2.1⟩
  · intro a
    rw [hrows, List.countP_append]
    have h0 : front.countP (fun q => decide (D4.tagOf x q.1 = some a)) = 0 := by
      rw [List.countP_eq_zero]
      intro q hq
      have hs := (hfo q hq).2
      simp [D4.tagOf, hs]
    rw [h0, zero_add]
    exact hbo.tag a
  · rw [he]
    simp [D4.project]
  · rw [he]
    simp [D4.project, D4.skeleton]

end CritFPTAS.CA1V2J.P7K.S2w
