import CritFPTAS.CA1V2_P7K_S3w_Base

/-!
# CA-1 v2, P7K, Step 3 (frames). The rows of a frame and the stripped classes

Every row of a D4 frame (CA1V2_D4.lean:420) is unwired: no target, declared set, witness,
outgoing arrow or receiver. Its incidence id is `pos·(d+5) + role`, its (B22) window stays
inside `[0, t]`, and it emits at most one label (`frame_row`). A terminal row carries the
terminal mark as its word (`back_facts`).

Hence stripping a wired placement gives a valid pre-placement whose demands are all
covered (`classes_sub`, cover.md:32): `D4.strip` resets exactly the data set by `D4.land`.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P7K.S3w
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {d m : ℕ}

/-! ## Rows of a frame -/

def roleField (q : D4.Inc d) : ℕ := (q.2.nm.map fun n => D4.roleNo n.role).getD 0

/-- The data shared by all rows of a frame. -/
structure FrameRow (x : Instc d) (q : D4.Inc d) : Prop where
  tgt : q.1.tgt = none
  decl : q.1.decl = none
  wit : q.1.wit = none
  out : q.2.out = OutK.none
  rcv : q.2.rcv = none
  cp : q.2.cp = false
  traj : q.1.traj = legsEdgeCount q.1
  rd : q.2.rd.isSome → q.1.term = .z4
  rid : q.2.rid = q.1.pos * (d+5) + roleField q
  win : ∀ k b, q.1.alt = some (k, b) → q.1.pos + k ≤ x.t
  em : q.2.em.length ≤ 1
  emNm : q.2.nm = none → q.2.em = []

def Plain (r : RowD) : Prop := r.tgt = none ∧ r.decl = none ∧ r.wit = none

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
    q = r ∨ ∃ k b, r.pos + k ≤ N ∧ q = {r with alt := some (k, b)} := by
  unfold D4.alternatives at h
  rcases List.mem_cons.mp h with rfl | h
  · exact .inl rfl
  split at h
  · obtain ⟨k, hk, hq⟩ := List.mem_flatMap.mp h
    obtain ⟨i, hi, rfl⟩ := List.mem_range'.mp hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    right
    rcases hq with rfl | rfl
    · exact ⟨_, true, by omega, rfl⟩
    · exact ⟨_, false, by omega, rfl⟩
  · simp at h

theorem outputs_facts {x : Instc d} {w : Word d x.t} {i : ℕ} {s : Fin d} {r : RowD}
    (h : r ∈ D4.outputs x w i s) :
    r.pos = i ∧ Plain r ∧ r.alt = none ∧ r.ch ≠ .stop := by
  obtain ⟨a, _, ha⟩ := List.mem_flatMap.mp h
  rcases List.mem_cons.mp ha with rfl | ha
  · exact ⟨rfl, ⟨rfl, rfl, rfl⟩, rfl, by intro h; cases h⟩
  obtain ⟨u, _, hu⟩ := List.mem_flatMap.mp ha
  rcases List.mem_cons.mp hu with rfl | hu
  · exact ⟨rfl, ⟨rfl, rfl, rfl⟩, rfl, by intro h; cases h⟩
  obtain ⟨⟨e, t⟩, _, he⟩ := List.mem_filterMap.mp hu
  dsimp only at he
  split at he
  · contradiction
  cases he
  exact ⟨rfl, ⟨rfl, rfl, rfl⟩, rfl, by intro h; cases h⟩

theorem annotate_row (x : Instc d) (wd : ℕ) (name : Option (TieName d)) (r : RowD)
    (hp : Plain r) (ht : r.traj = legsEdgeCount r) (hw : ∀ k b, r.alt = some (k, b) → r.pos + k ≤ x.t) :
    FrameRow x (D4.annotate wd name r) := by
  refine ⟨hp.1, hp.2.1, hp.2.2, rfl, rfl, rfl, ht, ?_, rfl, hw, ?_, ?_⟩
  · intro h
    change (if r.term = .z4 then some _ else none).isSome = true at h
    change r.term = .z4
    by_contra hn
    simp [hn] at h
  · change (if name.isSome then [_] else []).length ≤ 1
    split <;> simp
  · intro h
    change (if name.isSome then [_] else []) = []
    change name = none at h
    simp [h]

theorem atSlot_facts {L : Plan d} {x : Instc d} {w : Word d x.t} {wd i : ℕ}
    {name : Option (TieName d)} {s : Fin d} {q : D4.Inc d} (h : q ∈ D4.atSlot L x w wd i name s) :
    q.2.wd = wd ∧ q.2.nm = name ∧ q.1.pos = i ∧ q.1.ch ≠ .stop ∧ FrameRow x q := by
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp h
  obtain ⟨v, hv, hrv⟩ := List.mem_flatMap.mp hr
  obtain ⟨u, hu, hvu⟩ := List.mem_flatMap.mp hv
  have hu' : u.pos = i ∧ Plain u ∧ u.alt = none ∧ u.ch ≠ .stop := by
    rcases List.mem_cons.mp hu with rfl | hu
    · exact ⟨rfl, ⟨rfl, rfl, rfl⟩, rfl, by intro h; cases h⟩
    · exact outputs_facts hu
  obtain ⟨tm, rh, qr, rfl⟩ := terms_form hrv
  have hv' : v.pos = i ∧ Plain v ∧ v.ch ≠ .stop ∧ (∀ k b, v.alt = some (k, b) → v.pos + k ≤ x.t) := by
    rcases alternatives_form hvu with rfl | ⟨k, b, hk, rfl⟩
    · refine ⟨hu'.1, hu'.2.1, hu'.2.2.2, ?_⟩
      intro k b hb
      rw [hu'.2.2.1] at hb
      cases hb
    · refine ⟨hu'.1, hu'.2.1, hu'.2.2.2, ?_⟩
      intro k' b' hb
      simp only [Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact hk
  refine ⟨rfl, rfl, hv'.1, hv'.2.2.1, annotate_row x _ _ _ hv'.2.1 rfl hv'.2.2.2⟩

theorem stopped_facts {L : Plan d} {x : Instc d} {w : Word d x.t} {ij : D2.Span} {q : D4.Inc d}
    (h : q ∈ D4.stopped L x w ij) :
    q.2.wd = ij.1 ∧ q.2.nm = none ∧ q.1.pos = ij.1 ∧ q.1.ch = .stop ∧ q.1.alt = none ∧
      FrameRow x q := by
  unfold D4.stopped at h
  dsimp only at h
  split at h
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp h
    obtain ⟨tm, rh, qr, rfl⟩ := terms_form hr
    refine ⟨rfl, rfl, rfl, rfl, rfl, annotate_row x _ _ _ ⟨rfl, rfl, rfl⟩ rfl ?_⟩
    intro k b hb
    cases hb
  · simp at h

theorem sideMenu_facts {L : Plan d} {x : Instc d} {w : Word d x.t} {h : Replay d x.t} {u : WWord d}
    {role : Role} {a : Side d} {q : D4.Inc d} (hq : q ∈ D4.sideMenu L x w h u role a) :
    q.2.wd = u.s ∧ q.2.nm = some ⟨u.hist, u.s, role, false⟩ ∧ q.1.pos = a.piv ∧
      q.1.ch ≠ .stop ∧ FrameRow x q := by
  unfold D4.sideMenu at hq
  split at hq
  · obtain ⟨l, _, hl⟩ := List.mem_flatMap.mp hq
    obtain ⟨h1, h2, h3, h4, h5⟩ := atSlot_facts hl
    exact ⟨h1, h2, h3, h4, h5⟩
  · simp at hq

theorem roleNo_lt (r : Role) : D4.roleNo r ≤ 3 := by cases r <;> decide

theorem roleField_le (q : D4.Inc d) : roleField q ≤ 3 := by
  unfold roleField
  cases h : q.2.nm with
  | none => simp
  | some n => exact roleNo_lt n.role

/-- The rows chosen at the terminal of a history (CA1V2_D4.lean:376). -/
structure BackFacts (x : Instc d) (h : Replay d x.t) (back : List (D4.Inc d)) : Prop where
  row : ∀ q ∈ back, q.1.ch ≠ .stop ∧ q.2.wd = D4.mark (D4.terminal h) ∧ FrameRow x q
  wall : D4.kind (D4.terminal h) = .wall → back = []
  free : D4.kind (D4.terminal h) ≠ .wall → back ≠ []
  pos : ∀ u, D4.terminal h = .wd u → u.StPos → ∀ q ∈ back, u.s ≤ q.1.pos ∧ q.1.pos ≤ u.e
  key : (back.map fun q => (q.1.pos, roleField q)).Nodup
  len : back.length ≤ 2
  emD : D4.kind (D4.terminal h) = .D → ∀ q ∈ back, q.2.em = []

theorem back_facts {L : Plan d} {x : Instc d} {w : Word d x.t} {h : Replay d x.t} {s : Fin d}
    {back : List (D4.Inc d)} (hb : back ∈ D4.terminalRows L x w h s) : BackFacts x h back := by
  unfold D4.terminalRows at hb
  split at hb
  · rename_i lo hi att ht
    rcases List.mem_singleton.mp hb with rfl
    refine ⟨by simp, fun _ => rfl, ?_, ?_, by simp, by simp, by simp⟩
    · intro hk
      exact absurd (by rw [ht]; rfl) hk
    · intro u hu
      rw [ht] at hu
      cases hu
  · rename_i u ht
    have hmk : D4.mark (D4.terminal h) = u.st.cdPiv.getD u.s := by rw [ht]; rfl
    have hkd : D4.kind (D4.terminal h) = kindOf u.st := by rw [ht]; rfl
    split at hb
    · rename_i i hst
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hb
      obtain ⟨h1, h2, h3, h4, h5⟩ := atSlot_facts hr
      refine ⟨?_, ?_, fun _ => by simp, ?_, by simp, by simp, ?_⟩
      · intro q hq
        rcases List.mem_singleton.mp hq with rfl
        refine ⟨h4, ?_, h5⟩
        rw [hmk, hst, h1]
        rfl
      · intro hk
        rw [hkd, hst] at hk
        cases hk
      · intro v hv hp q hq
        rw [ht] at hv
        cases hv
        rcases List.mem_singleton.mp hq with rfl
        unfold WWord.StPos at hp
        rw [hst] at hp
        rw [h3]
        exact hp
      · intro _ q hq
        rcases List.mem_singleton.mp hq with rfl
        exact h5.emNm h2
    · rename_i a hst
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hb
      obtain ⟨h1, h2, h3, h4, h5⟩ := sideMenu_facts hr
      refine ⟨?_, ?_, fun _ => by simp, ?_, by simp, by simp, ?_⟩
      · intro q hq
        rcases List.mem_singleton.mp hq with rfl
        refine ⟨h4, ?_, h5⟩
        rw [hmk, hst, h1]
        rfl
      · intro hk
        rw [hkd, hst] at hk
        cases hk
      · intro v hv hp q hq
        rw [ht] at hv
        cases hv
        rcases List.mem_singleton.mp hq with rfl
        unfold WWord.StPos at hp
        rw [hst] at hp
        rw [h3]
        exact hp
      · intro hk
        rw [hkd, hst] at hk
        cases hk
    · rename_i a b hst
      obtain ⟨r, hr, hm⟩ := List.mem_flatMap.mp hb
      obtain ⟨q', hq', he⟩ := List.mem_filterMap.mp hm
      split at he
      · cases he
        obtain ⟨h1, h2, h3, h4, h5⟩ := sideMenu_facts hr
        obtain ⟨g1, g2, g3, g4, g5⟩ := sideMenu_facts hq'
        refine ⟨?_, ?_, fun _ => by simp, ?_, ?_, by simp, ?_⟩
        · intro q hq
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl
          · refine ⟨h4, ?_, h5⟩
            rw [hmk, hst, h1]
            rfl
          · refine ⟨g4, ?_, g5⟩
            rw [hmk, hst, g1]
            rfl
        · intro hk
          rw [hkd, hst] at hk
          cases hk
        · intro v hv hp q hq
          rw [ht] at hv
          cases hv
          unfold WWord.StPos at hp
          rw [hst] at hp
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl
          · rw [h3]
            exact ⟨hp.2.1, hp.2.2.1⟩
          · rw [g3]
            exact ⟨hp.2.2.2.1, hp.2.2.2.2⟩
        · have hr1 : roleField r = 1 := by simp [roleField, h2, D4.roleNo]
          have hr2 : roleField q' = 2 := by simp [roleField, g2, D4.roleNo]
          simp [hr1, hr2]
        · intro hk
          rw [hkd, hst] at hk
          cases hk
      · contradiction
    · simp at hb

/-! ## Frames -/

theorem rows_project (I : IRec d) (qs : List (D4.Inc d)) : D4.rows (D4.project I qs) = qs := by
  change (qs.map Prod.fst).zip (qs.map Prod.snd) = qs
  induction qs with
  | nil => rfl
  | cons q qs ih => rw [List.map_cons, List.map_cons, List.zip_cons_cons, ih]

/-- The shape of a frame (CA1V2_D4.lean:420). -/
theorem frame_shape {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t} {h : Replay d x.t}
    {F : D4.Frame d x.t} (hF : F ∈ D4.frames L p x w h) :
    F.hist = h ∧ ∃ s ∈ D4.slots h, ∃ front ∈ D4.product (D4.stopMenus L x w (D4.skeleton p.R h s)),
      ∃ back ∈ D4.terminalRows L x w h s, F.recd = D4.project (D4.skeleton p.R h s) (front ++ back) := by
  obtain ⟨s, hs, hF⟩ := List.mem_flatMap.mp hF
  obtain ⟨front, hfront, hF⟩ := List.mem_flatMap.mp hF
  obtain ⟨back, hback, rfl⟩ := List.mem_map.mp hF
  exact ⟨rfl, s, hs, front, hfront, back, hback, rfl⟩

theorem front_facts {L : Plan d} {x : Instc d} {w : Word d x.t} {I : IRec d}
    {front : List (D4.Inc d)} (hf : front ∈ D4.product (D4.stopMenus L x w I)) :
    List.Forall₂ (fun i q => q.2.wd = i ∧ q.2.nm = none ∧ q.1.pos = i ∧ q.1.ch = .stop ∧
      q.1.alt = none ∧ FrameRow x q) I.strPiv front := by
  unfold D4.stopMenus at hf
  have h2 := product_map_iff.mp hf
  have h3 : List.Forall₂ (fun ij q => q ∈ D4.stopped L x w ij)
      (I.strPiv.zip (I.strPiv.tail ++ [I.tmark])) front := h2
  have hlen : (I.strPiv.zip (I.strPiv.tail ++ [I.tmark])).map Prod.fst = I.strPiv := by
    rw [List.map_fst_zip]
    simp only [List.length_append, List.length_tail, List.length_singleton]
    omega
  rw [← hlen]
  rw [List.forall₂_map_left_iff]
  exact forall₂_imp h3 fun ij _ q _ hq => stopped_facts hq

/-- The rows of a frame: all unwired, labelled and windowed (CA1V2_D4.lean:420). -/
theorem frame_row {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t} {h : Replay d x.t}
    {F : D4.Frame d x.t} (hF : F ∈ D4.frames L p x w h) {q : D4.Inc d} (hq : q ∈ D4.rows F.recd) :
    FrameRow x q := by
  obtain ⟨_, s, _, front, hfront, back, hback, he⟩ := frame_shape hF
  rw [he, rows_project] at hq
  rcases List.mem_append.mp hq with hq | hq
  · obtain ⟨i, _, hi⟩ := forall₂_mem (front_facts hfront) hq
    exact hi.2.2.2.2.2
  · exact ((back_facts hback).row q hq).2.2

theorem frame_len {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t} {h : Replay d x.t}
    {F : D4.Frame d x.t} (hF : F ∈ D4.frames L p x w h) :
    F.recd.rx.length = F.recd.base.rows.length := by
  obtain ⟨_, s, _, front, _, back, _, he⟩ := frame_shape hF
  rw [he]
  simp [D4.project]

theorem frame_aux {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t} {h : Replay d x.t}
    {F : D4.Frame d x.t} (hF : F ∈ D4.frames L p x w h) :
    F.recd.base.aux = (F.recd.base.rows.map D4.auxGrade).sum := by
  obtain ⟨_, s, _, front, _, back, _, he⟩ := frame_shape hF
  rw [he]
  rfl

/-! ## Wiring -/

theorem plain_core {r : RowD} (h1 : r.tgt = none) (h2 : r.decl = none) (h3 : r.wit = none) :
    ({r with tgt := none, decl := none, wit := none} : RowD) = r := by
  cases r
  simp_all

theorem plainX_core {u : RowX d} (h1 : u.out = OutK.none) (h2 : u.rcv = none) :
    ({u with out := OutK.none, rcv := none} : RowX d) = u := by
  cases u
  simp_all

theorem frameRow_unwired {x : Instc d} {q : D4.Inc d} (h : FrameRow x q) :
    P7.reducedInc q = q := by
  have h1 : D4.eraseRow q.1 = q.1 := by
    unfold D4.eraseRow
    split
    · exact plain_core h.tgt h.decl h.wit
    · rfl
  have h2 : D4.eraseOut q.2 = q.2 := by
    unfold D4.eraseOut
    rw [h.out]
  show (D4.eraseRow q.1, D4.eraseOut q.2) = q
  rw [h1, h2]

theorem eraseOut_arrow (u : RowX d) (o : OutK) (r : Option ℕ)
    (ho : o = OutK.wall ∨ (∃ s, o = OutK.dset s) ∨ (∃ s, o = OutK.dstr s)) :
    D4.eraseOut ({u with out := o, rcv := r} : RowX d) = {u with out := OutK.none, rcv := none} := by
  rcases ho with rfl | ⟨s, rfl⟩ | ⟨s, rfl⟩ <;> rfl

theorem landOut_cases {V : Type} (D : D4.Declaration V) :
    let o := if D.wall then OutK.wall else if D.str then OutK.dstr D.owner else OutK.dset D.owner
    o = OutK.wall ∨ (∃ s, o = OutK.dset s) ∨ (∃ s, o = OutK.dstr s) := by
  intro o
  by_cases hw : D.wall = true <;> by_cases hs : D.str = true <;> simp [o, hw, hs]

theorem reduced_landInc {x : Instc d} {w : Word d x.t} {q : D4.Inc d} {a : Key x.V}
    {D : D4.Declaration x.V} {f : D4.Face x.V} {n : ℕ} (hd : D4.demand q.1 = true)
    (h : FrameRow x q) : P7.reducedInc (landInc x w q a D f n) = q := by
  have h1 : D4.eraseRow (landInc x w q a D f n).1 = q.1 := by
    unfold D4.eraseRow
    rw [if_pos (show D4.demand (landInc x w q a D f n).1 = true from hd)]
    exact plain_core h.tgt h.decl h.wit
  have h2 : D4.eraseOut (landInc x w q a D f n).2 = q.2 := by
    rw [← plainX_core h.out h.rcv]
    exact eraseOut_arrow q.2 _ f.carrier (landOut_cases D)
  show (D4.eraseRow _, D4.eraseOut _) = q
  rw [h1, h2]

theorem matched_reduced {q y q' : D4.Inc d} (hc : q.1.ch = .mat)
    (h : D4.matchInput q y = some q') : P7.reducedInc q' = q' := by
  obtain ⟨o, e, o', _, _, _, rfl⟩ := matchInput_eq h
  have hd : D4.demand ({q.1 with tgt := some y.2.wd} : RowD) = false := by
    simp [D4.demand, hc]
  simp only [P7.reducedInc, D4.eraseRow, hd]
  rfl

/-- A wired row of a frame row, against the pre-wired menu (CA1V2_D4.lean:579, P7K_I). -/
theorem arrows_erase {x : Instc d} {w : Word d x.t} {ds : List (D4.Declaration x.V)}
    {rs : List (D4.Inc d)} {q q' : D4.Inc d} (hq : FrameRow x q) (h : q' ∈ D4.arrows x w ds rs q) :
    P7.reducedInc q' ∈ arrowsPre rs q ∧ (q'.1.ch = .mat → P7.reducedInc q' = q') := by
  unfold D4.arrows at h
  split at h
  · rename_i hc
    obtain ⟨y, hy, hm⟩ := List.mem_filterMap.mp h
    have hr := matched_reduced hc hm
    refine ⟨?_, fun _ => hr⟩
    rw [hr]
    unfold arrowsPre
    rw [if_pos hc]
    exact List.mem_filterMap.mpr ⟨y, hy, hm⟩
  · rename_i hc
    split at h
    · rename_i hd
      split at h
      · obtain ⟨D, _, hl⟩ := List.mem_filterMap.mp h
        obtain ⟨_, f, n, _, rfl⟩ := land_eq hl
        refine ⟨?_, fun hm => absurd hm hc⟩
        rw [reduced_landInc hd hq]
        unfold arrowsPre
        rw [if_neg hc]
        exact List.mem_singleton_self _
      · simp at h
    · rw [List.mem_singleton.mp h]
      refine ⟨?_, fun hm => absurd hm hc⟩
      rw [frameRow_unwired hq]
      unfold arrowsPre
      rw [if_neg hc]
      exact List.mem_singleton_self _

theorem recSame_project_frame {I : IRec2 d} {B : IRec d} {rs qs : List (D4.Inc d)}
    (hI : I = D4.project B rs) (h : List.Forall₂ Same (D4.rows I) qs) :
    RecSame (D4.project I.base qs) I := by
  subst hI
  rw [rows_project] at h
  have hr : qs.map (fun q => coreRow q.1) = rs.map (fun q => coreRow q.1) :=
    forall₂_map_eq (fun a b hab => hab.1) h
  have hx : qs.map (fun q => coreX q.2) = rs.map (fun q => coreX q.2) :=
    forall₂_map_eq (fun a b hab => hab.2) h
  have ha : qs.map (fun q => D4.auxGrade q.1) = rs.map (fun q => D4.auxGrade q.1) :=
    forall₂_map_eq (fun a b hab => hab.row D4.auxGrade (fun _ => rfl)) h
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · change ((qs.map Prod.fst).map D4.auxGrade).sum = ((rs.map Prod.fst).map D4.auxGrade).sum
    rw [List.map_map, List.map_map]
    exact congrArg List.sum ha
  · change (qs.map Prod.fst).map coreRow = (rs.map Prod.fst).map coreRow
    rw [List.map_map, List.map_map]
    exact hr
  · change (qs.map Prod.snd).map coreX = (rs.map Prod.snd).map coreX
    rw [List.map_map, List.map_map]
    exact hx

theorem eraseRec_project (B : IRec d) (qs : List (D4.Inc d)) :
    eraseRec (D4.project B qs) = D4.project B (qs.map P7.reducedInc) := by
  have h1 : (qs.map Prod.fst).map D4.eraseRow = (qs.map P7.reducedInc).map Prod.fst := by
    simp [List.map_map, P7.reducedInc, Function.comp_def]
  have h2 : (qs.map Prod.snd).map D4.eraseOut = (qs.map P7.reducedInc).map Prod.snd := by
    simp [List.map_map, P7.reducedInc, Function.comp_def]
  have h3 : ((qs.map Prod.fst).map D4.auxGrade).sum =
      (((qs.map P7.reducedInc).map Prod.fst).map D4.auxGrade).sum := by
    rw [← h1]
    congr 1
    symm
    rw [List.map_map]
    refine List.map_congr_left fun r _ => ?_
    show D4.auxGrade (D4.eraseRow r) = D4.auxGrade r
    unfold D4.eraseRow
    split <;> rfl
  let B1 : IRec d := {B with rows := (qs.map Prod.fst).map D4.eraseRow, aux := ((qs.map Prod.fst).map D4.auxGrade).sum}
  let B2 : IRec d := {B with rows := (qs.map P7.reducedInc).map Prod.fst, aux := (((qs.map P7.reducedInc).map Prod.fst).map D4.auxGrade).sum}
  have hB : B1 = B2 := by
    simp only [B1, B2]
    rw [h1, h3]
  change (⟨B1, (qs.map Prod.snd).map D4.eraseOut⟩ : IRec2 d) = ⟨B2, (qs.map P7.reducedInc).map Prod.snd⟩
  rw [hB, h2]

variable {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}

/-- An erased wiring of a frame is a pre-wiring with the same matrix rows. -/
theorem wire_erase {ds : List (D4.Declaration x.V)} {rs : List (D4.Inc d)} {h : Replay d x.t}
    {F G : D4.Frame d x.t} (hF : F ∈ D4.frames L p x w h) (hG : G ∈ D4.wire x w ds rs F) :
    eraseF G ∈ wirePre x rs F ∧ RecSame G.recd F.recd ∧ G.hist = F.hist ∧
      (∀ q ∈ D4.rows G.recd, q.1.ch = .mat → P7.reducedInc q = q) := by
  obtain ⟨qs, hqs, rfl⟩ := List.mem_map.mp hG
  have h2 := product_map_iff.mp hqs
  have hrow : ∀ q ∈ D4.rows F.recd, FrameRow x q := fun q hq => frame_row hF hq
  obtain ⟨_, s, _, front, _, back, _, he⟩ := frame_shape hF
  have hsame : List.Forall₂ Same (D4.rows F.recd) qs :=
    forall₂_imp h2 fun q _ q' _ hq' => arrows_same hq'
  refine ⟨?_, recSame_project_frame he hsame, rfl, ?_⟩
  · change ({F with recd := eraseRec (D4.project F.recd.base qs)} : D4.Frame d x.t) ∈ wirePre x rs F
    rw [eraseRec_project]
    unfold wirePre
    refine List.mem_map.mpr ⟨qs.map P7.reducedInc, ?_, rfl⟩
    rw [product_map_iff, forall₂_map_right]
    exact forall₂_imp h2 fun q hq q' _ hq' => (arrows_erase (hrow q hq) hq').1
  · intro q hq hc
    change q ∈ D4.rows (D4.project F.recd.base qs) at hq
    rw [rows_project] at hq
    obtain ⟨q0, hq0, hq'⟩ := forall₂_mem h2 hq
    exact (arrows_erase (hrow q0 hq0) hq').2 hc

theorem matrix_erase (wired : List (D4.Frame d x.t))
    (hm : ∀ G ∈ wired, ∀ q ∈ D4.rows G.recd, q.1.ch = .mat → P7.reducedInc q = q) :
    D4.matrix (wired.map eraseF) = D4.matrix wired := by
  unfold D4.matrix
  have hr : (wired.map eraseF).flatMap (fun F => D4.rows F.recd) =
      (wired.flatMap fun F => D4.rows F.recd).map P7.reducedInc := by
    rw [List.flatMap_map, List.map_flatMap]
    exact List.flatMap_congr fun G _ => rows_erase G.recd
  rw [hr, List.filter_map]
  have hc : ((fun q : D4.Inc d => q.1.ch == RowCh.mat) ∘ P7.reducedInc) = fun q => q.1.ch == RowCh.mat := by
    funext q
    simp only [Function.comp, (same_reduced q).ch]
  rw [hc]
  conv_rhs => rw [← List.map_id (List.filter _ _)]
  refine List.map_congr_left fun q hq => ?_
  obtain ⟨hq, hb⟩ := List.mem_filter.mp hq
  obtain ⟨G, hG, hq⟩ := List.mem_flatMap.mp hq
  exact hm G hG q hq (by simpa using hb)

end CritFPTAS.CA1V2J.P7K.S3w
