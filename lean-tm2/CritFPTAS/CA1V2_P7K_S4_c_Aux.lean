import CritFPTAS.CA1V2_P7K_S4_c_Rows

/-!
# CA-1 v2, P7K, Step 4 (piece 4c, auxiliary half). No other row reads the phase of an
uncovered auxiliary demand

The phases `ρ_q` are read only by `D8.output` (CA1V2_D8.lean:213–225): an auxiliary row reads its
output dart `undart (r.phase)`, a matrix row its output dart `undart (r.matIO.1)` (`ReadsPhase`).
Every other part of the row (spins, redraw, statuses, cube, collision weights) is unchanged by
`phaseTo` (`rowValue_phaseTo`).

A row of another part that read the phase at `qd` would carry the face `{phase qd}` in the
terminal declaration of its part (`D4.rowFaces`, CA1V2_D4.lean:467), so the uncovered demand
would land there (the marks differ, `tmark_inj`). The other row of an `O` pair is excluded by
`D4.pairOK` (equal phase demands have equal tags; a matrix output at `qd` has its site equal or
adjacent to the demand's site, cover.md:28). The demand entry occurs once (`demand_index`).
Hence the auxiliary half of `LocalityRows` (`localityRows_aux`; projection.md:176: "Each auxiliary
output has a centered input `ρ_q − 1` with coefficient omitting the phase").
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P7K.S4c
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words
open ConcreteC (vEnc vDec)
open P7K.S4 (rowValue phaseTo Uncov decls PreOf)

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {d m : ℕ}

/-- A row reads the phase at `qd` (CA1V2_D8.lean:213–225). -/
def ReadsPhase (x : Instc d) (r : RowD) (qd : D8.Dart x) : Prop :=
  (r.ch = .aux ∧ D4.undart x (r.phase.getD 0) = qd) ∨
    (r.ch = .mat ∧ D4.undart x (r.matIO.getD (0, 0)).1 = qd)

section Invariance
variable (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)

theorem observed_phaseTo (qd : D8.Dart x) (a : ℝ) (η : Ω L p x) :
    D6.observed x L p (phaseTo L p x qd a η).1 = D6.observed x L p η.1 := rfl

theorem status_phaseTo (qd : D8.Dart x) (a : ℝ) (η : Ω L p x) (i : D6.Index d x.t) :
    D8.status L p x w (phaseTo L p x qd a η) i = D8.status L p x w η i := rfl

theorem first_phaseTo (qd : D8.Dart x) (a : ℝ) (η : Ω L p x) :
    D8.first L p x w (phaseTo L p x qd a η) = D8.first L p x w η := rfl

theorem vacancy_phaseTo (qd : D8.Dart x) (a : ℝ) (η : Ω L p x) :
    D8.vacancy L p x w (phaseTo L p x qd a η) = D8.vacancy L p x w η := rfl

theorem phase_phaseTo_ne (qd : D8.Dart x) (a : ℝ) (η : Ω L p x) {q : D8.Dart x} (hq : q ≠ qd) :
    D8.phase L p x (phaseTo L p x qd a η) q = D8.phase L p x η q := by
  simp only [D8.phase, phaseTo, SC.KID.withPhase, Hid2.phases, Function.update_of_ne hq]

theorem output_phaseTo (qd : D8.Dart x) (a : ℝ) (η : Ω L p x) {r : RowD}
    (hr : ¬ ReadsPhase x r qd) (D : D8.SlotD x.V d) (pins : D8.Mask d)
    (z : SC.Proj.Pos (d - 1)) (pm : D8.Dart x → Bool) (R : (D8.Dart x → Bool) → ℂ) :
    D8.output L p x (phaseTo L p x qd a η) r D pins z pm R = D8.output L p x η r D pins z pm R := by
  unfold D8.output
  cases hc : r.ch with
  | fore => rfl
  | stop => rfl
  | phys => rfl
  | aux =>
    have hne : D4.undart x (r.phase.getD 0) ≠ qd := fun h => hr (.inl ⟨hc, h⟩)
    simp only [phase_phaseTo_ne L p x qd a η hne]
    rfl
  | mat =>
    have hne : D4.undart x (r.matIO.getD (0, 0)).1 ≠ qd := fun h => hr (.inr ⟨hc, h⟩)
    generalize r.matIO.getD (0, 0) = io at hne ⊢
    obtain ⟨o, i⟩ := io
    simp only [phase_phaseTo_ne L p x qd a η hne]
    rfl

theorem atDepth_phaseTo (qd : D8.Dart x) (a : ℝ) (η : Ω L p x) {r : RowD}
    (hr : ¬ ReadsPhase x r qd) (I : IRec2 d) (i : D6.Index d x.t) (n : ℕ) (s : D8.Deform d) :
    D8.atDepth L p x w (phaseTo L p x qd a η) I r i n s = D8.atDepth L p x w η I r i n s := by
  unfold D8.atDepth
  cases hc : r.ch with
  | fore => rfl
  | stop => rfl
  | phys | aux | mat =>
    simp only [observed_phaseTo, status_phaseTo]
    refine Finset.sum_congr rfl fun z _ => ?_
    split_ifs
    · refine congrArg (D8.endpoint x w r) ?_
      funext g
      exact output_phaseTo L p x qd a η hr _ _ _ _ _
    · rfl

theorem before_phaseTo (qd : D8.Dart x) (a : ℝ) (η : Ω L p x) {r : RowD}
    (hr : ¬ ReadsPhase x r qd) (I : IRec2 d) (i : D6.Index d x.t) :
    D8.before L p x w (phaseTo L p x qd a η) I r i = D8.before L p x w η I r i := by
  have hA : ∀ n, D8.atDepth L p x w (phaseTo L p x qd a η) I r i n none =
      D8.atDepth L p x w η I r i n none := fun n => atDepth_phaseTo L p x w qd a η hr I i n none
  unfold D8.before
  simp only [hA, observed_phaseTo, first_phaseTo, vacancy_phaseTo]

theorem meanChange_phaseTo (qd : D8.Dart x) (a : ℝ) (η : Ω L p x) (b : D8.Request x)
    (hr : ¬ ReadsPhase x b.inc.1 qd) (D : D8.Labels x) (v : ℂ) :
    P7.meanChange L p x (phaseTo L p x qd a η) b D v = P7.meanChange L p x η b D v := by
  unfold P7.meanChange D8.change
  simp only [atDepth_phaseTo L p x b.path qd a η hr]

theorem lawRow_phaseTo (qd : D8.Dart x) (a : ℝ) (η : Ω L p x) (I : IRec2 d) (i : D6.Index d x.t)
    {q : D4.Inc d} (hr : ¬ ReadsPhase x q.1 qd) (D : D8.Labels x) (v : ℂ) :
    P7.lawRow L p x w (phaseTo L p x qd a η) I i q D v = P7.lawRow L p x w η I i q D v := by
  change (if q.1.term = .z4 then
      (if q.1.rho = D6.cap x w L (D6.actual x w L (D6.observed x L p η.1).status) i then
        P7.meanChange L p x (phaseTo L p x qd a η) ⟨w, I, q, i⟩ D v else 0)
      else D8.before L p x w (phaseTo L p x qd a η) I q.1 i) =
    (if q.1.term = .z4 then
      (if q.1.rho = D6.cap x w L (D6.actual x w L (D6.observed x L p η.1).status) i then
        P7.meanChange L p x η ⟨w, I, q, i⟩ D v else 0)
      else D8.before L p x w η I q.1 i)
  rw [meanChange_phaseTo L p x qd a η ⟨w, I, q, i⟩ hr, before_phaseTo L p x w qd a η hr I i]

theorem rowValue_phaseTo (qd : D8.Dart x) (a : ℝ) (η : Ω L p x) (e : List (Part d x.t))
    (I : IRec2 d) {q : D4.Inc d} (hr : ¬ ReadsPhase x q.1 qd) :
    rowValue L p x w e (I, q) (phaseTo L p x qd a η) = rowValue L p x w e (I, q) η := by
  unfold rowValue P7.averagedRow
  split
  · rfl
  · rename_i i _
    exact congrArg (D8.multiplier x w q * ·) (lawRow_phaseTo L p x w qd a η I i hr _ 1)

end Invariance

/-! ## Faces and landings -/

section Faces
variable {L : Plan d} {x : Instc d} {w : Word d x.t}

theorem phase_inj {e e' : D8.Dart x} (h : D4.phase e = D4.phase e') : e = e' := by
  simp only [D4.phase, Prod.mk.injEq, List.cons.injEq, and_true] at h
  exact Prod.ext h.1 (S2w.vEnc_inj x h.2)

/-- A row reading the phase at `qd` declares the face `{phase qd}` (CA1V2_D4.lean:467). -/
theorem readsPhase_face {q : D4.Inc d} {qd : D8.Dart x} (hr : ReadsPhase x q.1 qd)
    (ho : OutData x q.1) : ∃ f ∈ D4.rowFaces L x w q, D4.phase qd ∈ f.tags := by
  rcases hr with ⟨hc, hq⟩ | ⟨hc, hq⟩
  · obtain ⟨z, e, -, -, hph, -⟩ := ho.aux hc
    rw [hph, Option.getD_some, S2w.undart_dart] at hq
    subst hq
    refine ⟨⟨{D4.phase e}, q.1.pos, false, false, some q.2.rid,
      q.1.legs.head?.getD [vEnc (SCB25.bareVtx x.P w q.1.pos)]⟩, ?_, Finset.mem_singleton_self _⟩
    unfold D4.rowFaces
    simp only [hc]
    refine List.mem_append_right _ ?_
    simp [D4.tagOf, hc, hph, S2w.undart_dart]
  · obtain ⟨z, e, e', -, -, hm⟩ := ho.mat hc
    rw [hm, Option.getD_some, S2w.undart_dart] at hq
    subst hq
    refine ⟨⟨{D4.phase e}, q.1.pos, false, false, some q.2.rid,
      q.1.legs.head?.getD [vEnc (SCB25.bareVtx x.P w q.1.pos)]⟩, ?_, Finset.mem_singleton_self _⟩
    unfold D4.rowFaces
    simp only [hc]
    refine List.mem_append_right _ ?_
    simp [hm, S2w.undart_dart]

/-- A landing exists when the guard passes and some face contains the tag. -/
theorem land_ne_none {q : D4.Inc d} {a : Key x.V} {D : D4.Declaration x.V}
    (hg : q.2.wd ≠ D.owner ∨ D.str = true) (hf : ∃ f ∈ D.faces, a ∈ f.tags) :
    D4.land x w q a D ≠ none := by
  obtain ⟨f, hf, ha⟩ := hf
  have hfind : (D.faces.zipIdx.find? fun z => decide (a ∈ z.1.tags)).isSome := by
    obtain ⟨n, hn⟩ : ∃ n, (f, n) ∈ D.faces.zipIdx := by
      obtain ⟨n, hn, hfn⟩ := List.mem_iff_getElem.mp hf
      exact ⟨n, List.mem_iff_getElem.mpr ⟨n, by simpa using hn, by simp [hfn]⟩⟩
    exact List.find?_isSome.mpr ⟨(f, n), hn, by simpa using ha⟩
  obtain ⟨⟨f', n'⟩, hfn'⟩ := Option.isSome_iff_exists.mp hfind
  rw [S3w.land_some hg hfn']
  simp

/-- The terminal declaration of a free part (CA1V2_D4.lean:524). -/
theorem term_decl_mem {h : Replay d x.t} {u : WWord d} (ht : D4.terminal h = .wd u) (I : IRec2 d) :
    ∃ D ∈ D4.declarations L x w h I, D.owner = I.base.tmark ∧ D.str = false ∧
      D.faces = D4.terminalFaces L x w I := by
  refine ⟨⟨I.base.tmark, Nat.pair I.base.tmark 1, decide (I.base.tkind = .wall), false,
    [1, u.s, u.e], D4.terminalFaces L x w I, (I.base.rows.filterMap (D4.tagOf x)).toFinset⟩,
    ?_, rfl, rfl, rfl⟩
  unfold D4.declarations
  simp only [ht]
  exact List.mem_append_right _ (List.mem_singleton_self _)

theorem face_terminal {I : IRec2 d} {q : D4.Inc d} (hq : q ∈ D4.rows I) {f : D4.Face x.V}
    (hf : f ∈ D4.rowFaces L x w q) : f ∈ D4.terminalFaces L x w I := by
  unfold D4.terminalFaces
  exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨q, hq, hf⟩)

theorem decl_mem_decls {e : List (Part d x.t)} {J : Part d x.t} (hJ : J ∈ e)
    {D : D4.Declaration x.V} (hD : D ∈ D4.declarations L x w J.hist J.recd) : D ∈ decls L x w e :=
  List.mem_flatMap.mpr ⟨J, hJ, hD⟩

end Faces

/-! ## The other rows -/

section Other
variable (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)

theorem incTags_sep {z z' : x.V} {e : D8.Dart x} (h : e ∈ SC.Cover.incTags x.P.GS z)
    (h' : e ∈ SC.Cover.incTags x.P.GS z') : z = z' ∨ x.P.GS.Adj z z' := by
  have h1 := (mem_filter.mp h).2
  have h2 := (mem_filter.mp h').2
  rcases h1.2 with h1' | h1' <;> rcases h2.2 with h2' | h2'
  · exact .inl (h1'.symm.trans h2')
  · right; rw [← h1', ← h2']; exact h1.1
  · right; rw [← h1', ← h2']; exact h1.1.symm
  · exact .inl (h1'.symm.trans h2')

/-- Inside an `O` pair the partner of an auxiliary demand at `qd` does not read `qd`. -/
theorem pair_not_reads {a b : Side d} {r1 r2 : D4.Inc d} (hpair : D4.pairOK x a b r1.1 r2.1)
    (ho1 : OutData x r1.1) (ho2 : OutData x r2.1) {qd : D8.Dart x}
    (h1 : r1.1.ch = .aux ∧ D4.tagOf x r1.1 = some (D4.phase qd))
    (h2 : ReadsPhase x r2.1 qd) : False := by
  obtain ⟨z, e, he, hs, hph, htg⟩ := ho1.aux h1.1
  have hq : e = qd := by
    have := h1.2
    simp only [D4.tagOf, h1.1, hph, Option.map_some, Option.some.injEq, S2w.undart_dart] at this
    exact phase_inj this
  subst hq
  rcases h2 with ⟨hc, hq⟩ | ⟨hc, hq⟩
  · obtain ⟨z', e', -, -, hph', htg'⟩ := ho2.aux hc
    rw [hph', Option.getD_some, S2w.undart_dart] at hq
    subst hq
    exact hpair.2.1 (by simp [D4.demand, h1.1]) (by simp [D4.demand, hc]) (htg.trans htg'.symm)
  · obtain ⟨z', e', e'', he', hs', hm⟩ := ho2.mat hc
    rw [hm, Option.getD_some, S2w.undart_dart] at hq
    subst hq
    have hsep := hpair.2.2 (vEnc z) (by rw [hs]; rfl) (vEnc z') (by rw [hs']; rfl)
    rw [ConcreteC.vDec_vEnc, ConcreteC.vDec_vEnc] at hsep
    rcases incTags_sep x he he' with heq | hadj
    · exact hsep.1 (congrArg vEnc heq)
    · exact hsep.2 hadj

/-- The symmetric case: the demand is the second row of the pair. -/
theorem pair_not_reads' {a b : Side d} {r1 r2 : D4.Inc d} (hpair : D4.pairOK x a b r1.1 r2.1)
    (ho1 : OutData x r1.1) (ho2 : OutData x r2.1) {qd : D8.Dart x}
    (h2 : r2.1.ch = .aux ∧ D4.tagOf x r2.1 = some (D4.phase qd))
    (h1 : ReadsPhase x r1.1 qd) : False := by
  obtain ⟨z, e, he, hs, hph, htg⟩ := ho2.aux h2.1
  have hq : e = qd := by
    have := h2.2
    simp only [D4.tagOf, h2.1, hph, Option.map_some, Option.some.injEq, S2w.undart_dart] at this
    exact phase_inj this
  subst hq
  rcases h1 with ⟨hc, hq⟩ | ⟨hc, hq⟩
  · obtain ⟨z', e', -, -, hph', htg'⟩ := ho1.aux hc
    rw [hph', Option.getD_some, S2w.undart_dart] at hq
    subst hq
    exact hpair.2.1 (by simp [D4.demand, hc]) (by simp [D4.demand, h2.1]) (htg'.trans htg.symm)
  · obtain ⟨z', e', e'', he', hs', hm⟩ := ho1.mat hc
    rw [hm, Option.getD_some, S2w.undart_dart] at hq
    subst hq
    have hsep := hpair.2.2 (vEnc z') (by rw [hs']; rfl) (vEnc z) (by rw [hs]; rfl)
    rw [ConcreteC.vDec_vEnc, ConcreteC.vDec_vEnc] at hsep
    rcases incTags_sep x he' he with heq | hadj
    · exact hsep.1 (congrArg vEnc heq)
    · exact hsep.2 hadj

theorem aux_ch {q : D4.Inc d} {qd : D8.Dart x} (htag : D4.tagOf x q.1 = some (D4.phase qd)) :
    q.1.ch = .aux := by
  unfold D4.tagOf at htag
  split at htag
  · obtain ⟨n, -, hn⟩ := Option.map_eq_some_iff.mp htag
    simp [D4.phase, D4.physical] at hn
  · assumption
  · cases htag

/-- **No other row reads the phase of an uncovered auxiliary demand.** -/
theorem aux_other {hs : List (Replay d x.t)} {e : List (Part d x.t)}
    (he : e ∈ decoratePre L p x w hs) (hnd : (e.map fun J => J.recd.base.tmark).Nodup)
    {I : Part d x.t} {q : D4.Inc d} {qd : D8.Dart x} (hU : Uncov L x w e I q (D4.phase qd))
    {J : Part d x.t} (hJ : J ∈ e) {q' : D4.Inc d} (hq' : q' ∈ D4.rows J.recd)
    (hne : (J.recd, q') ≠ (I.recd, q)) : ¬ ReadsPhase x q'.1 qd := by
  classical
  intro hrd
  obtain ⟨hI, hq, hdq, htag, hland⟩ := hU
  have hch : q.1.ch = .aux := aux_ch x htag
  -- the frame of `J`
  obtain ⟨hJ0, -, FJ, hFJ, rsJ, msJ, qsJ, hqsJ, rfl⟩ := part_frame L p x w he hJ
  rw [rows_emit_project] at hq'
  obtain ⟨sJ, frJ, hfrJ, bkJ, hbkJ, hrowsJ, hhJ, -⟩ := frame_rows hFJ
  have h2J := product_forall₂ hqsJ
  obtain ⟨q0', hq0', hsame'⟩ := S3w.forall₂_mem h2J hq'
  rw [hrowsJ] at hq0'
  have hnot_front : q0' ∉ frJ := fun hm => by
    have hst := front_stop hfrJ hm
    have hc' : q'.1.ch = .stop := (wired_same hsame').ch.trans hst
    rcases hrd with ⟨hc, -⟩ | ⟨hc, -⟩ <;> rw [hc'] at hc <;> cases hc
  have hb' : q0' ∈ bkJ := (List.mem_append.mp hq0').resolve_left hnot_front
  have ho' : OutData x q'.1 := outData_of_same (wired_same hsame') (back_out hbkJ hb')
  -- the frame of `I`
  obtain ⟨hI0, -, FI, hFI, rsI, msI, qsI, hqsI, hIeq⟩ := part_frame L p x w he hI
  have hqI : q ∈ qsI := by rw [hIeq, rows_emit_project] at hq; exact hq
  obtain ⟨sI, frI, hfrI, bkI, hbkI, hrowsI, hhI, -⟩ := frame_rows hFI
  have h2I := product_forall₂ hqsI
  obtain ⟨q0, hq0, hsame⟩ := S3w.forall₂_mem h2I hqI
  have hq0q : q = q0 := wired_eq_of_ne_mat hsame (by
    rw [← (wired_same hsame).ch, hch]; intro h; cases h)
  subst hq0q
  rw [hrowsI] at hq0
  have hqb : q ∈ bkI := (List.mem_append.mp hq0).resolve_left fun hm => by
    have := front_stop hfrI hm
    rw [hch] at this; cases this
  have hwdq : q.2.wd = I.recd.base.tmark := by
    rw [back_wd hbkI hqb, hIeq, ← hhI]
    exact ((S3w.frame_gen hFI).mark).symm
  by_cases hJI : (D4.emit L x w msJ { FJ with recd := D4.project FJ.recd.base qsJ }) = I
  · -- the same part: the partner of an `O` pair
    have hFJI : D4.rows (D4.emit L x w msJ { FJ with recd := D4.project FJ.recd.base qsJ }).recd =
        D4.rows I.recd := by rw [hJI]
    rw [rows_emit_project, hIeq, rows_emit_project] at hFJI
    have hqne : q' ≠ q := fun h => hne (by rw [hJI, h])
    -- `q'` is a wiring of a terminal row of `I`'s frame
    rw [hFJI] at hq'
    obtain ⟨q1, hq1, hsame1⟩ := S3w.forall₂_mem h2I hq'
    rw [hrowsI] at hq1
    have hq1b : q1 ∈ bkI := (List.mem_append.mp hq1).resolve_left fun hm => by
      have hst := front_stop hfrI hm
      have hc' : q'.1.ch = .stop := (wired_same hsame1).ch.trans hst
      rcases hrd with ⟨hc, -⟩ | ⟨hc, -⟩ <;> rw [hc'] at hc <;> cases hc
    have ho1 : OutData x q1.1 := back_out hbkI hq1b
    have hrd1 : ReadsPhase x q1.1 qd := by
      have hs1 := wired_same hsame1
      unfold ReadsPhase at hrd ⊢
      rw [hs1.ch, hs1.phase, hs1.matIO] at hrd
      exact hrd
    have hq1q : q1 ≠ q := by
      rintro rfl
      exact hqne (wired_eq_of_ne_mat hsame1 (by rw [hch]; intro h; cases h))
    rcases back_cases hbkI with hb0 | ⟨r0, hb1⟩ | ⟨u, a', b', r1, r2, -, -, hb2, hpair, -, -⟩
    · rw [hb0] at hqb; simp at hqb
    · rw [hb1] at hqb hq1b
      exact hq1q ((List.mem_singleton.mp hq1b).trans (List.mem_singleton.mp hqb).symm)
    · rw [hb2] at hqb hq1b
      have ho_r1 : OutData x r1.1 := back_out hbkI (by rw [hb2]; simp)
      have ho_r2 : OutData x r2.1 := back_out hbkI (by rw [hb2]; simp)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hqb hq1b
      rcases hqb with rfl | rfl <;> rcases hq1b with rfl | rfl
      · exact hq1q rfl
      · exact pair_not_reads x hpair ho_r1 ho_r2 ⟨hch, htag⟩ hrd1
      · exact pair_not_reads' x hpair ho_r1 ho_r2 ⟨hch, htag⟩ hrd1
      · exact hq1q rfl
  · -- another part: the demand lands in its terminal declaration
    have htm : FJ.recd.base.tmark ≠ I.recd.base.tmark := fun h =>
      hJI (part_eq_of_tmark x hnd hJ hI h)
    obtain ⟨u, hu⟩ := back_terminal hbkJ hb'
    have hu' : D4.terminal (D4.emit L x w msJ { FJ with recd := D4.project FJ.recd.base qsJ }).hist =
        .wd u := by
      change D4.terminal FJ.hist = _
      rw [hhJ]; exact hu
    obtain ⟨D, hD, hDo, hDs, hDf⟩ := term_decl_mem (L := L) (w := w) hu'
      (D4.emit L x w msJ { FJ with recd := D4.project FJ.recd.base qsJ }).recd
    obtain ⟨f, hf, hft⟩ := readsPhase_face (L := L) (w := w) hrd ho'
    exact land_ne_none (w := w) (q := q) (a := D4.phase qd) (D := D)
      (.inl (by rw [hDo, hwdq]; exact fun h' => htm h'.symm))
      ⟨f, by rw [hDf]; exact face_terminal (by rw [rows_emit_project]; exact hq') hf, hft⟩
      (hland D (decl_mem_decls hJ hD))

end Other

/-! ## The auxiliary half -/

section Half
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)

theorem demand_of_tag {q : D4.Inc d} {a : Key x.V} (ha : D4.tagOf x q.1 = some a) :
    D4.demand q.1 = true := by
  unfold D4.tagOf at ha
  split at ha <;> simp_all [D4.demand]

/-- **The auxiliary half of `LocalityRows`.** -/
theorem localityRows_aux (hx : OK (L₀).K ε p x) {w : Word d x.t} (_hw : x.P.live w)
    {e : List (Part d x.t)} (he : PreOf hd Q ε h p x w e) {I : Part d x.t} {q : D4.Inc d}
    {qd : D8.Dart x} (hU : Uncov L₀ x w e I q (D4.phase qd)) :
    ∃ j₀ : P7.Occ x e, (P7.ordered x e).get j₀ = (I.recd, q) ∧
      ∀ j, j ≠ j₀ → ∀ (η : Ω L₀ p x) (a : ℝ),
        rowValue L₀ p x w e ((P7.ordered x e).get j) (phaseTo L₀ p x qd a η) =
          rowValue L₀ p x w e ((P7.ordered x e).get j) η := by
  obtain ⟨r, hr, bs, hbs, hpre⟩ := he
  have hdec := S4.pre_mem L₀ p x w hpre
  have hR : 1 ≤ p.R := hx.1
  have hg := S3w.plan_gap_two hd Q ε h
  have hnd := tmark_inj L₀ p x w hd hR hg hr hbs hdec
  have hdq : D4.demand q.1 = true := demand_of_tag x hU.2.2.2.1
  obtain ⟨j₀, hj₀, hother⟩ := demand_index L₀ p x w hdec hnd hU.1 hU.2.1 hdq
  refine ⟨j₀, hj₀, fun j hj η a => ?_⟩
  obtain ⟨J, hJ, q', hq', hget, hne⟩ := hother j hj
  rw [hget]
  exact rowValue_phaseTo L₀ p x w qd a η e J.recd
    (aux_other L₀ p x w hdec hnd hU hJ hq' hne)

end Half

end CritFPTAS.CA1V2J.P7K.S4c
end
