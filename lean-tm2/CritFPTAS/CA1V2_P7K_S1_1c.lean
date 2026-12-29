import CritFPTAS.CA1V2_P7K_S1_1c_Faces

/-!
# CA-1 v2, P7K, Step 1, piece 1c: scalar arrows failing the shifted test (cover.md:60)

**`P7K.piece1c_proof : Piece1c hd Q ε h p x`** (statement frozen in CA1V2_P7K_S1_I.lean).

A scalar row of a placement whose arrow fails `D4.scalarTest` other than on an unshifted face of a
free terminal is a landed demand (`D4.land`) on a shifted face: a stretch backbone or side
offshoot (`D4.stretchFaces`), a wall star, or a star of an `O, P` terminal. Its actual base `k`
lies in the initial natural run of the arm, `i ≤ k ≤ i + n(A)` (the failure of `D4.shifted`).
The malformed arrows (no witness, a face index out of range, an output that is not a scalar
destination, a non-demand row with a target) do not occur in a decorated placement.

* **Own stretch** (cover.md:60, "a self-hit, if any, is strictly back into the stretch"): the
  bases of the stretch end at the terminal mark, which is at most `i`; so `k = i` is the last
  backbone face `{v_i}`, and the endpoint of the arm is the issuer itself — impossible, the arm
  is a simple path (`C1c.arm_last_ne`). An auxiliary tag is not physical.
* **Another interval** ("either `k < i`, or the stop buffer precedes `k`"): the padded spans are
  disjoint, so the receiving interval lies after the issuer and has a mark `m` with
  `i < m ≤ k + 1` (`C1c.first_le_strPiv`, `C1c.tmark_of_OP`, `C1c.wall_star_spans`). A natural
  run of positive length lies on the successor slot of a directional row (`C1c.slot_of_root`,
  `C1c.sideSlot_ne`), and it reaches `k ≥ m − 1`; the (K4) cut at the first mark kills the class
  (`S1.Cut.vanishes_main`, CA1V2_P7K_S1_1b_Cut.lean).
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P7K
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words

set_option maxHeartbeats 3200000
set_option maxRecDepth 4096

variable {d m : ℕ}

namespace S1.C1c

section Land
variable {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}

/-- A row of a wired part comes from a row of its frame through `D4.arrows`. -/
theorem row_land {fs wired : List (D4.Frame d x.t)}
    (hW : List.Forall₂ (fun F W => W ∈ D4.wire x w (S3w.dsOf L x w fs) (S3w.rsOf fs) F) fs wired)
    (ms : List (D4.Inc d)) (i : Fin (wired.map (D4.emit L x w ms)).length) (hk : i.val < fs.length)
    {q : D4.Inc d} (hq : q ∈ D4.rows (D4.placed (wired.map (D4.emit L x w ms)) i)) :
    ∃ q0 ∈ D4.rows (fs.get ⟨i.val, hk⟩).recd,
      q ∈ D4.arrows x w (S3w.dsOf L x w fs) (S3w.rsOf fs) q0 := by
  have hi : i.val < wired.length := by have := i.isLt; simpa using this
  have hG := hW.get hk hi
  obtain ⟨qs, hqs, he⟩ := S3w.wire_rows hG
  have hP : D4.placed (wired.map (D4.emit L x w ms)) i =
      D4.signed ms (D4.project (fs.get ⟨i.val, hk⟩).recd.base qs) := by
    change ((wired.map (D4.emit L x w ms)).get i).recd = _
    rw [List.get_eq_getElem, List.getElem_map]
    have he' : wired[i.val]'hi = {fs.get ⟨i.val, hk⟩ with
        recd := D4.project (fs.get ⟨i.val, hk⟩).recd.base qs} := he
    rw [he']
    rfl
  rw [hP] at hq
  have hrows : D4.rows (D4.signed ms (D4.project (fs.get ⟨i.val, hk⟩).recd.base qs)) = qs :=
    S3w.rows_project (fs.get ⟨i.val, hk⟩).recd.base qs
  rw [hrows] at hq
  exact S3w.forall₂_mem hqs hq

/-- **A terminal row of a residual frame** sits at or after the terminal mark and is an entry of
`D4.atSlot` at its position; a named row is on a side slot. -/
theorem term_row {r : Replay d x.t} {b : D4.Block d} (hb : S3w.BlockOK L.block.g x.t b)
    {F : D4.Frame d x.t} (hF : F ∈ D4.frames L p x w (D4.restrictTo L.block.g p.R r b))
    {q0 : D4.Inc d} (hq0 : q0 ∈ D4.rows F.recd) (hst : q0.1.ch ≠ .stop) :
    F.recd.base.tmark ≤ q0.1.pos ∧ ∃ wd name s', q0 ∈ D4.atSlot L x w wd q0.1.pos name s' ∧
      (name.isSome → ∃ (hi : q0.1.pos < x.t) (l : Fin (d - 1)),
        s' = D2.sideSlot (AH.N.RD8S.slotL (letterAt w ⟨q0.1.pos, hi⟩)) l) := by
  obtain ⟨-, s, -, front, hfront, back, hback, he⟩ := S3w.frame_shape hF
  have hrows : D4.rows F.recd = front ++ back := by rw [he, S3w.rows_project]
  rw [hrows] at hq0
  rcases List.mem_append.mp hq0 with hq | hq
  · exact absurd (S1.stop_of_front hfront q0 hq) hst
  · have hmark : F.recd.base.tmark = D4.mark (D4.terminal (D4.restrictTo L.block.g p.R r b)) := by
      rw [he]; rfl
    cases ht : D4.terminal (D4.restrictTo L.block.g p.R r b) with
    | ob lo hi att =>
      have h0 := (S3w.back_facts hback).wall (by rw [ht]; rfl)
      rw [h0] at hq
      simp at hq
    | wd u =>
      have hu : u.StPos := by
        have hbt : b.terminal = .wd u := by rw [← S3w.restrict_terminal L.block.g p.R r b, ht]
        have hmem : Item.wd u ∈ b.work := by rw [D4.Block.work, ← hbt]; simp
        exact (hb.words u hmem).2
      obtain ⟨h1, -, rest⟩ := back_rows hback ht hu hq
      exact ⟨by rw [hmark]; exact h1, rest⟩

theorem mem_marksOf {c : List (Part d x.t)} {P : Part d x.t} (hP : P ∈ c) {m : ℕ}
    (hm : m ∈ P.recd.base.marks) : m ∈ marksOf x w c := by
  unfold marksOf
  refine Finset.mem_union_left _ ?_
  induction c with
  | nil => simp at hP
  | cons P' c ih =>
    simp only [List.map_cons, List.foldr_cons, Finset.mem_union]
    rcases List.mem_cons.mp hP with rfl | hP
    · exact Or.inl hm
    · exact Or.inr (ih hP)

end Land

end S1.C1c

section Main
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)

open S1 S1.C1c in
/-- **Piece 1c (scalar shifted, cover.md:60).** -/
theorem piece1c_proof : Piece1c hd Q ε h p x := by
  classical
  intro hx w c hPl i j q hq htg hch hff hst
  obtain ⟨hw, r, hr, bs, hbs, hc⟩ := hPl
  have hR : 1 ≤ p.R := hx.1
  have hg := S3w.plan_gap_two hd Q ε h
  -- the plan constants
  have hgrid := (P6.grid hd Q ε h p x).1
  have hok := (P6.grid hd Q ε h p x).2.1
  rw [hgrid] at hok
  have hL : 1 ≤ (L₀).block.Lblk := hok.2.1
  have hω : 0 ≤ (L₀).block.omegaK4 := by
    have h1 := hok.param.two_le
    have h2 := hok.param.pos
    change 2 * (L₀).block.deltaZ1 ≤ (L₀).block.omegaK4 at h1
    change 0 < (L₀).block.deltaZ1 at h2
    linarith
  have hK : (L₀).block.Dc + Probe2Layout.Blast (L₀).block.Lblk (L₀).block.bblk ≤
      4 * (L₀).block.Bbuf + 2 := by
    have h1 : Probe2Layout.Blast (L₀).block.Lblk (L₀).block.bblk ≤ (L₀).block.Blast := hok.2.2.1
    have h2 : (L₀).block.Blast + (L₀).block.Dc ≤ (L₀).block.Bbuf := hok.buf.1
    omega
  -- unpack the placement
  obtain ⟨hdec, -, -⟩ := (placedNF_iff L₀ p x w _ c).mp hc
  obtain ⟨fs, wired, hF, hW, -, hceq⟩ := mem_decorate.mp hdec
  subst hceq
  have hfs : fs ∈ D4.product ((bs.map (D4.restrictTo (L₀).block.g p.R r)).map
      (D4.frames L₀ p x w)) :=
    mem_product.mpr (List.forall₂_map_left_iff.mpr hF)
  have hctx := S3w.residual_ctx hd hR hg hr hbs hfs
  obtain ⟨hblk, -⟩ := S3w.residual_blocks hd hR hg hr hbs
  have hblock : ∀ F ∈ fs, ∃ b ∈ bs, F ∈ D4.frames L₀ p x w (D4.restrictTo (L₀).block.g p.R r b) := by
    intro F hFm
    obtain ⟨h', hh', hFh⟩ := S3w.forall₂_mem hF hFm
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hh'
    exact ⟨b, hb, hFh⟩
  have hW' : List.Forall₂ (fun F W => W ∈ D4.wire x w (S3w.dsOf L₀ x w fs) (S3w.rsOf fs) F)
      fs wired := hW
  have hlen : wired.length = fs.length := hW.length_eq.symm
  have hik : i.val < fs.length := by have := i.isLt; simp at this; omega
  have hjk : j.val < fs.length := by have := j.isLt; simp at this; omega
  -- the frame row behind `q`
  obtain ⟨q0, hq0, harr⟩ := row_land hW' (D4.matrix wired) i hik hq
  set F := fs.get ⟨i.val, hik⟩ with hFdef
  have hFm : F ∈ fs := List.get_mem _ _
  have hgen := hctx.gen F hFm
  have hland : D4.demand q0.1 = true ∧ ∃ a D f n, D4.tagOf x q0.1 = some a ∧
      D ∈ S3w.dsOf L₀ x w fs ∧ (q0.2.wd ≠ D.owner ∨ D.str = true) ∧
      D.faces.zipIdx.find? (fun z => decide (a ∈ z.1.tags)) = some (f, n) ∧
      q = S3w.landInc x w q0 a D f n := by
    rcases S3w.arrows_cases harr with ⟨hmat, y, -, o, e, o', -, -, -, hqq⟩ | hland | ⟨-, -, hqq⟩
    · exfalso; rw [hqq] at hch; exact hch hmat
    · exact hland
    · exfalso; rw [hqq, (hgen.row q0 hq0).tgt] at htg; cases htg
  obtain ⟨hdem, a, D, f, n, hta, hD, hguard, hfind, rfl⟩ := hland
  -- the row and its frame
  have hst0 : q0.1.ch ≠ .stop := by
    rcases S3w.demand_iff.mp hdem with h' | h' <;> rw [h'] <;> intro h'' <;> cases h''
  obtain ⟨bF, hbF, hFb⟩ := hblock F hFm
  obtain ⟨htm0, wd0, name0, s0, hat0, hside0⟩ := term_row (hblk bF hbF) hFb hq0 hst0
  obtain ⟨path, hpath, hlegs, hsite, hslot, hphase, hpos0, hnm0, hwd0⟩ := atSlot_demand hat0 hdem
  have hposF := (hctx.pos F hFm).pos q0 hq0
  -- the declaration and its frame
  obtain ⟨F', hF'm, hDF'⟩ := List.mem_flatMap.mp hD
  have hok' := S3w.decl_facts (hctx.gen F' hF'm) hDF'
  have hpj := (S3w.part_info hctx hW' (D4.matrix wired) j).same
  have hF'j : F' = fs.get ⟨j.val, hjk⟩ := by
    apply hctx.tmarkInj hF'm (List.get_mem _ _)
    have h1 : some D.owner = some (D4.placed (wired.map (D4.emit L₀ x w (D4.matrix wired))) j).base.tmark := htg
    rw [← hok'.owner, Option.some.inj h1, hpj.tmark]
  have hfD : f ∈ D.faces := S3w.face_of_find hfind
  have hfa : a ∈ f.tags := by
    have := List.find?_some hfind
    simpa using this
  have hfn : D.faces[n]? = some f :=
    List.mem_zipIdx_iff_getElem?.mp (List.mem_of_find?_eq_some hfind)
  set k := D4.baseAt x w a f with hkdef
  -- the shifted test fails
  have hS : ¬ D4.shifted x w q0.1.pos (D4.mainLeg q0.1) k := by
    intro hsh
    apply hst
    refine ⟨k, n, rfl, ?_⟩
    cases hwl : D.wall
    · cases hstr : D.str
      · -- a free terminal set
        have hout : (S3w.landInc x w q0 a D f n).2.out = OutK.dset D.owner := by
          simp [S3w.landInc, hwl, hstr]
        rw [hout]
        rcases decl_cases hDF' with ⟨hs', -⟩ | ⟨-, lo, hi, att, ht, -⟩ | ⟨-, u, ht, hfaces⟩
        · rw [hstr] at hs'; cases hs'
        · exfalso
          have hk' : F'.recd.base.tkind = .wall := by
            rw [(hctx.gen F' hF'm).kind, ht]; rfl
          rw [hok'.wall, hk'] at hwl
          simp at hwl
        · have htf : D4.terminalFaces L₀ x w (D4.placed (wired.map (D4.emit L₀ x w (D4.matrix wired))) j) =
              D.faces := by
            rw [hfaces, hpj.terminalFaces, ← hF'j]
          refine ⟨f, by rw [htf]; exact hfn, ?_⟩
          have hfs' : f.shifted = true := by
            by_contra hns
            apply hff
            refine ⟨⟨D.owner, hout⟩, k, n, f, rfl, by rw [htf]; exact hfn, ?_⟩
            simpa using hns
          rw [if_pos hfs']
          exact hsh
      · have hout : (S3w.landInc x w q0 a D f n).2.out = OutK.dstr D.owner := by
          simp [S3w.landInc, hwl, hstr]
        rw [hout]
        exact hsh
    · have hout : (S3w.landInc x w q0 a D f n).2.out = OutK.wall := by
        simp [S3w.landInc, hwl]
      rw [hout]
      exact hsh
  unfold D4.shifted at hS
  push_neg at hS
  obtain ⟨hk1, hk2⟩ := hS
  -- the main leg is the arm
  have hmain : D4.mainLeg q0.1 = path.map ConcreteC.vEnc := by
    unfold D4.mainLeg; rw [hlegs]; rfl
  by_cases hFF : F' = F
  · -- the own stretch: impossible
    exfalso
    have hwdF : q0.2.wd = F'.recd.base.tmark := by rw [hFF]; exact hgen.termWd q0 hq0 hst0
    have htm' : F'.recd.base.tmark ≤ q0.1.pos := by rw [hFF]; exact htm0
    have hstr : D.str = true := by
      rcases hguard with hg' | hg'
      · exact absurd (hwdF.trans hok'.owner.symm) hg'
      · exact hg'
    rcases decl_cases hDF' with ⟨-, i₁, rest, hpiv, hfaces⟩ | ⟨hs', -⟩ | ⟨hs', -⟩
    · rw [hfaces] at hfD
      obtain ⟨hstar, -, hb2, hbj⟩ := stretchFaces_mem hfD
      have hkb : k = f.base := baseAt_nonstar a hstar
      have hkeq : f.base = F'.recd.base.tmark := by omega
      have htags := hbj hkeq
      rw [htags] at hfa
      have hpe : q0.1.pos = F'.recd.base.tmark := by omega
      have ha : a = D4.physical (SCB25.bareVtx x.P w q0.1.pos) := by
        rw [hpe]
        unfold D4.physicalSet at hfa
        simpa using hfa
      rcases tagOf_demand hta hphase with ⟨-, n', hn', ha'⟩ | ⟨-, ha'⟩
      · rw [hsite] at hn'
        cases hn'
        rw [ha'] at ha
        have hz : ConcreteC.vDec x.P (ConcreteC.vEnc (path.getLast?.getD x.P.root)) =
            SCB25.bareVtx x.P w q0.1.pos := by
          have := congrArg Prod.fst ha
          simpa [D4.physical] using this
        rw [ConcreteC.vDec_vEnc] at hz
        rw [hpos0] at hz
        exact arm_last_ne x w hpath hz
      · rw [ha] at ha'
        exact ha' rfl
    · rw [hstr] at hs'; cases hs'
    · rw [hstr] at hs'; cases hs'
  · -- another interval
    obtain ⟨bF', hbF', hF'b⟩ := hblock F' hF'm
    have hpos' := hctx.pos F' hF'm
    -- the base and a mark of the receiving frame
    have hface : ∃ m ∈ F'.recd.base.marks, F'.recd.base.first ≤ m ∧ m ≤ k + 1 ∧
        m ≤ F'.recd.base.last ∧ F'.recd.base.first ≤ k + 1 ∧ k ≤ F'.recd.base.last + 1 := by
      rcases decl_cases hDF' with ⟨-, i₁, rest, hpiv, hfaces⟩ |
          ⟨-, lo, hi, att, ht, z, hz, hfaces⟩ | ⟨hs', u, ht, hfaces⟩
      · rw [hfaces] at hfD
        obtain ⟨hstar, hb1, hb2, -⟩ := stretchFaces_mem hfD
        have hkb : k = f.base := baseAt_nonstar a hstar
        have hfirst := first_le_strPiv (hblk bF' hbF') hF'b hpiv
        have htl := hpos'.tmark.2
        refine ⟨i₁, ?_, hfirst, by omega, by omega, by omega, by omega⟩
        unfold IRec.marks
        rw [hpiv]
        simp
      · rw [hfaces] at hfD
        obtain ⟨-, -, hz1, hz2⟩ := stars_mem hfD
        obtain ⟨hb1, hb2⟩ := baseAt_star (x := x) (w := w) a f
        have hhist : F'.hist = D4.restrictTo (L₀).block.g p.R r bF' := (S3w.frame_shape hF'b).1
        have hbt : bF'.terminal = .ob lo hi att := by
          rw [← S3w.restrict_terminal (L₀).block.g p.R r bF', ← hhist, ht]
        rw [hhist] at hz
        obtain ⟨hlo, hhi⟩ := wall_star_spans hR hg hr hbs hbF' hbt hz
        obtain ⟨htmk, hlast⟩ := wall_frame hF'b (by rw [← hhist]; exact ht)
        have htf := hpos'.tmark.1
        refine ⟨F'.recd.base.tmark, by unfold IRec.marks; simp, htf, by omega, by omega,
          by omega, by omega⟩
      · rw [hfaces] at hfD
        -- not a wall: a wall frame has only stop rows, hence no terminal face
        have hwl : D.wall = false := by
          by_contra hwl
          have hk' : F'.recd.base.tkind = .wall := by
            have := hok'.wall
            simp only [Bool.not_eq_false] at hwl
            rw [hwl] at this
            simpa using this.symm
          have hnil : D4.terminalFaces L₀ x w F'.recd = [] := by
            unfold D4.terminalFaces
            dsimp only
            rw [hk']
            simp only [List.append_nil]
            refine List.flatMap_eq_nil_iff.mpr fun y hy => ?_
            have := (hctx.gen F' hF'm).wallStop hk' y hy
            unfold D4.rowFaces
            dsimp only
            rw [this]
          rw [hnil] at hfD
          simp at hfD
        have hfs' : f.shifted = true := by
          by_contra hns
          apply hff
          have hout : (S3w.landInc x w q0 a D f n).2.out = OutK.dset D.owner := by
            simp [S3w.landInc, hwl, hs']
          have htf : D4.terminalFaces L₀ x w (D4.placed (wired.map (D4.emit L₀ x w (D4.matrix wired))) j) =
              D.faces := by
            rw [hfaces, hpj.terminalFaces, ← hF'j]
          refine ⟨⟨D.owner, hout⟩, k, n, f, rfl, by rw [htf]; exact hfn, ?_⟩
          simpa using hns
        obtain ⟨hkind, rcv, hfst⟩ := terminalFaces_shifted hfD hfs'
        obtain ⟨-, -, hz1, hz2⟩ := stars_mem hfst
        obtain ⟨hb1, hb2⟩ := baseAt_star (x := x) (w := w) a f
        have htmk := tmark_of_OP hF'b hkind
        have htf := hpos'.tmark.1
        have hlast : F'.recd.base.last = F'.recd.base.term.e := rfl
        refine ⟨F'.recd.base.tmark, by unfold IRec.marks; simp, htf, by omega, ?_, by omega,
          by omega⟩
        exact hpos'.tmark.2
    obtain ⟨mk, hmk, hm1, hm2, hm3, hk3, hk4⟩ := hface
    -- the receiving interval is after the issuer
    have hji : (⟨i.val, hik⟩ : Fin fs.length) ≠ ⟨j.val, hjk⟩ := by
      intro he
      apply hFF
      rw [hF'j, hFdef, he]
    have hdisj := hctx.disj _ _ hji
    have hgv : (L₀).block.toV1.g = (L₀).block.g := rfl
    have hafter : q0.1.pos + 1 < F'.recd.base.first := by
      by_contra hle
      push_neg at hle
      have hin1 : q0.1.pos ∈ (fs.get ⟨i.val, hik⟩).recd.base.pad (L₀).block.toV1 := by
        rw [← hFdef]
        simp only [IRec.pad, padIv, ell0, Finset.mem_Icc, hgv]
        exact ⟨by omega, by omega⟩
      have hin2 : q0.1.pos ∈ (fs.get ⟨j.val, hjk⟩).recd.base.pad (L₀).block.toV1 := by
        rw [← hF'j]
        simp only [IRec.pad, padIv, ell0, Finset.mem_Icc, hgv]
        exact ⟨by omega, by omega⟩
      exact Finset.disjoint_left.mp hdisj hin1 hin2
    -- the natural run has positive length: a directional row on the successor slot
    have hnat1 : 1 ≤ D4.natural x w q0.1.pos (path.map ConcreteC.vEnc) := by
      rw [← hmain]; omega
    obtain ⟨hroot, hlt⟩ := arm_natural_pos x w hpath hnat1
    have hs0 := slot_of_root x w hw hlt hroot
    have hnm : q0.2.nm = none := by
      rw [hnm0]
      cases hn : name0 with
      | none => rfl
      | some nm =>
        exfalso
        obtain ⟨hi', l, hl⟩ := hside0 (by rw [hn]; rfl)
        have : s0 = AH.N.RD8S.slotL (letterAt w ⟨q0.1.pos, hi'⟩) := hs0
        rw [this] at hl
        exact sideSlot_ne _ l hl.symm
    have hsucc : D8.successor x w (er (S3w.landInc x w q0 a D f n).1) = true := by
      unfold D8.successor
      apply decide_eq_true
      change (AH.slotChron w q0.1.pos).map Fin.val = q0.1.slot
      rw [hslot]
      unfold AH.slotChron
      rw [dif_pos hlt]
      simp only [Option.map_some, Option.some.injEq]
      rw [hs0]
      rfl
    -- the mark of the receiving interval is a mark of the placement
    have hmc : mk ∈ marksOf x w (wired.map (D4.emit L₀ x w (D4.matrix wired))) := by
      have hmj : mk ∈ (D4.placed (wired.map (D4.emit L₀ x w (D4.matrix wired))) j).base.marks := by
        rw [hpj.marks, ← hF'j]; exact hmk
      exact mem_marksOf (List.get_mem _ _) hmj
    obtain ⟨kq, hkq⟩ := List.getElem?_of_mem hq
    refine ⟨i.val, kq, Cut.vanishes_main hd hw (P := (wired.map (D4.emit L₀ x w (D4.matrix wired))).get i)
      (List.getElem?_eq_getElem i.isLt) hkq ?_ hnm hL hω hK hsucc hmc
      (show q0.1.pos < mk by omega) (le_trans hm3 hpos'.lastT) ?_⟩
    · change D4.short q0.1 = true
      rcases S3w.demand_iff.mp hdem with h' | h' <;> simp [D4.short, h']
    · change mk ≤ q0.1.pos + D4.natural x w q0.1.pos (D4.mainLeg q0.1) + (L₀).block.Dc + 1
      omega

end Main

end CritFPTAS.CA1V2J.P7K
end
