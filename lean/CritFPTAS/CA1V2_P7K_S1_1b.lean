import CritFPTAS.CA1V2_P7K_S1_1b_Geo

/-!
# CA-1 v2, P7K, Step 1, piece 1b: a matrix contact failing `D4.unshifted` (proof)

`piece1b_proof : Piece1b hd Q ε h p x` (frozen statement, CA1V2_P7K_S1_I.lean). cover.md:56
("Let `i < j` be the issuing positions, irrespective of the arrow orientation. The later nonempty
prefix cannot start on its predecessor edge. The earlier one cannot follow the natural path for
`j − i − D_0 − 1` steps … For a successor the stop is no later than the mark of the word at `j`"),
projection.md:173.

Proof. The matched input `y'` of the matrix row `q` is a terminal row of the frame of part `j`
(`S3w.Ctx.matRow`, tmarks injective), and its wired copy `y` in part `j` has `q.2.rcv = y.2.rid`,
so the failing filter gives `¬ D4.unshifted q.1.pos y.1.pos (testLeg q.1) (mainLeg y.1)`. The two
parts have disjoint pads, so their rows are more than `g ≥ D_c + 2` apart (`sep_of_pads`). The
predecessor clause of `D4.earlier` always holds (`earlier_first`), so the earlier row has a leg
whose natural run reaches within `D_c + 1` of the later row, hence of the later part's terminal
mark (`Geo.frame_tmark_le`). A nonzero natural run puts the row on the successor slot and makes it
directional (`Geo.successor_of_natural`, `Geo.natural_departure`, `Geo.sideSlot_ne`). The earlier
row vanishes by `Cut.vanishes_test` (issuer earlier, remote test leg) or `Cut.vanishes_main`
(issuer earlier with a local test, or receiver earlier).

Reused: `S1.placedNF_iff`, `S1.mem_decorate`, `S1.mem_wire`, `S3w.residual_ctx`,
`S3w.residual_blocks`, `S3w.arrows_cases`, `S3w.arrows_same`, `S3w.Ctx.matRow`, `S3w.Ctx.tmarkInj`,
`S3w.Ctx.inPad`, `S3w.product_map_iff`, and the modules CA1V2_P7K_S1_1b_{Cut,Remote,Geo}.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P7K
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words
open S1

set_option maxHeartbeats 3200000
set_option maxRecDepth 4096

variable {d m : ℕ}

namespace S1.P1b

section Rows
variable {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}

/-- The parts of a decorated placement and their frames. -/
theorem part_frame {hs : List (Replay d x.t)} {c : List (Part d x.t)}
    (hc : c ∈ D4.decorate L p x w hs) :
    ∃ fs : List (D4.Frame d x.t), fs ∈ D4.product (hs.map (D4.frames L p x w)) ∧
      fs.length = c.length ∧ ∀ a (ha : a < c.length) (hf : a < fs.length),
        (c[a]).recd.base.tmark = (fs[a]).recd.base.tmark ∧
        (c[a]).recd.base.marks = (fs[a]).recd.base.marks ∧
        List.Forall₂ (fun q0 q => q ∈ D4.arrows x w (S3w.dsOf L x w fs) (S3w.rsOf fs) q0)
          (D4.rows (fs[a]).recd) (D4.rows (c[a]).recd) := by
  obtain ⟨fs, wired, hF, hW, -, rfl⟩ := mem_decorate.mp hc
  refine ⟨fs, S3w.product_map_iff.mpr hF, by rw [List.length_map]; exact hW.length_eq, ?_⟩
  intro a ha hf
  have hWa := forall₂_getElem hW hf
  obtain ⟨qs, hqs, hWa'⟩ := mem_wire.mp hWa
  have hrec : ((wired.map (D4.emit L x w (D4.matrix wired)))[a]).recd =
      D4.signed (D4.matrix wired) (D4.project (fs[a]).recd.base qs) := by
    rw [List.getElem_map]
    show D4.signed _ (wired[a]'(by simpa using ha)).recd = _
    rw [hWa']
  rw [hrec]
  refine ⟨rfl, rfl, ?_⟩
  rw [rows_signed, rows_project]
  exact S3w.product_map_iff.mp hqs

theorem sep_of_pads {g f₁ l₁ f₂ l₂ a b : ℕ} (hd : Disjoint (padIv g f₁ l₁) (padIv g f₂ l₂))
    (ha : f₁ ≤ a ∧ a ≤ l₁) (hb : f₂ ≤ b ∧ b ≤ l₂) (hab : a < b) : l₁ + g < f₂ := by
  by_contra hc
  push_neg at hc
  have h0 : ell0 = 1 := rfl
  have hm1 : max (f₁ - ell0) (f₂ - ell0) ∈ padIv g f₁ l₁ := by
    simp only [padIv, mem_Icc, h0]; omega
  have hm2 : max (f₁ - ell0) (f₂ - ell0) ∈ padIv g f₂ l₂ := by
    simp only [padIv, mem_Icc, h0]; omega
  exact Finset.disjoint_left.mp hd hm1 hm2

theorem natural_nil (i : ℕ) : D4.natural x w i [] = 0 := by
  simp [D4.natural, SC.Phi.Filter.natRun]

theorem mainLeg_mem {r : RowD} (h : D4.mainLeg r ≠ []) : D4.mainLeg r ∈ r.legs := by
  unfold D4.mainLeg at h ⊢
  cases hl : r.legs with
  | nil => rw [hl] at h; simp at h
  | cons l ls => simp

theorem testLeg_cases (r : RowD) :
    (∃ t, r.legs[1]? = some t ∧ D4.testLeg r = t ∧ t ∈ r.legs) ∨
      (r.legs[1]? = none ∧ D4.testLeg r = D4.mainLeg r) := by
  unfold D4.testLeg
  cases ht : r.legs[1]? with
  | none => exact Or.inr ⟨rfl, rfl⟩
  | some t => exact Or.inl ⟨t, rfl, rfl, List.mem_of_getElem? ht⟩

/-- The first clause of `D4.earlier` holds for every main or test leg of a shaped row. -/
theorem earlier_first {i : ℕ} {s : Fin d} {r : RowD} (hr : Geo.LegShape x w i s r)
    {B : List ℕ} (hB : B = D4.mainLeg r ∨ B = D4.testLeg r) :
    B.length ≤ 1 ∨ B[1]? ≠ some (ConcreteC.vEnc (SCB25.bareVtx x.P w (i - 1))) := by
  have hmain : D4.mainLeg r = [] ∨ D4.mainLeg r ∈ r.legs := by
    by_cases h0 : D4.mainLeg r = []
    · exact Or.inl h0
    · exact Or.inr (mainLeg_mem h0)
  have key : B = [] ∨ B ∈ r.legs := by
    rcases hB with rfl | rfl
    · exact hmain
    · rcases testLeg_cases r with ⟨t, -, ht, htm⟩ | ⟨-, ht⟩
      · exact Or.inr (ht ▸ htm)
      · rw [ht]; exact hmain
  rcases key with rfl | hm
  · left; simp
  · right; exact Geo.leg_second_ne x w hr hm

end Rows

section Vanish
variable {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}

/-- **A shaped short row whose main leg is natural up to a mark has a vanishing class.** -/
theorem vanish_main_row (hd : 2 ≤ d) (hw : x.P.live w) {c : List (Part d x.t)} {a k : ℕ}
    {P : Part d x.t} {q : D4.Inc d} (hP : c[a]? = some P) (hq : (D4.rows P.recd)[k]? = some q)
    (hsh : D4.short q.1 = true) {s : Fin d} (hsh' : Geo.LegShape x w q.1.pos s q.1)
    (hsl : q.1.slot = some s.val)
    (hside : q.2.nm.isSome → ∀ hi : q.1.pos < x.t, s ≠ AH.N.RD8S.slotL (letterAt w ⟨q.1.pos, hi⟩))
    (hL : 1 ≤ L.block.Lblk) (hω : 0 ≤ L.block.omegaK4)
    (hK : L.block.Dc + Probe2Layout.Blast L.block.Lblk L.block.bblk ≤ 4 * L.block.Bbuf + 2)
    (hn : D4.natural x w q.1.pos (D4.mainLeg q.1) ≠ 0)
    {m : ℕ} (hm : m ∈ marksOf x w c) (hpm : q.1.pos < m) (hmt : m ≤ x.t)
    (hrun : m ≤ q.1.pos + D4.natural x w q.1.pos (D4.mainLeg q.1) + L.block.Dc + 1) :
    Vanishes L p x w c a k := by
  have hmem : D4.mainLeg q.1 ∈ q.1.legs :=
    mainLeg_mem fun h0 => hn (by rw [h0]; exact natural_nil _)
  have hsucc := Geo.successor_of_natural x w hw hsh' hsl hmem hn
  have hnm : q.2.nm = none := by
    cases hq2 : q.2.nm with
    | none => rfl
    | some nm =>
      exfalso
      obtain ⟨hi, hs⟩ := Geo.natural_departure x w hw hsh' hmem hn
      exact hside (by rw [hq2]; rfl) hi hs
  exact Cut.vanishes_main hd hw hP hq hsh hnm hL hω hK hsucc hm hpm hmt hrun

/-- **A shaped matrix row whose test leg is natural up to a mark has a vanishing class.** -/
theorem vanish_test_row (hd : 2 ≤ d) (hw : x.P.live w) {c : List (Part d x.t)} {a k : ℕ}
    {P : Part d x.t} {q : D4.Inc d} (hP : c[a]? = some P) (hq : (D4.rows P.recd)[k]? = some q)
    (hmat : q.1.ch = .mat) {s : Fin d} (hsh' : Geo.LegShape x w q.1.pos s q.1)
    (hsl : q.1.slot = some s.val)
    (hside : q.2.nm.isSome → ∀ hi : q.1.pos < x.t, s ≠ AH.N.RD8S.slotL (letterAt w ⟨q.1.pos, hi⟩))
    (hL : 1 ≤ L.block.Lblk) (hω : 0 ≤ L.block.omegaK4)
    (hK : L.block.Dc + Probe2Layout.Blast L.block.Lblk L.block.bblk ≤ 4 * L.block.Bbuf + 2)
    (hn : D4.natural x w q.1.pos (D4.testLeg q.1) ≠ 0)
    {m : ℕ} (hm : m ∈ marksOf x w c) (hpm : q.1.pos < m) (hmt : m ≤ x.t)
    (hrun : m ≤ q.1.pos + D4.natural x w q.1.pos (D4.testLeg q.1) + L.block.Dc + 1) :
    Vanishes L p x w c a k := by
  have hsh : D4.short q.1 = true := by simp [D4.short, hmat]
  rcases testLeg_cases q.1 with ⟨t, ht1, ht, htm⟩ | ⟨-, ht⟩
  · rw [ht] at hn hrun
    have hsucc := Geo.successor_of_natural x w hw hsh' hsl htm hn
    have hnm : q.2.nm = none := by
      cases hq2 : q.2.nm with
      | none => rfl
      | some nm =>
        exfalso
        obtain ⟨hi, hs⟩ := Geo.natural_departure x w hw hsh' htm hn
        exact hside (by rw [hq2]; rfl) hi hs
    exact Cut.vanishes_test hd hw hP hq hmat hnm ht1 (hsh'.remote t ht1) hL hω hK hsucc hm hpm
      hmt hrun
  · rw [ht] at hn hrun
    exact vanish_main_row hd hw hP hq hsh hsh' hsl hside hL hω hK hn hm hpm hmt hrun

end Vanish

end S1.P1b

section Main
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)

/-- The constants of the selected plan used by the cut. -/
theorem S1.P1b.plan_consts : 1 ≤ (L₀).block.Lblk ∧ 0 ≤ (L₀).block.omegaK4 ∧
    (L₀).block.Dc + Probe2Layout.Blast (L₀).block.Lblk (L₀).block.bblk ≤ 4 * (L₀).block.Bbuf + 2 ∧
    (L₀).block.Dc + 2 ≤ (L₀).block.g := by
  refine ⟨le_trans (by decide : 1 ≤ 8) (le_max_left _ _),
    (ConcreteCA1.L.omegaT_pos hd (D0.early_pos hd h)).le, ?_, ?_⟩
  · simp only [plan, D0.layout]
    unfold D0.disp D0.buffer D0.last
    omega
  · simp only [plan, D0.layout]
    unfold D0.disp D0.gap D0.buffer D0.last
    omega

/-- The shape of a row of a placement: its frame row is a stop row or a row of `D4.atSlot`. -/
theorem S1.P1b.row_shape {w : Word d x.t} {r : Replay d x.t} {b : D4.Block d} {F : D4.Frame d x.t}
    (hF : F ∈ D4.frames L₀ p x w (D4.restrictTo (L₀).block.g p.R r b)) {q0 q : D4.Inc d}
    (hq0 : q0 ∈ D4.rows F.recd) (hsame : S3w.Same q0 q) (hns : q0.1.ch ≠ .stop) :
    ∃ s : Fin d, Geo.LegShape x w q.1.pos s q.1 ∧ q.1.slot = some s.val ∧
      (q.2.nm.isSome → ∀ hi : q.1.pos < x.t, s ≠ AH.N.RD8S.slotL (letterAt w ⟨q.1.pos, hi⟩)) := by
  rcases Geo.frame_row_shape x w hF hq0 with ⟨hst, -⟩ | ⟨wd, name, s', hu, hside⟩
  · exact absurd hst hns
  · obtain ⟨hshape, -, hsl, hnm⟩ := Geo.atSlot_shape x w hu
    refine ⟨s', ?_, by rw [hsame.slot]; exact hsl, fun hn hi => ?_⟩
    · rw [hsame.pos]
      exact hshape.of_eq x w hsame.legs hsame.matIO hsame.ch
    · rw [hsame.nm, hnm] at hn
      have := hside hn (by rw [← hsame.pos]; exact hi)
      simpa [hsame.pos] using this

theorem S1.P1b.marks_mem {w : Word d x.t} {c : List (Part d x.t)} {a : ℕ} (ha : a < c.length) :
    (c[a]).recd.base.tmark ∈ marksOf x w c := by
  unfold marksOf
  refine Finset.mem_union_left _ ?_
  have hmem : (c[a]).recd.base.marks ∈ c.map fun P => P.recd.base.marks :=
    List.mem_map.mpr ⟨c[a], List.getElem_mem ha, rfl⟩
  have hsub : ∀ (l : List (Finset ℕ)) (S : Finset ℕ), S ∈ l → S ⊆ l.foldr (· ∪ ·) ∅ := by
    intro l
    induction l with
    | nil => intro S hS; cases hS
    | cons T l ih =>
      intro S hS
      rcases List.mem_cons.mp hS with rfl | hS
      · exact Finset.subset_union_left
      · exact (ih S hS).trans Finset.subset_union_right
  exact hsub _ _ hmem (by unfold IRec.marks; exact Finset.mem_insert_self _ _)

/-- **Piece 1b (matrix contact, cover.md:56, projection.md:173).** -/
theorem piece1b_proof : Piece1b hd Q ε h p x := by
  intro hx w c hPl i j q hq htg hmat hfail
  obtain ⟨hw, r, hr, bs, hbs, hcP⟩ := hPl
  obtain ⟨hdec, -, -⟩ := (placedNF_iff L₀ p x w _ c).mp hcP
  obtain ⟨fs, hfs, hlen, hpart⟩ := P1b.part_frame hdec
  have hR : 1 ≤ p.R := hx.1
  have hg : 2 ≤ (L₀).block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  have hctx := S3w.residual_ctx hd hR hg hr hbs hfs
  have hFb : List.Forall₂ (fun b F => F ∈ D4.frames L₀ p x w (D4.restrictTo (L₀).block.g p.R r b))
      bs fs := by
    have := S3w.product_map_iff.mp hfs
    rw [List.forall₂_map_left_iff] at this
    exact this
  obtain ⟨hblk, -⟩ := S3w.residual_blocks hd hR hg hr hbs
  obtain ⟨hLb, hω, hK, hDcg⟩ := P1b.plan_consts hd Q ε h
  have hi : i.val < c.length := i.isLt
  have hj : j.val < c.length := j.isLt
  have hfi : i.val < fs.length := by rw [hlen]; exact hi
  have hfj : j.val < fs.length := by rw [hlen]; exact hj
  have hbi : i.val < bs.length := by rw [hFb.length_eq]; exact hfi
  have hbj : j.val < bs.length := by rw [hFb.length_eq]; exact hfj
  have hFi := forall₂_getElem hFb hbi
  have hFj := forall₂_getElem hFb hbj
  obtain ⟨htmi, hmki, hrowsi⟩ := hpart i.val hi hfi
  obtain ⟨htmj, hmkj, hrowsj⟩ := hpart j.val hj hfj
  have hpi : D4.placed c i = (c[i.val]).recd := rfl
  have hpj : D4.placed c j = (c[j.val]).recd := rfl
  rw [hpi] at hq
  rw [hpj] at htg hfail
  -- the frame row of `q` and its matched input
  obtain ⟨q0, hq0, harr⟩ := S3w.forall₂_mem hrowsi hq
  have hsq := S3w.arrows_same harr
  have hch0 : q0.1.ch = .mat := hsq.ch.symm.trans hmat
  obtain ⟨y', hy', o, e, o', hio, hyio, hwd, hqeq⟩ :
      ∃ y' ∈ S3w.rsOf fs, ∃ o e o', q0.1.matIO = some (o, e) ∧ y'.1.matIO = some (e, o') ∧
        q0.2.wd ≠ y'.2.wd ∧ q.1.tgt = some y'.2.wd ∧ q.2.rcv = some y'.2.rid := by
    rcases S3w.arrows_cases harr with ⟨-, y', hy', o, e, o', h1, h2, h3, rfl⟩ | ⟨hd0, -⟩ |
        ⟨hc0, -, -⟩
    · exact ⟨y', hy', o, e, o', h1, h2, h3, rfl, rfl⟩
    · exfalso
      have := (S3w.demand_iff.mp hd0)
      rw [hch0] at this
      rcases this with h | h <;> cases h
    · exact absurd hch0 hc0
  obtain ⟨htgy, hrcvy⟩ := hqeq
  obtain ⟨F', hF', hy'F', hy'wd, -⟩ := hctx.matRow hy' hyio
  have hF'j : F' = fs[j.val] := by
    refine hctx.tmarkInj hF' (List.getElem_mem hfj) ?_
    rw [← hy'wd, ← htmj]
    exact Option.some.inj (htgy.symm.trans htg)
  rw [hF'j] at hy'F' hy'wd
  obtain ⟨y, hy, harry⟩ := S3w.forall₂_mem_left hrowsj hy'F'
  have hsy := S3w.arrows_same harry
  have hrcv : q.2.rcv = some y.2.rid := by rw [hrcvy, hsy.rid]
  have hfail' : ¬ D4.unshifted (L₀).block x w q.1.pos y.1.pos (D4.testLeg q.1) (D4.mainLeg y.1) :=
    fun hu => hfail ⟨y, hy, hrcv, hu⟩
  -- frame facts
  have hposi := hctx.pos _ (List.getElem_mem hfi)
  have hposj := hctx.pos _ (List.getElem_mem hfj)
  have hgeni := hctx.gen _ (List.getElem_mem hfi)
  have hgenj := hctx.gen _ (List.getElem_mem hfj)
  have hy'ch : y'.1.ch ≠ .stop := fun hst => by
    rw [((hgenj.stop y' hy'F') hst).2] at hyio; cases hyio
  have hq0w : q0.2.wd = (fs[i.val]).recd.base.tmark :=
    hgeni.termWd q0 hq0 (by rw [hch0]; decide)
  have hij : i.val ≠ j.val := by
    intro he
    apply hwd
    rw [hq0w, hy'wd]
    simp only [he]
  have hdisj := hctx.disj ⟨i.val, hfi⟩ ⟨j.val, hfj⟩ (fun he => hij (Fin.mk.inj_iff.mp he))
  simp only [List.get_eq_getElem] at hdisj
  have hqpos := hposi.pos q0 hq0
  have hypos := hposj.pos y' hy'F'
  have hqp : q.1.pos = q0.1.pos := hsq.pos
  have hyp : y.1.pos = y'.1.pos := hsy.pos
  -- the shapes of the two rows
  obtain ⟨sq, hshq, hslq, hsideq⟩ := P1b.row_shape hd Q ε h p x hFi hq0 hsq (by rw [hch0]; decide)
  obtain ⟨sy, hshy, hsly, hsidey⟩ := P1b.row_shape hd Q ε h p x hFj hy'F' hsy hy'ch
  have hymat : y.1.ch = .mat := by
    rw [hsy.ch]
    rcases Geo.frame_row_shape x w hFj hy'F' with ⟨hst, -⟩ | ⟨wd, name, s', hu, -⟩
    · exact absurd hst hy'ch
    · exact (Geo.atSlot_shape x w hu).1.mat (by rw [hyio]; rfl)
  -- the indices of the two rows
  obtain ⟨kq, hkq⟩ := List.mem_iff_getElem?.mp hq
  obtain ⟨ky, hky⟩ := List.mem_iff_getElem?.mp hy
  have hci : c[i.val]? = some c[i.val] := List.getElem?_eq_getElem hi
  have hcj : c[j.val]? = some c[j.val] := List.getElem?_eq_getElem hj
  -- the marks
  have hmi : (fs[i.val]).recd.base.tmark ∈ marksOf x w c := htmi ▸ P1b.marks_mem x hi
  have hmj : (fs[j.val]).recd.base.tmark ∈ marksOf x w c := htmj ▸ P1b.marks_mem x hj
  have htle_i : (fs[i.val]).recd.base.tmark ≤ q0.1.pos :=
    Geo.frame_tmark_le x w (hblk _ (List.getElem_mem hbi)) hFi hq0 (by rw [hch0]; decide)
  have htle_j : (fs[j.val]).recd.base.tmark ≤ y'.1.pos :=
    Geo.frame_tmark_le x w (hblk _ (List.getElem_mem hbj)) hFj hy'F' hy'ch
  have htT_i := hctx.tmarkLe (List.getElem_mem hfi)
  have htT_j := hctx.tmarkLe (List.getElem_mem hfj)
  have hgV : (L₀).block.toV1.g = (L₀).block.g := rfl
  rcases Nat.lt_trichotomy q0.1.pos y'.1.pos with hlt | heq | hgt
  · -- the issuing row is earlier: it vanishes
    have hsep := P1b.sep_of_pads hdisj hqpos hypos hlt
    have hnear : ¬ (D4.natural x w q.1.pos (D4.testLeg q.1) + (L₀).block.Dc + 2 ≤
        y.1.pos - q.1.pos) := by
      intro hle
      apply hfail'
      left
      exact ⟨by omega, P1b.earlier_first hshy (Or.inl rfl), hle⟩
    refine ⟨i.val, kq, P1b.vanish_test_row hd hw hci hkq hmat hshq hslq hsideq hLb hω hK ?_
      hmj ?_ htT_j ?_⟩
    · intro h0; rw [h0] at hnear; omega
    · have := hposj.tmark.1; omega
    · omega
  · exfalso
    have hsep := P1b.sep_of_pads hdisj hqpos hypos
    have hmem1 : q0.1.pos ∈ (fs[i.val]).recd.base.pad (L₀).block.toV1 := hctx.inPad
      (List.getElem_mem hfi) hqpos.1 hqpos.2
    have hmem2 : q0.1.pos ∈ (fs[j.val]).recd.base.pad (L₀).block.toV1 := by
      rw [heq]; exact hctx.inPad (List.getElem_mem hfj) hypos.1 hypos.2
    exact Finset.disjoint_left.mp hdisj hmem1 hmem2
  · -- the receiving row is earlier: it vanishes
    have hsep := P1b.sep_of_pads hdisj.symm hypos hqpos hgt
    have hnear : ¬ (D4.natural x w y.1.pos (D4.mainLeg y.1) + (L₀).block.Dc + 2 ≤
        q.1.pos - y.1.pos) := by
      intro hle
      apply hfail'
      right
      exact ⟨by omega, P1b.earlier_first hshq (Or.inr rfl), hle⟩
    have hysh : D4.short y.1 = true := by simp [D4.short, hymat]
    refine ⟨j.val, ky, P1b.vanish_main_row hd hw hcj hky hysh hshy hsly hsidey hLb hω hK ?_
      hmi ?_ htT_i ?_⟩
    · intro h0; rw [h0] at hnear; omega
    · have := hposi.tmark.1; omega
    · omega

end Main

end CritFPTAS.CA1V2J.P7K
