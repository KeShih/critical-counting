import CritFPTAS.CA1V2_P7K_S4_b_Walls

/-!
# CA-1 v2, P7K, Step 4 (piece 4b). The block tables do not read a live uncovered demand

**`localityTables_proof : LocalityTables hd Q ε h p x`** (frozen in CA1V2_P7K_S4_I.lean).

For a live uncovered physical demand at `y` of a pre-placement `e`, the product of the block
tables `P7.slotProduct` is the same at `σ` and at `σ ∪ {y}` (cover.md:30–32, words.md:23,
projection.md:176). Each block table is a permutation mean of the pieces of the full replay
layer (`joint_block`, CA1V2_P7K_S5.lean), and every factor of a piece is invariant:

* a `D` word has a constant multiplier (`P7.altAgy.cd_free_const`; plan 4b2);
* the multiplier of an `O`/`P` terminal of another part reads only the closed stars of its
  span (`P3` support invariant, `P7.altAgy.stars_cover_onSpan`; plan 4b1), which that part
  declares (`D4.terminalFaces`; plan 4b3), so the uncovered site is not among them;
* a frozen wall table of another part reads only the stars of an active fixed span or of an
  attachment (`P7.altAgy.frozen_spans_cover`), which that part declares (`D4.declarations`);
* the multiplier of the own `O`/`P` terminal omits its kept sides, and reads only protected
  pivots and the roots of the other sides; the live site is the label of an interior word of
  the active N2 cut of its own side, hence neither (`site_protected`,
  `P7.altAgy.onWord_toggle_eq`; plan 4b4). The kept side is the one whose resolved slot is
  the demand's slot under the joint permutation (`own_side`).

The parts other than the own one pass the owner guard of `D4.land` because the terminal
marks of the parts are distinct (`tmark_inj`).
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P7K.S4
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words
open ConcreteC (vEnc vDec)
open P7.Shuffle (Allocation allocate piece Tables allocated)
open private P4.Has P4.region P4.loc P4.at_ob P4.Ob P4.Apart P4.Account P4.Account.cover
  P4.Account.paid P4.accounts from CritFPTAS.CA1V2_P4
open private P5.wall_bounds from CritFPTAS.CA1V2_P5

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {d m : ℕ}

section Spins
variable (x : Instc d) (w : Word d x.t)

theorem onWord_onSpan {v : WWord d} {F : D3.Table d} (hF : P3.Coordinates.OnWord v F)
    (hk : D3.keptForward v.st = []) : P3.Coordinates.OnSpan (v.s, v.e) F := by
  intro σ τ ha hz
  unfold P3.Coordinates.OnWord at hF
  rw [hk] at hF
  exact hF σ τ ha (fun i j h1 h2 h3 _ => hz i j h1 h2 h3 (by simp))

/-- Two spin sets differing at a site outside the stars of a span agree on those stars. -/
theorem star_agree {σ : Finset x.V} {y : x.V} {z : D2.Span}
    (hy : ∀ k ∈ Icc z.1 z.2, y ∉ SC.Cover.declBalls x.P.GS 1 [SCB25.bareVtx x.P w k]) :
    ∀ k ∈ Icc z.1 z.2, ∀ y' ∈ SC.Cover.declBalls x.P.GS 1 [D6.vertex x w k],
      y' ∈ σ ↔ y' ∈ insert y σ := by
  intro k hk y' hy'
  have hne : y' ≠ y := fun he => hy k hk (he ▸ hy')
  simp [Finset.mem_insert, hne]

theorem words_work (b : D4.Block d) :
    SC.Phi.words b.work = b.stretch ++ SC.Phi.words [b.terminal] := by
  unfold D4.Block.work SC.Phi.words
  rw [List.filterMap_append, List.filterMap_map]
  congr 1
  exact List.filterMap_some

end Spins

section Main
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)

/-- The demand row of a live uncovered physical demand lies in the terminal menu of its part,
with that part's terminal mark, and the terminal is a word. -/
theorem demand_back {w : Word d x.t} {hs : List (Replay d x.t)} {e : List (Part d x.t)}
    (hdec : e ∈ decoratePre L₀ p x w hs) {I : Part d x.t} {q : D4.Inc d} {y : x.V}
    (hU : Uncov L₀ x w e I q (D4.physical y)) :
    q.2.wd = I.recd.base.tmark ∧ D4.kind (D4.terminal I.hist) ≠ .wall := by
  obtain ⟨-, s, back, hback, htm, -, -, hdem, -⟩ := part_data L₀ p x w hdec hU.1
  have hqb : q ∈ back := hdem q hU.2.1 hU.2.2.1
  have hbf := S3w.back_facts hback
  refine ⟨((hbf.row q hqb).2.1).trans htm.symm, fun hk => ?_⟩
  rw [hbf.wall hk] at hqb
  simp at hqb

/-- **The own `O`/`P` terminal (N2 protection).** -/
theorem own_word_inv (hx : OK (L₀).K ε p x) {w : Word d x.t} (hw : x.P.live w)
    (ρ : Fin x.t → Fin m) {r : Replay d x.t} (hr : r ∈ P7.residual L₀ p x w)
    {bs : List (D4.Block d)} (hbs : bs ∈ D4.group (L₀).block.g r r.work [])
    {e : List (Part d x.t)} (hpre : e ∈ pre L₀ p x w (bs.map (D4.restrictTo (L₀).block.g p.R r)))
    {l : D3.Layer d}
    (hrep : D3.replay Q (L₀).block.g p.R (permanents x.P w) (D3.draw w ρ) r = some l)
    (hlw : l.work = r.work)
    {I : Part d x.t} {q : D4.Inc d} {y : x.V} (hU : Uncov L₀ x w e I q (D4.physical y))
    (hlive : ∃ η, rowValue L₀ p x w e (I.recd, q) η ≠ 0)
    {σ : Finset x.V} (hyσ : y ∉ σ)
    {b : D4.Block d} (hb : b ∈ bs) (hIb : I.hist = D4.restrictTo (L₀).block.g p.R r b)
    {v : WWord d} (hbt : b.terminal = .wd v) (hnc : ∀ i, v.st ≠ .CD i)
    (β : D3.Beta d x.t)
    (hj : P7.joint x w r.src (SC.Phi.words b.work) β = (D8.resolved I).map some) :
    l.free v (D3.physical x w r.src β σ) = l.free v (D3.physical x w r.src β (insert y σ)) := by
  classical
  have hdec := pre_mem L₀ p x w hpre
  have ha : r ∈ finals L₀ p x (permanents x.P w) := (List.mem_filter.mp hr).1
  have hR : 1 ≤ p.R := hx.1
  have hg : 2 ≤ (L₀).block.g := P7.altAgy.plan_g_ge2 hd Q ε h
  have hal := allocate hd hR hg Q ρ ha hrep hbs
  obtain ⟨hblk, -⟩ := S3w.residual_blocks hd hR hg hr hbs
  -- the terminal menu of the own part
  obtain ⟨-, s, back, hback, -, -, hterm, hdem, hres⟩ := part_data L₀ p x w hdec hU.1
  have hqb : q ∈ back := hdem q hU.2.1 hU.2.2.1
  have hti : D4.terminal I.hist = .wd v := by rw [hIb, S3w.restrict_terminal]; exact hbt
  obtain ⟨c, hc, ⟨role, hqc⟩, himg⟩ := own_side L₀ x w hback hti hqb hnc
  -- the joint permutation sends the kept side `c` to the slot of the demand row
  have hleaves : P7.leaves (SC.Phi.words b.work) = D3.keptSides v.st := by
    rw [words_work, hbt]
    unfold P7.leaves
    rw [List.flatMap_append]
    have hst : b.stretch.flatMap (fun u => D3.keptSides u.st) = [] := by
      refine List.flatMap_eq_nil_iff.mpr fun u hu => ?_
      obtain ⟨i, hi⟩ := (hblk b hb).stretchCD u hu
      rw [hi]
      rfl
    rw [hst, List.nil_append]
    simp [SC.Phi.words]
  have hjc : D8.imageSlot x w r.src β c = q.1.slot := by
    apply himg
    rw [← hres, ← hj]
    unfold P7.joint
    rw [hleaves]
  obtain ⟨hpos, hct, ⟨nm, hnm, -⟩, l0, hsl⟩ := sideMenu_data L₀ x w hqc
  -- the index of the demand row is the side window of the terminal
  have hidx : ∃ i, D6.index x I.recd q = some i := by
    by_contra hno
    push Not at hno
    obtain ⟨η, hη⟩ := hlive
    apply hη
    have h0 : D6.index x I.recd q = none := Option.eq_none_iff_forall_ne_some.mpr hno
    unfold rowValue P7.averagedRow
    simp [h0]
  obtain ⟨i, hi⟩ := hidx
  obtain ⟨win, rfl, hw1, hw2, hw3, hw4⟩ := side_index x hi hnm hsl
  -- the site of the demand
  obtain ⟨i', s', path, hpath, hsite, hlegs, -⟩ := pre_shape L₀ p x w hpre hU.1 hU.2.1 hU.2.2.1
  obtain ⟨hne, -⟩ := arms_last x w hpath
  have htag := hU.2.2.2.1
  have hch : q.1.ch = .phys := by
    unfold D4.tagOf at htag
    split at htag
    · assumption
    · obtain ⟨n, -, hn⟩ := Option.map_eq_some_iff.mp htag
      simp [D4.phase, D4.physical] at hn
    · cases htag
  have hyl : path.getLast?.getD x.P.root = y := by
    unfold D4.tagOf at htag
    rw [hch, hsite] at htag
    simp only [Option.map_some, Option.some.injEq, D4.physical, Prod.mk.injEq] at htag
    rw [← htag.1, ConcreteC.vDec_vEnc]
  obtain ⟨⟨i₀, s₀⟩, hphys, hprot, hcp⟩ :=
    site_protected hd Q ε h p x w e I.recd hch hne hlegs hi hlive
  obtain ⟨hi0, hs0⟩ := request_some x w hphys
  -- the terminal word
  have hvb : Item.wd v ∈ b.work := by
    unfold D4.Block.work
    rw [hbt]
    exact List.mem_append_right _ (List.mem_singleton_self _)
  have hvl : Item.wd v ∈ l.work := (hal.word hb (by
    rw [words_work, hbt]; simp [SC.Phi.words])).1
  have hvr : Item.wd v ∈ r.work := hlw ▸ hvl
  obtain ⟨hs1, hord, he1, -, hclean⟩ := P7.altAgy.word_clean L₀ p x w hR hg hw ha hvr
  have hF := hal.valid.mult v hvl
  have hterm' : I.recd.base.term = v.toRec := by rw [hterm, hti]; rfl
  have hpv : v.StPos := ((hblk b hb).words v hvb).2
  have hvc : v.s ≤ c.piv := by
    unfold WWord.StPos at hpv
    cases hvst : v.st with
    | CP c' =>
      rw [hvst] at hc hpv
      simp only [D3.keptSides, List.mem_singleton] at hc
      subst hc
      exact hpv.1
    | CO c1 c2 =>
      rw [hvst] at hc hpv
      simp only [D3.keptSides, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact hpv.2.1
      · exact hpv.2.2.2.1
    | U1 c' =>
      rw [hvst] at hc hpv
      simp only [D3.keptSides, List.mem_singleton] at hc
      subst hc
      exact hpv.1
    | U3 c' j =>
      rw [hvst] at hc hpv
      simp only [D3.keptSides, List.mem_singleton] at hc
      subst hc
      exact hpv.1
    | _ => rw [hvst] at hc; simp [D3.keptSides] at hc
  simp only at hi0 hs0
  have hi0' : i₀ = c.piv := by
    rw [hi0, hw1, hw3, hpos, hterm']
    change v.s + (c.piv - v.s) = c.piv
    omega
  have hk0 : (D2.sideSlot (AH.N.RD8S.slotL (letterAt w ⟨c.piv, hct⟩)) l0).val < d :=
    (D2.sideSlot (AH.N.RD8S.slotL (letterAt w ⟨c.piv, hct⟩)) l0).isLt
  have hs0' : s₀ = D2.sideSlot (AH.N.RD8S.slotL (letterAt w ⟨c.piv, hct⟩)) l0 := by
    apply Fin.ext
    rw [hs0, hw4, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  -- the kept side is the only formal label sent to the demand slot
  have hkept : ∀ hit : i₀ < x.t, ∀ l' : Fin (d - 1),
      D2.sideSlot (AH.N.RD8S.slotL (letterAt w ⟨i₀, hit⟩))
        (if (⟨i₀, hit⟩ : Fin x.t) ∈ r.src.centered then l' else β ⟨i₀, hit⟩ l') = s₀ →
      (⟨i₀, l'⟩ : Side d) ∈ D3.keptSides v.st := by
    intro hit l' hl'
    subst hi0'
    have hjc' := hjc
    unfold D8.imageSlot at hjc'
    rw [dif_pos hct, hsl] at hjc'
    have hfin : D2.sideSlot (AH.N.RD8S.slotL (letterAt w ⟨c.piv, hct⟩))
        (if (⟨c.piv, hct⟩ : Fin x.t) ∈ r.src.centered then c.lab else β ⟨c.piv, hct⟩ c.lab) =
        D2.sideSlot (AH.N.RD8S.slotL (letterAt w ⟨c.piv, hct⟩)) l0 :=
      Fin.ext (Option.some.inj hjc')
    have h1 := sideSlot_inj _ hfin
    have h2 := sideSlot_inj _ (hl'.trans hs0')
    have h3 : (if (⟨c.piv, hit⟩ : Fin x.t) ∈ r.src.centered then l' else β ⟨c.piv, hit⟩ l') =
        (if (⟨c.piv, hct⟩ : Fin x.t) ∈ r.src.centered then c.lab else β ⟨c.piv, hct⟩ c.lab) :=
      h2.trans h1.symm
    have hll : l' = c.lab := by
      split_ifs at h3 with hcen
      · exact h3
      · exact (β ⟨c.piv, hct⟩).injective h3
    rw [hll]
    exact hc
  have hst' : ConcreteD.Idx13.st (Sum.inl win : D6.Index d x.t) = v.s := by
    change (win.1 : ℕ) = v.s
    rw [hw1, hterm']
  have hfin' : ConcreteD.Idx13.st (Sum.inl win : D6.Index d x.t) +
      ConcreteD.Idx13.len (Sum.inl win : D6.Index d x.t) = v.e + 1 := by
    change (win.1 : ℕ) + (win.2.1 : ℕ) = v.e + 1
    rw [hw1, hw2, hterm']
    change v.s + (v.e + 1 - v.s) = v.e + 1
    omega
  rw [hyl] at hprot hcp
  have key := P7.altAgy.onWord_toggle_eq x w hw hs1 hord (by omega) hclean hF hst' hfin' hprot hcp
    hkept σ
  rw [Finset.erase_eq_of_notMem hyσ] at key
  exact key.symm

/-- **The `O`/`P` terminal of another part.** -/
theorem other_word_inv {w : Word d x.t} (hw : x.P.live w) (hR : 1 ≤ p.R)
    {r : Replay d x.t} (ha : r ∈ finals L₀ p x (permanents x.P w))
    {hs : List (Replay d x.t)} {e : List (Part d x.t)} (hdec : e ∈ decoratePre L₀ p x w hs)
    {l : D3.Layer d} {s : Source d x.t} (hvalid : P3.Coordinates.Valid s l)
    (hlw : l.work = r.work)
    {I : Part d x.t} {q : D4.Inc d} {y : x.V} (hU : Uncov L₀ x w e I q (D4.physical y))
    {σ : Finset x.V} (hσS : σ ⊆ x.P.S) (hσ'S : insert y σ ⊆ x.P.S)
    {J : Part d x.t} (hJ : J ∈ e) {v : WWord d} (hti : D4.terminal J.hist = .wd v)
    (hk : (∃ c, v.st = .CP c) ∨ ∃ c₁ c₂, v.st = .CO c₁ c₂)
    (hvl : Item.wd v ∈ l.work) (hguard : q.2.wd ≠ J.recd.base.tmark) (β : D3.Beta d x.t) :
    l.free v (D3.physical x w s β σ) = l.free v (D3.physical x w s β (insert y σ)) := by
  classical
  have hg : 2 ≤ (L₀).block.g := P7.altAgy.plan_g_ge2 hd Q ε h
  obtain ⟨-, -, -, -, -, htk, hterm, -, -⟩ := part_data L₀ p x w hdec hJ
  obtain ⟨D, hD, howner, hfaces⟩ := decl_word L₀ x w (I := J.recd) hti
  have htk' : J.recd.base.tkind = .O ∨ J.recd.base.tkind = .P := by
    rw [htk, hti]
    rcases hk with ⟨c, hc⟩ | ⟨c₁, c₂, hc⟩
    · right
      change kindOf v.st = .P
      rw [hc]
      rfl
    · left
      change kindOf v.st = .O
      rw [hc]
      rfl
  have hy := uncov_stars L₀ x w hU (decls_mem L₀ x w hJ hD) (howner ▸ hguard)
    (fun f hf => hfaces ▸ terminalFaces_stars L₀ x w htk' f hf)
  have hterm' : J.recd.base.term = v.toRec := by rw [hterm, hti]; rfl
  rw [hterm'] at hy
  have hvr : Item.wd v ∈ r.work := hlw ▸ hvl
  obtain ⟨-, hord, he1, -, -⟩ := P7.altAgy.word_clean L₀ p x w hR hg hw ha hvr
  have hkf : D3.keptForward v.st = [] := by
    rcases hk with ⟨c, hc⟩ | ⟨c₁, c₂, hc⟩ <;> rw [hc] <;> rfl
  exact P7.altAgy.stars_cover_onSpan x w hw (z := (v.s, v.e)) hord (by omega)
    (onWord_onSpan (hvalid.mult v hvl) hkf) hσS hσ'S (star_agree x w hy)

/-- **A free word of a block.** -/
theorem free_inv (hx : OK (L₀).K ε p x) {w : Word d x.t} (hw : x.P.live w)
    (ρ : Fin x.t → Fin m) {r : Replay d x.t} (hr : r ∈ P7.residual L₀ p x w)
    {bs : List (D4.Block d)} (hbs : bs ∈ D4.group (L₀).block.g r r.work [])
    {e : List (Part d x.t)} (hpre : e ∈ pre L₀ p x w (bs.map (D4.restrictTo (L₀).block.g p.R r)))
    {l : D3.Layer d}
    (hrep : D3.replay Q (L₀).block.g p.R (permanents x.P w) (D3.draw w ρ) r = some l)
    (hlw : l.work = r.work)
    {I : Part d x.t} {q : D4.Inc d} {y : x.V} (hU : Uncov L₀ x w e I q (D4.physical y))
    (hlive : ∃ η, rowValue L₀ p x w e (I.recd, q) η ≠ 0)
    {σ : Finset x.V} (hyσ : y ∉ σ) (hσS : σ ⊆ x.P.S) (hσ'S : insert y σ ⊆ x.P.S)
    {b : D4.Block d} (hb : b ∈ bs) {J : Part d x.t} (hJ : J ∈ e)
    (hJb : J.hist = D4.restrictTo (L₀).block.g p.R r b)
    (β : D3.Beta d x.t)
    (hj : P7.joint x w r.src (SC.Phi.words b.work) β = (D8.resolved J).map some)
    {v : WWord d} (hv : v ∈ SC.Phi.words b.work) :
    l.free v (D3.physical x w r.src β σ) = l.free v (D3.physical x w r.src β (insert y σ)) := by
  classical
  have hdec := pre_mem L₀ p x w hpre
  have ha : r ∈ finals L₀ p x (permanents x.P w) := (List.mem_filter.mp hr).1
  have hR : 1 ≤ p.R := hx.1
  have hg : 2 ≤ (L₀).block.g := P7.altAgy.plan_g_ge2 hd Q ε h
  have hal := allocate hd hR hg Q ρ ha hrep hbs
  have ha' : r ∈ P3.layer L₀ p x w (rounds L₀ p x (permanents x.P w)) := ha
  obtain ⟨hblk, -⟩ := S3w.residual_blocks hd hR hg hr hbs
  have hvl := (hal.word hb hv).1
  have hvr : Item.wd v ∈ r.work := hlw ▸ hvl
  have hfin := D3.finished L₀ p x (permanents x.P w) r ha
  have hunf : v.st.unfinished = false := by
    unfold unfinishedAny at hfin
    have h1 := List.any_eq_false.mp hfin _ hvr
    simpa [Item.isUnf] using h1
  -- a word with a kept side is the terminal of its block
  have hterm_of : ∀ c, c ∈ D3.keptSides v.st → b.terminal = .wd v := by
    intro c hc
    rw [words_work] at hv
    rcases List.mem_append.mp hv with hv' | hv'
    · obtain ⟨i, hi⟩ := (hblk b hb).stretchCD v hv'
      rw [hi] at hc
      simp [D3.keptSides] at hc
    · cases hbt : b.terminal with
      | ob => rw [hbt] at hv'; simp [SC.Phi.words] at hv'
      | wd u =>
        rw [hbt] at hv'
        simp [SC.Phi.words] at hv'
        rw [hv']
  have hside : ∀ c, c ∈ D3.keptSides v.st → (∀ i, v.st ≠ .CD i) →
      ((∃ c, v.st = .CP c) ∨ ∃ c₁ c₂, v.st = .CO c₁ c₂) →
      l.free v (D3.physical x w r.src β σ) = l.free v (D3.physical x w r.src β (insert y σ)) := by
    intro c hc hnc hk
    have hbt := hterm_of c hc
    have hti : D4.terminal J.hist = .wd v := by rw [hJb, S3w.restrict_terminal]; exact hbt
    by_cases hown : q.2.wd = J.recd.base.tmark
    · -- the own part
      have hqI := (demand_back hd Q ε h p x hdec hU).1
      have hJI : J = I := tmark_inj L₀ p x w hd hR hg hr hbs hdec hJ hU.1 (hown.symm.trans hqI)
      subst hJI
      exact own_word_inv hd Q ε h p x hx hw ρ hr hbs hpre hrep hlw hU hlive hyσ hb hJb hbt hnc β hj
    · exact other_word_inv hd Q ε h p x hw hR ha hdec hal.valid hlw hU hσS hσ'S hJ hti hk hvl
        hown β
  cases hst : v.st with
  | U1 _ => rw [hst] at hunf; cases hunf
  | U2 _ _ => rw [hst] at hunf; cases hunf
  | U3 _ _ => rw [hst] at hunf; cases hunf
  | CD i =>
    exact P7.altAgy.cd_free_const Q L₀ p x w hR hg ρ _ r ha' l hrep v hvl i hst _ _
  | CP c =>
    exact hside c (by rw [hst]; simp [D3.keptSides]) (fun i h => by rw [hst] at h; cases h)
      (Or.inl ⟨c, hst⟩)
  | CO c₁ c₂ =>
    exact hside c₁ (by rw [hst]; simp [D3.keptSides]) (fun i h => by rw [hst] at h; cases h)
      (Or.inr ⟨c₁, c₂, hst⟩)

/-- **A frozen wall table allocated to a block.** -/
theorem frozen_inv (hx : OK (L₀).K ε p x) {w : Word d x.t} (hw : x.P.live w)
    (ρ : Fin x.t → Fin m) {r : Replay d x.t} (hr : r ∈ P7.residual L₀ p x w)
    {bs : List (D4.Block d)} (hbs : bs ∈ D4.group (L₀).block.g r r.work [])
    {e : List (Part d x.t)} (hpre : e ∈ pre L₀ p x w (bs.map (D4.restrictTo (L₀).block.g p.R r)))
    {l : D3.Layer d}
    (hrep : D3.replay Q (L₀).block.g p.R (permanents x.P w) (D3.draw w ρ) r = some l)
    (hlw : l.work = r.work)
    {I : Part d x.t} {q : D4.Inc d} {y : x.V} (hU : Uncov L₀ x w e I q (D4.physical y))
    {σ : Finset x.V} (hσS : σ ⊆ x.P.S) (hσ'S : insert y σ ⊆ x.P.S)
    {b : D4.Block d} (hb : b ∈ bs) {J : Part d x.t} (hJ : J ∈ e)
    (hJb : J.hist = D4.restrictTo (L₀).block.g p.R r b)
    (β : D3.Beta d x.t) {zF : D2.Span × D3.Table d} (hz : zF ∈ allocated l b) :
    zF.2 (D3.physical x w r.src β σ) = zF.2 (D3.physical x w r.src β (insert y σ)) := by
  classical
  have hdec := pre_mem L₀ p x w hpre
  have ha : r ∈ finals L₀ p x (permanents x.P w) := (List.mem_filter.mp hr).1
  have hR : 1 ≤ p.R := hx.1
  have hg : 2 ≤ (L₀).block.g := P7.altAgy.plan_g_ge2 hd Q ε h
  have hal := allocate hd hR hg Q ρ ha hrep hbs
  have ha' : r ∈ P3.layer L₀ p x w (rounds L₀ p x (permanents x.P w)) := ha
  have hinv : SC.Phi.Inv (L₀).block.g r.work := (P3.layer_valid p x L₀ w hR hg ha').1
  have hbd : ∀ y ∈ r.work, y.hi ≤ x.t := P7.Stretch.bounds_layer hR hg ha'
  have hgap := P3.Barrier.all_gaps hinv.gap hinv.lohi
  obtain ⟨hzl, henc⟩ := List.mem_filter.mp hz
  have henc' : b.span.1 ≤ zF.1.1 ∧ zF.1.2 ≤ b.span.2 := of_decide_eq_true henc
  obtain ⟨-, hzord, hheld⟩ := hal.valid.fixed zF hzl
  obtain ⟨y0, hy0, hh0⟩ := hheld zF.1.1 (mem_Icc.mpr ⟨le_rfl, hzord⟩)
  obtain ⟨y1, hy1, hh1⟩ := hheld zF.1.2 (mem_Icc.mpr ⟨hzord, le_rfl⟩)
  obtain ⟨hob0, hreg0⟩ := P4.at_ob.mp hh0
  obtain ⟨-, hreg1⟩ := P4.at_ob.mp hh1
  have hle : zF.1.2 ≤ x.t := (mem_Icc.mp hreg1).2.trans (hbd y1 (hlw ▸ hy1))
  obtain ⟨-, hobo, hwdo⟩ := P7.altAgy.group_block_origin x hinv hbd (pre := []) (ws := [])
    (by simp) hbs b hb
  cases hbt : b.terminal with
  | wd u =>
    exfalso
    obtain ⟨-, hsep⟩ := hwdo u hbt
    have hm := mem_Icc.mp hreg0
    rcases hsep y0 (hlw ▸ hy0) hob0 with h1 | h1 <;> simp only [P4.loc] at hm <;> omega
  | ob f e' att' =>
    have hti : D4.terminal J.hist = .ob f e' att' := by
      rw [hJb, S3w.restrict_terminal]; exact hbt
    -- another part: the owner guard passes
    have hguard : q.2.wd ≠ J.recd.base.tmark := by
      intro heq
      obtain ⟨hqI, hkI⟩ := demand_back hd Q ε h p x hdec hU
      have hJI : J = I := tmark_inj L₀ p x w hd hR hg hr hbs hdec hJ hU.1 (heq.symm.trans hqI)
      subst hJI
      exact hkI (by rw [hti]; rfl)
    have hspan2 : b.span.2 = e' := by
      unfold D4.Block.span
      rw [hbt]
      rfl
    rcases P7.altAgy.frozen_spans_cover Q L₀ p x w hd hR hg ρ _ r ha' l hrep zF hzl with
      hc | ⟨hfix, hon, hdisj⟩ | ⟨lo, hi, att, hob, ra, hra, hon, hraord, h1, h2, h3, h4⟩
    · exact hc _ _
    · -- an active fixed span, declared by its part
      have hsep : (bs.map D4.Block.span).Pairwise (P4.Apart (L₀).block.g) :=
        (S3w.residual_blocks hd hR hg hr hbs).2
      have hacc : P4.Account p.R r := P4.accounts hd p x L₀ w hR hg ha'
      have hcov := hal.covers_work hd hR hg ha hbs
      have hcover : ∀ i ∈ D2.support p.R r.src, P4.Has (bs.map D4.Block.span) i := by
        intro i hi
        obtain ⟨_, hm, hiy⟩ := P4.Account.cover hacc i hi
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hm
        cases y with
        | wd v => exact hcov.free v hy i hiy
        | ob lo hi' att =>
          exact hcov.paid i (P4.Account.paid hacc i hi ⟨_, hy, (P4.at_ob).mpr ⟨rfl, hiy⟩⟩)
      obtain ⟨i, hi1, hi2⟩ := Finset.not_disjoint_iff.mp hdisj
      have hib : i ∈ Icc b.span.1 b.span.2 := by
        have := mem_Icc.mp hi2
        exact mem_Icc.mpr ⟨henc'.1.trans this.1, this.2.trans henc'.2⟩
      have hrest := (P7.Shuffle.support_restrict hal.source_mem (by omega) hsep hcover
        (List.mem_map_of_mem hb) i).mpr ⟨hi1, hib⟩
      have hfixJ : zF.1 ∈ J.hist.fixed := by
        rw [hJb]
        refine List.mem_filter.mpr ⟨hfix, ?_⟩
        simp only [henc, Bool.true_and, Bool.not_eq_eq_eq_not, Bool.not_true,
          decide_eq_false_iff_not]
        exact Finset.not_disjoint_iff.mpr ⟨i, hrest, hi2⟩
      obtain ⟨D, hD, howner, hfaces⟩ := decl_fixed L₀ x w (I := J.recd) hti hfixJ
      have hy := uncov_stars L₀ x w hU (decls_mem L₀ x w hJ hD) (howner ▸ hguard)
        (fun f hf => hfaces ▸ hf)
      exact P7.altAgy.stars_cover_onSpan x w hw hzord hle hon hσS hσ'S (star_agree x w hy)
    · -- an attachment of the wall, declared by its part
      obtain ⟨lo₁, hi₁, att₁, stop₁, hm₁, hws₁, hatt₁⟩ :=
        wall_terminal r.work [] bs hbs b hb f e' att' hbt
      obtain ⟨lo₂, hi₂, att₂, stop₂, hm₂, hws₂, hstr₂, hsep₂⟩ := hobo f e' att' hbt
      obtain ⟨hl₁, hfe, -⟩ := P5.wall_bounds hws₁
      obtain ⟨hl₂, -, -⟩ := P5.wall_bounds hws₂
      have he₁ : e' ≤ hi₁ := wallSpans_hi hws₁ (hinv.lohi _ hm₁) (hbd _ hm₁)
      have he₂ : e' ≤ hi₂ := wallSpans_hi hws₂ (hinv.lohi _ hm₂) (hbd _ hm₂)
      have h12 := item_eq_of_meet hgap hm₁ hm₂ (i := f) ⟨hl₁, hfe.trans he₁⟩ ⟨hl₂, hfe.trans he₂⟩
      simp only [Item.ob.injEq] at h12
      obtain ⟨rfl, rfl, rfl⟩ := h12
      have hob' : Item.ob lo hi att ∈ r.work := hlw ▸ hob
      have hlo : lo₁ ≤ lo := by
        rcases hsep₂ _ hob' rfl with h5 | h5
        · simp only [Item.hi] at h5
          omega
        · exact h5
      have hm1 : (Item.ob lo hi att).lo ≤ zF.1.1 ∧ zF.1.1 ≤ (Item.ob lo hi att).hi := by
        simp only [Item.lo, Item.hi]
        omega
      have hm2 : (Item.ob lo₁ hi₁ att₁).lo ≤ zF.1.1 ∧ zF.1.1 ≤ (Item.ob lo₁ hi₁ att₁).hi := by
        simp only [Item.lo, Item.hi]
        rw [hspan2] at henc'
        omega
      have hmeet := item_eq_of_meet hgap hob' hm₁ hm1 hm2
      simp only [Item.ob.injEq] at hmeet
      obtain ⟨rfl, rfl, rfl⟩ := hmeet
      have hf : f ≤ zF.1.1 := by
        by_cases hsn : b.stretch = []
        · have hs1 : b.span.1 = f := by
            unfold D4.Block.span
            rw [hsn, hbt]
            rfl
          omega
        · rw [hstr₂ hsn]
          exact h1
      have hra' : ra ∈ att' := by
        rw [hatt₁]
        refine List.mem_filter.mpr ⟨hra, ?_⟩
        simp only [D4.enclosed, decide_eq_true_eq]
        constructor <;> omega
      obtain ⟨D, hD, howner, hfaces⟩ := decl_att L₀ x w (I := J.recd) hti hra'
      have hy := uncov_stars L₀ x w hU (decls_mem L₀ x w hJ hD) (howner ▸ hguard)
        (fun f hf => hfaces ▸ hf)
      exact P7.altAgy.stars_cover_onSpan x w hw (z := (ra.s, ra.e)) hraord (by omega) hon
        hσS hσ'S (star_agree x w hy)

/-- **4b (`locality_tables`), proved.** -/
theorem localityTables_proof : LocalityTables hd Q ε h p x := by
  classical
  intro hx w hw ρ e he I q y hU hlive σ hyσ hσ hσ1
  obtain ⟨r, hr, bs, hbs, hpre⟩ := he
  have hdec := pre_mem L₀ p x w hpre
  have ha : r ∈ finals L₀ p x (permanents x.P w) := (List.mem_filter.mp hr).1
  have hR : 1 ≤ p.R := hx.1
  have hg : 2 ≤ (L₀).block.g := P7.altAgy.plan_g_ge2 hd Q ε h
  obtain ⟨l, hl, hrep, hlw, -⟩ := P7.local_replay Q hd L₀ p x _ (D3.draw w ρ) r ha
  have hal := allocate hd hR hg Q ρ ha hrep hbs
  have htab : ∀ b ∈ bs, Tables x w L₀ p Q ρ r l b := by
    intro b hb
    have hc := hal.covers_work hd hR hg ha hbs
    have ha' : r ∈ P3.layer L₀ p x w (rounds L₀ p x (permanents x.P w)) := ha
    obtain ⟨ys, hy, _⟩ := P7.Shuffle.follows_induction hd hR hg hal.sorted hb
      (fun s hs hcs => P7.Shuffle.init_tracks hd hR hg hal.sorted hb hs hcs) ha' hc
    exact P7.Shuffle.tables_of_follows Q x w L₀ p ρ hy hrep (hal.inside b hb)
  have hσS : σ ⊆ x.P.S := (Finset.mem_powerset.mp (Finset.mem_filter.mp hσ).1)
  have hσ'S : insert y σ ⊆ x.P.S := (Finset.mem_powerset.mp (Finset.mem_filter.mp hσ1).1)
  have hhist := decoratePre_hist L₀ p x w hdec
  apply congrArg List.prod
  refine List.map_congr_left fun J hJ => ?_
  obtain ⟨b, hb, hJb⟩ : ∃ b ∈ bs, J.hist = D4.restrictTo (L₀).block.g p.R r b := by
    have hm : J.hist ∈ bs.map (D4.restrictTo (L₀).block.g p.R r) := by
      rw [← hhist]
      exact List.mem_map_of_mem hJ
    obtain ⟨b, hb, he⟩ := List.mem_map.mp hm
    exact ⟨b, hb, he.symm⟩
  unfold P7.slotProduct
  rw [hJb, joint_block L₀ p x w Q ρ hal hb (htab b hb) σ,
    joint_block L₀ p x w Q ρ hal hb (htab b hb) (insert y σ)]
  congr 1
  unfold P7.betaMean
  congr 1
  refine Finset.sum_congr rfl fun β _ => ?_
  dsimp only
  split_ifs with hj
  · congr 1
    unfold piece
    congr 1
    · apply congrArg List.prod
      refine List.map_congr_left fun v hv => ?_
      exact free_inv hd Q ε h p x hx hw ρ hr hbs hpre hrep hlw hU hlive hyσ hσS hσ'S hb hJ
        hJb β hj hv
    · apply congrArg List.prod
      refine List.map_congr_left fun zF hzF => ?_
      exact frozen_inv hd Q ε h p x hx hw ρ hr hbs hpre hrep hlw hU hσS hσ'S hb hJ
        hJb β hzF
  · rfl

end Main

end CritFPTAS.CA1V2J.P7K.S4
end
