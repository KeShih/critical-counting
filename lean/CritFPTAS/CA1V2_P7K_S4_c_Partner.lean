import CritFPTAS.CA1V2_P7K_S4_c_N2

/-!
# CA-1 v2, P7K, Step 4 (piece 4c, physical half: the partner of an `O` demand)

Let `q` be a live uncovered physical demand at `y` in a part with an `O` terminal `CO a b`, and `q'`
the other terminal row (`D4.terminalRows`, CA1V2_D4.lean:376). The two sides are distinct
(`WWord.StPos`, via `S3w.residual_blocks`), so by `D4.pairOK` the physical labels of the two rows
differ, and each is a counterpart of the other in the common window of the word
(`D6.counterparts`, CA1V2_D6.lean:200). By N2 (`n2_lab`, `n2_protect`, `n2_root`) the site `y`
labels no word of the active cut of `q'`, is not its pivot and not its slot root. Hence every spin
read of `q'` (its vacancy, direct pin, and all its heat-bath values) avoids `y` (`partner_row`).
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P7K.S4c
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words
open ConcreteC (vEnc vDec)
open P7K.S4 (rowValue flipTo Uncov decls PreOf PairCtx)

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {d m : ℕ}

section Helpers
variable (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)

theorem heat_of_sig (K : PhiConst2) (D : D8.SlotD x.V d) (s : D8.Deform d) (pins : D8.Mask d)
    {σ₁ σ₂ : Finset x.V} (g : Option ℕ) (z : SC.Proj.Pos (d - 1)) (pm : D8.Dart x → Bool)
    (hb : decide (D.u ∈ σ₁) = decide (D.u ∈ σ₂)) (hτ : D8.sigTD D σ₁ = D8.sigTD D σ₂) :
    D8.heat x K D s pins σ₁ g z pm = D8.heat x K D s pins σ₂ g z pm := by
  unfold D8.heat
  rw [hb, hτ]

/-- A label of a slot tree is the label of a word of its cut. -/
theorem slot_lab_word (hd : 2 ≤ d) {i : D6.Index d x.t} {c : D6.Label d}
    (hph : D6.physical x w i = some c) {n : ℕ} {γ : SC.Proj.Pos (d - 1)} {v : x.V}
    (hroot : ([] : List (Fin (d - 1 + 1 + 1))) ∈ (D8.slot x w i n).c.S)
    (h : CompT11.layLab (D8.slot x w i n).c γ = some v) :
    ∃ β ∈ (D6.cut x w i (some c)).S ∪ (D6.cut x w i (some c)).P,
      (D6.cut x w i (some c)).lab β = v := by
  obtain ⟨β, hβ, -, hlab⟩ := CompT11.layLab_word_t11 (D8.slot x w i n).c hroot h
  obtain ⟨n', rfl⟩ : ∃ n', d = n' + 1 := ⟨d - 1, by omega⟩
  have hDc : (D8.slot x w i n).c = SCLevels.truncCut (D6.cut x w i (some c)) n := by
    simp [D8.slot, D8.cutC, hph]
  rw [hDc] at hβ hlab
  refine ⟨β, ?_, hlab⟩
  simp only [SCLevels.truncCut, Finset.mem_union, Finset.mem_filter] at hβ
  rcases hβ with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩
  · exact Finset.mem_union_left _ h1
  · exact Finset.mem_union_right _ h1
  · exact Finset.mem_union_left _ h1

/-- The terminal word of a part of a residual grouping. -/
theorem part_terminal_word (hd : 2 ≤ d) (hR : 1 ≤ p.R) (hg : 2 ≤ L.block.g) {r : Replay d x.t}
    (hres : r ∈ P7.residual L p x w) {bs : List (D4.Block d)}
    (hbs : bs ∈ D4.group L.block.g r r.work [])
    {e : List (Part d x.t)} (he : e ∈ decoratePre L p x w (bs.map (D4.restrictTo L.block.g p.R r)))
    {J : Part d x.t} (hJ : J ∈ e) {u : WWord d} (ht : D4.terminal J.hist = .wd u) :
    u.StPos ∧ u.e + L.block.g < x.t ∧ J.recd.base.term = u.toRec := by
  obtain ⟨h, hh, F, hF, rs, ms, qs, hqs, rfl⟩ := part_frame L p x w he hJ
  obtain ⟨s, front, hfront, back, hback, hrows, hFh, hFrec⟩ := frame_rows hF
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hh
  obtain ⟨hblk, -⟩ := S3w.residual_blocks hd hR hg hres hbs
  have ht' : D4.terminal (D4.restrictTo L.block.g p.R r b) = .wd u := by
    have : (D4.emit L x w ms { F with recd := D4.project F.recd.base qs }).hist = F.hist := rfl
    rw [this, hFh] at ht
    exact ht
  have hbt : b.terminal = .wd u := by rw [← S3w.restrict_terminal L.block.g p.R r b]; exact ht'
  have hmem : Item.wd u ∈ b.work := by rw [D4.Block.work, ← hbt]; simp
  refine ⟨((hblk b hb).words u hmem).2, (hblk b hb).termT u hbt, ?_⟩
  change F.recd.base.term = _
  rw [hFrec]
  change D4.termRec p.R (D4.restrictTo L.block.g p.R r b).src
    (D4.terminal (D4.restrictTo L.block.g p.R r b)) = _
  rw [ht']
  rfl

end Helpers

section Partner
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)

theorem side_eq {a b : Side d} (h1 : a.piv = b.piv) (h2 : a.lab = b.lab) : a = b := by
  cases a; cases b; simp_all

theorem phys_ch {q : D4.Inc d} {y : x.V} (htag : D4.tagOf x q.1 = some (D4.physical y)) :
    q.1.ch = .phys := by
  unfold D4.tagOf at htag
  split at htag
  · assumption
  · obtain ⟨n, -, hn⟩ := Option.map_eq_some_iff.mp htag
    simp [D4.phase, D4.physical] at hn
  · cases htag

/-- **The partner of a live uncovered physical demand in an `O` word does not read its site.** -/
theorem partner_row (hx : OK (L₀).K ε p x) {w : Word d x.t} (hw : x.P.live w)
    {e : List (Part d x.t)} (he : PreOf hd Q ε h p x w e) {I : Part d x.t} {q : D4.Inc d}
    {y : x.V} (hU : Uncov L₀ x w e I q (D4.physical y))
    (hlive : ∃ η, rowValue L₀ p x w e (I.recd, q) η ≠ 0)
    {q' : D4.Inc d} (hq' : q' ∈ D4.rows I.recd) (hc' : q'.1.ch ≠ .stop) (hne : q' ≠ q)
    {η : Ω L₀ p x} (hctx : PairCtx L₀ p x y η.1) :
    rowValue L₀ p x w e (I.recd, q') (flipTo L₀ p x (insert y η.1.1) η) =
      rowValue L₀ p x w e (I.recd, q') η := by
  obtain ⟨r, hr, bs, hbs, hpre⟩ := he
  have hdec := S4.pre_mem L₀ p x w hpre
  have hR : 1 ≤ p.R := hx.1
  have hg := S3w.plan_gap_two hd Q ε h
  have hK : (D6.Grid L₀ p x).Ok := (P6.grid hd Q ε h p x).2.1
  obtain ⟨hI, hq, hdq, htag, -⟩ := hU
  have hqch : q.1.ch = .phys := phys_ch x htag
  have hqns : q.1.ch ≠ .stop := by rw [hqch]; intro h0; cases h0
  -- the frame of `I`
  obtain ⟨h0, hh0, F, hF, rs, ms, qs, hqs, hIeq⟩ := part_frame L₀ p x w hdec hI
  obtain ⟨s, front, hfront, back, hback, hrows, hFh, hFrec⟩ := frame_rows hF
  have hrowsI : D4.rows I.recd = qs := by rw [hIeq]; exact rows_emit_project L₀ x w ms qs F
  have h2 := product_forall₂ hqs
  have hqqs : q ∈ qs := hrowsI ▸ hq
  have hq'qs : q' ∈ qs := hrowsI ▸ hq'
  obtain ⟨q0, hq0, hsame0⟩ := S3w.forall₂_mem h2 hqqs
  have hqq0 : q = q0 := wired_eq_of_ne_mat hsame0 (by
    rw [← (wired_same hsame0).ch, hqch]; intro h0; cases h0)
  subst hqq0
  obtain ⟨q1, hq1, hsame1⟩ := S3w.forall₂_mem h2 hq'qs
  have hs1 := wired_same hsame1
  rw [hrows] at hq0 hq1
  have hqb : q ∈ back := (List.mem_append.mp hq0).resolve_left fun hm => hqns (front_stop hfront hm)
  have hq1b : q1 ∈ back := (List.mem_append.mp hq1).resolve_left fun hm =>
    hc' (hs1.ch.trans (front_stop hfront hm))
  have hq1q : q1 ≠ q := by
    rintro rfl
    exact hne (wired_eq_of_ne_mat hsame1 (by rw [hqch]; intro h0; cases h0))
  rcases back_cases hback with hb0 | ⟨r0, hb1⟩ | ⟨u, a', b', r1, r2, ht, hst, hb2, hpair, hr1, hr2⟩
  · rw [hb0] at hqb; simp at hqb
  · rw [hb1] at hqb hq1b
    exact absurd ((List.mem_singleton.mp hq1b).trans (List.mem_singleton.mp hqb).symm) hq1q
  -- the `O` pair
  have htI : D4.terminal I.hist = .wd u := by
    rw [hIeq]; change D4.terminal F.hist = _; rw [hFh]; exact ht
  obtain ⟨hpos, hte, hterm⟩ := part_terminal_word L₀ p x w hd hR hg hr hbs hdec hI htI
  unfold WWord.StPos at hpos
  rw [hst] at hpos
  obtain ⟨hab, ha1, ha2, hb1', hb2'⟩ := hpos
  obtain ⟨-, hnm1, hpos1, -, -⟩ := S3w.sideMenu_facts hr1
  obtain ⟨-, hnm2, hpos2, -, -⟩ := S3w.sideMenu_facts hr2
  rw [hb2] at hqb hq1b
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hqb hq1b
  -- the two rows are the two sides, in some order
  have hpair' : ∀ {t t' : D4.Inc d}, (t = r1 ∧ t' = r2) ∨ (t = r2 ∧ t' = r1) →
      t.1.pos = t'.1.pos → t.1.slot = t'.1.slot → False := by
    intro t t' htt hp hsl
    have hpiv : a'.piv = b'.piv := by
      rcases htt with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [← hpos1, ← hpos2]; exact hp
      · rw [← hpos1, ← hpos2]; exact hp.symm
    have hsl' : r1.1.slot = r2.1.slot := by
      rcases htt with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hsl
      · exact hsl.symm
    have hlab := (hpair.1 hpiv).mpr hsl'
    exact hab (side_eq hpiv hlab)
  have hqq1 : (q = r1 ∧ q1 = r2) ∨ (q = r2 ∧ q1 = r1) := by
    rcases hqb with rfl | rfl <;> rcases hq1b with rfl | rfl
    · exact absurd rfl hq1q
    · exact .inl ⟨rfl, rfl⟩
    · exact .inr ⟨rfl, rfl⟩
    · exact absurd rfl hq1q
  -- liveness: the site is the label of an interior word with no comparisons
  obtain ⟨η₀, hη₀⟩ := hlive
  have hnode : ∃ i, D6.index x I.recd q = some i ∧ ∃ (n : ℕ) (s₀ : D8.Deform d),
      ∃ z ∈ SC.Proj.nodes (D8.layout x (D6.Grid L₀ p x) (D8.slot x w i n) s₀),
        D8.arm x (D8.slot x w i n) z = some (D4.mainLeg q.1) := by
    by_contra hno
    push Not at hno
    exact hη₀ (rowValue_zero_of_nodes hd Q ε h p x w η₀ e I.recd hqch
      (fun i hi n s₀ z hz => hno i hi n s₀ z hz))
  obtain ⟨ia, hia, n₀, s₀, z₀, hz₀, harm₀⟩ := hnode
  have hnmq : ∃ nm, q.2.nm = some nm := by
    rcases hqq1 with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact ⟨_, hnm1⟩
    · exact ⟨_, hnm2⟩
  obtain ⟨nmq, hnmq⟩ := hnmq
  obtain ⟨wa, ka, rfl, -, hwa1, hwa2, -, -⟩ := index_inl x hia hnmq
  obtain ⟨a, hpha, hWa, ba, hba, hcmpa, hza⟩ := side_word hd Q ε h p x w rfl hz₀
  obtain ⟨-, -, path, -, hsite, hlegs, -⟩ := S4.pre_shape L₀ p x w hpre hI hq hdq
  have hyz : D8.zVD (D8.slot x w (.inl wa) n₀) z₀ = y := by
    have hpn : path ≠ [] := by
      intro h0; rw [h0] at hlegs; simp [D4.mainLeg, hlegs] at harm₀
      unfold D8.arm at harm₀
      obtain ⟨A, hA, hAe⟩ := Option.map_eq_some_iff.mp harm₀
      obtain ⟨hAh, -, -⟩ := armOf_prefix x hA
      simp at hAe
      rw [hAe] at hAh
      simp at hAh
    have hml : D4.mainLeg q.1 = path.map vEnc := by simp [D4.mainLeg, hlegs]
    rw [hml] at harm₀
    rw [S4.zVD_of_arm x hpn harm₀]
    unfold D4.tagOf at htag
    rw [hqch, hsite] at htag
    simp only [Option.map_some, Option.some.injEq, D4.physical, Prod.mk.injEq] at htag
    rw [← htag.1, ConcreteC.vDec_vEnc]
  rw [hyz] at hza
  -- the physical label of `q`
  obtain ⟨hapos, haslot, -⟩ := term_row_physical L₀ p x w hd hR hg hr hbs hdec hI hq hqns hia hpha
  obtain ⟨-, -, hasides, -, -⟩ := request_some x w hpha
  -- the window of the word
  have hst_a : ConcreteD.Idx13.st (Sum.inl wa : D6.Index d x.t) = u.s := by
    change wa.1.val = u.s; rw [hwa1, hterm]
  have hlen_a : ConcreteD.Idx13.len (Sum.inl wa : D6.Index d x.t) = u.e + 1 - u.s := by
    change wa.2.1.val = _; rw [hwa2, hterm]; try rfl
  have hposq : u.s ≤ q.1.pos ∧ q.1.pos ≤ u.e := by
    rcases hqq1 with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · rw [hpos1]; exact ⟨ha1, ha2⟩
    · rw [hpos2]; exact ⟨hb1', hb2'⟩
  have hposq' : u.s ≤ q'.1.pos ∧ q'.1.pos ≤ u.e := by
    rw [hs1.pos]
    rcases hqq1 with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · rw [hpos2]; exact ⟨hb1', hb2'⟩
    · rw [hpos1]; exact ⟨ha1, ha2⟩
  -- the site is no pivot of the window
  have hyv : y ≠ D6.vertex x w q'.1.pos := by
    rw [hza]
    exact n2_protect x w hcmpa (by rw [hst_a]; omega) (by rw [hst_a, hlen_a]; omega) (by omega)
  have hbare := SCB25.bare_path_props x.P w ((SC.KID.bare_path_simple x.P w).1 hw)
  -- the counterparts
  have hcounter : ∀ ib, D6.index x I.recd q' = some ib → ∀ c, D6.physical x w ib = some c →
      ∃ wb, ib = .inl wb ∧ c ∈ D6.counterparts x w (.inl wa) a ∧ a ∈ D6.counterparts x w ib c := by
    intro ib hib c hphc
    have hnmq' : ∃ nm, q'.2.nm = some nm := by
      rw [hs1.nm]
      rcases hqq1 with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · exact ⟨_, hnm2⟩
      · exact ⟨_, hnm1⟩
    obtain ⟨nmq', hnmq'⟩ := hnmq'
    obtain ⟨wb, kb, rfl, -, hwb1, hwb2, -, -⟩ := index_inl x hib hnmq'
    obtain ⟨hcpos, hcslot, -⟩ := term_row_physical L₀ p x w hd hR hg hr hbs hdec hI hq' hc' hib hphc
    obtain ⟨-, -, hcsides, -, -⟩ := request_some x w hphc
    have hst_b : ConcreteD.Idx13.st (Sum.inl wb : D6.Index d x.t) = u.s := by
      change wb.1.val = u.s; rw [hwb1, hterm]
    have hlen_b : ConcreteD.Idx13.len (Sum.inl wb : D6.Index d x.t) = u.e + 1 - u.s := by
      change wb.2.1.val = _; rw [hwb2, hterm]; try rfl
    have hca : c ≠ a := by
      intro hca
      have hp : q1.1.pos = q.1.pos := by rw [← hs1.pos, ← hcpos, hca, hapos]
      have hsl : q1.1.slot = q.1.slot := by rw [← hs1.slot, hcslot, hca, haslot]
      rcases hqq1 with ⟨h1, h2'⟩ | ⟨h1, h2'⟩
      · exact hpair' (.inr ⟨h2', h1⟩) hp hsl
      · exact hpair' (.inl ⟨h2', h1⟩) hp hsl
    refine ⟨wb, rfl, ?_, ?_⟩
    · refine Finset.mem_erase.mpr ⟨hca, Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_Ico.mpr ?_, Finset.mem_univ _⟩, hcsides⟩⟩
      rw [hst_a, hlen_a, hcpos]; omega
    · refine Finset.mem_erase.mpr ⟨Ne.symm hca, Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_Ico.mpr ?_, Finset.mem_univ _⟩, hasides⟩⟩
      rw [hst_b, hlen_b, hapos]; omega
  -- the slot root of a counterpart
  have hroot_ne : ∀ ib, D6.index x I.recd q' = some ib → ∀ c, D6.physical x w ib = some c →
      ∀ u', D4.slotRoot x w c.1 c.2 = some u' → u' ≠ y := by
    intro ib hib c hphc u' hu'
    obtain ⟨wb, rfl, hcc, -⟩ := hcounter ib hib c hphc
    obtain ⟨hcpos, -, -⟩ := term_row_physical L₀ p x w hd hR hg hr hbs hdec hI hq' hc' hib hphc
    have hvS : D6.vertex x w c.1 ∈ x.P.S := hbare.1 _ (by rw [hcpos]; omega)
    have hadj : x.P.GS.Adj (D6.vertex x w c.1) u' := by
      unfold D4.slotRoot at hu'
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hu'
      obtain ⟨u'', hu1, hu2⟩ := hu'
      split_ifs at hu2 with huS
      cases hu2
      exact ⟨(x.P.slot_adj _ _ _ _ hu1).1, hvS, huS⟩
    have := n2_root x w hcmpa hcc hu' hd hadj
    exact fun h0 => this (hza.symm.trans h0.symm)
  refine rowValue_flip L₀ p x w _ η e I.recd q' fun ib hib => ?_
  by_cases hfore : q'.1.ch = .fore
  · have hv : D8.vacancy L₀ p x w (flipTo L₀ p x (insert y η.1.1) η) q'.1.pos =
        D8.vacancy L₀ p x w η q'.1.pos := by
      unfold D8.vacancy
      change ((1 - spinV (insert y η.1.1) (D6.vertex x w q'.1.pos) : ℝ) : ℂ) =
        ((1 - spinV η.1.1 (D6.vertex x w q'.1.pos) : ℝ) : ℂ)
      unfold spinV
      simp [Finset.mem_insert, Ne.symm hyv]
    have hdir : ∀ c, D6.physical x w ib = some c →
        D6.direct x w (insert y η.1.1) c = D6.direct x w η.1.1 c := by
      intro c hc
      refine direct_eq x w fun u' hu' => ?_
      have hne' := hroot_ne ib hib c hc u' hu'
      simp [Finset.mem_insert, hne']
    exact ⟨⟨fun n => fore_atDepth_eq L₀ p x w _ η I.recd hfore ib hv hdir n none,
      fun B v => fore_atDepth_eq L₀ p x w _ η I.recd hfore ib hv hdir _ _⟩, fun _ => ⟨hv, hdir⟩⟩
  · have hdepth : ∀ n (s₁ : D8.Deform d),
        D8.atDepth L₀ p x w (flipTo L₀ p x (insert y η.1.1) η) I.recd q'.1 ib n s₁ =
          D8.atDepth L₀ p x w η I.recd q'.1 ib n s₁ := by
      intro n s₁
      refine out_atDepth_eq L₀ p x w _ η I.recd ⟨hfore, hc'⟩ ib n s₁ ?_
      intro z hz _ g pm' _
      obtain ⟨j, s₂, u₂, hph2, hroot2, hadj2, hW2, hn2, hjt2⟩ := slot_live x hd w hw _ ib n s₁ hz
      obtain ⟨hDu2, hcut2, -, -, -⟩ := P7.altAgy.slot_geom x w hd ib hph2 hroot2 hadj2 hW2 hn2
      obtain ⟨wb, rfl, hcc, hac⟩ := hcounter ib hib (j, s₂) hph2
      obtain ⟨hcpos, -, -⟩ := term_row_physical L₀ p x w hd hR hg hr hbs hdec hI hq' hc' hib hph2
      refine heat_of_sig x _ _ s₁ _ g z pm' ?_ ?_
      · have hne' : (D8.slot x w (.inl wb) n).u ≠ y := by
          rw [hDu2]
          change D6.vertex x w (j, s₂).1 ≠ y
          rw [hcpos]
          exact Ne.symm hyv
        simp [Finset.mem_insert, hne']
      · funext γ
        refine sigTD_insert x η.1.1 fun hl => ?_
        obtain ⟨β, hβ, hβl⟩ := slot_lab_word x w hd hph2 hcut2.root_mem hl
        exact n2_lab x w hd rfl rfl hcc hac hba hcmpa hph2 hW2 hroot2 hadj2 hβ (hβl.trans hza)
    exact ⟨⟨fun n => hdepth n none, fun B v => hdepth _ _⟩, fun h0 => absurd h0 hfore⟩

end Partner

end CritFPTAS.CA1V2J.P7K.S4c
end
