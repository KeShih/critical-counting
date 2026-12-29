import CritFPTAS.CA1V2_P16K3_ShortCover
import CritFPTAS.CA1V2_P16K3_LinkRoute
import CritFPTAS.CA1V2_P16K3_LinkUnmarked
import CritFPTAS.CA1V2_P16_alt_agy_OptShortBijection


/-! Single short components with U4 corrections in the front and the full
physical menu at the last row. Group by route and retain the charge at
one stopped row whenever the terminal itself is static. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ShortForm
open Finset MeasureTheory AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words D4 P21 P12 P12.altCodex P16
open AH.N.RD8S (slotL)
open ConcreteC (vEnc vDec)
open altAgy altAgy.W2 altAgyR2 LinkSum
open LinkForm (issue code stopRow extra byTime linkPrice linkKappa)
set_option maxHeartbeats 1700000
set_option maxRecDepth 4096
set_option autoImplicit false
variable {d m : ℕ}

theorem rawExact_slotMul_of_short (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d) (hr : 1 ≤ p.R) (w : Word d x.t)
    (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
    (u : U3) (z v : ℂ) (θ : Fin x.t → Fin m)
    {idx : P21.Path.Index d x.t} (hidx : idx ∈ P21.Path.indices (plan hd Q ε h) p x ∅)
    {I : Part d x.t} (hsp : [I] ∈ split (plan hd Q ε h) p x (P21.Path.replayAt (plan hd Q ε h) p x ∅ idx))
    (hdec : [I] ∈ D4.decorate (plan hd Q ε h) p x w [I.hist])
    (hfp : D4.filterPair (plan hd Q ε h) x w I.recd I.recd)
    (hoptI : isOptPart (plan hd Q ε h) p x I) (hshort : HasShort I)
    (hj : I.recd.base.tmark < x.t) :
    rawExact hd Q ε h p x w η a u z v θ [I] =
      SCB25.slotMul d (rawSlot (letterAt w ⟨I.recd.base.tmark, hj⟩)) I.recd.base.tslot *
        rawExactNoMulShort hd Q ε h p x w η a u z I := by
  classical
  let L₀ := plan hd Q ε h
  have hg : 2 ≤ L₀.block.g := two_le_plan_g hd Q ε h
  obtain ⟨front,q_back,hrw⟩ := rows_of_decorate hdec hfp hoptI hshort
  have hrows := hrw.rows
  have hopt : isOpt L₀ p x [I] := fun J hJ => (List.mem_singleton.mp hJ) ▸ hoptI
  have hsc := copies_scalar_of_isOpt Q L₀ p x w θ hopt
  have hdarts : P7.Matrix.darts x (P7.matrixRows x [I]) = [] := by
    have hno := single_opt_no_mat L₀ p x w hdec hoptI.1
    unfold P7.Matrix.darts P7.matrixRows P7.ordered
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_map,
      Function.comp_def, List.filterMap_eq_nil_iff]
    intro r hr_m; obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr_m; simp [hno q hq]
  have hout : Readers.outer L₀ p x w [I] η a =
      D9.replay L₀ p x w (Readers.atTail L₀ p x η a (P8.basePoint L₀ p x).2.2.2) true I *
        D8.coverFactor L₀ p x w (Readers.atTail L₀ p x η a (P8.basePoint L₀ p x).2.2.2) I := by
    unfold Readers.outer
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    rw [replay_empty_classD_const hd L₀ p x hr hg hidx hsp hoptI.1 w _]
  have hact_empty : P7.activeReaders L₀ p x w [I] hd
      (P7.Matrix.env L₀ p x η (P7.Matrix.initial L₀ p x)) = ∅ := by
    refine eq_empty_of_forall_notMem fun k hk => ?_
    have hact := (mem_filter.mp hk).2
    have hmem := List.get_mem (P7.ordered x [I]) k
    unfold P7.ordered at hmem
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_map] at hmem
    obtain ⟨q, hq, hqeq⟩ := hmem
    exact hoptI.2.2.2 q hq ((congrArg (fun p : P7.Entry d => p.2.1.term) hqeq).trans hact.2.1)
  have hus : altAgy.unitStoppedRows L₀ p x w [I] hd η v =
      SCB25.slotMul d (rawSlot (letterAt w ⟨I.recd.base.tmark, hj⟩)) I.recd.base.tslot *
        ((D4.rows I.recd).map fun q => unitFixedRowNoTermMul L₀ p x w hd η I.recd q).prod := by
    unfold altAgy.unitStoppedRows altAgy.unitFixedProduct
    rw [hact_empty, prod_empty, mul_one]
    have hord : P7.ordered x [I] = (D4.rows I.recd).map (I.recd, ·) := by simp [P7.ordered]
    have hget : (∏ j1 : Fin (P7.ordered x [I]).length,
          altAgy.unitFixedRow L₀ p x w hd η ((P7.ordered x [I]).get j1)) =
        ((P7.ordered x [I]).map (altAgy.unitFixedRow L₀ p x w hd η)).prod := by
      rw [← List.ofFn_getElem_eq_map, Fin.prod_ofFn]; rfl
    rw [hget, hord, List.map_map, hrows, List.map_append, List.map_append, List.prod_append,
      List.prod_append, List.map_singleton, List.map_singleton, List.prod_singleton,
      List.prod_singleton]
    have hfront_eq : (front.map ((altAgy.unitFixedRow L₀ p x w hd η) ∘ (I.recd, ·))).prod =
        (front.map fun q => unitFixedRowNoTermMul L₀ p x w hd η I.recd q).prod := by
      refine congrArg List.prod (List.map_congr_left fun q hq => ?_)
      obtain ⟨ij, _, hi, hstop⟩ := forall2_mem_left'' hrw.stops hq
      have hne := hoptI.2.2.2 q (by rw [hrows]; exact List.mem_append_left _ hq)
      have hch : q.1.ch = .stop := congrArg (fun r : D4.Inc d => r.1.ch) hstop.1
      unfold Function.comp altAgy.unitFixedRow unitFixedRowNoTermMul
      cases D6.index x I.recd q <;> simp [hch, hne]
    have hqb_eq : altAgy.unitFixedRow L₀ p x w hd η (I.recd, q_back) =
        SCB25.slotMul d (rawSlot (letterAt w ⟨I.recd.base.tmark, hj⟩)) I.recd.base.tslot *
          unitFixedRowNoTermMul L₀ p x w hd η I.recd q_back := by
      have hmul := multiplier_eq_slotMul x w q_back ⟨I.recd.base.tmark, hj⟩ I.recd.base.tslot
        hrw.nm hrw.pos hrw.slot
      have hne_z4 : q_back.1.term ≠ .z4 := hoptI.2.2.2 q_back (by rw [hrows]; simp)
      have hne_st : q_back.1.ch ≠ .stop := by rw [hrw.channel]; decide
      unfold altAgy.unitFixedRow unitFixedRowNoTermMul
      cases D6.index x I.recd q_back <;> simp [hne_z4, hne_st, hmul]
    rw [hfront_eq]; dsimp only [Function.comp]; rw [hqb_eq]; ring
  unfold rawExact rawExactNoMulShort
  rw [hsc, hdarts, if_pos List.nodup_nil, one_mul, hout, hus]
  ring

theorem front_product (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d) (w : Word d x.t) (η : D6.Sample (plan hd Q ε h) p x)
    {I : Part d x.t} {front : List (D4.Inc d)} {qb : D4.Inc d}
    (hrw : Rows (plan hd Q ε h) p x w I front qb)
    {z : Profile d} (hfit : P12.FitsProfile I z)
    (hpw : (I.recd.base.strPiv ++ [I.recd.base.tmark]).Pairwise (· < ·))
    {j : Fin x.t} (htm : I.recd.base.tmark = j.val) (idx : P21.Path.Index d x.t)
    (J : IRec2 d) (hgap : ∀ i : Fin z.1, D5.stopGap J.base (issue z j i).val = z.2.2.2.1 i) :
    Real.exp (D0.tube hd ε h * (((front.map Prod.fst).map RowD.kappa).sum : ℝ)) *
      ‖(front.map fun q => unitFixedRowNoTermMul (plan hd Q ε h) p x w hd η I.recd q).prod‖ =
    ∏ i : Fin z.1, linkPrice hd Q ε h p x w η J z j i (code z (idx, I) i) := by
  rw [hrw.front_eq hfit hpw htm idx]
  simp only [List.map_ofFn, List.sum_ofFn, List.prod_ofFn, Function.comp_apply, Nat.cast_sum,
    Finset.mul_sum, Real.exp_sum, norm_prod, ← Finset.prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  have hspec := hrw.issue_spec hfit hpw htm idx i
  dsimp only at hspec
  have hc : code z (idx, I) i = .static ∨ ∃ r, code z (idx, I) i = .u4E (z.2.2.2.1 i) r := by
    rcases mem_insert.mp hspec.2.2.2.2.2 with hc | hc
    · exact Or.inl hc
    · unfold extra at hc
      obtain ⟨r, _, hr⟩ := mem_image.mp hc
      exact Or.inr ⟨r, hr.symm⟩
  have hne : code z (idx, I) i ≠ .z4 := by rcases hc with hc | ⟨_, hc⟩ <;> rw [hc] <;> simp
  have hκ : (stopRow x w (issue z j i) (code z (idx, I) i)).1.kappa =
      linkKappa (code z (idx, I) i) := by
    rcases hc with hc | ⟨_, hc⟩ <;> rw [hc] <;> simp [linkKappa, stopRow, D4.annotate, D4.vacant, RowD.kappa]
  unfold linkPrice
  have hs : unitFixedRowNoTermMul (plan hd Q ε h) p x w hd η I.recd
        (stopRow x w (issue z j i) (code z (idx,I) i)) =
      unitFixedRowNoForeMul (plan hd Q ε h) p x w hd η I.recd
        (stopRow x w (issue z j i) (code z (idx,I) i)) := by
    unfold unitFixedRowNoTermMul unitFixedRowNoForeMul
    cases D6.index x I.recd (stopRow x w (issue z j i) (code z (idx,I) i)) <;>
      simp [stopRow, D4.annotate, D4.vacant]
  rw [hκ, hs, LinkForm.stop_eq hd _ _ _ _ _ I.recd J _ _ hne (hspec.2.2.2.1.trans (hgap i).symm)]

theorem length_le (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d) (hr : 1 ≤ p.R)
    (w : Word d x.t)
    {idx : P21.Path.Index d x.t} (hidx : idx ∈ P21.Path.indices (plan hd Q ε h) p x ∅)
    {I : Part d x.t} (hsp : [I] ∈ split (plan hd Q ε h) p x (P21.Path.replayAt (plan hd Q ε h) p x ∅ idx))
    (hopt : isOptPart (plan hd Q ε h) p x I)
    {front : List (D4.Inc d)} {q_back : D4.Inc d}
    (hrw : Rows (plan hd Q ε h) p x w I front q_back) :
    front.length + 1 ≤ I.recd.base.kDeg := by
  have hg : 2 ≤ (plan hd Q ε h).block.g := two_le_plan_g hd Q ε h
  have hnw : I.recd.base.tkind ≠ .wall := by rw [hopt.1]; decide
  have hF : FreeIso (plan hd Q ε h) p x idx I := ⟨hidx, hsp, hnw⟩
  have hfl := hrw.length
  obtain ⟨B, v0, ha, _, _, _, _, _, hw_all, hterm₀, hstr₀, hpiv, _, _, _, _, _⟩ :=
    free_one_part hd hr hg hF
  have hsp_len : I.recd.base.strPiv.length = B.stretch.length := by rw [hpiv, List.length_map]
  -- Every word in `B.stretch ++ [v0]` has `1 ≤ deg` from `lemmaC_bound`
  have hdeg_ge : B.stretch.length + 1 ≤ I.recd.base.kDeg := by
    have hk1 : ∀ u ∈ B.stretch ++ [v0], 1 ≤ u.deg := by
      obtain ⟨hm, hreach⟩ := P23.sentinel_reach (plan hd Q ε h) p x (n := rounds (plan hd Q ε h) p x ∅) ha
      have hP : ∀ i ∈ insert 0 (insert x.t (∅ : Finset ℕ)), i ≤ x.t := by simp
      have hn : (plan hd Q ε h).block.g + 2 ≤ (plan hd Q ε h).block.c1WL := by
        change (plan hd Q ε h).block.g + 2 ≤ 4 * (d + 1) + (plan hd Q ε h).block.g; omega
      have hinit := P21.initial_span hm hr (le_trans (by decide : 1 ≤ 2) hg) hP
        (mem_insert_self ..) (mem_insert_of_mem (mem_insert_self ..)) hn
      obtain ⟨he, _, _, _⟩ := P21.split_segment hsp List.mem_cons_self hnw
      have hcb := (lemmaC_bound hinit hg (P21.final_of_reach hinit hg hreach he)).1
      exact fun u hu => (hcb u (hw_all.symm ▸ hu)).2
    rw [IRec.kDeg, hstr₀, hterm₀, List.map_map]
    have hsum_ge : ∀ ls : List (WWord d), (∀ u ∈ ls, 1 ≤ u.deg) → ls.length ≤ (ls.map fun u => u.deg).sum := by
      intro ls hls
      induction ls with
      | nil => simp
      | cons u ls ih =>
        simp only [List.length_cons, List.map_cons, List.sum_cons]
        have := hls u List.mem_cons_self
        have := ih (fun w hw => hls w (List.mem_cons_of_mem _ hw))
        omega
    have hv01 := hk1 v0 (by simp)
    have hst_ge := hsum_ge B.stretch (fun u hu => hk1 u (List.mem_append_left _ hu))
    change B.stretch.length + 1 ≤ (B.stretch.map fun u => u.deg).sum + v0.deg
    omega
  omega

theorem cost_le (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d) (hr : 1 ≤ p.R) (ht : (plan hd Q ε h).block.g + 1 < x.t)
    (w : Word d x.t)
    {idx : P21.Path.Index d x.t} (hidx : idx ∈ P21.Path.indices (plan hd Q ε h) p x ∅)
    {I : Part d x.t} (hsp : [I] ∈ split (plan hd Q ε h) p x (P21.Path.replayAt (plan hd Q ε h) p x ∅ idx))
    (hopt : isOptPart (plan hd Q ε h) p x I)
    {front : List (D4.Inc d)} {q_back : D4.Inc d}
    (hrw : Rows (plan hd Q ε h) p x w I front q_back)
    {z : Profile d} (hfit : P12.FitsProfile I z) :
    let L₀ := plan hd Q ε h
    let k := I.recd.base.kDeg
    let l := I.recd.base.lCont
    let G := I.recd.base.Gst
    let padB := G + (D0.span d (D0.small hd ε) + 2 * L₀.block.g + 4) * k + l + (L₀.block.g + 1)
    I.cost ≤ 2 * k + l + padB + q_back.1.kappa +
      ((front.map Prod.fst).map RowD.kappa).sum := by
  dsimp only
  have hg : 2 ≤ (plan hd Q ε h).block.g := two_le_plan_g hd Q ε h
  have hnw : I.recd.base.tkind ≠ .wall := by rw [hopt.1]; decide
  have hF : FreeIso (plan hd Q ε h) p x idx I := ⟨hidx, hsp, hnw⟩
  obtain ⟨_, _, _, _, _, _, hterm_I, _⟩ := free_one_part hd hr hg hF
  have hIeq := hrw.emit
  have hIint : I.intrinsic = I.hist.src.degree p.R := by
    rw [hIeq, emit_nil_intrinsic]; rfl
  have hdeg_tot := (free_bounds hd Q ε h p x hr ht hF hfit rfl hIint).2.2.2.2.2
  have hpad_le := free_pad_card_le hd Q ε h p x hr hF
  have hcost_eq : I.cost = I.recd.base.cost (plan hd Q ε h).block.toV1 := by
    rw [hIeq, emit_nil_cost, emit_nil_recd]
  have hudeg_eq : I.recd.base.udeg = I.intrinsic := by
    rw [hIeq, emit_nil_intrinsic, emit_nil_recd]
  have hdec0 : I.recd.base.dec = 0 := by
    rw [hIeq, emit_nil_recd]; simp [D4.project, D4.skeleton, D4.added, hterm_I]
  have hlen_rows : I.recd.base.rows.length ≤ I.recd.base.kDeg := by
    have hr_len : I.recd.base.rows.length = front.length + 1 := by
      rw [hIeq, emit_nil_recd]; simp [D4.project]
    rw [hr_len]
    exact length_le hd Q ε h p x hr w hidx hsp hopt hrw
  have hrows_list : I.recd.base.rows = front.map Prod.fst ++ [q_back.1] := by
    rw [hIeq, emit_nil_recd]; simp [D4.project]
  have hkappa_sum : (I.recd.base.rows.map RowD.kappa).sum =
      ((front.map Prod.fst).map RowD.kappa).sum + q_back.1.kappa := by
    rw [hrows_list, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
  rw [hcost_eq, IRec.cost, if_neg hnw, hdec0, hkappa_sum, hudeg_eq]
  change degTotal I.intrinsic + I.recd.base.lCont + (I.recd.base.pad (plan hd Q ε h).block.toV1).card + 0 +
      I.recd.base.rows.length +
        (((front.map Prod.fst).map RowD.kappa).sum + q_back.1.kappa) ≤ _
  rw [hdeg_tot]
  omega

/-- A single short row requires a preceding stretch in addition to its terminal. -/
theorem two_le_kDeg (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d) (hr : 1 ≤ p.R)
    (w : Word d x.t)
    {idx : P21.Path.Index d x.t} (hidx : idx ∈ P21.Path.indices (plan hd Q ε h) p x ∅)
    {I : Part d x.t} (hsp : [I] ∈ split (plan hd Q ε h) p x (P21.Path.replayAt (plan hd Q ε h) p x ∅ idx))
    (hdec : [I] ∈ D4.decorate (plan hd Q ε h) p x w [I.hist])
    (hfp : D4.filterPair (plan hd Q ε h) x w I.recd I.recd)
    (hopt : isOptPart (plan hd Q ε h) p x I) (hshort : HasShort I) :
    2 ≤ I.recd.base.kDeg := by
  obtain ⟨front,qb,hrw⟩ := rows_of_decorate hdec hfp hopt hshort
  obtain ⟨_,_,_,_,_,_,i,rest,_,_,hpiv,_⟩ := hrw.arm
  have hl := length_le hd Q ε h p x hr w hidx hsp hopt hrw
  rw [hrw.length, hpiv, List.length_cons] at hl
  omega

private theorem before_ref (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)
    (η : D6.Sample L p x) (I J : IRec2 d) (i : D6.Index d x.t)
    {q₀ qb : D4.Inc d} (hs : P7K.S3w.Same q₀ qb) (hch : qb.1.ch = .phys) :
    altAgy.unitBefore L p x w η I qb.1 i = altAgy.unitBefore L p x w η J q₀.1 i := by
  refine Eq.trans ?_ (hs.row (fun r => altAgy.unitBefore L p x w η J r i) (fun _ => rfl))
  simp only [altAgy.unitBefore, altAgy.unitAtDepth, hch]

private theorem same_of_data {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
    {I : Part d x.t} {front : List (D4.Inc d)} {qb : D4.Inc d}
    (hrw : Rows L p x w I front qb)
    {j : Fin x.t} (htm : I.recd.base.tmark = j.val)
    {s : Fin d} (hts : I.recd.base.tslot = s)
    {path : List x.V} (hleg : I.recd.base.rows.getLast?.map D4.mainLeg = some (path.map vEnc))
    {alt : Option (ℕ × Bool)} (halt : I.recd.base.rows.getLast?.map RowD.alt = some alt)
    {tb : CTerm} (htb : I.recd.base.rows.getLast?.map RowD.term = some tb) :
    P7K.S3w.Same (source L x j.val s path alt tb) qb := by
  obtain ⟨path',_,_,hl,_,hland,_⟩ := hrw.arm
  simp only [hrw.baseRows,List.getLast?_concat, Option.map_some,Option.some.injEq] at hleg halt htb
  have hi : Function.Injective (vEnc : x.V → ℕ) := fun a b he => by
    rw [← ConcreteC.vDec_vEnc x.P a, ← ConcreteC.vDec_vEnc x.P b, he]
  have he : path' = path := List.map_injective_iff.mpr hi (hl.symm.trans hleg)
  rw [← he, ← halt, ← htb, ← htm, ← hts]
  exact P7K.S3w.arrows_same hland

/-- Compare the single-part norm with the stopped-link product and the
canonical physical source. Its directional value is independent of the
landing data and the choice of reference record. -/
theorem raw_le (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d) (hr : 1 ≤ p.R) (ht : (plan hd Q ε h).block.g + 1 < x.t)
    (w : Word d x.t) (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
    {u : U3} (hu : ∀ i, ‖u i‖ ≤ (plan hd Q ε h).K.ρu)
    {zv : ℂ} (hzv : ‖zv‖ ≤ Real.exp (plan hd Q ε h).K.ν)
    {idx : P21.Path.Index d x.t} (hidx : idx ∈ P21.Path.indices (plan hd Q ε h) p x ∅)
    {I : Part d x.t} (hsp : [I] ∈ split (plan hd Q ε h) p x (P21.Path.replayAt (plan hd Q ε h) p x ∅ idx))
    (hdec : [I] ∈ D4.decorate (plan hd Q ε h) p x w [I.hist])
    (hfp : D4.filterPair (plan hd Q ε h) x w I.recd I.recd)
    (hopt : isOptPart (plan hd Q ε h) p x I) (hshort : HasShort I)
    {z : Profile d} (hfit : P12.FitsProfile I z)
    {j : Fin x.t} (htm : I.recd.base.tmark = j.val)
    {s : Fin d} (hts : I.recd.base.tslot = s)
    {path : List x.V} (hleg : I.recd.base.rows.getLast?.map D4.mainLeg = some (path.map vEnc))
    {alt : Option (ℕ × Bool)} (halt : I.recd.base.rows.getLast?.map RowD.alt = some alt)
    {tb : CTerm} (htb : I.recd.base.rows.getLast?.map RowD.term = some tb)
    (D : IRec2 d)
    (J : IRec2 d) (hgap : ∀ i : Fin z.1, D5.stopGap J.base (issue z j i).val = z.2.2.2.1 i) :
    let L₀ := plan hd Q ε h
    let k := I.recd.base.kDeg
    let l := I.recd.base.lCont
    let G := I.recd.base.Gst
    let padB := G + (D0.span d (D0.small hd ε) + 2 * L₀.block.g + 4) * k + l + (L₀.block.g + 1)
    let q₀ := source L₀ x j.val s path alt tb
    let C := SCAn.A20.a20C (D6.Grid L₀ p x).ε0 *
      Real.exp ((D0.small hd ε / 2) * ((path.length - 1 + 2 : ℕ) : ℝ))
    ‖rawExactNoMulShort hd Q ε h p x w η a u zv I‖ ≤
      (D0.tube hd ε h) ^ k *
      P12.altCodex.scale d k (2 * (k - (z.1 + 1)) + 1) l *
      Real.exp ((D0.small hd ε / 2) * (padB : ℝ) + D0.tube hd ε h * ((2 * k + l + padB : ℕ) : ℝ)) *
      (C * (Real.exp (D0.tube hd ε h * (q₀.1.kappa : ℝ)) *
        ‖altAgy.unitBefore L₀ p x w η D q₀.1 (.inr (j.castSucc,s))‖)) *
      ∏ i : Fin z.1, linkPrice hd Q ε h p x w η J z j i (code z (idx, I) i) := by
  intro L₀ k l G padB q₀ C
  have hg : 2 ≤ (plan hd Q ε h).block.g := two_le_plan_g hd Q ε h
  obtain ⟨hF, _, _, hpw, _, front, q_back, hrw⟩ :=
    structure_rows hd (plan hd Q ε h) p x hr hg w hidx hsp hdec hfp hopt hshort
  have hIeq := hrw.emit
  have hrows := hrw.rows
  have hs : P7K.S3w.Same q₀ q_back := same_of_data hrw htm hts hleg halt htb
  have hκ : q_back.1.kappa = q₀.1.kappa := hs.row RowD.kappa (fun _ => rfl)
  let K := ((front.map Prod.fst).map RowD.kappa).sum
  have hIint : I.intrinsic = I.hist.src.degree p.R := by
    rw [hIeq, emit_nil_intrinsic]; rfl
  have hdeg_tot := (free_bounds hd Q ε h p x hr ht hF hfit rfl hIint).2.2.2.2.2
  -- 1. `mon` bound
  have hmon : ‖mon (D8.uGrade [I]) u‖ ≤ (D0.tube hd ε h) ^ k := by
    have hug : D8.uGrade [I] = I.intrinsic := by simp [D8.uGrade]
    rw [hug]
    unfold mon
    change ‖u 0 ^ I.intrinsic.1 * u 1 ^ I.intrinsic.2.1 * u 2 ^ I.intrinsic.2.2‖ ≤
      (D0.tube hd ε h) ^ I.recd.base.kDeg
    rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_pow, ← hdeg_tot]
    unfold degTotal
    rw [pow_add, pow_add]
    have hρu : 0 ≤ D0.tube hd ε h := (D0.tube_pos hd ε h).le
    exact mul_le_mul (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hu 0) _)
      (pow_le_pow_left₀ (norm_nonneg _) (hu 1) _) (pow_nonneg (norm_nonneg _) _) (pow_nonneg hρu _))
      (pow_le_pow_left₀ (norm_nonneg _) (hu 2) _) (pow_nonneg (norm_nonneg _) _)
      (mul_nonneg (pow_nonneg hρu _) (pow_nonneg hρu _))
  -- 2. `z ^ zGrade` bound
  have hzpow : ‖zv ^ D8.zGrade [I]‖ ≤
      Real.exp (D0.tube hd ε h * ((2 * k + l + padB : ℕ) : ℝ)) *
        Real.exp (D0.tube hd ε h * (q₀.1.kappa : ℝ)) *
        Real.exp (D0.tube hd ε h * (K : ℝ)) := by
    have hzg : D8.zGrade [I] = I.cost := by simp [D8.zGrade]
    rw [hzg, norm_pow, ← Real.exp_add, ← Real.exp_add, ← mul_add, ← mul_add]
    have hcost := cost_le hd Q ε h p x hr ht w hidx hsp hopt hrw hfit
    dsimp only at hcost
    rw [hκ] at hcost
    have h1 : ‖zv‖ ^ I.cost ≤ Real.exp ((I.cost : ℝ) * D0.tube hd ε h) := by
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ (norm_nonneg _) hzv I.cost
    refine h1.trans (Real.exp_le_exp.mpr ?_)
    rw [mul_comm]
    have hcost_r : (I.cost : ℝ) ≤ ((2 * k + l + padB : ℕ) : ℝ) + (q₀.1.kappa : ℝ) + (K : ℝ) := by
      exact_mod_cast hcost
    exact mul_le_mul_of_nonneg_left hcost_r (D0.tube_pos hd ε h).le
  -- 3. `D9.replay` bound
  have hrep := free_replay_cap hd Q ε h p x hr w
    (Readers.atTail (plan hd Q ε h) p x η a (P8.basePoint (plan hd Q ε h) p x).2.2.2) hF hfit
  -- 4. `D8.coverFactor` bound
  have ha20 : 0 ≤ SCAn.A20.a20C (D6.Grid L₀ p x).ε0 :=
    zero_le_one.trans (SCAn.A20.one_le_a20C (Outer.eps_pos hd Q ε h p x))
  have hC : 0 ≤ C := mul_nonneg ha20 (Real.exp_pos _).le
  have hr_eq : (I.recd.base.rows.getLast?.map fun q => (D4.mainLeg q).length - 1) =
      some (path.length - 1) := by
    simp only [hrw.baseRows, List.getLast?_concat, Option.map_some, Option.some.injEq] at hleg ⊢
    rw [hleg, List.length_map]
  have hcov : ‖D8.coverFactor L₀ p x w (Readers.atTail L₀ p x η a (P8.basePoint L₀ p x).2.2.2) I‖ ≤
      C * Real.exp ((D0.small hd ε / 2) * (padB : ℝ)) := by
    refine (cover_norm hd Q ε h p x hr w _ hidx hsp hdec hfp hopt hshort hr_eq).trans ?_
    unfold C
    rw [mul_assoc, ← Real.exp_add, ← mul_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left ?_ (div_nonneg (D0.small_pos hd h).le (by norm_num)))) ha20
    have hpl : (I.recd.base.pad (plan hd Q ε h).block.toV1).card ≤ padB :=
      free_pad_card_le hd Q ε h p x hr hF
    rw [← Nat.cast_add]
    exact Nat.cast_le.mpr (by omega)
  -- 5. `Copies.fixed` product ≤ 1
  have hfix : ‖∏ j' : Fin x.t, Copies.fixed Q (ReplayScale.owners (plan hd Q ε h) p [I] j')‖ ≤ 1 := by
    rw [norm_prod]
    exact prod_le_one₀ (fun _ _ => norm_nonneg _) (fun j' _ => Copies.fixed_bound Q hd _)
  -- 6. Front rows, with the same stop gaps at the reference record.
  have hf := front_product hd Q ε h p x w η hrw hfit hpw htm idx J hgap
  -- 7. Terminal row
  have hback : unitFixedRowNoTermMul L₀ p x w hd η I.recd q_back =
      altAgy.unitBefore L₀ p x w η D q₀.1 (.inr (j.castSucc,s)) := by
    have hind : D6.index x I.recd q_back = some (.inr (j.castSucc, s)) := by
      unfold D6.index D6.atFin
      rw [hrw.slot,hrw.nm,hrw.pos,htm,hts]
      simp [Nat.lt_succ_of_lt j.isLt, s.isLt]
      exact Fin.ext rfl
    unfold unitFixedRowNoTermMul
    rw [hind]
    dsimp only
    rw [if_neg (by rw [hrw.channel]; decide), one_mul]
    exact before_ref L₀ p x w η I.recd D _ hs hrw.channel
  -- Combine all 7 factors
  unfold rawExactNoMulShort
  dsimp only
  rw [hrows, List.map_append, List.map_singleton, List.prod_append, List.prod_singleton,
    norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul]
  have hsc_nn : 0 ≤ P12.altCodex.scale d k (2 * (k - (z.1 + 1)) + 1) l := by
    unfold P12.altCodex.scale; have := (thetaW_pos hd).le; have := zero_le_one.trans (stagePrice_one d); positivity
  have hcomb :
      ‖mon (D8.uGrade [I]) u‖ * ‖zv ^ D8.zGrade [I]‖ *
        (‖D9.replay (plan hd Q ε h) p x w (Readers.atTail (plan hd Q ε h) p x η a (P8.basePoint (plan hd Q ε h) p x).2.2.2) true I‖ *
          ‖D8.coverFactor (plan hd Q ε h) p x w (Readers.atTail (plan hd Q ε h) p x η a (P8.basePoint (plan hd Q ε h) p x).2.2.2) I‖ *
          (‖(front.map fun q => unitFixedRowNoTermMul (plan hd Q ε h) p x w hd η I.recd q).prod‖ *
            ‖unitFixedRowNoTermMul (plan hd Q ε h) p x w hd η I.recd q_back‖)) *
        ‖∏ j' : Fin x.t, Copies.fixed Q (ReplayScale.owners (plan hd Q ε h) p [I] j')‖ ≤
      ((D0.tube hd ε h) ^ k *
        (Real.exp (D0.tube hd ε h * ((2 * k + l + padB : ℕ) : ℝ)) *
          Real.exp (D0.tube hd ε h * (q₀.1.kappa : ℝ)) *
          Real.exp (D0.tube hd ε h * (K : ℝ)))) *
        (P12.altCodex.scale d k (2 * (k - (z.1 + 1)) + 1) l *
          (C * Real.exp ((D0.small hd ε / 2) * (padB : ℝ))) *
          (‖(front.map fun q => unitFixedRowNoTermMul (plan hd Q ε h) p x w hd η I.recd q).prod‖ *
            ‖unitFixedRowNoTermMul L₀ p x w hd η I.recd q_back‖)) * 1 := by
    have htb0 : 0 ≤ (D0.tube hd ε h) ^ k := pow_nonneg (D0.tube_pos hd ε h).le k
    gcongr
  refine hcomb.trans (le_of_eq ?_)
  rw [← hf, Real.exp_add, hback]
  ring

variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
  (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
local notation "L₀" => (plan hd Q ε h)
local notation "s₀" => (D0.small hd ε)
local notation "t₀" => (D0.tube hd ε h)
local notation "X₀" => (P21.Path.Index d x.t × Part d x.t)

def adjusted (u : U3) (zv : ℂ) (M : Fin (x.t+1) → ℝ) (e : X₀) : ℝ :=
  Real.exp (-(s₀ * e.2.recd.base.Gst)) *
    (Real.exp (-(∑ i ∈ footprint' L₀ x [e.2], charge (byTime x M i))) *
      ‖rawExactNoMulShort hd Q ε h p x w η a u zv e.2‖)

theorem fixed_route (hr : 1 ≤ p.R) (ht : (L₀).block.g + 1 < x.t)
    {u : U3} (hu : ∀ i, ‖u i‖ ≤ (L₀).K.ρu)
    {zv : ℂ} (hzv : ‖zv‖ ≤ Real.exp (L₀).K.ν)
    (M : Fin (x.t+1) → ℝ) (hM : ∀ i, 0 < M i)
    (j : Fin x.t) (s : Fin d) (path : List x.V) (alt : Option (ℕ × Bool)) (tb : CTerm)
    (J : IRec2 d)
    {B₀ B₁ Y A : ℝ} (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁) (hY : 0 ≤ Y)
    (hA : (A = spread x s₀ M j ∧ tb = .static) ∨ A = 1)
    {k l G : ℕ} {z : P12.Profile d} (hz : z ∈ P12.profiles hd ε h k l G)
    (idx : P21.Path.Index d x.t) (S : Finset X₀)
    (hS : ∀ y ∈ S, FreeIso L₀ p x y.1 y.2 ∧ [y.2] ∈ D4.decorate L₀ p x w [y.2.hist] ∧
      D4.filterPair L₀ x w y.2.recd y.2.recd ∧ isOptPart L₀ p x y.2 ∧ HasShort y.2 ∧ P12.FitsProfile y.2 z ∧
      y.1 = idx ∧ y.2.recd.base.tmark = j.val ∧ y.2.recd.base.tslot = s ∧
      y.2.recd.base.rows.getLast?.map D4.mainLeg = some (path.map vEnc) ∧
      y.2.recd.base.rows.getLast?.map RowD.alt = some alt ∧
      y.2.recd.base.rows.getLast?.map RowD.term = some tb)
    (herr : ∀ y ∈ S, ∃ q ∈ D4.rows y.2.recd, q.1.term ≠ .static)
    (hkg : ∀ y ∈ S, y.2.recd.base.kDeg = k ∧ y.2.recd.base.lCont = l ∧
      y.2.recd.base.Gst = G)
    (hprice : ∀ y ∈ S, (∀ i, D5.stopGap y.2.recd.base (issue z j i).val = z.2.2.2.1 i) →
      ∀ i, linkPrice hd Q ε h p x w η y.2.recd z j i .static ≤ B₀ * Y ^ (z.2.2.2.1 i) ∧
      (∑ c ∈ extra x w z j i, linkPrice hd Q ε h p x w η y.2.recd z j i c) ≤
        M (issue z j i).castSucc * (B₁ * Y ^ (z.2.2.2.1 i))) :
    let q₀ := source L₀ x j.val s path alt tb
    let C := SCAn.A20.a20C (D6.Grid L₀ p x).ε0 *
      Real.exp ((s₀ / 2) * ((path.length - 1 + 2 : ℕ) : ℝ))
    let T := C * (Real.exp (t₀ * (q₀.1.kappa : ℝ)) *
      ‖altAgy.unitBefore L₀ p x w η J q₀.1 (.inr (j.castSucc,s))‖)
    ∑ y ∈ S, adjusted hd Q ε h p x w η a u zv M y ≤
      routePrice hd Q ε h (B₀+B₁) Y (T*A) k l G z := by
  classical
  intro q₀ C T
  have ha20 := zero_le_one.trans (SCAn.A20.one_le_a20C (Outer.eps_pos hd Q ε h p x))
  have hT : 0 ≤ T := mul_nonneg (mul_nonneg ha20 (Real.exp_pos _).le)
    (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
  have hA0 : 0 < A := hA.elim
    (fun he => he.1.symm ▸ spread_pos x s₀ M (D0.small_pos hd h).le hM j)
    (fun he => he.symm ▸ zero_lt_one)
  let g := (L₀).block.g
  let padB := G + (D0.span d s₀ + 2 * g + 4) * k + l + (g + 1)
  let P := t₀ ^ k * P12.altCodex.scale d k (2 * (k - (z.1 + 1)) + 1) l *
    Real.exp ((s₀ / 2) * (padB : ℝ) + t₀ * ((2 * k + l + padB : ℕ) : ℝ))
  have hP : 0 ≤ P := by
    have hsc : 0 ≤ P12.altCodex.scale d k (2 * (k - (z.1 + 1)) + 1) l := by
      unfold P12.altCodex.scale
      have := (thetaW_pos hd).le
      have := zero_le_one.trans (stagePrice_one d)
      positivity
    exact mul_nonneg (mul_nonneg (pow_nonneg (D0.tube_pos hd ε h).le _) hsc) (Real.exp_pos _).le
  suffices (∑ y ∈ S, adjusted hd Q ε h p x w η a u zv M y) ≤
      P * (∏ i : Fin z.1, (B₀ + B₁) * Y ^ (z.2.2.2.1 i)) * (T * A) by
    refine this.trans_eq ?_
    unfold routePrice P
    dsimp only [g, padB]
    ring
  rcases S.eq_empty_or_nonempty with h0 | hne
  · rw [h0, sum_empty]
    exact mul_nonneg (mul_nonneg hP (prod_nonneg (fun i _ =>
      mul_nonneg (add_nonneg hB₀ hB₁) (pow_nonneg hY _)))) (mul_nonneg hT hA0.le)
  have hg := two_le_plan_g hd Q ε h
  obtain ⟨hinj, hmem⟩ := issue_sites' hd L₀ p x hr hg w z j S (fun y hy => by
    obtain ⟨hf,hd',hfp,ho,hn,hfit,_,htm,_⟩ := hS y hy
    exact ⟨hf,hd',hfp,ho,hn,hfit,htm⟩) hne
  obtain ⟨hi, hm⟩ := code_spec hd L₀ p x hr hg w z j idx s (path.map vEnc) alt tb S hS
  obtain ⟨e, he⟩ := hne
  obtain ⟨hf, hd', hfp, ho, hn, hfit, _, htm, _⟩ := hS e he
  obtain ⟨_,_,_,hpw,_,front,qb,hrw⟩ :=
    structure_rows hd L₀ p x hr hg w hf.1 hf.2.1 hd' hfp ho hn
  have hgap (i : Fin z.1) : D5.stopGap e.2.recd.base (issue z j i).val = z.2.2.2.1 i :=
    (hrw.issue_spec hfit hpw htm e.1 i).2.2.2.1
  let W := linkPrice hd Q ε h p x w η e.2.recd z j
  let N (y : X₀) := ‖rawExactNoMulShort hd Q ε h p x w η a u zv y.2‖
  have hraw (y : X₀) (hy : y ∈ S) : N y ≤ P * T * ∏ i, W i (code z y i) := by
    obtain ⟨hf',hd'',hfp',ho',hn',hfit',_,htm',hts',hlg,ha,htb'⟩ := hS y hy
    have hw := raw_le hd Q ε h p x hr ht w η a hu hzv hf'.1 hf'.2.1 hd'' hfp' ho' hn' hfit'
      htm' hts' hlg ha htb' J e.2.recd hgap
    dsimp only at hw
    obtain ⟨hk,hl,hG⟩ := hkg y hy
    rw [hk,hl,hG] at hw
    exact hw
  have hn (i) (c) : 0 ≤ W i c := mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
  have he' (i) : CTerm.static ∉ extra x w z j i := by simp [extra]
  rcases hA with ⟨rfl,htb⟩ | rfl
  · have hb (y : X₀) (hy : y ∈ S) : ∃ i, code z y i ≠ .static := by
      obtain ⟨_,hd'',hfp',ho',hn',hfit',_,_,_,_,_,htb'⟩ := hS y hy
      obtain ⟨_,_,hrw'⟩ := rows_of_decorate hd'' hfp' ho' hn'
      simp only [hrw'.baseRows, List.getLast?_concat, Option.map_some, Option.some.injEq] at htb'
      exact hrw'.code_marked hfit' y.1 (htb'.trans htb) (herr y hy)
    refine le_trans ?_ (discount_fibre S (code z) .static (extra x w z j) W z.2.2.2.1 N
      (B₀ := B₀) (r := s₀ * G) hA0 hP hT hB₁ hY
      (fun i => (Sum.inl (issue z j i).castSucc : Site' x)) hinj (byTime x M)
      (fun y => footprint' L₀ x [y.2]) hmem ?_ hn he'
      (fun i => (hprice e he hgap i).1) (fun i => (hprice e he hgap i).2)
      hi hm hb hraw)
    · refine le_of_eq (sum_congr rfl fun y hy => ?_)
      unfold adjusted
      rw [(hkg y hy).2.2]
    · intro i
      exact Or.inl (spread_ge x s₀ M (D0.small_pos hd h).le (fun k => (hM k).le)
        j (issue z j i) (LinkForm.issue_bound hz j i).1 (LinkForm.issue_bound hz j i).2)
  · rw [mul_one]
    refine le_trans ?_ (discount_fibre_unmarked S (code z) .static (extra x w z j) W z.2.2.2.1 N
      (B₀ := B₀) hP hT hB₁ hY
      (fun i => (Sum.inl (issue z j i).castSucc : Site' x)) hinj (byTime x M)
      (fun y => footprint' L₀ x [y.2]) hmem hn he'
      (fun i => (hprice e he hgap i).1) (fun i => (hprice e he hgap i).2)
      hi hm hraw)
    refine sum_le_sum fun y _ => ?_
    exact mul_le_of_le_one_left (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr
        (mul_nonneg (D0.small_pos hd h).le (Nat.cast_nonneg _))))

private theorem with_alt {s δ P G L H B U V N : ℝ}
    (hs : 0 ≤ s) (hδ : δ ≤ s) (hL : 0 ≤ L) (hP : L ≤ P + H) (hG : G ≤ P)
    (hB : 0 ≤ B) (hN : 0 ≤ N) (hV : V ≤ B * N) :
    Real.exp (-U) * Real.exp (δ * L) * V ≤
      B * Real.exp (s * H) *
        (Real.exp (2 * s * P) * (Real.exp (-(s * G)) * (Real.exp (-U) * N))) := by
  refine (mul_le_mul_of_nonneg_left hV
    (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)).trans ?_
  have he : -U + δ * L ≤ s * H + (2 * s * P + (-(s * G) + (-U))) := by
    linarith only [mul_le_mul_of_nonneg_right hδ hL, mul_le_mul_of_nonneg_left hP hs,
      mul_le_mul_of_nonneg_left hG hs]
  rw [← Real.exp_add]
  refine (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr he) (mul_nonneg hB hN)).trans_eq ?_
  simp only [Real.exp_add]
  ring

/-- Sum the discounted raw activities for one physical arm, alternative, terminal
and degree/continuation/gap slice. A static terminal allows the spread factor
because the non-static tag must then occur on a preceding stop. -/
theorem fixed_slice (hr : 1 ≤ p.R) (ht : (L₀).block.g + 1 < x.t)
    {u : U3} (hu : ∀ i, ‖u i‖ ≤ (L₀).K.ρu)
    {zv : ℂ} (hzv : ‖zv‖ ≤ Real.exp (L₀).K.ν)
    (v : ℂ) (θ : Fin x.t → Fin m)
    (M : Fin (x.t+1) → ℝ) (hM : ∀ i, 0 < M i)
    (j : Fin x.t) (s : Fin d) (path : List x.V) (alt : Option (ℕ × Bool)) (tb : CTerm)
    (J : IRec2 d) (k l G : ℕ)
    {B₀ B₁ Y A : ℝ} (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁) (hY : 0 ≤ Y)
    (hA : (A = spread x s₀ M j ∧ tb = .static) ∨ A = 1)
    {R δ : ℝ} (hR : Y * Real.exp s₀ ≤ R) (hδ : δ ≤ s₀)
    (S : Finset X₀)
    (hS : ∀ y ∈ S, y.1 ∈ P21.Path.indices L₀ p x ∅ ∧
      [y.2] ∈ split L₀ p x (P21.Path.replayAt L₀ p x ∅ y.1) ∧
      [y.2] ∈ D4.decorate L₀ p x w [y.2.hist] ∧
      D4.filterPair L₀ x w y.2.recd y.2.recd ∧
      isOptPart L₀ p x y.2 ∧ HasShort y.2 ∧
      (∃ q ∈ D4.rows y.2.recd, q.1.term ≠ .static) ∧
      y.2.recd.base.tmark = j.val ∧ y.2.recd.base.tslot = s ∧
      y.2.recd.base.rows.getLast?.map D4.mainLeg = some (path.map vEnc) ∧
      y.2.recd.base.rows.getLast?.map RowD.alt = some alt ∧
      y.2.recd.base.rows.getLast?.map RowD.term = some tb ∧
      y.2.recd.base.kDeg = k ∧ y.2.recd.base.lCont = l ∧ y.2.recd.base.Gst = G)
    (hprice : ∀ y ∈ S, ∀ z : P12.Profile d, P12.FitsProfile y.2 z →
      (∀ i, D5.stopGap y.2.recd.base (issue z j i).val = z.2.2.2.1 i) →
      ∀ i, linkPrice hd Q ε h p x w η y.2.recd z j i .static ≤ B₀ * Y ^ (z.2.2.2.1 i) ∧
      (∑ c ∈ extra x w z j i, linkPrice hd Q ε h p x w η y.2.recd z j i c) ≤
        M (issue z j i).castSucc * (B₁ * Y ^ (z.2.2.2.1 i))) :
    let qb := source L₀ x j.val s path alt tb
    let r := path.length - 1
    let T := Real.exp (t₀ * (qb.1.kappa : ℝ)) *
      ‖altAgy.unitBefore L₀ p x w η J qb.1 (.inr (j.castSucc,s))‖ *
      Real.exp (s₀ * (((alt.map Prod.fst).getD 0 : ℕ) : ℝ))
    ∑ y ∈ S, Real.exp (-(∑ i ∈ footprint' L₀ x [y.2], charge (byTime x M i))) *
      Real.exp (δ * (footprint' L₀ x [y.2]).card) *
      ‖rawExact hd Q ε h p x w η a u zv v θ [y.2]‖ ≤
    if 2 ≤ k then
      ETilt.pref hd ε h * (t₀ * degreePrice hd ε h (B₀+B₁)) ^ k *
        (ETilt.cont hd ε) ^ l * (gapPrice hd ε R) ^ G *
        (((d : ℝ) - 1) * SCAn.A20.a20C (D6.Grid L₀ p x).ε0 *
          Real.exp ((s₀ / 2) * ((r + 2 : ℕ) : ℝ)) * T * A)
    else 0 := by
  classical
  intro qb r T
  by_cases hk2 : 2 ≤ k
  swap
  · rw [if_neg hk2]
    have hemp : S = ∅ := eq_empty_of_forall_notMem fun y hy => by
      obtain ⟨hi,hsp,hdec,hfp,ho,hn,_,_,_,_,_,_,hk,_⟩ := hS y hy
      apply hk2
      rw [← hk]
      exact two_le_kDeg hd Q ε h p x hr w hi hsp hdec hfp ho hn
    rw [hemp,sum_empty]
  rw [if_pos hk2]
  let H := (alt.map Prod.fst).getD 0
  let F := SCAn.A20.a20C (D6.Grid L₀ p x).ε0 * Real.exp ((s₀ / 2) * ((r + 2 : ℕ) : ℝ)) *
    (Real.exp (t₀ * (qb.1.kappa : ℝ)) *
      ‖altAgy.unitBefore L₀ p x w η J qb.1 (.inr (j.castSucc,s))‖)
  have hF0 : 0 ≤ F := mul_nonneg
    (mul_nonneg (zero_le_one.trans (SCAn.A20.one_le_a20C (Outer.eps_pos hd Q ε h p x)))
      (Real.exp_pos _).le)
    (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
  have hA0 : 0 < A := hA.elim
    (fun he => he.1.symm ▸ spread_pos x s₀ M (D0.small_pos hd h).le hM j)
    (fun he => he.symm ▸ zero_lt_one)
  have hf : ∀ y ∈ S, FreeIso L₀ p x y.1 y.2 ∧ y.2.recd.base.tmark = j.val := by
    intro y hy
    obtain ⟨hi,hsp,_,_,ho,_,_,htm,_⟩ := hS y hy
    exact ⟨⟨hi,hsp, by rw [ho.1]; decide⟩, htm⟩
  let W := adjusted hd Q ε h p x w η a u zv M
  have hn (e : X₀) : 0 ≤ W e :=
    mul_nonneg (Real.exp_pos _).le (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
  have hroute : ∀ k' l' G', ∀ z ∈ P12.profiles hd ε h k' l' G', ∀ idx, ∀ D ⊆ S,
      (∀ y ∈ D, y.1 = idx ∧ y.2.recd.base.kDeg = k' ∧ y.2.recd.base.lCont = l' ∧
        y.2.recd.base.Gst = G' ∧ P12.FitsProfile y.2 z) →
      ∑ e ∈ D, W e ≤ routePrice hd Q ε h (B₀+B₁) Y (F*A) k' l' G' z := by
    intro k' l' G' z hz idx D hD hpart
    refine fixed_route hd Q ε h p x w η a hr ht hu hzv M hM j s path alt tb J
      hB₀ hB₁ hY hA hz idx D ?_ ?_ ?_ ?_
    · intro y hy
      obtain ⟨_,_,hd',hfp,ho,hns,_,htm,hts,hlg,ha,htb,_⟩ := hS y (hD hy)
      obtain ⟨hi,_,_,_,hfit⟩ := hpart y hy
      exact ⟨(hf y (hD hy)).1,hd',hfp,ho,hns,hfit,hi,htm,hts,hlg,ha,htb⟩
    · intro y hy
      obtain ⟨_,_,_,_,_,_,hm,_⟩ := hS y (hD hy)
      exact hm
    · intro y hy
      obtain ⟨_,hk,hl,hG,_⟩ := hpart y hy
      exact ⟨hk,hl,hG⟩
    · intro y hy
      exact hprice y (hD hy) z (hpart y hy).2.2.2.2
  have hs := route_slice hd Q ε h p x hr ht j S W hn hf (add_nonneg hB₀ hB₁)
    hY hR (mul_nonneg hF0 hA0.le) hroute k l G
  have hsame : S.filter (fun y => y.2.recd.base.kDeg = k ∧
      y.2.recd.base.lCont = l ∧ y.2.recd.base.Gst = G) = S := by
    refine filter_true_of_mem fun y hy => ?_
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,hkg⟩ := hS y hy
    exact hkg
  rw [hsame, if_pos (Nat.le_trans (by decide : 1 ≤ 2) hk2)] at hs
  have hd1 : 0 ≤ (d : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ d by exact_mod_cast hd]
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hs
    (mul_nonneg hd1 (Real.exp_pos (s₀ * (H : ℝ))).le)).trans_eq ?_)
  · rw [mul_sum]
    refine sum_le_sum fun y hy => ?_
    obtain ⟨hi,hsp,hdec,hfp,ho,hsh,_,htm,_,_,ha,_⟩ := hS y hy
    have hlast : (y.2.recd.base.rows.getLast?.map fun q => (q.alt.map Prod.fst).getD 0) =
        some H := by
      cases he : y.2.recd.base.rows.getLast? with
      | none => simp [he] at ha
      | some q =>
        simp only [he, Option.map_some, Option.some.injEq] at ha
        rw [Option.map_some, ha]
    have hp : (footprint' L₀ x [y.2]).card ≤ ETilt.pad hd ε y.2.recd.base + H := by
      have hp' := footprint_le hd Q ε h p x hr w hi hsp hdec hfp ho hsh hlast
      refine hp'.trans ?_
      exact Nat.add_le_add_right (Nat.le_succ _) _
    have hG : y.2.recd.base.Gst ≤ ETilt.pad hd ε y.2.recd.base := by
      unfold ETilt.pad
      dsimp only
      omega
    refine with_alt (D0.small_pos hd h).le hδ (Nat.cast_nonneg _) ?_ (Nat.cast_le.mpr hG)
      hd1 (norm_nonneg _) ?_
    · rw [← Nat.cast_add]; exact Nat.cast_le.mpr hp
    · have hj : y.2.recd.base.tmark < x.t := by rw [htm]; exact j.isLt
      rw [rawExact_slotMul_of_short hd Q ε h p x hr w η a u zv v θ hi hsp hdec hfp ho hsh hj,
        norm_mul]
      exact mul_le_mul_of_nonneg_right (altAgy.slotMul_norm_le hd _ _) (norm_nonneg _)
  · unfold F H T
    ring

end CritFPTAS.CA1V2J.P16.P16K3.ShortForm
end
