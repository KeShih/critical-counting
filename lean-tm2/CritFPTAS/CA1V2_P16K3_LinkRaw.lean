import CritFPTAS.CA1V2_P16K3_LinkCode

/-! The covers of the no-short components are insensitive to U4 and N16 tags. -/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.LinkForm
open Finset MeasureTheory AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words D4 P21 P12 P12.altCodex P16
open AH.N.RD8S (slotL)
open altAgy altAgy.W2 altAgyR2

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option autoImplicit false

variable {d m : ℕ}


private def plain (q : D4.Inc d) : D4.Inc d :=
  ({ q.1 with term := .static }, q.2)

/-- Replace every tagged row by its static version. This preserves the placement,
the tag sets used by the cover factor, and every position in the pad. -/
theorem static_shadow (hd : 2 ≤ d) (L : Plan d) (p : Par) (x : Instc d)
    (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) (w : Word d x.t)
    {idx : P21.Path.Index d x.t} (hidx : idx ∈ P21.Path.indices L p x ∅)
    {I : Part d x.t} (hsp : [I] ∈ split L p x (P21.Path.replayAt L p x ∅ idx))
    (hdec : [I] ∈ D4.decorate L p x w [I.hist])
    (hopt : isOptPart L p x I) (hns : NoShort I) :
    ∃ I_stat : Part d x.t,
      I_stat.recd.base.implicitShape = true ∧
      CritFPTAS.CA1V2J.tags L x w I_stat = CritFPTAS.CA1V2J.tags L x w I ∧
      I_stat.recd.base.pad L.block.toV1 = I.recd.base.pad L.block.toV1 ∧
      [I_stat] ∈ split L p x (P21.Path.replayAt L p x ∅ idx) := by
  classical
  obtain ⟨fr, q_back, hrw⟩ := rows_of_decorate hdec hopt hns
  have hF : FreeIso L p x idx I := ⟨hidx, hsp, by rw [hopt.1]; decide⟩
  obtain ⟨b, v, _, hbs, _, hhist, hterm_I, _⟩ := free_one_part hd hr hg hF
  have hk := hrw.kind.symm.trans hopt.1
  rw [hterm_I] at hk
  obtain ⟨j, hvst⟩ : ∃ j, v.st = .CD j := by
    cases hs : v.st <;> simp [D4.kind, kindOf, hs] at hk ⊢
  have htm : I.recd.base.tmark = j := by
    rw [hrw.pivots.2, hterm_I]
    simp [D4.mark, hvst, WSt.cdPiv]
  let front := fr.map plain
  have hfa_front : List.Forall₂ (fun q ij => ∃ hi : ij.1 < x.t,
          q = D4.annotate ij.1 none (D4.vacant ij.1 (slotL (letterAt w ⟨ij.1, hi⟩)) .stop))
        front (I.recd.base.strPiv.zip (I.recd.base.strPiv.tail ++ [j])) := by
    unfold front
    rw [List.forall₂_map_left_iff, ← htm]
    refine hrw.stops.imp fun q ij hq => ?_
    obtain ⟨hi, he, hu⟩ := hq
    refine ⟨hi, ?_⟩
    rw [he]
    rcases hu with hc | ⟨r, _, hc⟩ <;> rw [hc] <;> rfl
  set s := I.recd.base.tslot
  set qb_stat : D4.Inc d := D4.annotate j none (D4.vacant j s .fore)
  set F_stat : D4.Frame d x.t := ⟨I.hist, D4.project (D4.skeleton p.R I.hist s) (front ++ [qb_stat])⟩
  set I_stat : Part d x.t := D4.emit L x w [] F_stat
  have hrec_s : I_stat.recd = F_stat.recd := emit_nil_recd L x w F_stat
  have hrec_I : I.recd = D4.project (D4.skeleton p.R I.hist s) (fr ++ [q_back]) := hrw.recd
  have hqb : plain q_back = qb_stat := by
    rw [hrw.back.1, htm]
    rcases hrw.back.2 with hc | ⟨_, _, hc⟩ | ⟨_, _, hc⟩ <;> rw [hc] <;> rfl
  have hall_rows : front ++ [qb_stat] = (fr ++ [q_back]).map plain := by simp [front, hqb]
  -- Step 1: `I_stat` has `implicitShape = true`
  have hstat_impl : I_stat.recd.base.implicitShape = true := by
    have htk : I_stat.recd.base.tkind = .D := by
      rw [hrec_s]; simp [F_stat, D4.project, D4.skeleton, hterm_I, D4.kind, kindOf, hvst]
    have hdec0 : I_stat.recd.base.dec = 0 := by
      rw [hrec_s]; simp [F_stat, D4.project, D4.skeleton, D4.added, hterm_I]
    have haux0 : I_stat.recd.base.aux = 0 := by
      rw [hrec_s]
      change (((front ++ [qb_stat]).map Prod.fst).map D4.auxGrade).sum = 0
      rw [List.sum_eq_zero_iff]
      intro n hn
      obtain ⟨r, hr_mem, rfl⟩ := List.mem_map.mp hn
      obtain ⟨q, hq_mem, rfl⟩ := List.mem_map.mp hr_mem
      rcases List.mem_append.mp hq_mem with hqf | hqb
      · obtain ⟨ij, _, hi, rfl⟩ := forall2_mem_left'' hfa_front hqf
        rfl
      · rcases List.mem_singleton.mp hqb with rfl; rfl
    have hall : I_stat.recd.base.rows.all RowD.isStatic = true := by
      rw [hrec_s, List.all_eq_true]
      intro r hr_mem
      obtain ⟨q, hq_mem, rfl⟩ := List.mem_map.mp hr_mem
      rcases List.mem_append.mp hq_mem with hqf | hqb
      · obtain ⟨ij, _, hi, rfl⟩ := forall2_mem_left'' hfa_front hqf
        rfl
      · rcases List.mem_singleton.mp hqb with rfl; rfl
    unfold IRec.implicitShape
    simp [htk, hall, hdec0, haux0]
  -- Step 2: `CritFPTAS.CA1V2J.tags L x w I_stat = CritFPTAS.CA1V2J.tags L x w I`
  have htags_eq : CritFPTAS.CA1V2J.tags L x w I_stat = CritFPTAS.CA1V2J.tags L x w I := by
    have hrx_eq : I_stat.recd.rx = I.recd.rx := by
      rw [hrec_s, hrec_I]
      simp only [F_stat, D4.project, hall_rows, List.map_map]
      rfl
    have htf_eq : D4.terminalFaces L x w I_stat.recd = D4.terminalFaces L x w I.recd := by
      unfold D4.terminalFaces
      have hrows_s : D4.rows I_stat.recd = front ++ [qb_stat] := hrec_s ▸ rows_project_eq'
      have hrows_I : D4.rows I.recd = fr ++ [q_back] := hrec_I ▸ rows_project_eq'
      have htk_eq : I_stat.recd.base.tkind = I.recd.base.tkind := by rw [hrec_s, hrec_I]; rfl
      have htm_eq : I_stat.recd.base.tmark = I.recd.base.tmark := by rw [hrec_s, hrec_I]; rfl
      have hterm_eq : I_stat.recd.base.term = I.recd.base.term := by rw [hrec_s, hrec_I]; rfl
      rw [hrows_s, hrows_I, hrx_eq, htk_eq, htm_eq, hterm_eq]
      rw [hall_rows, List.flatMap_map]
      rfl
    have hfm_eq : I_stat.recd.base.rows.filterMap (D4.tagOf x) =
        I.recd.base.rows.filterMap (D4.tagOf x) := by
      rw [hrec_s, hrec_I]
      simp only [F_stat, D4.project, hall_rows, List.map_map, List.filterMap_map]
      rfl
    have hdecl_eq : D4.declarations L x w I_stat.hist I_stat.recd =
        D4.declarations L x w I.hist I.recd := by
      have hhist_s : I_stat.hist = I.hist := rfl
      have hsp_eq : I_stat.recd.base.strPiv = I.recd.base.strPiv := by rw [hrec_s, hrec_I]; rfl
      have htm_eq : I_stat.recd.base.tmark = I.recd.base.tmark := by rw [hrec_s, hrec_I]; rfl
      have htk_eq : I_stat.recd.base.tkind = I.recd.base.tkind := by rw [hrec_s, hrec_I]; rfl
      unfold D4.declarations
      rw [hhist_s, hrx_eq, hsp_eq, htm_eq, htk_eq, htf_eq, hfm_eq]
    unfold CritFPTAS.CA1V2J.tags D4.tagSets
    rw [hdecl_eq]
  -- Step 3: `[I_stat] ∈ split L p x (replayAt L p x ∅ idx)`
  have hstat_split : [I_stat] ∈ split L p x (P21.Path.replayAt L p x ∅ idx) := by
    have hdec_s : [I_stat] ∈ D4.decorate L p x w [I.hist] := by
      refine (decorate_single_optFore_iff L p x w I.hist I_stat ?_).mpr ⟨F_stat, ?_, rfl⟩
      · intro q hq
        have hrows_s : D4.rows I_stat.recd = front ++ [qb_stat] := hrec_s ▸ rows_project_eq'
        rw [hrows_s] at hq
        rcases List.mem_append.mp hq with hqf | hqb
        · obtain ⟨ij, _, hi, rfl⟩ := forall2_mem_left'' hfa_front hqf
          exact ⟨rfl, rfl, Or.inr ⟨rfl, rfl⟩⟩
        · rcases List.mem_singleton.mp hqb with rfl
          exact ⟨rfl, rfl, Or.inl ⟨rfl, Or.inl rfl⟩⟩
      · unfold D4.frames
        refine List.mem_flatMap.mpr ⟨s, ?_, List.mem_flatMap.mpr ⟨front, ?_, List.mem_map.mpr ⟨[qb_stat], ?_, rfl⟩⟩⟩
        · unfold D4.slots
          have : D4.kind (D4.terminal I.hist) = .D := by simp [hterm_I, D4.kind, kindOf, hvst]
          rw [if_pos this]; exact List.mem_finRange s
        · rw [mem_product_iff_forall₂']
          unfold D4.stopMenus
          rw [List.forall₂_map_right_iff]
          have hsk_sp : (D4.skeleton p.R I.hist s).strPiv = I.recd.base.strPiv := by
            rw [hrec_I]; rfl
          have hsk_tm : (D4.skeleton p.R I.hist s).tmark = j := by
            rw [← htm, hrec_I]; rfl
          rw [hsk_sp, hsk_tm]
          exact hfa_front.imp fun q ij ⟨hi, hq⟩ => ((stopped_mem_optFore_iff L x w hi q).mpr hq).1
        · unfold D4.terminalRows
          rw [hterm_I]; dsimp only; rw [hvst]
          exact List.mem_map.mpr ⟨qb_stat, ((atSlot_mem_optFore_iff L x w j s qb_stat).mpr (Or.inl rfl)).1, rfl⟩
    have hlay_s : P21.Occurrence.Layout L p (P21.Path.replayAt L p x ∅ idx) [b] [I_stat] := by
      unfold P21.Occurrence.Layout
      simp [I_stat, F_stat, D4.emit, hhist]
    have hhist_s : I_stat.hist = I.hist := rfl
    have hdec_s' : [I_stat] ∈ D4.decorate L p x w ([I_stat].map Part.hist) := by
      rw [List.map_singleton, hhist_s]
      exact hdec_s
    exact P21.Occurrence.split_of_nonempty (fun n hn => by simp at hn) ⟨idx, hidx, hbs⟩ hlay_s
      (by simp) (Finset.mem_biUnion.mpr ⟨w, Finset.mem_univ w, List.mem_toFinset.mpr hdec_s'⟩)
  have hpad_eq : I_stat.recd.base.pad L.block.toV1 = I.recd.base.pad L.block.toV1 := by
    rw [hrec_s, hrec_I]
    simp only [F_stat, D4.project, IRec.pad, IRec.first, IRec.last]
  exact ⟨I_stat, hstat_impl, htags_eq, hpad_eq, hstat_split⟩


/-- A no-short part has the usual cover volume even with tagged stop rows. -/
theorem cover_norm (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d) (hr : 1 ≤ p.R) (w : Word d x.t)
    (y : Ω (plan hd Q ε h) p x)
    {idx : P21.Path.Index d x.t} (hidx : idx ∈ P21.Path.indices (plan hd Q ε h) p x ∅)
    {I : Part d x.t} (hsp : [I] ∈ split (plan hd Q ε h) p x (P21.Path.replayAt (plan hd Q ε h) p x ∅ idx))
    (hdec : [I] ∈ D4.decorate (plan hd Q ε h) p x w [I.hist])
    (hopt : isOptPart (plan hd Q ε h) p x I) (hns : NoShort I) :
    let L₀ := plan hd Q ε h
    ‖D8.coverFactor L₀ p x w y I‖ ≤
      Real.exp ((D0.small hd ε / 2) * ((I.recd.base.pad L₀.block.toV1).card : ℝ)) := by
  dsimp only
  have hg : 2 ≤ (plan hd Q ε h).block.g := two_le_plan_g hd Q ε h
  obtain ⟨I_stat, hstat_impl, htags_eq, hpad_eq, hstat_split⟩ :=
    static_shadow hd (plan hd Q ε h) p x hr hg w hidx hsp hdec hopt hns
  have hcov_eq : D8.coverFactor (plan hd Q ε h) p x w y I = D8.coverFactor (plan hd Q ε h) p x w y I_stat := by
    unfold D8.coverFactor; rw [htags_eq]
  have ha_inv := (P23.sentinel_valid (plan hd Q ε h) p x (n := rounds (plan hd Q ε h) p x ∅) hr hg
    (P12.altCodex.final_at hidx)).1
  have h1 := P12.cover_norm (plan hd Q ε h) p x w y I_stat hstat_impl
  have h2 := (P6.split_bounds hd Q ε h p x w I_stat ha_inv hstat_split hstat_impl).1
  rw [hcov_eq, ← hpad_eq]
  refine h1.trans (Real.exp_le_exp.mpr ?_)
  have hε0 : (D6.Grid (plan hd Q ε h) p x).ε0 = D0.small hd ε / (2 * (plan hd Q ε h).Ctag) := rfl
  have hCtag : 0 < (plan hd Q ε h).Ctag := D0.tagPrice_pos hd _
  have hsm : 0 < D0.small hd ε := D0.small_pos hd h
  have h2' : ((((CritFPTAS.CA1V2J.tags (plan hd Q ε h) x w I_stat).map fun e => e.2.card).sum : ℕ) : ℝ) ≤
      (plan hd Q ε h).Ctag * ((I_stat.recd.base.pad (plan hd Q ε h).block.toV1).card : ℝ) := by
    rw [Nat.cast_list_sum, List.map_map]; exact h2
  have hfac : 0 ≤ D0.small hd ε / (2 * (plan hd Q ε h).Ctag) := by positivity
  rw [hε0]
  calc (D0.small hd ε / (2 * (plan hd Q ε h).Ctag)) *
          ((((CritFPTAS.CA1V2J.tags (plan hd Q ε h) x w I_stat).map fun e => e.2.card).sum : ℕ) : ℝ)
      ≤ (D0.small hd ε / (2 * (plan hd Q ε h).Ctag)) *
          ((plan hd Q ε h).Ctag * ((I_stat.recd.base.pad (plan hd Q ε h).block.toV1).card : ℝ)) :=
        mul_le_mul_of_nonneg_left h2' hfac
    _ = D0.small hd ε / 2 * ((I_stat.recd.base.pad (plan hd Q ε h).block.toV1).card : ℝ) := by
        field_simp [hCtag.ne']

end CritFPTAS.CA1V2J.P16.P16K3.LinkForm
end

/-! Numerical cost and exact profile reconstruction for the stopped rows of a U4 block. -/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.LinkForm
open Finset MeasureTheory AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words D4 P21 P12 P12.altCodex P16
open AH.N.RD8S (slotL)
open altAgy altAgy.W2 altAgyR2

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option autoImplicit false

variable {d m : ℕ}


/-- Only the correction level is charged on a stopped link. -/
def linkKappa : CTerm → ℕ
  | .u4E _ r => 1 + r
  | _ => 0

def linkPrice (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d) (w : Word d x.t) (η : D6.Sample (plan hd Q ε h) p x)
    (J : IRec2 d) (z : Profile d) (j : Fin x.t) (i : Fin z.1) (c : CTerm) : ℝ :=
  Real.exp (D0.tube hd ε h * (linkKappa c : ℝ)) *
    ‖unitFixedRow (plan hd Q ε h) p x w hd η (J, stopRow x w (issue z j i) c)‖

/-- The designated record may come from any component with the same stop gap. -/
theorem stop_eq (hd : 2 ≤ d) (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)
    (η : D6.Sample L p x) (I J : IRec2 d) (k : Fin x.t) (c : CTerm)
    (hc : c ≠ .z4) (he : D5.stopGap I.base k.val = D5.stopGap J.base k.val) :
    unitFixedRowNoForeMul L p x w hd η I (stopRow x w k c) =
    unitFixedRow L p x w hd η (J, stopRow x w k c) := by
  have hind : D6.index x I (stopRow x w k c) = D6.index x J (stopRow x w k c) := rfl
  have hch : (stopRow x w k c).1.ch ≠ .fore := by change RowCh.stop ≠ RowCh.fore; decide
  have hne : (stopRow x w k c).1.term ≠ .z4 := hc
  unfold unitFixedRowNoForeMul unitFixedRow
  dsimp only
  rw [hind]
  cases hidx : D6.index x J (stopRow x w k c) with
  | none => rfl
  | some idx =>
    simp only [if_neg hch, if_neg hne]
    congr 1
    unfold unitBefore
    simp only [unitAtDepth, stopRow, D4.annotate, D4.vacant, he]
    cases c <;> first | rfl | (dsimp only <;> split_ifs <;> rfl)

/-- Changing the record on a stopped row only requires equality of the stop gap. -/
theorem unitFixedRow_stop_congr (hd : 2 ≤ d) (L : Plan d) (p : Par) (x : Instc d)
    (w : Word d x.t) (η : D6.Sample L p x) (I J : IRec2 d) (k : Fin x.t) (c : CTerm)
    (hc : c ≠ .z4) (he : D5.stopGap I.base k.val = D5.stopGap J.base k.val) :
    unitFixedRow L p x w hd η (I, stopRow x w k c) =
    unitFixedRow L p x w hd η (J, stopRow x w k c) :=
  (stop_eq hd L p x w η I I k c hc rfl).symm.trans (stop_eq hd L p x w η I J k c hc he)

/-- For fixed terminal time, the product over front rows is exactly a product
of prices indexed by profile coordinates and by their tags. -/
theorem front_product (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d) (w : Word d x.t) (η : D6.Sample (plan hd Q ε h) p x)
    {I : Part d x.t} {front : List (D4.Inc d)} {qb : D4.Inc d}
    (hrw : Rows (plan hd Q ε h) p x w I front qb)
    {z : Profile d} (hfit : P12.FitsProfile I z)
    (hpw : (I.recd.base.strPiv ++ [I.recd.base.tmark]).Pairwise (· < ·))
    {j : Fin x.t} (htm : I.recd.base.tmark = j.val) (idx : P21.Path.Index d x.t)
    (J : IRec2 d) (hgap : ∀ i : Fin z.1, D5.stopGap J.base (issue z j i).val = z.2.2.2.1 i) :
    Real.exp (D0.tube hd ε h * (((front.map Prod.fst).map RowD.kappa).sum : ℝ)) *
      ‖(front.map fun q => unitFixedRowNoForeMul (plan hd Q ε h) p x w hd η I.recd q).prod‖ =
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
  rw [hκ, stop_eq hd _ _ _ _ _ I.recd J _ _ hne (hspec.2.2.2.1.trans (hgap i).symm)]

/-- The extra cost beyond the usual volume and the terminal tag is the sum
of the stopped-link charges. -/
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
    I.cost ≤ 2 * k + l + padB + foreTermKappa q_back.1.term +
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
  have hrows_list : I.recd.base.rows = front.map Prod.fst ++ [q_back.1] := by
    rw [hIeq, emit_nil_recd]; simp [D4.project]
  have hqbκ : q_back.1.kappa = foreTermKappa q_back.1.term := by
    conv_lhs => rw [hrw.back.1]
    rcases hrw.back.2 with hc | ⟨_, _, hc⟩ | ⟨_, _, hc⟩ <;>
      rw [hc] <;> simp [RowD.kappa, foreTermKappa, D4.annotate, D4.vacant]
  have hkappa_sum : (I.recd.base.rows.map RowD.kappa).sum =
      ((front.map Prod.fst).map RowD.kappa).sum + foreTermKappa q_back.1.term := by
    rw [hrows_list, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, hqbκ]
  rw [hcost_eq, IRec.cost, if_neg hnw, hdec0, hkappa_sum, hudeg_eq]
  change degTotal I.intrinsic + I.recd.base.lCont + (I.recd.base.pad (plan hd Q ε h).block.toV1).card + 0 +
      I.recd.base.rows.length +
        (((front.map Prod.fst).map RowD.kappa).sum + foreTermKappa q_back.1.term) ≤ _
  rw [hdeg_tot]
  omega

end CritFPTAS.CA1V2J.P16.P16K3.LinkForm
end

/-! A pointwise majorant with factorized front prices for no-short optional blocks. -/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.LinkForm
open Finset MeasureTheory AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words D4 P21 P12 P12.altCodex P16
open AH.N.RD8S (slotL)
open altAgy altAgy.W2 altAgyR2

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option autoImplicit false

variable {d m : ℕ}


/-- The stopped-link correction terms pay their numerical level individually.
All dependence on the front tags is through `linkPrice`, at one fixed record `J`.
The terminal forecast is retained without its directional slot multiplier. -/
theorem raw_le (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d) (hr : 1 ≤ p.R) (ht : (plan hd Q ε h).block.g + 1 < x.t)
    (w : Word d x.t) (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
    {u : U3} (hu : ∀ i, ‖u i‖ ≤ (plan hd Q ε h).K.ρu)
    {zv : ℂ} (hzv : ‖zv‖ ≤ Real.exp (plan hd Q ε h).K.ν)
    {idx : P21.Path.Index d x.t} (hidx : idx ∈ P21.Path.indices (plan hd Q ε h) p x ∅)
    {I : Part d x.t} (hsp : [I] ∈ split (plan hd Q ε h) p x (P21.Path.replayAt (plan hd Q ε h) p x ∅ idx))
    (hdec : [I] ∈ D4.decorate (plan hd Q ε h) p x w [I.hist])
    (hopt : isOptPart (plan hd Q ε h) p x I) (hns : NoShort I)
    {z : Profile d} (hfit : P12.FitsProfile I z)
    {j : Fin x.t} (htm : I.recd.base.tmark = j.val)
    {s : Fin d} (hts : I.recd.base.tslot = s)
    {t_back : CTerm}
    (htb : (tags I).getLast? = some t_back)
    (J : IRec2 d) (hgap : ∀ i : Fin z.1, D5.stopGap J.base (issue z j i).val = z.2.2.2.1 i) :
    let L₀ := plan hd Q ε h
    let k := I.recd.base.kDeg
    let l := I.recd.base.lCont
    let G := I.recd.base.Gst
    let padB := G + (D0.span d (D0.small hd ε) + 2 * L₀.block.g + 4) * k + l + (L₀.block.g + 1)
    ‖rawExactNoMul hd Q ε h p x w η a u zv I‖ ≤
      (D0.tube hd ε h) ^ k *
      P12.altCodex.scale d k (2 * (k - (z.1 + 1)) + 1) l *
      Real.exp ((D0.small hd ε / 2) * (padB : ℝ) + D0.tube hd ε h * ((2 * k + l + padB : ℕ) : ℝ)) *
      Real.exp (D0.tube hd ε h * (foreTermKappa t_back : ℝ)) *
      |altAgy.foreTerm x L₀ w (D6.observed x L₀ p η) (.inr (j.castSucc, s))
        { D4.vacant j.val s .fore with term := t_back }| *
      ∏ i : Fin z.1, linkPrice hd Q ε h p x w η J z j i (code z (idx, I) i) := by
  dsimp only
  have hg : 2 ≤ (plan hd Q ε h).block.g := two_le_plan_g hd Q ε h
  obtain ⟨hF, _, _, hpw, _, front, q_back, hrw⟩ :=
    part_structure hd (plan hd Q ε h) p x hr hg w hidx hsp hdec hopt hns
  have hIeq := hrw.emit
  have hrows := hrw.rows
  have hterm_eq : q_back.1.term = t_back := by
    rw [hrw.tags hfit idx] at htb
    simpa using htb
  let K := ((front.map Prod.fst).map RowD.kappa).sum
  set k := I.recd.base.kDeg
  set l := I.recd.base.lCont
  set G := I.recd.base.Gst
  set padB := G + (D0.span d (D0.small hd ε) + 2 * (plan hd Q ε h).block.g + 4) * k + l + ((plan hd Q ε h).block.g + 1)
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
        Real.exp (D0.tube hd ε h * (foreTermKappa t_back : ℝ)) *
        Real.exp (D0.tube hd ε h * (K : ℝ)) := by
    have hzg : D8.zGrade [I] = I.cost := by simp [D8.zGrade]
    rw [hzg, norm_pow, ← Real.exp_add, ← Real.exp_add, ← mul_add, ← mul_add]
    have hcost := LinkForm.cost_le hd Q ε h p x hr ht w hidx hsp hopt hrw hfit
    dsimp only at hcost
    rw [hterm_eq] at hcost
    have h1 : ‖zv‖ ^ I.cost ≤ Real.exp ((I.cost : ℝ) * D0.tube hd ε h) := by
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ (norm_nonneg _) hzv I.cost
    refine h1.trans (Real.exp_le_exp.mpr ?_)
    rw [mul_comm]
    have hcost_r : (I.cost : ℝ) ≤ ((2 * k + l + padB : ℕ) : ℝ) + (foreTermKappa t_back : ℝ) + (K : ℝ) := by
      exact_mod_cast hcost
    exact mul_le_mul_of_nonneg_left hcost_r (D0.tube_pos hd ε h).le
  -- 3. `D9.replay` bound
  have hrep := free_replay_cap hd Q ε h p x hr w
    (Readers.atTail (plan hd Q ε h) p x η a (P8.basePoint (plan hd Q ε h) p x).2.2.2) hF hfit
  -- 4. `D8.coverFactor` bound
  have hcov : ‖D8.coverFactor (plan hd Q ε h) p x w (Readers.atTail (plan hd Q ε h) p x η a (P8.basePoint (plan hd Q ε h) p x).2.2.2) I‖ ≤
      Real.exp ((D0.small hd ε / 2) * (padB : ℝ)) := by
    refine (LinkForm.cover_norm hd Q ε h p x hr w _ hidx hsp hdec hopt hns).trans (Real.exp_le_exp.mpr ?_)
    have hpl : ((I.recd.base.pad (plan hd Q ε h).block.toV1).card : ℝ) ≤ (padB : ℝ) :=
      Nat.cast_le.mpr (free_pad_card_le hd Q ε h p x hr hF)
    exact mul_le_mul_of_nonneg_left hpl (div_nonneg (D0.small_pos hd h).le (by norm_num))
  -- 5. `Copies.fixed` product ≤ 1
  have hfix : ‖∏ j' : Fin x.t, Copies.fixed Q (ReplayScale.owners (plan hd Q ε h) p [I] j')‖ ≤ 1 := by
    rw [norm_prod]
    exact prod_le_one₀ (fun _ _ => norm_nonneg _) (fun j' _ => Copies.fixed_bound Q hd _)
  -- 6. Front rows, with the same stop gaps at the reference record.
  have hf := front_product hd Q ε h p x w η hrw hfit hpw htm idx J hgap
  -- 7. Terminal row
  have hqb_eq : q_back = D4.annotate j.val none { D4.vacant j.val s .fore with term := t_back } := by
    rw [hrw.back.1, htm, hts, hterm_eq]
  have hback : ‖unitFixedRowNoForeMul (plan hd Q ε h) p x w hd η I.recd q_back‖ ≤
      |altAgy.foreTerm x (plan hd Q ε h) w (D6.observed x (plan hd Q ε h) p η) (.inr (j.castSucc, s))
        { D4.vacant j.val s .fore with term := t_back }| := by
    rw [hqb_eq]
    have hind : D6.index x I.recd (D4.annotate j.val none { D4.vacant j.val s .fore with term := t_back }) =
        some (.inr (j.castSucc, s)) := by
      unfold D6.index D6.atFin
      simp [D4.annotate, D4.vacant, Nat.lt_succ_of_lt j.isLt, s.isLt]
      exact Fin.ext rfl
    unfold unitFixedRowNoForeMul
    rw [hind]
    have hch_f : (D4.annotate (d := d) j.val none { D4.vacant j.val s .fore with term := t_back }).1.ch = .fore := rfl
    dsimp only
    rw [if_pos hch_f, one_mul]
    have hb := unitBefore_fore_eq (plan hd Q ε h) p x w η I.recd j s t_back
    change ‖altAgy.unitBefore (plan hd Q ε h) p x w η I.recd
        { D4.vacant j.val s .fore with term := t_back } (.inr (j.castSucc, s))‖ ≤ _
    rw [hb, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    have hvac : |1 - spinV η.1 (D6.vertex x w j.val)| ≤ 1 := by
      unfold spinV; split_ifs <;> norm_num
    exact (mul_le_mul_of_nonneg_right hvac (abs_nonneg _)).trans (one_mul _).le
  -- Combine all 7 factors
  unfold rawExactNoMul
  dsimp only
  rw [hrows, List.map_append, List.map_singleton, List.prod_append, List.prod_singleton,
    norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul]
  have hsc_nn : 0 ≤ P12.altCodex.scale d k (2 * (k - (z.1 + 1)) + 1) l := by
    unfold P12.altCodex.scale; have := (thetaW_pos hd).le; have := zero_le_one.trans (stagePrice_one d); positivity
  have hcomb :
      ‖mon (D8.uGrade [I]) u‖ * ‖zv ^ D8.zGrade [I]‖ *
        (‖D9.replay (plan hd Q ε h) p x w (Readers.atTail (plan hd Q ε h) p x η a (P8.basePoint (plan hd Q ε h) p x).2.2.2) true I‖ *
          ‖D8.coverFactor (plan hd Q ε h) p x w (Readers.atTail (plan hd Q ε h) p x η a (P8.basePoint (plan hd Q ε h) p x).2.2.2) I‖ *
          (‖(front.map fun q => unitFixedRowNoForeMul (plan hd Q ε h) p x w hd η I.recd q).prod‖ *
            ‖unitFixedRowNoForeMul (plan hd Q ε h) p x w hd η I.recd q_back‖)) *
        ‖∏ j' : Fin x.t, Copies.fixed Q (ReplayScale.owners (plan hd Q ε h) p [I] j')‖ ≤
      ((D0.tube hd ε h) ^ k *
        (Real.exp (D0.tube hd ε h * ((2 * k + l + padB : ℕ) : ℝ)) *
          Real.exp (D0.tube hd ε h * (foreTermKappa t_back : ℝ)) *
          Real.exp (D0.tube hd ε h * (K : ℝ)))) *
        (P12.altCodex.scale d k (2 * (k - (z.1 + 1)) + 1) l *
          Real.exp ((D0.small hd ε / 2) * (padB : ℝ)) *
          (‖(front.map fun q => unitFixedRowNoForeMul (plan hd Q ε h) p x w hd η I.recd q).prod‖ *
            |altAgy.foreTerm x (plan hd Q ε h) w (D6.observed x (plan hd Q ε h) p η) (.inr (j.castSucc, s))
              { D4.vacant j.val s .fore with term := t_back }|)) * 1 := by
    have htb0 : 0 ≤ (D0.tube hd ε h) ^ k := pow_nonneg (D0.tube_pos hd ε h).le k
    gcongr
  refine hcomb.trans (le_of_eq ?_)
  rw [← hf, Real.exp_add]
  ring

end CritFPTAS.CA1V2J.P16.P16K3.LinkForm
end
