import CritFPTAS.CA1V2_P16K3_PredSq
import CritFPTAS.CA1V2_P16K3_LinkForm

/-! Discounted link components. Removing the permanent obstacles preserves
the footprint and the raw activity, including terms with several U4 links. -/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.LinkForm
open NormCX
open Finset MeasureTheory AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words D4 P21 P16
open altAgy altAgy.W2 P16K P16K.P3acx
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

open private blockOfWork blockOfWork_restrictTo transport_part_self list_prod_fin_eq' from CritFPTAS.CA1V2_P16_alt_agy_OptPolicy

variable {d m : ℕ}

/-- The terminal row is the only fore row, so its directional multiplier can
be factored out even if a stopped row carries a link correction. -/
theorem rawExact_slotMul_of_noShort (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d) (hr : 1 ≤ p.R) (w : Word d x.t)
    (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
    (u : U3) (z v : ℂ) (θ : Fin x.t → Fin m)
    {idx : P21.Path.Index d x.t} (hidx : idx ∈ P21.Path.indices (plan hd Q ε h) p x ∅)
    {I : Part d x.t} (hsp : [I] ∈ split (plan hd Q ε h) p x (P21.Path.replayAt (plan hd Q ε h) p x ∅ idx))
    (hdec : [I] ∈ D4.decorate (plan hd Q ε h) p x w [I.hist])
    (hoptI : isOptPart (plan hd Q ε h) p x I) (hns : NoShort I)
    (hj : I.recd.base.tmark < x.t) :
    rawExact hd Q ε h p x w η a u z v θ [I] =
      SCB25.slotMul d (rawSlot (letterAt w ⟨I.recd.base.tmark, hj⟩)) I.recd.base.tslot *
        rawExactNoMul hd Q ε h p x w η a u z I := by
  classical
  let L₀ := plan hd Q ε h
  have hg : 2 ≤ L₀.block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  obtain ⟨front, q_back, hrw⟩ := rows_of_decorate hdec hoptI hns
  have hIrows := hrw.rows
  have hopt : isOpt L₀ p x [I] := fun J hJ => (List.mem_singleton.mp hJ) ▸ hoptI
  have hsc := copies_scalar_of_isOpt Q L₀ p x w θ hopt
  have hdarts : P7.Matrix.darts x (P7.matrixRows x [I]) = [] := by
    unfold P7.Matrix.darts P7.matrixRows P7.ordered
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_map,
      Function.comp_def, List.filterMap_eq_nil_iff]
    intro r hr
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
    have hnm : q.1.ch ≠ .mat := by
      intro hm
      have hn := hns q hq
      simp [D4.short, hm] at hn
    simp [hnm]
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
    have hqz : ((P7.ordered x [I]).get k).2.1.term = .z4 := hact.2.1
    have hqz' : q.1.term = .z4 :=
      (congrArg (fun p : P7.Entry d => p.2.1.term) hqeq).trans hqz
    exact hoptI.2.2.2 q hq hqz'
  have hus : altAgy.unitStoppedRows L₀ p x w [I] hd η v =
      SCB25.slotMul d (rawSlot (letterAt w ⟨I.recd.base.tmark, hj⟩)) I.recd.base.tslot *
        ((D4.rows I.recd).map fun q => unitFixedRowNoForeMul L₀ p x w hd η I.recd q).prod := by
    unfold altAgy.unitStoppedRows altAgy.unitFixedProduct
    rw [hact_empty, prod_empty, mul_one, list_prod_fin_eq']
    have hord : P7.ordered x [I] = (D4.rows I.recd).map (I.recd, ·) := by
      simp [P7.ordered]
    rw [hord, List.map_map, hIrows, List.map_append, List.map_append, List.prod_append,
      List.prod_append, List.map_singleton, List.map_singleton, List.prod_singleton,
      List.prod_singleton]
    have hfront_eq : (front.map ((altAgy.unitFixedRow L₀ p x w hd η) ∘ (I.recd, ·))).prod =
        (front.map fun q => unitFixedRowNoForeMul L₀ p x w hd η I.recd q).prod := by
      refine congrArg List.prod (List.map_congr_left fun q hq => ?_)
      obtain ⟨ij, _, hi, hstop⟩ := forall2_mem_left'' hrw.stops hq
      have hne_z4 := hoptI.2.2.2 q (by rw [hIrows]; exact List.mem_append_left _ hq)
      have hch : q.1.ch = .stop := congrArg (fun r : D4.Inc d => r.1.ch) hstop.1
      have hne_fore : q.1.ch ≠ .fore := by rw [hch]; decide
      unfold Function.comp altAgy.unitFixedRow unitFixedRowNoForeMul
      cases hi : D6.index x I.recd q with
      | none => rfl
      | some idx' => simp [hne_z4, hne_fore]
    have hqb_eq : altAgy.unitFixedRow L₀ p x w hd η (I.recd, q_back) =
        SCB25.slotMul d (rawSlot (letterAt w ⟨I.recd.base.tmark, hj⟩)) I.recd.base.tslot *
          unitFixedRowNoForeMul L₀ p x w hd η I.recd q_back := by
      have hbk := hrw.back.1
      have hch : q_back.1.ch = .fore := congrArg (fun r : D4.Inc d => r.1.ch) hbk
      have hne_z4 := hoptI.2.2.2 q_back (by rw [hIrows]; simp)
      have hmul := multiplier_eq_slotMul x w q_back ⟨I.recd.base.tmark, hj⟩ I.recd.base.tslot
        (congrArg (fun r : D4.Inc d => r.2.nm) hbk)
        (congrArg (fun r : D4.Inc d => r.1.pos) hbk)
        (congrArg (fun r : D4.Inc d => r.1.slot) hbk)
      unfold altAgy.unitFixedRow unitFixedRowNoForeMul
      cases hi : D6.index x I.recd q_back with
      | none => simp
      | some idx' => simp [hne_z4, hch, hmul]
    rw [hfront_eq]
    dsimp only [Function.comp]
    rw [hqb_eq]
    ring
  unfold rawExact rawExactNoMul
  rw [hsc, hdarts, if_pos List.nodup_nil, one_mul, hout, hus]
  ring

variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
local notation "L₀" => (plan hd Q ε h)
local notation "δ₀" => (δK hd ε h)
local notation "F₀" => (V2CX.sites hd Q ε h p x w)
local notation "C₀" => (u4EOptComps hd Q ε h p x w)
local notation "H₀" => (D6.Sample L₀ p x)
local notation "A₀" => (D7.Cover L₀ p x)

local notation "u₀" => (PredSq.uRad hd ε h)

private theorem sum_by_mark_slot {t : ℕ} (T : Finset (P21.Path.Index d t × Part d t))
    (G : P21.Path.Index d t × Part d t → ℝ) (hG : ∀ xI, 0 ≤ G xI)
    (hj : ∀ xI ∈ T, xI.2.recd.base.tmark < t) (B : Fin t → Fin d → ℝ)
    (hB : ∀ (j : Fin t) (s : Fin d), ∑ xI ∈ T.filter (fun xI => xI.2.recd.base.tmark = j.val ∧
      xI.2.recd.base.tslot = s), G xI ≤ B j s) :
    ∑ xI ∈ T, G xI ≤ ∑ j, ∑ s, B j s := by
  refine (sum_le_sum_filter_of_exists T (univ : Finset (Fin t × Fin d))
    (fun js xI => xI.2.recd.base.tmark = js.1.val ∧ xI.2.recd.base.tslot = js.2)
    G hG (fun xI hI => ⟨(⟨_, hj _ hI⟩, xI.2.recd.base.tslot), mem_univ _, rfl, rfl⟩)).trans ?_
  rw [Fintype.sum_prod_type]
  exact sum_le_sum fun j _ => sum_le_sum fun s _ => hB j s

set_option maxHeartbeats 2600000 in
/-- Push the discounted sum onto the image of the path injection, then
group by terminal mark and slot. The discount may have either sign. -/
theorem u4EOptComps_sum_of_slot (hx : OK (L₀).K ε p x) (hw : x.P.live w)
    (η : H₀) (a : A₀) (H : Site' x → ℝ) (slotBound : Fin x.t → Fin d → ℝ)
    (hslot : ∀ (j : Fin x.t) (s : Fin d) (S : Finset (P21.Path.Index d x.t × Part d x.t)),
      (∀ xI ∈ S, xI.1 ∈ P21.Path.indices L₀ p x ∅ ∧
        [xI.2] ∈ split L₀ p x (P21.Path.replayAt L₀ p x ∅ xI.1) ∧
        [xI.2] ∈ D4.decorate L₀ p x w [xI.2.hist] ∧
        isOptPart L₀ p x xI.2 ∧ NoShort xI.2 ∧
        (∃ q ∈ D4.rows xI.2.recd, ∃ g r, q.1.term = .u4E g r) ∧
        xI.2.recd.base.tmark = j.val ∧ xI.2.recd.base.tslot = s) →
      ∑ xI ∈ S, Real.exp (-(∑ i ∈ footprint' L₀ x [xI.2], H i)) *
        Real.exp (δ₀ * (footprint' L₀ x [xI.2]).card) *
        ‖rawExactNoMul hd Q ε h p x w η a u₀ (Real.exp (L₀).K.ν : ℂ) xI.2‖ ≤ slotBound j s) :
    ∑ γ ∈ C₀, Split.discounted F₀ (atRadius hd Q ε h p x w η a) δ₀ H γ ≤
      ((d : ℝ) - 1) * ∑ j, ∑ s, slotBound j s := by
  classical
  have hr : 1 ≤ p.R := hx.1
  have hg : 2 ≤ (L₀).block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  let P := permanents x.P w
  obtain ⟨uEmpty⟩ := empty_grouped_unique hd Q ε h p x hx w hw
  -- For each non-wall block `b` cleared from `P`, choose ONE fixed equivalence
  -- `Grouped L₀ p x P [b] ≃ Grouped L₀ p x ∅ [b]` with `Slice.Cut` witness.
  let OkBlock (b : D4.Block d) : Prop :=
    D4.kind b.terminal ≠ .wall ∧ P21.Gap.Fits (L₀).block.g P [] b []
  have hfac : ∀ b : D4.Block d, OkBlock b →
      ∃ e : P21.Slice.Grouped L₀ p x P [b] ≃ P21.Slice.Grouped L₀ p x ∅ [b],
        ∀ gP, P21.Slice.Cut L₀ p x P b gP.val uEmpty.default.val (e gP).val := by
    intro b hb
    obtain ⟨er, hcut⟩ := P21.Gap.factor_fits (L := L₀) (p := p) (x := x) (w := w)
      (U := []) (V := []) (B := b) hd hr hg hb.1 hb.2
    let e0 : P21.Slice.Grouped L₀ p x P ([] ++ []) × P21.Slice.Grouped L₀ p x ∅ [b] ≃
        P21.Slice.Grouped L₀ p x ∅ [b] :=
      ⟨fun pr => pr.2, fun g => (uEmpty.default, g),
        fun ⟨a, g⟩ => Prod.ext (uEmpty.uniq a).symm rfl, fun _ => rfl⟩
    refine ⟨er.trans e0, fun gP => ?_⟩
    have heq1 : (er gP).1 = uEmpty.default := uEmpty.uniq _
    have hcut' := hcut gP
    rw [heq1] at hcut'
    exact hcut'
  -- Helper: extract block, `Grouped`, `OkBlock` from `γ ∈ u4EOptComps`
  have hγ_data : ∀ γ ∈ u4EOptComps hd Q ε h p x w,
      ∃ (I : Part d x.t) (gP : P21.Slice.Grouped L₀ p x P [blockOfWork I.hist.work]),
        γ.1.1.2 = [I] ∧ gP.val = γ.1.1.1 ∧
        I.hist = D4.restrictTo (L₀).block.g p.R (P21.Path.replayAt L₀ p x P gP.val)
          (blockOfWork I.hist.work) ∧
        OkBlock (blockOfWork I.hist.work) := by
    intro γ hγ
    obtain ⟨_, hlen, _⟩ := mem_filter.mp hγ
    obtain ⟨I, hIeq⟩ := List.length_eq_one_iff.mp hlen
    have hpl := (P21.Occurrence.placed_mem L₀ p x w).mp γ.1.2
    rw [hIeq] at hpl
    obtain ⟨⟨hiP, hspP⟩, hcomp⟩ := hpl
    obtain ⟨bs, hbs, hlay⟩ := P21.Occurrence.layout_of_split (P3.perm_bound x w) hiP hspP
    have hbs1 : bs.length = 1 := by
      have := congrArg List.length hlay
      simp only [List.length_map] at this
      exact this.symm
    obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp hbs1
    have hhist : I.hist = D4.restrictTo (L₀).block.g p.R (P21.Path.replayAt L₀ p x P γ.1.1.1) b :=
      (List.cons.inj hlay).1
    have hbw : blockOfWork I.hist.work = b := by
      rw [hhist, blockOfWork_restrictTo]
    have hdec : [I] ∈ D4.decorate L₀ p x w [I.hist] := (hcomp.resolve_left (by simp)).1
    have hval : D4.valid L₀ x w [I] := (hcomp.resolve_left (by simp)).2
    obtain ⟨hf, hl, htk, _, _, _⟩ := P21.Extraction.shape hdec List.mem_cons_self hhist
    have hoptI : isOptPart L₀ p x I := γ.2.1 I (hIeq ▸ List.mem_cons_self)
    have hnw : I.recd.base.tkind ≠ .wall := by rw [hoptI.1]; decide
    have hnw_b : D4.kind b.terminal ≠ .wall := htk ▸ hnw
    have hobsI := hval.1 I List.mem_cons_self
    have hcl := W2.clear_of_ne_wall hg hf hl hnw hobsI.1 hobsI.2
    refine ⟨I, ⟨γ.1.1.1, hiP, hbw.symm ▸ hbs⟩, hIeq, rfl, hbw.symm ▸ hhist, ?_⟩
    rw [hbw]
    exact ⟨hnw_b, hcl, by simp, by simp⟩
  -- Define the forward map `Φ` on `γ ∈ u4EOptComps`
  let Φ : ∀ γ ∈ u4EOptComps hd Q ε h p x w, P21.Path.Index d x.t × Part d x.t :=
    fun γ hγ =>
      let hd1 := hγ_data γ hγ
      let I := hd1.choose
      let gP := hd1.choose_spec.choose
      let hok := hd1.choose_spec.choose_spec.2.2.2
      let e := (hfac (blockOfWork I.hist.work) hok).choose
      let g0 := e gP
      (g0.val, P21.Transport.part (P21.Path.replayAt L₀ p x ∅ g0.val) I)
  let θ := firstOrder Q x.t
  let Valid (xI : P21.Path.Index d x.t × Part d x.t) :=
    xI.1 ∈ P21.Path.indices L₀ p x ∅ ∧
    [xI.2] ∈ split L₀ p x (P21.Path.replayAt L₀ p x ∅ xI.1) ∧
    [xI.2] ∈ D4.decorate L₀ p x w [xI.2.hist] ∧
    isOptPart L₀ p x xI.2 ∧ NoShort xI.2 ∧
    (∃ q ∈ D4.rows xI.2.recd, ∃ g r, q.1.term = .u4E g r)
  have hΦ : ∀ (γ : CutOptComp hd Q ε h p x w) (hγ : γ ∈ C₀),
      let xI := Φ γ hγ
      Valid xI ∧ F₀ γ = footprint' L₀ x [xI.2] ∧
      cutOptW hd Q ε h p x w η a u₀ (Real.exp (L₀).K.ν : ℂ) 0 θ γ =
        rawExact hd Q ε h p x w η a u₀ (Real.exp (L₀).K.ν : ℂ) 0 θ [xI.2] := by
    intro γ hγ
    dsimp only [Φ, cutOptW]
    let I := (hγ_data γ hγ).choose
    let gP := (hγ_data γ hγ).choose_spec.choose
    obtain ⟨hIeq, hgPval, hhist, hok⟩ := (hγ_data γ hγ).choose_spec.choose_spec
    let b := blockOfWork I.hist.work
    let e := (hfac b hok).choose
    have hcut := (hfac b hok).choose_spec gP
    let g0 := e gP
    let aP := P21.Path.replayAt L₀ p x P gP.val
    let u0 := P21.Path.replayAt L₀ p x ∅ g0.val
    obtain ⟨hct, heqH⟩ := W2.histEquiv_of_cut_internal hd Q L₀ p x hr hg w θ hok.1 hok.2
      gP uEmpty.default g0 hcut
    have hpe : altAgy.PartEquiv L₀ p x w I (P21.Transport.part u0 I) :=
      (W2.PartEquiv.of_changeTape hhist hct heqH).toSites
    have hpl := (P21.Occurrence.placed_mem L₀ p x w).mp γ.1.2
    rw [hIeq] at hpl
    have hcomp := hpl.2
    have hdecP : [I] ∈ D4.decorate L₀ p x w [I.hist] := (hcomp.resolve_left (by simp)).1
    have hI0_hist : (P21.Transport.part u0 I).hist = D4.restrictTo (L₀).block.g p.R u0 b := by
      change P21.Transport.changeTape u0 I.hist = _; rw [hhist]; exact hct
    have hdec0 : [P21.Transport.part u0 I] ∈ D4.decorate L₀ p x w [(P21.Transport.part u0 I).hist] := by
      have hd0 := P21.Transport.decorate L₀ p x w u0 hdecP
      simpa [P21.Transport.part] using hd0
    have hlay0 : P21.Occurrence.Layout L₀ p u0 [b] [P21.Transport.part u0 I] := by
      unfold P21.Occurrence.Layout; simp [hI0_hist]
    have hsp0 : [P21.Transport.part u0 I] ∈ split L₀ p x u0 :=
      P21.Occurrence.split_of_nonempty (fun n hn => by simp at hn) g0 hlay0 (by simp)
        (mem_biUnion.mpr ⟨w, mem_univ _, List.mem_toFinset.mpr (by simpa using hdec0)⟩)
    have hoptI : isOptPart L₀ p x I := γ.2.1 I (hIeq ▸ List.mem_cons_self)
    have hprop := (mem_filter.mp hγ).2.2 I (hIeq ▸ List.mem_cons_self)
    refine ⟨⟨g0.property.1, hsp0, hdec0, hpe.isOptPart_iff.mp hoptI, ?_⟩, ?_, ?_⟩
    · exact hprop
    · have hc : footprint' L₀ x γ.1.1.2 = footprint' L₀ x [P21.Transport.part u0 I] := by
        rw [hIeq]
        simp only [footprint', List.map_singleton, List.foldr_cons, List.foldr_nil, union_empty]
        exact hpe.sites'_eq
      exact hc
    · exact (congrArg (rawExact hd Q ε h p x w η a u₀ (Real.exp (L₀).K.ν : ℂ) 0 θ) hIeq).trans
        (listForall2_rawExact hd Q ε h p x w η a u₀ (Real.exp (L₀).K.ν : ℂ) 0 θ (.cons hpe .nil))
  have hΦ_inj : ∀ γ₁ (hγ₁ : γ₁ ∈ C₀) γ₂ (hγ₂ : γ₂ ∈ C₀),
      Φ γ₁ hγ₁ = Φ γ₂ hγ₂ → γ₁ = γ₂ := by
    intro γ₁ hγ₁ γ₂ hγ₂ heqΦ
    dsimp only [Φ] at heqΦ
    let I₁ := (hγ_data γ₁ hγ₁).choose
    let gP₁ := (hγ_data γ₁ hγ₁).choose_spec.choose
    obtain ⟨hIeq₁, hgPval₁, hhist₁, hok₁⟩ := (hγ_data γ₁ hγ₁).choose_spec.choose_spec
    let I₂ := (hγ_data γ₂ hγ₂).choose
    let gP₂ := (hγ_data γ₂ hγ₂).choose_spec.choose
    obtain ⟨hIeq₂, hgPval₂, hhist₂, hok₂⟩ := (hγ_data γ₂ hγ₂).choose_spec.choose_spec
    have hbw_eq : blockOfWork I₁.hist.work = blockOfWork I₂.hist.work := by
      have hpart := congrArg Prod.snd heqΦ
      have hwork := congrArg (fun J : Part d x.t => blockOfWork J.hist.work) hpart
      exact hwork
    have hgP_eq : gP₁.val = gP₂.val := by
      have h0eq : ((hfac (blockOfWork I₁.hist.work) hok₁).choose gP₁).val =
          ((hfac (blockOfWork I₂.hist.work) hok₂).choose gP₂).val := congrArg Prod.fst heqΦ
      have heq_inj : ∀ {b₁ b₂ : D4.Block d} (hb : b₁ = b₂) (h1 : OkBlock b₁) (h2 : OkBlock b₂)
          (x₁ : P21.Slice.Grouped L₀ p x P [b₁]) (x₂ : P21.Slice.Grouped L₀ p x P [b₂]),
          ((hfac b₁ h1).choose x₁).val = ((hfac b₂ h2).choose x₂).val → x₁.val = x₂.val := by
        intro b₁ b₂ hb h1 h2 x₁ x₂ h
        subst hb
        exact congrArg Subtype.val ((hfac b₁ h1).choose.injective (Subtype.ext h))
      exact heq_inj hbw_eq hok₁ hok₂ gP₁ gP₂ h0eq
    have hidx_eq : γ₁.1.1.1 = γ₂.1.1.1 := hgPval₁.symm.trans (hgP_eq.trans hgPval₂)
    have hI_eq : I₁ = I₂ := by
      have hpart : P21.Transport.part (P21.Path.replayAt L₀ p x ∅
            ((hfac (blockOfWork I₁.hist.work) hok₁).choose gP₁).val) I₁ =
          P21.Transport.part (P21.Path.replayAt L₀ p x ∅
            ((hfac (blockOfWork I₂.hist.work) hok₂).choose gP₂).val) I₂ :=
        congrArg Prod.snd heqΦ
      let aP := P21.Path.replayAt L₀ p x P gP₁.val
      have h1 : P21.Transport.part aP (P21.Transport.part (P21.Path.replayAt L₀ p x ∅
          ((hfac (blockOfWork I₁.hist.work) hok₁).choose gP₁).val) I₁) = I₁ := by
        rw [P21.Transport.twice_part]
        exact transport_part_self hhist₁
      have h2 : P21.Transport.part aP (P21.Transport.part (P21.Path.replayAt L₀ p x ∅
          ((hfac (blockOfWork I₂.hist.work) hok₂).choose gP₂).val) I₂) = I₂ := by
        rw [P21.Transport.twice_part]
        have haP : aP = P21.Path.replayAt L₀ p x P gP₂.val :=
          congrArg (P21.Path.replayAt L₀ p x P) hgP_eq
        rw [haP]
        exact transport_part_self hhist₂
      rw [← h1, hpart, h2]
    exact Subtype.ext (Subtype.ext (Prod.ext hidx_eq
      (hIeq₁.trans ((congrArg (fun J => [J]) hI_eq).trans hIeq₂.symm))))
  let T := (C₀).attach.image fun γ => Φ γ.1 γ.2
  have hT : ∀ xI ∈ T, Valid xI := by
    intro xI hxI
    obtain ⟨γ, _, rfl⟩ := mem_image.mp hxI
    exact (hΦ γ.1 γ.2).1
  have hj : ∀ xI, Valid xI → xI.2.recd.base.tmark < x.t := by
    rintro xI ⟨hidx, hsp, hdec, hopt, hns, _⟩
    exact (part_structure hd L₀ p x hr hg w hidx hsp hdec hopt hns).2.2.1
  let G (xI : P21.Path.Index d x.t × Part d x.t) :=
    Real.exp (-(∑ i ∈ footprint' L₀ x [xI.2], H i)) *
      Real.exp (δ₀ * (footprint' L₀ x [xI.2]).card) *
      ‖rawExactNoMul hd Q ε h p x w η a u₀ (Real.exp (L₀).K.ν : ℂ) xI.2‖
  have hG : ∀ xI, 0 ≤ G xI := by intro xI; unfold G; positivity
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : 0 ≤ (d : ℝ) - 1 := by linarith only [hd']
  refine le_trans (b := ((d : ℝ) - 1) * ∑ xI ∈ T, G xI) ?_ (mul_le_mul_of_nonneg_left ?_ hd0)
  · unfold T
    rw [← Finset.sum_attach C₀, Finset.mul_sum,
      Finset.sum_image (fun a _ b _ he => Subtype.ext (hΦ_inj a.1 a.2 b.1 b.2 he))]
    refine sum_le_sum fun γ _ => ?_
    let xI := Φ γ.1 γ.2
    obtain ⟨hv, hf, hwgt⟩ := hΦ γ.1 γ.2
    have hjt := hj xI hv
    obtain ⟨hidx, hsp, hdec, hopt, hns, _⟩ := hv
    have hsm : ‖SCB25.slotMul d (rawSlot (letterAt w ⟨xI.2.recd.base.tmark, hjt⟩))
        xI.2.recd.base.tslot‖ ≤ (d : ℝ) - 1 := by
      unfold SCB25.slotMul
      by_cases he : rawSlot (letterAt w ⟨xI.2.recd.base.tmark, hjt⟩) = xI.2.recd.base.tslot
      · rw [if_pos he, mul_one, show (1 : ℂ) - (d : ℂ) = ((1 - (d : ℝ) : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith only [hd'])]; linarith only [hd']
      · rw [if_neg he, mul_zero, sub_zero, norm_one]; linarith only [hd']
    unfold G
    rw [Split.discounted, PredSq.atRadius_eq, hf, hwgt,
      rawExact_slotMul_of_noShort hd Q ε h p x hr w η a u₀ (Real.exp (L₀).K.ν : ℂ) 0 θ hidx hsp hdec hopt hns hjt,
      norm_mul, ← mul_assoc, mul_left_comm ((d : ℝ) - 1)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsm (norm_nonneg _))
      (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
  · refine sum_by_mark_slot T G hG (fun xI hm => hj xI (hT xI hm)) slotBound ?_
    intro j s
    refine hslot j s _ ?_
    intro xI hxI
    obtain ⟨hm, hj', hs⟩ := mem_filter.mp hxI
    obtain ⟨hidx, hsp, hdec, hopt, hns, hu⟩ := hT xI hm
    exact ⟨hidx, hsp, hdec, hopt, hns, hu, hj', hs⟩



/-! The terminal menu separates the predictable rows from error increments.
Only the predictable rows require the spread at the issuing mark. -/

section Menu

def menu (y : Instc d) (u : Word d y.t) (j : Fin y.t) (s : Fin d) : Finset CTerm :=
  insert .static (((range (D4.depth y u j.val s)).image CTerm.n16A) ∪
    ((range (D4.depth y u j.val s)).image CTerm.n16E))

theorem mem_menu (y : Instc d) (u : Word d y.t) (j : Fin y.t) (s : Fin d) (t : CTerm) :
    t ∈ menu y u j s ↔ t = .static ∨
      (∃ r < D4.depth y u j.val s, t = .n16A r) ∨
      (∃ r < D4.depth y u j.val s, t = .n16E r) := by
  rcases Classical.em (t = .static) with rfl | _
  · simp [menu]
  simp only [menu, mem_insert, mem_union, mem_image, mem_range]
  exact or_congr Iff.rfl (or_congr
    (exists_congr fun _ => and_congr Iff.rfl eq_comm)
    (exists_congr fun _ => and_congr Iff.rfl eq_comm))

theorem sum_by_menu {L : Plan d} {p : Par} (x : Instc d) (w : Word d x.t)
    (j : Fin x.t) (s : Fin d) (S : Finset (P21.Path.Index d x.t × Part d x.t))
    (G : P21.Path.Index d x.t × Part d x.t → ℝ) (hG : ∀ xI, 0 ≤ G xI)
    (hS : ∀ xI ∈ S, (∃ front qb, Rows L p x w xI.2 front qb) ∧
      xI.2.recd.base.tmark = j.val ∧ xI.2.recd.base.tslot = s) :
    ∑ xI ∈ S, G xI ≤ ∑ t ∈ menu x w j s,
      ∑ xI ∈ S.filter (fun xI => (tags xI.2).getLast? = some t), G xI := by
  refine sum_le_sum_filter_of_exists S (menu x w j s)
    (fun t xI => (tags xI.2).getLast? = some t) G hG ?_
  intro xI hm
  obtain ⟨⟨front, qb, hr⟩, ht, hs⟩ := hS _ hm
  refine ⟨qb.1.term, ?_, by simp [tags, hr.rows]⟩
  rw [mem_menu, ← ht, ← hs]
  exact hr.back.2

private theorem menu_sum (x : Instc d) (w : Word d x.t) (j : Fin x.t) (s : Fin d)
    (F : CTerm → ℝ) :
    ∑ t ∈ menu x w j s, F t =
      (F .static + ∑ r ∈ range (D4.depth x w j.val s), F (.n16A r)) +
        ∑ r ∈ range (D4.depth x w j.val s), F (.n16E r) := by
  have hdj : Disjoint ((range (D4.depth x w j.val s)).image CTerm.n16A)
      ((range (D4.depth x w j.val s)).image CTerm.n16E) := by
    refine disjoint_left.mpr ?_
    intro t ha he
    obtain ⟨r, _, rfl⟩ := mem_image.mp ha
    obtain ⟨r', _, h⟩ := mem_image.mp he
    cases h
  rw [menu, sum_insert (by simp [mem_image]), sum_union hdj,
    sum_image (fun _ _ _ _ h => CTerm.n16A.inj h),
    sum_image (fun _ _ _ _ h => CTerm.n16E.inj h), add_assoc]

def terminalA {n : ℕ} (spread : Fin n → ℝ) (j : Fin n) : CTerm → ℝ
  | .static | .n16A _ => spread j
  | _ => 1

theorem terminalA_eq {n : ℕ} (spread : Fin n → ℝ) (j : Fin n) (t : CTerm) :
    terminalA spread j t = spread j ∨ terminalA spread j t = 1 := by
  rcases Classical.em (terminalA spread j t = spread j) with h | h
  · exact Or.inl h
  · right
    cases t <;> simp [terminalA] at h ⊢

end Menu

variable (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)

def terminalF (j : Fin x.t) (s : Fin d) (t : CTerm) : ℝ :=
  Real.exp (D0.tube hd ε h * (foreTermKappa t : ℝ)) *
    |altAgy.foreTerm x L₀ w (D6.observed x L₀ p η) (.inr (j.castSucc, s))
      { D4.vacant j.val s .fore with term := t }|

local notation "F₁" => (terminalF hd Q ε h p x w η)
local notation "W₁" => (PredSq.profile hd Q ε h p x w η)
local notation "M₁" => (n16ASumConst hd ε h)
local notation "ρ₁" => (D0.tube hd ε h)
local notation "B₁" => (D0.envelope hd ε h + 1)

theorem terminalF_nonneg (j : Fin x.t) (s : Fin d) (t : CTerm) : 0 ≤ F₁ j s t :=
  mul_nonneg (Real.exp_pos _).le (abs_nonneg _)

private theorem terminal_predictable (ht : 1 ≤ x.t) (hbr : (x.P.bareRun w).isSome)
    (j : Fin x.t) (s : Fin d) :
    F₁ j s .static + ∑ r ∈ range (D4.depth x w j.val s), F₁ j s (.n16A r) ≤ M₁ * W₁ j := by
  obtain ⟨hstat, hA⟩ := foreTerm_dir_le hd Q ε h p x ht w hbr η j s
  let W := altNamed.Wone hd Q ε h p x w η j.rev
  let B := altAgyR2.bStat hd Q ε h p x w η j.rev
  let D := (D0.stops hd ε h).δW
  let q := Real.exp (-(D / 2))
  have hw : 0 ≤ W := altNamed.Wone_nonneg hd Q ε h p x w η _
  have hb : 0 ≤ B := altAgyR2.bStat_nonneg hd Q ε h p x w η _
  have hdw : 0 < D := by
    change 0 < D0.levelRate hd / 16
    exact div_pos (D0.levelRate_pos hd) (by norm_num)
  have hq : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (half_pos hdw))
  have h0 : F₁ j s .static ≤ W + Real.sqrt (altAgyR2.statConst hd ε h) * B := by
    simp only [terminalF, foreTermKappa, Nat.cast_zero, mul_zero, Real.exp_zero, one_mul]
    exact hstat
  have hstep (r : ℕ) : F₁ j s (.n16A r) ≤ Real.exp ρ₁ * W * q ^ r := by
    refine (mul_le_mul_of_nonneg_left (hA r)
      (Real.exp_pos (ρ₁ * (foreTermKappa (.n16A r) : ℝ))).le).trans ?_
    have he : Real.exp (ρ₁ * (foreTermKappa (.n16A r) : ℝ)) * Real.exp (-(D * (r : ℝ))) ≤
        Real.exp ρ₁ * q ^ r := by
      unfold q
      rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
      simp only [foreTermKappa, Nat.cast_add, Nat.cast_one]
      have hh : ρ₁ ≤ D / 2 := tube_le_deltaW_half hd ε h
      linarith only [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α := ℝ) r)]
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right he hw).trans (le_of_eq (by ring))
  have hsum : ∑ r ∈ range (D4.depth x w j.val s), F₁ j s (.n16A r) ≤
      Real.exp ρ₁ * W * (1 - q)⁻¹ := by
    refine (sum_le_sum fun r _ => hstep r).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (geom_sum_le_inv (Real.exp_pos _).le hq _)
      (mul_nonneg (Real.exp_pos _).le hw)
  have hm : 1 + Real.exp ρ₁ * (1 - q)⁻¹ ≤ M₁ := le_max_left _ _
  have hn : Real.sqrt (altAgyR2.statConst hd ε h) ≤ M₁ := le_max_right _ _
  refine (add_le_add h0 hsum).trans ?_
  change _ ≤ M₁ * (W + B)
  linarith only [mul_le_mul_of_nonneg_right hm hw, mul_le_mul_of_nonneg_right hn hb]

private def errorSlot (j : Fin x.t) (s : Fin d) : ℝ :=
  ∑ r ∈ range (D4.depth x w j.val s),
    Real.exp ((D0.stops hd ε h).κ'' * (r : ℝ)) *
      |D6.incrementE x w L₀ (D6.observed x L₀ p η) (.inr (j.castSucc, s)) r|

local notation "e₁" => (errorSlot hd Q ε h p x w η)

private theorem terminal_error (j : Fin x.t) (s : Fin d) :
    ∑ r ∈ range (D4.depth x w j.val s), F₁ j s (.n16E r) ≤ Real.exp ρ₁ * e₁ j s := by
  unfold errorSlot
  rw [Finset.mul_sum]
  refine sum_le_sum fun r _ => ?_
  rw [← mul_assoc]
  have he : Real.exp (ρ₁ * (foreTermKappa (.n16E r) : ℝ)) ≤
      Real.exp ρ₁ * Real.exp ((D0.stops hd ε h).κ'' * (r : ℝ)) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    have ht_le := tube_le_kappa''_half hd ε h
    have hκ : 0 < (D0.stops hd ε h).κ'' := by
      change 0 < D0.levelRate hd / 4
      exact div_pos (D0.levelRate_pos hd) (by norm_num)
    simp only [foreTermKappa, Nat.cast_add, Nat.cast_one]
    have hh : ρ₁ ≤ (D0.stops hd ε h).κ'' := by linarith only [ht_le, hκ]
    linarith only [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α := ℝ) r)]
  exact mul_le_mul_of_nonneg_right he (abs_nonneg _)

private theorem terminal_slot (spread : Fin x.t → ℝ) (ht : 1 ≤ x.t)
    (hbr : (x.P.bareRun w).isSome) (hsp : ∀ j, 0 ≤ spread j) (j : Fin x.t) (s : Fin d) :
    ∑ t ∈ menu x w j s, F₁ j s t * terminalA spread j t ≤
      M₁ * (spread j ^ 2 + W₁ j ^ 2) + Real.exp ρ₁ * e₁ j s := by
  rw [menu_sum]
  simp only [terminalA, mul_one, ← Finset.sum_mul, ← add_mul]
  refine add_le_add ?_ (terminal_error hd Q ε h p x w η j s)
  refine (mul_le_mul_of_nonneg_right (terminal_predictable hd Q ε h p x w η ht hbr j s)
    (hsp j)).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (n16ASumConst_nonneg hd ε h)
  nlinarith only [sq_nonneg (spread j - W₁ j), sq_nonneg (spread j), sq_nonneg (W₁ j)]

def terminalPrice : ℝ :=
  (d : ℝ) * M₁ * (((D0.tolerance hd ε h).χ) / 64 + 4 * B₁) + 2 * Real.exp ρ₁

theorem terminalPrice_nonneg : 0 ≤ terminalPrice hd ε h := by
  have hm := n16ASumConst_nonneg hd ε h
  have hχ := (D0.tolerance_pos hd ε h).1
  have he := D0.envelope_pos hd ε h
  unfold terminalPrice
  positivity

/-- The total terminal charge is uniform in the length and in the spread.
The error increments are paid directly, with no factor of the word length. -/
theorem terminal_total (spread : Fin x.t → ℝ) (E : ℝ) (ht : 1 ≤ x.t)
    (hbr : (x.P.bareRun w).isSome) (hsp : ∀ j, 0 ≤ spread j)
    (hsq : ∑ j, spread j ^ 2 ≤ ((D0.tolerance hd ε h).χ) * E / 64)
    (hstatic : scoreE hd Q ε h p x w η a ≤ 2 * E) :
    ∑ j, ∑ s, ∑ t ∈ menu x w j s, F₁ j s t * terminalA spread j t ≤
      terminalPrice hd ε h * E := by
  have he : ∑ j, ∑ s, e₁ j s ≤ 2 * E :=
    (sum_dir_incrementE_le_scoreE hd Q ε h p x w hbr η a).trans hstatic
  have hwe : ∑ j, W₁ j ^ 2 ≤ 4 * B₁ * E := by
    have hb : 0 ≤ 2 * B₁ := by have := D0.envelope_pos hd ε h; positivity
    exact (PredSq.profile_sq hd Q ε h p x w η a ht hbr).trans
      ((mul_le_mul_of_nonneg_left hstatic hb).trans (le_of_eq (by ring)))
  refine (sum_le_sum fun j _ => sum_le_sum fun s _ =>
    terminal_slot hd Q ε h p x w η spread ht hbr hsp j s).trans ?_
  have hm := n16ASumConst_nonneg hd ε h
  have hprod := mul_le_mul_of_nonneg_left (add_le_add hsq hwe) (mul_nonneg (Nat.cast_nonneg d) hm)
  have herr := mul_le_mul_of_nonneg_left he (Real.exp_pos ρ₁).le
  simp only [Finset.sum_add_distrib, Finset.sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum]
  unfold terminalPrice
  linarith only [hprod, herr]



/-- Upper price evaluated at radius one. The maximum is the expression used in
the forecast constants, so this bound can be imposed before choosing the tube. -/
theorem terminalPrice_le :
    terminalPrice hd ε h ≤
      (d : ℝ) * max
        (1 + Real.exp 1 * (1 - Real.exp (-((D0.stops hd ε h).δW / 2)))⁻¹)
        (Real.sqrt (D0.reserve hd ε h / (1 - Real.exp (-(D0.small hd ε))) ^ 2)) *
      (((D0.tolerance hd ε h).χ) / 64 + 4 * B₁) + 2 * Real.exp 1 := by
  have hsm : D0.small hd ε ≤ (1 - thetaW d * Real.sqrt d) / 64 := by
    refine (D0.small_le_early hd h).trans ?_
    exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have ht : ρ₁ ≤ 1 := by
    linarith only [tube_le_small_div_16 hd ε h, hsm,
      mul_nonneg (thetaW_pos hd).le (Real.sqrt_nonneg (d : ℝ))]
  have hδ : 0 < (D0.stops hd ε h).δW := by
    change 0 < D0.levelRate hd / 16
    exact div_pos (D0.levelRate_pos hd) (by norm_num)
  have hq := inv_pos.mpr (sub_pos.mpr
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (half_pos hδ))))
  have hχ := (D0.tolerance_pos hd ε h).1
  have he := D0.envelope_pos hd ε h
  unfold terminalPrice n16ASumConst altAgyR2.statConst
  refine add_le_add (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg d)) (by positivity))
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ht) zero_le_two)
  exact max_le_max (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr ht) hq.le)) le_rfl


end CritFPTAS.CA1V2J.P16.P16K3.LinkForm
end
