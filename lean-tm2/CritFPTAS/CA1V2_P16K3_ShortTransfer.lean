import CritFPTAS.CA1V2_P16K3_ShortForm
import CritFPTAS.CA1V2_P16_alt_agy_OptShortErrGeom

/-! Transfer the single short components with a nonstatic row to empty-obstacle paths.
The target keeps the obstacle test, so that every nonzero weight has a genuine
preimage at which the directional cap can be checked. -/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ShortForm

open Finset MeasureTheory AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words D4 P21 P12 P16
open ConcreteC (vEnc)
open altAgy altAgy.W2 altAgyR2
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
set_option autoImplicit false

open private blockOfWork blockOfWork_restrictTo transport_part_self cutConnected_singleton from CritFPTAS.CA1V2_P16_alt_agy_OptPolicy

variable {d m : ℕ}

def isShortErrPart (L : Plan d) (p : Par) (x : Instc d) (I : Part d x.t) : Prop :=
  isOptPart L p x I ∧ HasShort I ∧ ∃ q ∈ D4.rows I.recd, q.1.term ≠ .static

lemma isShortErrPart_of_partEquiv {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
    {I J : Part d x.t} (h : altAgy.PartEquiv L p x w I J) :
    isShortErrPart L p x I ↔ isShortErrPart L p x J := by
  unfold isShortErrPart HasShort
  rw [h.isOptPart_iff, h.recd]

variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)

theorem err_of_singleton {w : Word d x.t} {γ : CutOptComp hd Q ε h p x w}
    (hγ : γ ∈ singleShortErrComps hd Q ε h p x w)
    {I : Part d x.t} (he : γ.1.1.2 = [I]) : isShortErrPart L₀ p x I := by
  obtain ⟨hm, J, hJ, herr⟩ := mem_filter.mp hγ
  obtain ⟨_, _, K, hK, hshort⟩ := mem_filter.mp hm
  rw [he] at hJ hK
  obtain rfl := List.mem_singleton.mp hJ
  obtain rfl := List.mem_singleton.mp hK
  exact ⟨γ.2.1 _ (he ▸ List.mem_cons_self), hshort, herr⟩

def emptyShortErrPlaced (w : Word d x.t) : Finset (P21.Path.Index d x.t × Part d x.t) := by
  classical
  exact (P21.Occurrence.isolated L₀ p x).toFinset.filter fun xI =>
    isShortErrPart L₀ p x xI.2 ∧
    [xI.2] ∈ D4.decorate L₀ p x w [xI.2.hist] ∧
    WF4 (L₀).block x.t xI.2.recd ∧
    SelfNarrow (D4.placed [xI.2]) univ ∧
    SC.KID.ValidR2NoL3 (L₀).block (D4.placed [xI.2]) (D4.filterPair L₀ x w) univ

lemma emptyShortErrPlaced_filterPair {w : Word d x.t}
    {xI : P21.Path.Index d x.t × Part d x.t}
    (hxI : xI ∈ emptyShortErrPlaced hd Q ε h p x w) :
    D4.filterPair L₀ x w xI.2.recd xI.2.recd := by
  classical
  have hval := (mem_filter.mp hxI).2.2.2.2.2
  exact hval.2.2.2.2.1 ⟨0, by simp⟩ (mem_univ _) ⟨0, by simp⟩ (mem_univ _) (Or.inl rfl)

/-- Bijection preserving the signed weight, record list and both footprints. -/
theorem singleShortErrComps_bij_empty (hx : OK (L₀).K ε p x) (w : Word d x.t) (hw : x.P.live w)
    (η : D6.Sample L₀ p x) (a : D7.Cover L₀ p x) (u : U3) (z v : ℂ) (θ : Fin x.t → Fin m) :
    ∃ Φ : ∀ γ ∈ singleShortErrComps hd Q ε h p x w, P21.Path.Index d x.t × Part d x.t,
      (∀ γ hγ, Φ γ hγ ∈ (emptyShortErrPlaced hd Q ε h p x w).filter
          (fun xI => D4.obstacles (L₀).block (permanents x.P w) xI.2.recd)) ∧
      (∀ γ₁ hγ₁ γ₂ hγ₂, Φ γ₁ hγ₁ = Φ γ₂ hγ₂ → γ₁ = γ₂) ∧
      (∀ xI ∈ (emptyShortErrPlaced hd Q ε h p x w).filter
          (fun xI => D4.obstacles (L₀).block (permanents x.P w) xI.2.recd),
        ∃ γ, ∃ hγ : γ ∈ singleShortErrComps hd Q ε h p x w, Φ γ hγ = xI) ∧
      (∀ γ hγ, cutOptW hd Q ε h p x w η a u z v θ γ =
          rawExact hd Q ε h p x w η a u z v θ [(Φ γ hγ).2]) ∧
      (∀ γ hγ, γ.1.1.2.map Part.recd = [(Φ γ hγ).2.recd]) ∧
      (∀ γ hγ, cutOptF hd Q ε h p x w γ = Fibre.footprint L₀ [(Φ γ hγ).2]) ∧
      (∀ γ hγ, footprint' L₀ x γ.1.1.2 = footprint' L₀ x [(Φ γ hγ).2]) := by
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
  -- Helper: extract block, `Grouped`, `OkBlock` from `γ ∈ singleShortErrComps`
  have hγ_data : ∀ γ ∈ singleShortErrComps hd Q ε h p x w,
      ∃ (I : Part d x.t) (gP : P21.Slice.Grouped L₀ p x P [blockOfWork I.hist.work]),
        γ.1.1.2 = [I] ∧ gP.val = γ.1.1.1 ∧
        I.hist = D4.restrictTo (L₀).block.g p.R (P21.Path.replayAt L₀ p x P gP.val)
          (blockOfWork I.hist.work) ∧
        OkBlock (blockOfWork I.hist.work) := by
    intro γ hγ
    obtain ⟨_, hlen, _⟩ := mem_filter.mp (mem_filter.mp hγ).1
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
    have herrI := err_of_singleton hd Q ε h p x hγ hIeq
    have hnw : I.recd.base.tkind ≠ .wall := by rw [herrI.1.1]; decide
    have hnw_b : D4.kind b.terminal ≠ .wall := htk ▸ hnw
    have hobsI := hval.1 I List.mem_cons_self
    have hcl := W2.clear_of_ne_wall hg hf hl hnw hobsI.1 hobsI.2
    refine ⟨I, ⟨γ.1.1.1, hiP, hbw.symm ▸ hbs⟩, hIeq, rfl, hbw.symm ▸ hhist, ?_⟩
    rw [hbw]
    exact ⟨hnw_b, hcl, by simp, by simp⟩
  -- Helper: extract `Grouped`, `OkBlock` from `xI ∈ (emptyShortErrPlaced w).filter (D4.obstacles ...)`
  have hxI_data : ∀ xI ∈ (emptyShortErrPlaced hd Q ε h p x w).filter
        (fun xI => D4.obstacles (L₀).block P xI.2.recd),
      ∃ g0 : P21.Slice.Grouped L₀ p x ∅ [blockOfWork xI.2.hist.work],
        g0.val = xI.1 ∧
        xI.2.hist = D4.restrictTo (L₀).block.g p.R (P21.Path.replayAt L₀ p x ∅ g0.val)
          (blockOfWork xI.2.hist.work) ∧
        OkBlock (blockOfWork xI.2.hist.work) := by
    intro xI hxI
    obtain ⟨hmem, hobs⟩ := mem_filter.mp hxI
    obtain ⟨hiso, herr, hdec, hwf, _, _⟩ := mem_filter.mp hmem
    obtain ⟨hidx, hsp⟩ := (P21.Occurrence.isolated_mem L₀ p x).mp (List.mem_toFinset.mp hiso)
    obtain ⟨bs, hbs, hlay⟩ := P21.Occurrence.layout_of_split
      (fun n hn => by simp at hn) hidx hsp
    have hbs1 : bs.length = 1 := by
      have := congrArg List.length hlay
      simp only [List.length_map] at this
      exact this.symm
    obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp hbs1
    have hhist : xI.2.hist = D4.restrictTo (L₀).block.g p.R (P21.Path.replayAt L₀ p x ∅ xI.1) b :=
      (List.cons.inj hlay).1
    have hbw : blockOfWork xI.2.hist.work = b := by rw [hhist, blockOfWork_restrictTo]
    obtain ⟨hf, hl, htk, _, _, _⟩ := P21.Extraction.shape hdec List.mem_cons_self hhist
    have hnw : xI.2.recd.base.tkind ≠ .wall := by rw [herr.1.1]; decide
    have hnw_b : D4.kind b.terminal ≠ .wall := htk ▸ hnw
    have hcl := W2.clear_of_ne_wall hg hf hl hnw hwf hobs
    refine ⟨⟨xI.1, hidx, hbw.symm ▸ hbs⟩, rfl, hbw.symm ▸ hhist, ?_⟩
    rw [hbw]
    exact ⟨hnw_b, hcl, by simp, by simp⟩
  -- Define the forward map `Φ` on `γ ∈ singleShortErrComps`
  let Φ : ∀ γ ∈ singleShortErrComps hd Q ε h p x w, P21.Path.Index d x.t × Part d x.t :=
    fun γ hγ =>
      let hd1 := hγ_data γ hγ
      let I := hd1.choose
      let gP := hd1.choose_spec.choose
      let hok := hd1.choose_spec.choose_spec.2.2.2
      let e := (hfac (blockOfWork I.hist.work) hok).choose
      let g0 := e gP
      (g0.val, P21.Transport.part (P21.Path.replayAt L₀ p x ∅ g0.val) I)
  refine ⟨Φ, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Maps into `(emptyShortErrPlaced w).filter (D4.obstacles ...)`
    intro γ hγ
    dsimp only [Φ]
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
    have hvalP : D4.valid L₀ x w [I] := (hcomp.resolve_left (by simp)).2
    have hI0_hist : (P21.Transport.part u0 I).hist = D4.restrictTo (L₀).block.g p.R u0 b := by
      change P21.Transport.changeTape u0 I.hist = _; rw [hhist]; exact hct
    have hdec0 : [P21.Transport.part u0 I] ∈ D4.decorate L₀ p x w [(P21.Transport.part u0 I).hist] := by
      have hd0 := P21.Transport.decorate L₀ p x w u0 hdecP
      simpa [P21.Transport.part] using hd0
    have hval0 : D4.valid L₀ x w [P21.Transport.part u0 I] := by
      have hv0 := (P21.Transport.valid L₀ x w u0).mpr hvalP
      simpa using hv0
    have hlay0 : P21.Occurrence.Layout L₀ p u0 [b] [P21.Transport.part u0 I] := by
      unfold P21.Occurrence.Layout; simp [hI0_hist]
    have hsp0 : [P21.Transport.part u0 I] ∈ split L₀ p x u0 :=
      P21.Occurrence.split_of_nonempty (fun n hn => by simp at hn) g0 hlay0 (by simp)
        (mem_biUnion.mpr ⟨w, mem_univ _, List.mem_toFinset.mpr (by simpa using hdec0)⟩)
    have hiso0 : (g0.val, P21.Transport.part u0 I) ∈ P21.Occurrence.isolated L₀ p x :=
      (P21.Occurrence.isolated_mem L₀ p x).mpr ⟨g0.property.1, hsp0⟩
    have herrI := err_of_singleton hd Q ε h p x hγ hIeq
    have herr0 : isShortErrPart L₀ p x (P21.Transport.part u0 I) :=
      (isShortErrPart_of_partEquiv hpe).mp herrI
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨List.mem_toFinset.mpr hiso0, herr0, hdec0,
      (hval0.1 _ List.mem_cons_self).1, hval0.2.1, hval0.2.2⟩,
      (hval0.1 _ List.mem_cons_self).2⟩
  · -- Injective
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
  · -- Surjective
    intro xI hxI
    obtain ⟨g0, hg0val, hhist0, hok⟩ := hxI_data xI hxI
    let b := blockOfWork xI.2.hist.work
    let e := (hfac b hok).choose
    let gP := e.symm g0
    have hegP : e gP = g0 := e.apply_symm_apply g0
    have hcut := (hfac b hok).choose_spec gP
    let aP := P21.Path.replayAt L₀ p x P gP.val
    let u0 := P21.Path.replayAt L₀ p x ∅ g0.val
    have ⟨hct, heqH⟩ := W2.histEquiv_of_cut_internal hd Q L₀ p x hr hg w θ hok.1 hok.2
      gP uEmpty.default (e gP) hcut
    rw [hegP] at hct heqH
    have hct_rev : P21.Transport.changeTape aP (D4.restrictTo (L₀).block.g p.R u0 b) =
        D4.restrictTo (L₀).block.g p.R aP b := by
      rw [← hct, P21.Transport.twice, P21.Transport.change_restrict]
    let I := P21.Transport.part aP xI.2
    have hI_hist : I.hist = D4.restrictTo (L₀).block.g p.R aP b := by
      change P21.Transport.changeTape aP xI.2.hist = _
      rw [hhist0]
      exact hct_rev
    have hpe : altAgy.PartEquiv L₀ p x w xI.2 I :=
      (W2.PartEquiv.of_changeTape hhist0 hct_rev heqH.symm).toSites
    obtain ⟨hmem, hobs⟩ := mem_filter.mp hxI
    obtain ⟨_, herr0, hdec0, hwf0, hsn0, hval0⟩ := mem_filter.mp hmem
    have hdecP : [I] ∈ D4.decorate L₀ p x w [I.hist] := by
      have := P21.Transport.decorate L₀ p x w aP hdec0
      simpa [I, P21.Transport.part] using this
    have hvalP : D4.valid L₀ x w [I] := by
      have hv0 : D4.valid L₀ x w [xI.2] :=
        ⟨fun J hJ => (List.mem_singleton.mp hJ) ▸ ⟨hwf0, hobs⟩, hsn0, hval0⟩
      have := (P21.Transport.valid L₀ x w aP).mpr hv0
      simpa [I] using this
    have hcompP : compatible L₀ p x w [I] := Or.inr ⟨hdecP, hvalP⟩
    have hlayP : P21.Occurrence.Layout L₀ p aP [b] [I] := by
      unfold P21.Occurrence.Layout; simp [hI_hist]
    have hspP : [I] ∈ split L₀ p x aP :=
      P21.Occurrence.split_of_compatible hd hr hg gP hlayP hcompP
    have hplP : (gP.val, [I]) ∈ P21.Occurrence.placed L₀ p x w :=
      (P21.Occurrence.placed_mem L₀ p x w).mpr ⟨⟨gP.property.1, hspP⟩, hcompP⟩
    have herrP : isShortErrPart L₀ p x I := (isShortErrPart_of_partEquiv hpe).mp herr0
    let γ : CutOptComp hd Q ε h p x w :=
      ⟨⟨(gP.val, [I]), hplP⟩, fun J hJ => (List.mem_singleton.mp hJ) ▸ herrP.1,
        cutConnected_singleton L₀ I⟩
    have hγ_mem : γ ∈ singleShortErrComps hd Q ε h p x w :=
      mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, rfl, I, List.mem_cons_self, herrP.2.1⟩,
        I, List.mem_cons_self, herrP.2.2⟩
    refine ⟨γ, hγ_mem, ?_⟩
    -- Show `Φ γ hγ_mem = xI`
    dsimp only [Φ]
    let I' := (hγ_data γ hγ_mem).choose
    let gP' := (hγ_data γ hγ_mem).choose_spec.choose
    obtain ⟨hIeq', hgPval', _, hok'⟩ := (hγ_data γ hγ_mem).choose_spec.choose_spec
    have hII' : I' = I := (List.cons.inj hIeq').1.symm
    have hb' : blockOfWork I'.hist.work = b := by
      rw [hII', hI_hist, blockOfWork_restrictTo]
    have hg0_eq : ((hfac (blockOfWork I'.hist.work) hok').choose gP').val = xI.1 := by
      have heq_apply : ∀ {b' : D4.Block d} (hb : b' = b) (h' : OkBlock b')
          (x' : P21.Slice.Grouped L₀ p x P [b']),
          x'.val = gP.val → ((hfac b' h').choose x').val = xI.1 := by
        intro b' hb h' x' hx'
        subst hb
        have : x' = gP := Subtype.ext hx'
        rw [this]
        exact (congrArg Subtype.val hegP).trans hg0val
      exact heq_apply hb' hok' gP' hgPval'
    refine Prod.ext hg0_eq ?_
    dsimp only
    rw [hg0_eq]
    change P21.Transport.part (P21.Path.replayAt L₀ p x ∅ xI.1) I' = xI.2
    rw [hII', ← hg0val]
    change P21.Transport.part u0 (P21.Transport.part aP xI.2) = xI.2
    rw [P21.Transport.twice_part]
    exact transport_part_self hhist0
  · -- Signed activity
    intro γ hγ
    dsimp only [Φ, cutOptW]
    let I := (hγ_data γ hγ).choose
    let gP := (hγ_data γ hγ).choose_spec.choose
    obtain ⟨hIeq, _, hhist, hok⟩ := (hγ_data γ hγ).choose_spec.choose_spec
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
    exact (congrArg (rawExact hd Q ε h p x w η a u z v θ) hIeq).trans
      (listForall2_rawExact hd Q ε h p x w η a u z v θ (.cons hpe .nil))
  · -- `map Part.recd` matches
    intro γ hγ
    dsimp only [Φ]
    obtain ⟨hIeq, _, _, _⟩ := (hγ_data γ hγ).choose_spec.choose_spec
    exact congrArg (List.map Part.recd) hIeq
  · -- `cutOptF` matches
    intro γ hγ
    dsimp only [Φ, cutOptF]
    obtain ⟨hIeq, _, _, _⟩ := (hγ_data γ hγ).choose_spec.choose_spec
    have heq := congrArg (Fibre.footprint L₀) hIeq
    exact heq
  · -- `footprint'` matches
    intro γ hγ
    dsimp only [Φ]
    obtain ⟨hIeq, _, _, _⟩ := (hγ_data γ hγ).choose_spec.choose_spec
    have heq := congrArg (footprint' L₀ x) hIeq
    exact heq

theorem sum_transfer (hx : OK (L₀).K ε p x) (w : Word d x.t) (hw : x.P.live w)
    (η : D6.Sample L₀ p x) (a : D7.Cover L₀ p x) (u : U3) (z v : ℂ) (θ : Fin x.t → Fin m)
    (F : Finset (Site' x) → ℂ → ℝ) :
    ∑ γ ∈ singleShortErrComps hd Q ε h p x w,
      F (footprint' L₀ x γ.1.1.2) (cutOptW hd Q ε h p x w η a u z v θ γ) =
    ∑ xI ∈ (emptyShortErrPlaced hd Q ε h p x w).filter
      (fun xI => D4.obstacles (L₀).block (permanents x.P w) xI.2.recd),
      F (footprint' L₀ x [xI.2]) (rawExact hd Q ε h p x w η a u z v θ [xI.2]) := by
  obtain ⟨Φ, hm, hi, hs, ha, _, _, hf⟩ :=
    singleShortErrComps_bij_empty hd Q ε h p x hx w hw η a u z v θ
  exact Finset.sum_bij Φ hm hi hs fun γ hγ => congrArg₂ F (hf γ hγ) (ha γ hγ)



/-- Nonzero weight forces a genuinely accessible directional arm, including
the backwards cap, the truncation by stretch length and a previous incidence. -/
theorem nonzero_geometry (hx : OK (L₀).K ε p x) (w : Word d x.t) (hw : x.P.live w)
    (η : D6.Sample L₀ p x) (a : D7.Cover L₀ p x) (u : U3) (z v : ℂ) (θ : Fin x.t → Fin m)
    {y : P21.Path.Index d x.t × Part d x.t}
    (hm : y ∈ (emptyShortErrPlaced hd Q ε h p x w).filter
      (fun xI => D4.obstacles (L₀).block (permanents x.P w) xI.2.recd))
    (hne : rawExact hd Q ε h p x w η a u z v θ [y.2] ≠ 0) :
    ∃ (j : Fin x.t) (s : Fin d) (path : List x.V) (alt : Option (ℕ × Bool)) (tb : CTerm),
      y.1 ∈ P21.Path.indices L₀ p x ∅ ∧
      [y.2] ∈ split L₀ p x (P21.Path.replayAt L₀ p x ∅ y.1) ∧
      [y.2] ∈ D4.decorate L₀ p x w [y.2.hist] ∧
      D4.filterPair L₀ x w y.2.recd y.2.recd ∧
      isOptPart L₀ p x y.2 ∧ HasShort y.2 ∧
      (∃ q ∈ D4.rows y.2.recd, q.1.term ≠ .static) ∧
      y.2.recd.base.tmark = j.val ∧ y.2.recd.base.tslot = s ∧
      y.2.recd.base.rows.getLast?.map D4.mainLeg = some (path.map vEnc) ∧
      y.2.recd.base.rows.getLast?.map RowD.alt = some alt ∧
      y.2.recd.base.rows.getLast?.map RowD.term = some tb ∧
      2 ≤ y.2.recd.base.kDeg ∧
      path ∈ D4.arms x w j.val s false ∧
      AltOK x.t j.val alt ∧
      Menu L₀ x w j.val s (source L₀ x j.val s path alt tb).1 ∧
      path.length - 1 ∈ Icc 1 (min (Fintype.card x.V)
        (y.2.recd.base.Gst + (D0.layout hd ε).Dc + 2)) ∧
      (j.castSucc, path) ∈ cappedArms x w (path.length - 1) ∧
      ∃ i < j.val, SC.Hrel.G3Sh (fgeomOf x w) ((D0.layout hd ε).Dc - 1) j.val i path := by
  have hm0 := (mem_filter.mp hm).1
  obtain ⟨hiso, ⟨hopt, hshort, herr⟩, hdec, _, _, _⟩ := mem_filter.mp hm0
  obtain ⟨hidx, hsp⟩ := (P21.Occurrence.isolated_mem L₀ p x).mp (List.mem_toFinset.mp hiso)
  have hfp := emptyShortErrPlaced_filterPair hd Q ε h p x hm0
  have hg : 2 ≤ (L₀).block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  obtain ⟨_, _, ht, _, _, front, qb, hrw⟩ :=
    structure_rows hd L₀ p x hx.1 hg w hidx hsp hdec hfp hopt hshort
  obtain ⟨path, harm, _, hleg, htraj, hland, i₀, rest, k, _, hpiv, _, hik, hkj, hv⟩ := hrw.arm
  let j : Fin x.t := ⟨_, ht⟩
  let s := y.2.recd.base.tslot
  have hsrc : Menu L₀ x w j.val s (source L₀ x j.val s path qb.1.alt qb.1.term).1 := by
    have hs := P7K.S3w.arrows_same hland
    have hlow : D4.lowRange L₀ qb.1 =
        D4.lowRange L₀ (source L₀ x j.val s path qb.1.alt qb.1.term).1 := by
      unfold D4.lowRange
      rw [hs.traj]
      rfl
    have hq := hrw.menu
    unfold Menu at hq
    rw [hs.term, hs.qry, hlow] at hq
    exact hq
  obtain ⟨Φ, _, _, hs, hact, hrec, _, _⟩ :=
    singleShortErrComps_bij_empty hd Q ε h p x hx w hw η a u z v θ
  obtain ⟨γ, hγ, he⟩ := hs y hm
  have hwt := hact γ hγ
  have hr := hrec γ hγ
  rw [he] at hwt hr
  obtain ⟨I, hI⟩ := List.length_eq_one_iff.mp (mem_filter.mp (mem_filter.mp hγ).1).2.1
  rw [hI] at hr
  have hrI : I.recd = y.2.recd := (List.cons.inj hr).1
  have him : I ∈ γ.1.1.2 := hI ▸ List.mem_cons_self
  have hk : 2 ≤ y.2.recd.base.kDeg := by
    have hk0 := part_str_succ_le_kDeg hd Q ε h p x hx hw (cutOptComp_mem_placements hd Q ε h p x γ)
      him (by rw [hrI, hopt.1]; decide)
    rw [hrI, hpiv, List.length_cons] at hk0
    omega
  have hγne : cutOptW hd Q ε h p x w η a u z v θ γ ≠ 0 := hwt.symm ▸ hne
  have hqb : qb ∈ D4.rows I.recd := by rw [hrI, hrw.rows]; simp
  have hbefore := ShortGeo.before_of_cutOptW hd Q ε h p x w η a u z v θ γ hγne him hqb
    j.castSucc s hrw.pos hrw.slot hrw.nm
  rw [hrI] at hbefore
  have htime : 1 ≤ x.t := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) ht)
  obtain ⟨hR, hcap, i, hi, _, hstretch⟩ :=
    ShortGeo.trunc_and_cap hd Q ε h p x htime w (x.P.sdl_bareLive_of_live w hw)
      η y.2.recd qb.1 hrw.channel j.castSucc s path harm hleg htraj hrw.pos rfl
      hpiv hik hkj hv ⟨qb.1.term, qb.1.qry, hbefore⟩
  refine ⟨j, s, path, qb.1.alt, qb.1.term, hidx, hsp, hdec, hfp, hopt, hshort, herr, rfl, rfl,
    ?_, ?_, ?_, hk, harm, hrw.alt, hsrc, hR, hcap, i, hi, hstretch⟩
  · simp [hrw.baseRows, hleg]
  · simp [hrw.baseRows]
  · simp [hrw.baseRows]


end CritFPTAS.CA1V2J.P16.P16K3.ShortForm
end
