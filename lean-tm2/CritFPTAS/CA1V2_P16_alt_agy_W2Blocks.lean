import CritFPTAS.CA1V2_P16_alt_agy_W2Valid
import CritFPTAS.CA1V2_P21_Replay
import CritFPTAS.CA1V2_P16_Replay

/-!
# CA-1 v2, P16 (`altAgy`). `(W2)` Multi-Block `Grouped` Bijection and Replay/Span Invariance

Establishes the exact multi-block `Grouped` bijection and replay/span invariance required for
`(W2)` placement factorization without `implicitShape = true`:

1. **`HistEquiv`, `PartEquiv`, and `Cut` invariance** (`histEquiv_of_cut_exterior`,
   `histEquiv_of_cut_internal`):
   By re-seeding `P21.altAgy.FoldRun` to `D9.layer` and tracing `ReplayScale.Trace.run` along
   `StepRel`, both `D9.replay` (for all `η`, `dir`) and `ReplayScale.spans` are preserved verbatim
   across every `P21.Slice.Cut`, on both exterior blocks `C ∈ U ++ V` and the cut free block `B`.
2. **Multi-block `Grouped` bijection** (`empty_grouped_unique`, `peel_free_blocks`,
   `grouped_split_equiv`):
   Under `OK (plan hd Q ε h).K ε p x` and `x.P.live w`, `Grouped L₀ p x P []` is a singleton, and
   iterating `P21.Gap.factor_fits` yields an explicit equivalence
   `Grouped L₀ p x P bs ≃ Grouped L₀ p x P (bs.filter Q) × Grouped L₀ p x P (bs.filter (!Q ·))`
   carrying `HistEquiv` and `Transport.changeTape` identities on every block of both halves.
3. **Chronological merge geometry** (`mergeBlocks`, `mergeParts`, `pad_disjoint_gap`):
   Canonical chronological interleaving of disjointly-padded block/part lists, with exact
   uniqueness (`mergeBlocks_eq_of_pairwise`), filter recovery, and gap-separation equivalence.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.altAgy.W2

open Finset AH ReadoutAsm CA2 SC.Phi SC.Words D4 P21
open P21.Path P21.Slice P21.Transport P21.altAgy
open private P21.altAgy.foldRun_of_perform P21.altAgy.foldRun_of_clean_single
  from CritFPTAS.CA1V2_P21_Replay
open private P21.Gap.single_region from CritFPTAS.CA1V2_P21_Gap
open private P4.grouped_slices P4.accounts P4.Slices.sep P4.Slices.ord P4.grouped_gaps
  P4.Apart P4.piece_bounds P4.piece_gap from CritFPTAS.CA1V2_P4

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

/-! ## 1. `HistEquiv`, `PartEquiv`, `FoldRun.reseed`, and `Slice.Cut` invariance -/

section CutReplay
variable {d m t : ℕ}

/-- Two restricted replays have identical `src`, `work`, `fixed`, `D9.layer` (up to `LayerEq`),
and `ReplayScale.spans` — hence identical `D9.replay`, `D8.coverFactor`, `ReplayScale.owners`,
`Copies.key`, `Copies.signature`, and `Copies.scalar`. -/
structure HistEquiv (L : Plan d) (p : Par) (h₁ h₂ : Replay d t) : Prop where
  src : h₁.src = h₂.src
  work : h₁.work = h₂.work
  fixed : h₁.fixed = h₂.fixed
  layer : match D9.layer L p h₁, D9.layer L p h₂ with
    | some l₁, some l₂ => LayerEq l₁ l₂
    | none, none => True
    | _, _ => False
  spans : ReplayScale.spans L p h₁ = ReplayScale.spans L p h₂

lemma HistEquiv.refl (L : Plan d) (p : Par) (h : Replay d t) : HistEquiv L p h h := by
  refine ⟨rfl, rfl, rfl, ?_, rfl⟩
  cases D9.layer L p h with
  | none => trivial
  | some l => exact LayerEq.refl l

lemma HistEquiv.symm {L : Plan d} {p : Par} {h₁ h₂ : Replay d t} (h : HistEquiv L p h₁ h₂) :
    HistEquiv L p h₂ h₁ := by
  refine ⟨h.src.symm, h.work.symm, h.fixed.symm, ?_, h.spans.symm⟩
  have hl := h.layer
  cases h1 : D9.layer L p h₁ <;> cases h2 : D9.layer L p h₂ <;> simp [h1, h2] at hl ⊢
  exact ⟨hl.1.symm, hl.2.symm⟩

lemma HistEquiv.trans {L : Plan d} {p : Par} {h₁ h₂ h₃ : Replay d t}
    (h12 : HistEquiv L p h₁ h₂) (h23 : HistEquiv L p h₂ h₃) :
    HistEquiv L p h₁ h₃ := by
  refine ⟨h12.src.trans h23.src, h12.work.trans h23.work, h12.fixed.trans h23.fixed, ?_,
    h12.spans.trans h23.spans⟩
  have hl1 := h12.layer
  have hl2 := h23.layer
  cases h1 : D9.layer L p h₁ <;> cases h2 : D9.layer L p h₂ <;> cases h3 : D9.layer L p h₃ <;>
    simp [h1, h2, h3] at hl1 hl2 ⊢
  exact ⟨hl1.1.trans hl2.1, hl1.2.trans hl2.2⟩

/-- Equivalence of two `Part`s differing only in their restricted replay step tapes. -/
structure PartEquiv (L : Plan d) (p : Par) (I J : Part d t) : Prop where
  recd : I.recd = J.recd
  cost : I.cost = J.cost
  intrinsic : I.intrinsic = J.intrinsic
  hist : HistEquiv L p I.hist J.hist

lemma PartEquiv.refl (L : Plan d) (p : Par) (I : Part d t) : PartEquiv L p I I :=
  ⟨rfl, rfl, rfl, HistEquiv.refl L p I.hist⟩

lemma PartEquiv.symm {L : Plan d} {p : Par} {I J : Part d t} (h : PartEquiv L p I J) :
    PartEquiv L p J I :=
  ⟨h.recd.symm, h.cost.symm, h.intrinsic.symm, h.hist.symm⟩

lemma PartEquiv.trans {L : Plan d} {p : Par} {I J K : Part d t}
    (h1 : PartEquiv L p I J) (h2 : PartEquiv L p J K) :
    PartEquiv L p I K :=
  ⟨h1.recd.trans h2.recd, h1.cost.trans h2.cost, h1.intrinsic.trans h2.intrinsic,
    h1.hist.trans h2.hist⟩

lemma PartEquiv.replay_eq {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
    (η : Ω L p x) (dir : Bool) {I J : Part d x.t} (h : PartEquiv L p I J) :
    D9.replay L p x w η dir I = D9.replay L p x w η dir J := by
  unfold D9.replay
  have hl := h.hist.layer
  cases h1 : D9.layer L p I.hist <;> cases h2 : D9.layer L p J.hist <;> simp [h1, h2] at hl ⊢
  rename_i l₁ l₂
  have heval : ∀ σ, D9.evaluate I.hist l₁ σ = D9.evaluate J.hist l₂ σ := fun σ => by
    unfold D9.evaluate
    rw [h.hist.work]
    congr 1
    · congr 1; exact List.map_congr_left fun u _ => congrFun (congrFun hl.1 u) σ
    · congr 1
      have hm₁ : (l₁.frozen.map fun z => z.2 σ) = (l₁.frozen.map Prod.snd).map fun f => f σ := by
        rw [List.map_map]; rfl
      have hm₂ : (l₂.frozen.map fun z => z.2 σ) = (l₂.frozen.map Prod.snd).map fun f => f σ := by
        rw [List.map_map]; rfl
      rw [hm₁, hm₂, hl.2]
  have hsides : D8.sides I.hist = D8.sides J.hist := by
    unfold D8.sides D4.terminal; rw [h.hist.work]
  have hres : D8.resolved I = D8.resolved J := by
    unfold D8.resolved; rw [h.recd]
  rw [h.recd, h.hist.src, hsides, hres]
  simp only [heval]

lemma PartEquiv.coverFactor_eq {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
    (η : Ω L p x) {I J : Part d x.t} (h : PartEquiv L p I J) :
    D8.coverFactor L p x w η I = D8.coverFactor L p x w η J := by
  unfold D8.coverFactor tags D4.tagSets D4.declarations D4.terminal
  rw [h.recd, h.hist.work, h.hist.fixed]

/-! ### Re-seeding `FoldRun` and comparing `ReplayScale.Trace.run` -/

lemma foldRun_reseed {g : ℕ} {l₀ l₁ : D3.Layer d} {ss : List Step} {ms : List (D3.Move d)}
    (h : FoldRun g l₀ ss ms l₁) (l₀' : D3.Layer d) (hw : l₀'.work = l₀.work) :
    ∃ l₁', FoldRun g l₀' ss ms l₁' ∧ l₁'.work = l₁.work := by
  induction h with
  | nil => exact ⟨l₀', .nil l₀', hw⟩
  | snoc prev hq ih =>
    obtain ⟨l', hfr', hlw'⟩ := ih
    refine ⟨l'.applyMove _, hfr'.snoc (hlw'.symm ▸ hq), ?_⟩
    unfold D3.Layer.applyMove
    cases _ : D3.Move.result _ <;> rfl

lemma foldRun_trace_eq_foldl {g : ℕ} {l₀ l₁ : D3.Layer d} {ss : List Step} {ms : List (D3.Move d)}
    (h : FoldRun g l₀ ss ms l₁) (r : ReplayScale.Trace d) :
    ReplayScale.Trace.run g r l₀.work ss = ms.foldl ReplayScale.Trace.move r := by
  have hrun_app : ∀ (s₁ s₂ : List Step) (r₀ : ReplayScale.Trace d) (w₀ : List (Item d))
      (l_a l_b : D3.Layer d) (ms₁ : List (D3.Move d)),
      l_a.work = w₀ → FoldRun g l_a s₁ ms₁ l_b →
      ReplayScale.Trace.run g r₀ w₀ (s₁ ++ s₂) =
        ReplayScale.Trace.run g (ms₁.foldl ReplayScale.Trace.move r₀) l_b.work s₂ := by
    intro s₁ s₂ r₀ w₀ l_a l_b ms₁ hwa hfr
    induction hfr generalizing s₂ r₀ w₀ with
    | nil =>
      subst hwa; simp
    | snoc prev hq ih =>
      rename_i l_m ss' ms' s q
      rw [List.append_assoc, ih ([s] ++ s₂) r₀ w₀ hwa]
      simp only [List.singleton_append, ReplayScale.Trace.run, hq, List.foldl_append,
        List.foldl_cons, List.foldl_nil]
      have hmw : (l_m.applyMove q).work = q.work := by
        unfold D3.Layer.applyMove; cases q.result <;> rfl
      rw [hmw]
  simpa [ReplayScale.Trace.run] using hrun_app ss [] r l₀.work l₀ l₁ ms rfl h

private lemma trace_move_eq_of_stepRel (r : ReplayScale.Trace d)
    {z₁ z₂ : Path.Choice d} (hst : Path.stamp z₁ = Path.stamp z₂)
    {q₁ q₂ : D3.Move d} (h₁ : StepRel z₁.1 q₁) (h₂ : StepRel z₂.1 q₂) :
    r.move q₁ = r.move q₂ := by
  have hw : z₁.1.word = z₂.1.word := congrArg (fun u => u.1) hst
  have he : z₁.1.events = z₂.1.events := congrArg (fun u => u.2.1) hst
  have hy : z₁.1.result = z₂.1.result := congrArg (fun u => u.2.2.1) hst
  have hL : SC.Phi.N.lemmaB_inj_aux.jLE z₁.1.events = true → z₁.1.left = z₂.1.left := by
    intro hj
    have h4 := congrArg (fun u => u.2.2.2.1) hst
    simp only [Path.stamp, hj, he ▸ hj, ↓reduceIte, Option.some.injEq] at h4
    exact h4
  have hR : SC.Phi.N.lemmaB_inj_aux.jRE z₁.1.events = true → z₁.1.right = z₂.1.right := by
    intro hj
    have h5 := congrArg (fun u => u.2.2.2.2) hst
    simp only [Path.stamp, hj, he ▸ hj, ↓reduceIte, Option.some.injEq] at h5
    exact h5
  have hqw : q₁.word = q₂.word := h₁.issuer.trans (hw.trans h₂.issuer.symm)
  have hqe : q₁.events = q₂.events := h₁.same.trans (he.trans h₂.same.symm)
  have hqL : SC.Phi.N.lemmaB_inj_aux.jLE q₁.events = true → ∀ v, q₁.left = .wd v ↔ q₂.left = .wd v := by
    intro hj v
    have hj1 : SC.Phi.N.lemmaB_inj_aux.jLE z₁.1.events = true := h₁.same ▸ hj
    have hj2 : SC.Phi.N.lemmaB_inj_aux.jLE z₂.1.events = true := he ▸ hj1
    rw [← h₁.left hj1 v, hL hj1, h₂.left hj2 v]
  have hqR : SC.Phi.N.lemmaB_inj_aux.jRE q₁.events = true → ∀ v, q₁.right = .wd v ↔ q₂.right = .wd v := by
    intro hj v
    have hj1 : SC.Phi.N.lemmaB_inj_aux.jRE z₁.1.events = true := h₁.same ▸ hj
    have hj2 : SC.Phi.N.lemmaB_inj_aux.jRE z₂.1.events = true := he ▸ hj1
    rw [← h₁.right hj1 v, hR hj1, h₂.right hj2 v]
  have hnt : ∀ (j : Bool) (a₁ a₂ : Item d),
      (j = true → ∀ v, a₁ = .wd v ↔ a₂ = .wd v) →
      r.nextTo j a₁ = r.nextTo j a₂ := by
    intro j a₁ a₂ ha
    cases j with
    | false => rfl
    | true =>
      cases a₁ with
      | ob =>
        cases a₂ with
        | ob => rfl
        | wd v => cases (ha rfl v).mpr rfl
      | wd v =>
        rw [(ha rfl v).mp rfl]
  have hmerge : r.merge q₁ = r.merge q₂ := by
    simp only [ReplayScale.Trace.merge, hqw, hqe,
      hnt (SC.Phi.N.lemmaB_inj_aux.jLE q₂.events) q₁.left q₂.left (hqe ▸ hqL),
      hnt (SC.Phi.N.lemmaB_inj_aux.jRE q₂.events) q₁.right q₂.right (hqe ▸ hqR)]
  have hqout : ∀ v, q₁.result = .wd v ↔ q₂.result = .wd v := fun v => by
    rw [← h₁.output v, hy, h₂.output v]
  unfold ReplayScale.Trace.move
  cases hr₁ : q₁.result with
  | wd v =>
    rw [(hqout v).mp hr₁, hmerge]
  | ob =>
    cases hr₂ : q₂.result with
    | wd v =>
      have := (hqout v).mpr hr₂
      rw [hr₁] at this; cases this
    | ob =>
      rw [hmerge]

private lemma foldRun_trace_eq {g : ℕ} {l₀ l₁ l₂ : D3.Layer d}
    {ss₁ ss₂ : List Step} {ms₁ ms₂ : List (D3.Move d)}
    {zs₁ zs₂ : List (Path.Choice d)}
    (hf₁ : FoldRun g l₀ ss₁ ms₁ l₁) (hf₂ : FoldRun g l₀ ss₂ ms₂ l₂)
    (hr₁ : List.Forall₂ (fun z q => StepRel z.1 q) zs₁ ms₁)
    (hr₂ : List.Forall₂ (fun z q => StepRel z.1 q) zs₂ ms₂)
    (hst : zs₁.map Path.stamp = zs₂.map Path.stamp)
    (r : ReplayScale.Trace d) :
    ReplayScale.Trace.run g r l₀.work ss₁ = ReplayScale.Trace.run g r l₀.work ss₂ := by
  rw [foldRun_trace_eq_foldl hf₁, foldRun_trace_eq_foldl hf₂]
  have hgen : ∀ (r₀ : ReplayScale.Trace d) (as₁ as₂ : List (D3.Move d))
      (bs₁ bs₂ : List (Path.Choice d)),
      List.Forall₂ (fun z q => StepRel z.1 q) bs₁ as₁ →
      List.Forall₂ (fun z q => StepRel z.1 q) bs₂ as₂ →
      bs₁.map Path.stamp = bs₂.map Path.stamp →
      as₁.foldl ReplayScale.Trace.move r₀ = as₂.foldl ReplayScale.Trace.move r₀ := by
    intro r₀ as₁
    induction as₁ generalizing r₀ with
    | nil =>
      intro as₂ bs₁ bs₂ h1 h2 hs
      cases h1; cases h2
      · rfl
      · simp at hs
    | cons q₁ as₁ ih =>
      intro as₂ bs₁ bs₂ h1 h2 hs
      cases h1 with
      | cons hq₁ h1' =>
        cases h2 with
        | nil => simp at hs
        | cons hq₂ h2' =>
          simp only [List.map_cons, List.cons.injEq] at hs
          simp only [List.foldl_cons, trace_move_eq_of_stepRel r₀ hs.1 hq₁ hq₂]
          exact ih _ _ _ _ h1' h2' hs.2
  exact hgen r ms₁ ms₂ zs₁ zs₂ hr₁ hr₂ hst

/-- Common helper building `HistEquiv L p h₁ h₂` from two lock-step `FoldRun`s on replays
sharing `src`, `work`, `fixed`, and `boundary`. -/
private lemma histEquiv_of_foldRuns {L : Plan d} {p : Par} {h₁ h₂ : Replay d t}
    {l₀₁ l₀₂ l₁ l₂ : D3.Layer d} {ms₁ ms₂ : List (D3.Move d)} {zs₁ zs₂ : List (Path.Choice d)}
    (hsrc : h₁.src = h₂.src) (hwork : h₁.work = h₂.work)
    (hfix : h₁.fixed = h₂.fixed) (hbnd : h₁.boundary = h₂.boundary)
    (hw1 : l₀₁.work = (D2.beginReplay L.block.g p.R (D4.blockers h₁) h₁.src).work)
    (hw2 : l₀₂.work = (D2.beginReplay L.block.g p.R (D4.blockers h₂) h₂.src).work)
    (hf₁ : FoldRun L.block.g l₀₁ h₁.steps ms₁ l₁)
    (hf₂ : FoldRun L.block.g l₀₂ h₂.steps ms₂ l₂)
    (hr₁ : List.Forall₂ (fun z q => StepRel z.1 q) zs₁ ms₁)
    (hr₂ : List.Forall₂ (fun z q => StepRel z.1 q) zs₂ ms₂)
    (hst : zs₁.map Path.stamp = zs₂.map Path.stamp) :
    HistEquiv L p h₁ h₂ := by
  have hbl : D4.blockers h₁ = D4.blockers h₂ := by simp [D4.blockers, hbnd]
  let b := D2.beginReplay L.block.g p.R (D4.blockers h₁) h₁.src
  let l₀ : D3.Layer d :=
    { work := b.work
      free := fun u => D9.spinTable h₁.src (u.s, u.e) (D3.keptSides u.st) (D3.keptForward u.st)
      frozen := h₁.fixed.map fun z => (z, D9.spinTable h₁.src z [] []) }
  have hw2' : l₀.work = l₀₂.work := by
    change (D2.beginReplay L.block.g p.R (D4.blockers h₁) h₁.src).work = l₀₂.work
    rw [hw2, hbl, hsrc]
  obtain ⟨k₁, hfk₁, _⟩ := foldRun_reseed hf₁ l₀ hw1.symm
  obtain ⟨k₂, hfk₂, _⟩ := foldRun_reseed hf₂ l₀ hw2'
  have hlay₁ : D9.layer L p h₁ = some k₁ := hfk₁.foldlM
  have hlay₂ : D9.layer L p h₂ = some k₂ := by
    unfold D9.layer
    dsimp only
    rw [← hbl, ← hsrc, ← hfix]
    exact hfk₂.foldlM
  have hleq : LayerEq k₁ k₂ := foldRun_layerEq hfk₁ hfk₂ hr₁ hr₂ hst
  have hsp : ReplayScale.spans L p h₁ = ReplayScale.spans L p h₂ := by
    unfold ReplayScale.spans
    dsimp only
    rw [← hbl, ← hsrc, ← hfix]
    have htr := foldRun_trace_eq hfk₁ hfk₂ hr₁ hr₂ hst ⟨fun v => [(v.s, v.e)], h₁.fixed⟩
    change (ReplayScale.Trace.run L.block.g ⟨fun v => [(v.s, v.e)], h₁.fixed⟩ l₀.work h₁.steps).output h₁ =
      (ReplayScale.Trace.run L.block.g ⟨fun v => [(v.s, v.e)], h₁.fixed⟩ l₀.work h₂.steps).output h₂
    rw [htr]
    unfold ReplayScale.Trace.output
    rw [hwork]
  refine ⟨hsrc, hwork, hfix, ?_, hsp⟩
  rw [hlay₁, hlay₂]
  exact hleq

/-- Exterior `HistEquiv` across any `P21.Slice.Cut`. -/
theorem histEquiv_of_cut_exterior (hd : 2 ≤ d) (Q : Quadrature d m) (L : Plan d) (p : Par)
    (x : Instc d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) (w : Word d x.t) (ρ : Fin x.t → Fin m)
    {U V : List (D4.Block d)} {B C : D4.Block d}
    (hfits : Gap.Fits L.block.g (permanents x.P w) U B V) (hC : C ∈ U ++ V)
    (gi : Slice.Grouped L p x (permanents x.P w) (U ++ B :: V))
    (gj : Slice.Grouped L p x (permanents x.P w) (U ++ V))
    (gk : Slice.Grouped L p x ∅ [B])
    (hcut : Slice.Cut L p x (permanents x.P w) B gi.val gj.val gk.val) :
    let a := Path.replayAt L p x (permanents x.P w) gi.val
    let b := Path.replayAt L p x (permanents x.P w) gj.val
    Transport.changeTape b (D4.restrictTo L.block.g p.R a C) = D4.restrictTo L.block.g p.R b C ∧
    HistEquiv L p (D4.restrictTo L.block.g p.R a C) (D4.restrictTo L.block.g p.R b C) := by
  let P := permanents x.P w
  let a := Path.replayAt L p x P gi.val
  let b := Path.replayAt L p x P gj.val
  have ha_fin : a ∈ finals L p x P := Slice.final_mem gi.property.1
  have hb_fin : b ∈ finals L p x P := Slice.final_mem gj.property.1
  obtain ⟨la, hla, _⟩ := P3.layer_replay Q L p x w ρ (rounds L p x P) ha_fin
  obtain ⟨lb, hlb, _⟩ := P3.layer_replay Q L p x w ρ (rounds L p x P) hb_fin
  have halloc_a := P7.Shuffle.allocate hd hr hg Q ρ ha_fin hla gi.property.2
  have halloc_b := P7.Shuffle.allocate hd hr hg Q ρ hb_fin hlb gj.property.2
  have hcov_a := halloc_a.covers_work hd hr hg ha_fin gi.property.2
  have hcov_b := halloc_b.covers_work hd hr hg hb_fin gj.property.2
  obtain ⟨hsi, _, hri, _⟩ := (Path.mem_indices (L := L) (p := p) (x := x) (P := P)).mp gi.property.1
  obtain ⟨hsj, _, hrj, _⟩ := (Path.mem_indices (L := L) (p := p) (x := x) (P := P)).mp gj.property.1
  have hCin : C ∈ U ++ B :: V := by
    rcases List.mem_append.mp hC with hU | hV
    · exact List.mem_append_left _ hU
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ hV)
  obtain ⟨ms₁, l₁, hfr₁, _, hrel₁⟩ :=
    P21.altAgy.foldRun_of_perform hd Q L p x hr hg w ρ halloc_a.sorted hCin hsi hri hcov_a
  obtain ⟨ms₂, l₂, hfr₂, _, hrel₂⟩ :=
    P21.altAgy.foldRun_of_perform hd Q L p x hr hg w ρ halloc_b.sorted hC hsj hrj hcov_b
  have hdisj : Disjoint (Icc C.span.1 C.span.2) (Icc B.span.1 B.span.2) := by
    apply disjoint_left.mpr
    intro k hk1 hk2
    rw [mem_Icc] at hk1 hk2
    rcases List.mem_append.mp hC with hU | hV
    · have := hfits.2.1 C hU; omega
    · have := hfits.2.2 C hV; omega
  have hext : Transport.changeTape b (D4.restrictTo L.block.g p.R a C) =
      D4.restrictTo L.block.g p.R b C := Transport.exterior hcut hdisj
  have hst : (gi.val.2.filter fun z => D4.inside C.span z.1.word.s).map Path.stamp =
      (gj.val.2.filter fun z => D4.inside C.span z.1.word.s).map Path.stamp := by
    have hfilter_map : ∀ (qs : List (Path.Choice d)) (S : D2.Span),
        (qs.filter fun z => D4.inside S z.1.word.s).map Path.stamp =
        (qs.map Path.stamp).filter (Path.internal S.1 S.2) := fun _ _ => by
      rw [List.filter_map]; rfl
    rw [hfilter_map, hfilter_map]
    have hproj := hcut.project.external_eq
    change ((gi.val.2.map Path.stamp).filter fun z => !Path.internal B.span.1 B.span.2 z) =
      gj.val.2.map Path.stamp at hproj
    rw [← hproj, List.filter_filter]
    apply List.filter_congr
    intro z _
    symm
    rw [Bool.and_eq_left_iff_imp]
    intro hC'
    simp only [Path.internal, D4.inside, Bool.not_eq_true', decide_eq_true_eq,
      decide_eq_false_iff_not] at hC' ⊢
    intro hB'
    exact disjoint_left.mp hdisj (mem_Icc.mpr hC') (mem_Icc.mpr hB')
  refine ⟨hext, histEquiv_of_foldRuns ?_ rfl ?_ ?_ rfl rfl hfr₁ hfr₂ hrel₁ hrel₂ hst⟩
  · rw [← hext]; rfl
  · rw [← hext]; rfl
  · rw [← hext]; rfl

/-- Internal `HistEquiv` across any `P21.Slice.Cut` on a non-wall block `B`. -/
theorem histEquiv_of_cut_internal (hd : 2 ≤ d) (Q : Quadrature d m) (L : Plan d) (p : Par)
    (x : Instc d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) (w : Word d x.t) (ρ : Fin x.t → Fin m)
    {U V : List (D4.Block d)} {B : D4.Block d}
    (hk : D4.kind B.terminal ≠ .wall)
    (hfits : Gap.Fits L.block.g (permanents x.P w) U B V)
    (gi : Slice.Grouped L p x (permanents x.P w) (U ++ B :: V))
    (gj : Slice.Grouped L p x (permanents x.P w) (U ++ V))
    (gk : Slice.Grouped L p x ∅ [B])
    (hcut : Slice.Cut L p x (permanents x.P w) B gi.val gj.val gk.val) :
    let a := Path.replayAt L p x (permanents x.P w) gi.val
    let u := Path.replayAt L p x ∅ gk.val
    Transport.changeTape u (D4.restrictTo L.block.g p.R a B) = D4.restrictTo L.block.g p.R u B ∧
    HistEquiv L p (D4.restrictTo L.block.g p.R a B) (D4.restrictTo L.block.g p.R u B) := by
  let P := permanents x.P w
  let a := Path.replayAt L p x P gi.val
  let u := Path.replayAt L p x ∅ gk.val
  have ha_fin : a ∈ finals L p x P := Slice.final_mem gi.property.1
  obtain ⟨la, hla, _⟩ := P3.layer_replay Q L p x w ρ (rounds L p x P) ha_fin
  have halloc_a := P7.Shuffle.allocate hd hr hg Q ρ ha_fin hla gi.property.2
  have hcov_a := halloc_a.covers_work hd hr hg ha_fin gi.property.2
  obtain ⟨hsi, _, hri, _⟩ := (Path.mem_indices (L := L) (p := p) (x := x) (P := P)).mp gi.property.1
  have hBin : B ∈ U ++ B :: V := List.mem_append_right _ List.mem_cons_self
  obtain ⟨ms₁, l₁, hfr₁, _, hrel₁⟩ :=
    P21.altAgy.foldRun_of_perform hd Q L p x hr hg w ρ halloc_a.sorted hBin hsi hri hcov_a
  obtain ⟨ms₂, l₂, hfr₂, hrel₂⟩ := P21.altAgy.foldRun_of_clean_single hd Q L p x hr hg w ρ hk gk
  have hclear : Transport.Clear L.block.g x.t P B := by
    have hreg := P21.Gap.single_region hd hr hg hk gk
    have hz := hreg.zone
    intro k hkP
    simp only [P3.Cut.blockers, mem_insert] at hkP
    rcases hkP with rfl | rfl | hkP
    · have := hz.west; omega
    · exact Or.inr (lt_of_lt_of_le hz.east hz.bound)
    · exact hfits.1 k hkP
  have hint : Transport.changeTape u (D4.restrictTo L.block.g p.R a B) =
      D4.restrictTo L.block.g p.R u B := Transport.internal hcut hclear
  have hst : (gi.val.2.filter fun z => D4.inside B.span z.1.word.s).map Path.stamp =
      gk.val.2.map Path.stamp := by
    have hfilter_map :
        (gi.val.2.filter fun z => D4.inside B.span z.1.word.s).map Path.stamp =
        (gi.val.2.map Path.stamp).filter (Path.internal B.span.1 B.span.2) := by
      rw [List.filter_map]; rfl
    rw [hfilter_map]
    exact hcut.project.internal_eq
  refine ⟨hint, histEquiv_of_foldRuns ?_ rfl ?_ ?_ rfl rfl hfr₁ hfr₂ hrel₁ hrel₂ hst⟩
  · rw [← hint]; rfl
  · rw [← hint]; rfl
  · rw [← hint]; rfl

end CutReplay

/-! ## 2. Multi-block `Grouped` bijection -/

section MultiBlock
variable {d m : ℕ}

/-- Under `OK (plan hd Q ε h).K ε p x` and `x.P.live w`, the empty grouping
`Grouped L₀ p x (permanents x.P w) []` has cardinality exactly 1 (`Nonempty (Unique ...)`). -/
theorem empty_grouped_unique (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d) (hx : OK (plan hd Q ε h).K ε p x) (w : Word d x.t)
    (hw : x.P.live w) :
    Nonempty (Unique (Slice.Grouped (plan hd Q ε h) p x (permanents x.P w) [])) := by
  let L₀ := plan hd Q ε h
  let P := permanents x.P w
  have hr : 1 ≤ p.R := hx.1
  have hg : 2 ≤ L₀.block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  have hc := (CA1V2J.missing_proof hd Q ε h p x hx w (x.P.sdl_bareLive_of_live w hw)).1
  change (D8.placements L₀ p x w).countP List.isEmpty = 1 at hc
  have hcnt : (Occurrence.placed L₀ p x w).countP (fun z => z.2.isEmpty) = 1 := by
    rw [← hc, ← Occurrence.placed_map, List.countP_map]; rfl
  have hflt_len : ((Occurrence.placed L₀ p x w).filter fun z => z.2.isEmpty).length = 1 := by
    rw [← List.countP_eq_length_filter]
    exact hcnt
  obtain ⟨z0, hz0_eq⟩ := List.length_eq_one_iff.mp hflt_len
  have hz0_mem : z0 ∈ Occurrence.placed L₀ p x w ∧ z0.2 = [] := by
    have hm : z0 ∈ (Occurrence.placed L₀ p x w).filter fun z => z.2.isEmpty := by
      rw [hz0_eq]; simp
    obtain ⟨h1, h2⟩ := List.mem_filter.mp hm
    exact ⟨h1, List.isEmpty_iff.mp h2⟩
  have hz0_grp : z0.1 ∈ Path.indices L₀ p x P ∧
      [] ∈ D4.group L₀.block.g (Path.replayAt L₀ p x P z0.1)
        (Path.replayAt L₀ p x P z0.1).work [] := by
    obtain ⟨⟨hidx, hsp⟩, _⟩ := (Occurrence.placed_mem L₀ p x w).mp hz0_mem.1
    rw [hz0_mem.2] at hsp
    obtain ⟨bs, hbs, hlay⟩ := Occurrence.layout_of_split (P3.perm_bound x w) hidx hsp
    have hbs_nil : bs = [] := List.map_eq_nil_iff.mp hlay.symm
    subst hbs_nil
    exact ⟨hidx, hbs⟩
  refine ⟨⟨⟨⟨z0.1, hz0_grp⟩⟩, fun g => ?_⟩⟩
  have hg_pl : (g.val, ([] : List (Part d x.t))) ∈ Occurrence.placed L₀ p x w := by
    refine (Occurrence.placed_mem L₀ p x w).mpr ⟨⟨g.property.1, ?_⟩, Or.inl rfl⟩
    exact Occurrence.split_of_compatible hd hr hg g rfl (Or.inl rfl)
  have hg_flt : (g.val, ([] : List (Part d x.t))) ∈
      (Occurrence.placed L₀ p x w).filter fun z => z.2.isEmpty :=
    List.mem_filter.mpr ⟨hg_pl, rfl⟩
  rw [hz0_eq, List.mem_singleton] at hg_flt
  exact Subtype.ext (congrArg Prod.fst hg_flt)

/-- Index-preserving cast equivalence for `Slice.Grouped` along equal block lists. -/
private def groupedCast {L : Plan d} {p : Par} {x : Instc d} {P : Finset ℕ}
    {bs₁ bs₂ : List (D4.Block d)} (h : bs₁ = bs₂) :
    Slice.Grouped L p x P bs₁ ≃ Slice.Grouped L p x P bs₂ :=
  { toFun := fun g => ⟨g.val, h ▸ g.property⟩
    invFun := fun g => ⟨g.val, h.symm ▸ g.property⟩
    left_inv := fun _ => Subtype.ext rfl
    right_inv := fun _ => Subtype.ext rfl }

@[simp] private lemma groupedCast_val {L : Plan d} {p : Par} {x : Instc d} {P : Finset ℕ}
    {bs₁ bs₂ : List (D4.Block d)} (h : bs₁ = bs₂) (g : Slice.Grouped L p x P bs₁) :
    (groupedCast h g).val = g.val := rfl

@[simp] private lemma groupedCast_symm_val {L : Plan d} {p : Par} {x : Instc d} {P : Finset ℕ}
    {bs₁ bs₂ : List (D4.Block d)} (h : bs₁ = bs₂) (g : Slice.Grouped L p x P bs₂) :
    ((groupedCast h).symm g).val = g.val := rfl

/-- Peel ALL blocks with `Q B = false` out of `bs` one by one via `P21.Gap.factor_fits`,
returning an explicit equivalence to `Grouped P (bs.filter Q)` times the product of single-block
clean groupings `Grouped ∅ [B]`, carrying `Transport.changeTape` + `HistEquiv` on every block. -/
theorem peel_free_blocks (hd : 2 ≤ d) (Q : Quadrature d m) (L : Plan d) (p : Par)
    (x : Instc d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) (w : Word d x.t) (ρ : Fin x.t → Fin m)
    (bs : List (D4.Block d)) (P_sel : D4.Block d → Bool)
    (hpw : bs.Pairwise fun b₁ b₂ => b₁.span.2 + L.block.g < b₂.span.1)
    (hfree : ∀ B ∈ bs, P_sel B = false →
      D4.kind B.terminal ≠ .wall ∧
      ∀ n ∈ permanents x.P w, n + L.block.g < B.span.1 ∨ B.span.2 + L.block.g < n) :
    let P := permanents x.P w
    let bs₁ := bs.filter P_sel
    let bs₂ := bs.filter fun B => !P_sel B
    ∃ e : Slice.Grouped L p x P bs ≃
        Slice.Grouped L p x P bs₁ × (∀ k : Fin bs₂.length, Slice.Grouped L p x ∅ [bs₂.get k]),
      ∀ gi : Slice.Grouped L p x P bs,
        let a := Path.replayAt L p x P gi.val
        let a₁ := Path.replayAt L p x P (e gi).1.val
        (∀ C ∈ bs₁,
          Transport.changeTape a₁ (D4.restrictTo L.block.g p.R a C) =
            D4.restrictTo L.block.g p.R a₁ C ∧
          HistEquiv L p (D4.restrictTo L.block.g p.R a C)
            (D4.restrictTo L.block.g p.R a₁ C)) ∧
        (∀ k : Fin bs₂.length,
          let B := bs₂.get k
          let u := Path.replayAt L p x ∅ ((e gi).2 k).val
          Transport.changeTape u (D4.restrictTo L.block.g p.R a B) =
            D4.restrictTo L.block.g p.R u B ∧
          HistEquiv L p (D4.restrictTo L.block.g p.R a B)
            (D4.restrictTo L.block.g p.R u B)) := by
  let P := permanents x.P w
  -- Induct on `(bs.filter (!P_sel ·)).length`
  suffices ∀ n : ℕ, ∀ (bs : List (D4.Block d)),
      (bs.filter fun B => !P_sel B).length = n →
      bs.Pairwise (fun b₁ b₂ => b₁.span.2 + L.block.g < b₂.span.1) →
      (∀ B ∈ bs, P_sel B = false →
        D4.kind B.terminal ≠ .wall ∧
        ∀ m ∈ P, m + L.block.g < B.span.1 ∨ B.span.2 + L.block.g < m) →
      let bs₁ := bs.filter P_sel
      let bs₂ := bs.filter fun B => !P_sel B
      ∃ e : Slice.Grouped L p x P bs ≃
          Slice.Grouped L p x P bs₁ × (∀ k : Fin bs₂.length, Slice.Grouped L p x ∅ [bs₂.get k]),
        ∀ gi : Slice.Grouped L p x P bs,
          let a := Path.replayAt L p x P gi.val
          let a₁ := Path.replayAt L p x P (e gi).1.val
          (∀ C ∈ bs₁,
            Transport.changeTape a₁ (D4.restrictTo L.block.g p.R a C) =
              D4.restrictTo L.block.g p.R a₁ C ∧
            HistEquiv L p (D4.restrictTo L.block.g p.R a C)
              (D4.restrictTo L.block.g p.R a₁ C)) ∧
          (∀ k : Fin bs₂.length,
            let B := bs₂.get k
            let u := Path.replayAt L p x ∅ ((e gi).2 k).val
            Transport.changeTape u (D4.restrictTo L.block.g p.R a B) =
              D4.restrictTo L.block.g p.R u B ∧
            HistEquiv L p (D4.restrictTo L.block.g p.R a B)
              (D4.restrictTo L.block.g p.R u B)) by
    exact this (bs.filter fun B => !P_sel B).length bs rfl hpw hfree
  intro n
  induction n with
  | zero =>
    intro bs hlen _ _
    have hnil : bs.filter (fun B => !P_sel B) = [] := List.length_eq_zero_iff.mp hlen
    have hall : bs.filter P_sel = bs := by
      apply List.filter_eq_self.mpr
      intro B hB
      cases hPB : P_sel B with
      | true => rfl
      | false =>
        have hmem : B ∈ bs.filter fun B => !P_sel B := List.mem_filter.mpr ⟨hB, by simp [hPB]⟩
        rw [hnil] at hmem; simp at hmem
    let e0 : Slice.Grouped L p x P bs ≃
        Slice.Grouped L p x P (bs.filter P_sel) ×
          (∀ k : Fin (bs.filter fun B => !P_sel B).length,
            Slice.Grouped L p x ∅ [(bs.filter fun B => !P_sel B).get k]) :=
      { toFun := fun gi => (groupedCast hall.symm gi, fun k => Fin.elim0 (hlen ▸ k))
        invFun := fun z => groupedCast hall z.1
        left_inv := fun _ => Subtype.ext rfl
        right_inv := fun ⟨g₁, g₂⟩ =>
          Prod.ext (Subtype.ext rfl) (funext fun k => Fin.elim0 (hlen ▸ k)) }
    refine ⟨e0, fun gi => ⟨fun C _ => ?_, fun k => Fin.elim0 (hlen ▸ k)⟩⟩
    have ha_eq : Path.replayAt L p x P (e0 gi).1.val = Path.replayAt L p x P gi.val := rfl
    rw [ha_eq]
    exact ⟨Transport.change_restrict _ _ _ _, HistEquiv.refl L p _⟩
  | succ n ih =>
    intro bs hlen hpw hfree
    -- Split `bs` at the first element `B` with `P_sel B = false`
    have hex : ∃ U B V, bs = U ++ B :: V ∧ (∀ u ∈ U, P_sel u = true) ∧ P_sel B = false := by
      have hne : bs.filter (fun B => !P_sel B) ≠ [] := by
        intro h; rw [h] at hlen; simp at hlen
      obtain ⟨B0, hB0⟩ := List.exists_mem_of_ne_nil _ hne
      clear hne hlen hpw hfree
      induction bs with
      | nil => simp at hB0
      | cons a rest ihr =>
        cases hPa : P_sel a with
        | false => exact ⟨[], a, rest, rfl, by simp, hPa⟩
        | true =>
          simp only [List.filter_cons, hPa, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hB0
          obtain ⟨U, B, V, rfl, hU, hPB⟩ := ihr hB0
          exact ⟨a :: U, B, V, rfl, fun u hu => by
            rcases List.mem_cons.mp hu with rfl | hu'
            · exact hPa
            · exact hU u hu', hPB⟩
    obtain ⟨U, B, V, rfl, hU_true, hPB⟩ := hex
    have hB_mem : B ∈ U ++ B :: V := List.mem_append_right _ List.mem_cons_self
    obtain ⟨hB_nwall, hB_perm⟩ := hfree B hB_mem hPB
    have hpw_app := List.pairwise_append.mp hpw
    have hpw_cons := List.pairwise_cons.mp hpw_app.2.1
    have hfits : Gap.Fits L.block.g P U B V :=
      ⟨hB_perm, fun u hu => hpw_app.2.2 u hu B List.mem_cons_self, hpw_cons.1⟩
    -- One-step peel via `Gap.factor_fits`
    obtain ⟨e_step, hcut⟩ := Gap.factor_fits hd hr hg hB_nwall hfits
    -- Properties on `U ++ V`
    have hpw_UV : (U ++ V).Pairwise fun b₁ b₂ => b₁.span.2 + L.block.g < b₂.span.1 := by
      rw [List.pairwise_append]
      exact ⟨hpw_app.1, hpw_cons.2, fun u hu v hv => hpw_app.2.2 u hu v (List.mem_cons_of_mem _ hv)⟩
    have hfree_UV : ∀ C ∈ U ++ V, P_sel C = false →
        D4.kind C.terminal ≠ .wall ∧
        ∀ m ∈ P, m + L.block.g < C.span.1 ∨ C.span.2 + L.block.g < m := fun C hC =>
      hfree C (by rcases List.mem_append.mp hC with h1 | h2
                  · exact List.mem_append_left _ h1
                  · exact List.mem_append_right _ (List.mem_cons_of_mem _ h2))
    have hflt1_eq : (U ++ B :: V).filter P_sel = (U ++ V).filter P_sel := by
      simp [List.filter_append, hPB]
    have hU_flt_nil : U.filter (fun X => !P_sel X) = [] :=
      List.filter_eq_nil_iff.mpr fun u hu => by simp [hU_true u hu]
    have hflt2_eq : (U ++ B :: V).filter (fun X => !P_sel X) =
        B :: (U ++ V).filter (fun X => !P_sel X) := by
      simp [List.filter_append, hU_flt_nil, hPB]
    have hlen_UV : ((U ++ V).filter fun X => !P_sel X).length = n := by
      rw [hflt2_eq, List.length_cons] at hlen; omega
    obtain ⟨e_rest, hrest⟩ := ih (U ++ V) hlen_UV hpw_UV hfree_UV
    -- Combine `e_step` and `e_rest`
    let bs₁ := (U ++ B :: V).filter P_sel
    let bs₂ := (U ++ B :: V).filter fun X => !P_sel X
    let bs₂' := (U ++ V).filter fun X => !P_sel X
    have hlen2 : bs₂.length = bs₂'.length + 1 := by
      change ((U ++ B :: V).filter fun X => !P_sel X).length = _
      rw [hflt2_eq, List.length_cons]
    have hget0 : ∀ k : Fin bs₂.length, k.val = 0 → bs₂.get k = B := by
      intro k hk
      simp only [List.get_eq_getElem, hk, bs₂, hflt2_eq, List.getElem_cons_zero]
    have hgets : ∀ k : Fin bs₂.length, ∀ hk : k.val ≠ 0,
        bs₂.get k = bs₂'.get ⟨k.val - 1, by omega⟩ := by
      intro k hk
      simp only [List.get_eq_getElem, bs₂, hflt2_eq]
      obtain ⟨j, hj⟩ : ∃ j, k.val = j + 1 := ⟨k.val - 1, by omega⟩
      simp [hj, bs₂']
    let e_vec : Slice.Grouped L p x ∅ [B] × (∀ k : Fin bs₂'.length, Slice.Grouped L p x ∅ [bs₂'.get k]) ≃
        (∀ k : Fin bs₂.length, Slice.Grouped L p x ∅ [bs₂.get k]) :=
      { toFun := fun ⟨gB, gs⟩ k =>
          if hk : k.val = 0 then
            groupedCast (congrArg (fun b => [b]) (hget0 k hk).symm) gB
          else
            groupedCast (congrArg (fun b => [b]) (hgets k hk).symm) (gs ⟨k.val - 1, by omega⟩)
        invFun := fun f =>
          (groupedCast (congrArg (fun b => [b]) (hget0 ⟨0, by omega⟩ rfl)) (f ⟨0, by omega⟩),
           fun k' =>
             let idx : Fin bs₂.length := ⟨k'.val + 1, by omega⟩
             groupedCast (congrArg (fun b => [b])
               (by simpa [idx] using hgets idx (Nat.succ_ne_zero _)))
               (f idx))
        left_inv := fun ⟨gB, gs⟩ => by
          refine Prod.ext (Subtype.ext rfl) (funext fun k' => Subtype.ext ?_)
          simp
        right_inv := fun f => by
          funext k
          by_cases hk : k.val = 0
          · apply Subtype.ext
            simp only [hk, ↓reduceDIte, groupedCast_val]
            exact congrArg (fun i => (f i).val) (Fin.ext hk.symm)
          · apply Subtype.ext
            simp only [hk, ↓reduceDIte, groupedCast_val]
            exact congrArg (fun i => (f i).val) (Fin.ext (by dsimp; omega)) }
    let e_all : Slice.Grouped L p x P (U ++ B :: V) ≃
        Slice.Grouped L p x P bs₁ × (∀ k : Fin bs₂.length, Slice.Grouped L p x ∅ [bs₂.get k]) :=
      e_step.trans
        ((e_rest.prodCongr (Equiv.refl _)).trans
          ((Equiv.prodAssoc _ _ _).trans
            ((groupedCast hflt1_eq.symm).prodCongr ((Equiv.prodComm _ _).trans e_vec))))
    refine ⟨e_all, fun gi => ?_⟩
    set gj := (e_step gi).1
    set gk := (e_step gi).2
    have hcut_i := hcut gi
    have hrest_j := hrest gj
    have he1_val : (e_all gi).1.val = (e_rest gj).1.val := rfl
    constructor
    · intro C hC
      have hC_UV : C ∈ (U ++ V).filter P_sel := hflt1_eq ▸ hC
      have hC_mem : C ∈ U ++ V := (List.mem_filter.mp hC_UV).1
      have ⟨hct1, heq1⟩ := histEquiv_of_cut_exterior hd Q L p x hr hg w ρ hfits hC_mem
        gi gj gk hcut_i
      have ⟨hct2, heq2⟩ := hrest_j.1 C hC_UV
      rw [he1_val]
      refine ⟨?_, heq1.trans heq2⟩
      rw [← hct2, ← hct1, Transport.twice]
    · intro k
      by_cases hk : k.val = 0
      · have hu_val : ((e_all gi).2 k).val = gk.val := by
          dsimp [e_all, e_vec, gk]; simp [hk]
        dsimp only
        rw [hu_val, hget0 k hk]
        exact histEquiv_of_cut_internal hd Q L p x hr hg w ρ hB_nwall hfits gi gj gk hcut_i
      · have hk' : k.val - 1 < bs₂'.length := by
          have hklt : k.val < bs₂.length := k.isLt
          omega
        let k' : Fin bs₂'.length := ⟨k.val - 1, hk'⟩
        have hu_val : ((e_all gi).2 k).val = ((e_rest gj).2 k').val := by
          dsimp [e_all, e_vec, gj, k']; simp [hk]
        dsimp only
        rw [hu_val, hgets k hk]
        have hC_mem : bs₂'.get k' ∈ U ++ V := (List.mem_filter.mp (List.get_mem bs₂' k')).1
        have ⟨hct1, heq1⟩ := histEquiv_of_cut_exterior hd Q L p x hr hg w ρ hfits hC_mem
          gi gj gk hcut_i
        have ⟨hct2, heq2⟩ := hrest_j.2 k'
        refine ⟨?_, heq1.trans heq2⟩
        rw [← hct2, ← hct1, Transport.twice]

/-- **Multi-block `Grouped` factorization**: for any ordered block list `bs` partitioned by `P_sel`
such that every `P_sel B = false` block is non-wall and cleared from `permanents x.P w`, there is
an explicit bijection
`Grouped L₀ p x P bs ≃ Grouped L₀ p x P (bs.filter P_sel) × Grouped L₀ p x P (bs.filter (!P_sel ·))`
preserving `HistEquiv` (and `Transport.changeTape` in BOTH directions!) on every block. -/
theorem grouped_split_equiv (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d) (hx : OK (plan hd Q ε h).K ε p x) (w : Word d x.t)
    (hw : x.P.live w) (ρ : Fin x.t → Fin m)
    (bs : List (D4.Block d)) (P_sel : D4.Block d → Bool)
    (hpw : bs.Pairwise fun b₁ b₂ => b₁.span.2 + (plan hd Q ε h).block.g < b₂.span.1)
    (hfree : ∀ B ∈ bs, P_sel B = false →
      D4.kind B.terminal ≠ .wall ∧
      ∀ n ∈ permanents x.P w, n + (plan hd Q ε h).block.g < B.span.1 ∨
        B.span.2 + (plan hd Q ε h).block.g < n) :
    let L₀ := plan hd Q ε h
    let P := permanents x.P w
    let bs₁ := bs.filter P_sel
    let bs₂ := bs.filter fun B => !P_sel B
    ∃ e : Slice.Grouped L₀ p x P bs ≃ Slice.Grouped L₀ p x P bs₁ × Slice.Grouped L₀ p x P bs₂,
      ∀ gi : Slice.Grouped L₀ p x P bs,
        let a := Path.replayAt L₀ p x P gi.val
        let a₁ := Path.replayAt L₀ p x P (e gi).1.val
        let a₂ := Path.replayAt L₀ p x P (e gi).2.val
        (∀ C ∈ bs₁,
          Transport.changeTape a₁ (D4.restrictTo L₀.block.g p.R a C) =
            D4.restrictTo L₀.block.g p.R a₁ C ∧
          Transport.changeTape a (D4.restrictTo L₀.block.g p.R a₁ C) =
            D4.restrictTo L₀.block.g p.R a C ∧
          HistEquiv L₀ p (D4.restrictTo L₀.block.g p.R a C)
            (D4.restrictTo L₀.block.g p.R a₁ C)) ∧
        (∀ B ∈ bs₂,
          Transport.changeTape a₂ (D4.restrictTo L₀.block.g p.R a B) =
            D4.restrictTo L₀.block.g p.R a₂ B ∧
          Transport.changeTape a (D4.restrictTo L₀.block.g p.R a₂ B) =
            D4.restrictTo L₀.block.g p.R a B ∧
          HistEquiv L₀ p (D4.restrictTo L₀.block.g p.R a B)
            (D4.restrictTo L₀.block.g p.R a₂ B)) := by
  let L₀ := plan hd Q ε h
  let P := permanents x.P w
  have hr : 1 ≤ p.R := hx.1
  have hg : 2 ≤ L₀.block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  let bs₁ := bs.filter P_sel
  let bs₂ := bs.filter fun B => !P_sel B
  -- Step A: peel `bs₂` out of `bs`
  obtain ⟨e₁, he₁⟩ := peel_free_blocks hd Q L₀ p x hr hg w ρ bs P_sel hpw hfree
  -- Step B: peel ALL of `bs₂` out of `bs₂` itself
  have hpw₂ : bs₂.Pairwise fun b₁ b₂ => b₁.span.2 + L₀.block.g < b₂.span.1 :=
    hpw.filter _
  have hfree₂ : ∀ B ∈ bs₂, (fun _ : D4.Block d => false) B = false →
      D4.kind B.terminal ≠ .wall ∧
      ∀ n ∈ P, n + L₀.block.g < B.span.1 ∨ B.span.2 + L₀.block.g < n := by
    intro B hB _
    obtain ⟨hBm, hPB⟩ := List.mem_filter.mp hB
    exact hfree B hBm (by simpa using hPB)
  obtain ⟨e₂_raw, he₂_raw⟩ := peel_free_blocks hd Q L₀ p x hr hg w ρ bs₂ (fun _ => false) hpw₂ hfree₂
  -- Rewrite `bs₂.filter (fun _ => false) = []` and `bs₂.filter (fun _ => !false) = bs₂`
  have hnil₂ : bs₂.filter (fun _ => false) = [] := by simp
  have hall₂ : bs₂.filter (fun _ => !(false : Bool)) = bs₂ := by simp
  -- Step C: `Grouped L₀ p x P [] ≃ Unit`
  obtain ⟨uEmpty⟩ := empty_grouped_unique hd Q ε h p x hx w hw
  have : Unique (Slice.Grouped L₀ p x P []) := uEmpty
  let e_nil : Slice.Grouped L₀ p x P (bs₂.filter fun _ => false) ≃ Unit :=
    (groupedCast hnil₂).trans (Equiv.equivPUnit _)
  have hlen_all₂ : (bs₂.filter fun _ => !(false : Bool)).length = bs₂.length := by rw [hall₂]
  have hget_all₂ : ∀ k : Fin bs₂.length,
      (bs₂.filter fun _ => !(false : Bool)).get (Fin.cast hlen_all₂.symm k) = bs₂.get k := by
    intro k; simp only [List.get_eq_getElem, Fin.val_cast, hall₂]
  let e_vec₂ : (∀ k : Fin (bs₂.filter fun _ => !(false : Bool)).length,
        Slice.Grouped L₀ p x ∅ [(bs₂.filter fun _ => !(false : Bool)).get k]) ≃
      (∀ k : Fin bs₂.length, Slice.Grouped L₀ p x ∅ [bs₂.get k]) :=
    { toFun := fun f k =>
        groupedCast (congrArg (fun b => [b]) (hget_all₂ k)) (f (Fin.cast hlen_all₂.symm k))
      invFun := fun g k =>
        groupedCast (congrArg (fun b => [b]) (by simp [← hget_all₂ (Fin.cast hlen_all₂ k)]))
          (g (Fin.cast hlen_all₂ k))
      left_inv := fun f => funext fun k => Subtype.ext (by
        simp only [groupedCast_val]; congr 2)
      right_inv := fun g => funext fun k => Subtype.ext (by
        simp only [groupedCast_val]; congr 2) }
  let e₂ : Slice.Grouped L₀ p x P bs₂ ≃ (∀ k : Fin bs₂.length, Slice.Grouped L₀ p x ∅ [bs₂.get k]) :=
    e₂_raw.trans ((e_nil.prodCongr e_vec₂).trans (Equiv.punitProd _))
  let e : Slice.Grouped L₀ p x P bs ≃ Slice.Grouped L₀ p x P bs₁ × Slice.Grouped L₀ p x P bs₂ :=
    e₁.trans ((Equiv.refl _).prodCongr e₂.symm)
  refine ⟨e, fun gi => ?_⟩
  set g₁ := (e gi).1
  set g₂ := (e gi).2
  have h1_eq : g₁ = (e₁ gi).1 := rfl
  have h2_eq : e₂ g₂ = (e₁ gi).2 := by
    dsimp [g₂, e]; exact e₂.apply_symm_apply _
  have hct_rev : ∀ (a b : Replay d x.t) (C : D4.Block d),
      Transport.changeTape b (D4.restrictTo L₀.block.g p.R a C) =
        D4.restrictTo L₀.block.g p.R b C →
      Transport.changeTape a (D4.restrictTo L₀.block.g p.R b C) =
        D4.restrictTo L₀.block.g p.R a C := fun a b C hct => by
    rw [← hct, Transport.twice, Transport.change_restrict]
  constructor
  · intro C hC
    have ⟨hct, heq⟩ := (he₁ gi).1 C hC
    rw [h1_eq]
    exact ⟨hct, hct_rev _ _ C hct, heq⟩
  · intro B hB
    obtain ⟨k, rfl⟩ := List.mem_iff_get.mp hB
    have ⟨hct1, heq1⟩ := (he₁ gi).2 k
    have hget_eq : ((e₂_raw g₂).2 (Fin.cast hlen_all₂.symm k)).val = ((e₁ gi).2 k).val := by
      have hvec := congrFun h2_eq k
      exact congrArg Subtype.val hvec
    have h2raw := (he₂_raw g₂).2 (Fin.cast hlen_all₂.symm k)
    dsimp only at h2raw
    rw [hget_eq] at h2raw
    rw [hget_all₂ k] at h2raw
    have ⟨hct2_raw, heq2_raw⟩ := h2raw
    have hct_12 : Transport.changeTape (Path.replayAt L₀ p x P g₂.val)
        (D4.restrictTo L₀.block.g p.R (Path.replayAt L₀ p x P gi.val) (bs₂.get k)) =
        D4.restrictTo L₀.block.g p.R (Path.replayAt L₀ p x P g₂.val) (bs₂.get k) := by
      have hrev2 := hct_rev _ _ (bs₂.get k) hct2_raw
      rw [← hrev2, ← hct1, Transport.twice]
    exact ⟨hct_12, hct_rev _ _ (bs₂.get k) hct_12, heq1.trans heq2_raw.symm⟩

end MultiBlock

/-! ## 3. Chronological merge geometry and pad-disjointness gap equivalence -/

section MergeOrder
variable {d t : ℕ}

/-- Chronological merge of two block lists ordered by `span.1`. -/
def mergeBlocks : List (D4.Block d) → List (D4.Block d) → List (D4.Block d)
  | [], bs₂ => bs₂
  | bs₁, [] => bs₁
  | a :: as, b :: bs =>
    if a.span.1 ≤ b.span.1 then a :: mergeBlocks as (b :: bs)
    else b :: mergeBlocks (a :: as) bs

/-- Chronological merge of two part lists ordered by `recd.base.first`. -/
def mergeParts : List (Part d t) → List (Part d t) → List (Part d t)
  | [], c₂ => c₂
  | c₁, [] => c₁
  | I :: c₁, J :: c₂ =>
    if I.recd.base.first ≤ J.recd.base.first then I :: mergeParts c₁ (J :: c₂)
    else J :: mergeParts (I :: c₁) c₂

@[simp] lemma mergeBlocks_nil_left (bs : List (D4.Block d)) : mergeBlocks [] bs = bs := by
  rw [mergeBlocks]

@[simp] lemma mergeBlocks_nil_right (bs : List (D4.Block d)) : mergeBlocks bs [] = bs := by
  cases bs <;> simp [mergeBlocks]

@[simp] lemma mergeParts_nil_left (c : List (Part d t)) : mergeParts [] c = c := by
  rw [mergeParts]

@[simp] lemma mergeParts_nil_right (c : List (Part d t)) : mergeParts c [] = c := by
  cases c <;> simp [mergeParts]

lemma mergeBlocks_mem_iff (bs₁ bs₂ : List (D4.Block d)) (B : D4.Block d) :
    B ∈ mergeBlocks bs₁ bs₂ ↔ B ∈ bs₁ ∨ B ∈ bs₂ := by
  induction bs₁ generalizing bs₂ with
  | nil => simp
  | cons a as ih₁ =>
    induction bs₂ with
    | nil => simp
    | cons b bs ih₂ =>
      unfold mergeBlocks
      split_ifs
      · simp only [List.mem_cons, ih₁ (b :: bs)]; tauto
      · simp only [List.mem_cons, ih₂]; tauto

lemma mergeBlocks_filter (Q : D4.Block d → Bool) (bs₁ bs₂ : List (D4.Block d))
    (h1 : ∀ B ∈ bs₁, Q B = true) (h2 : ∀ B ∈ bs₂, Q B = false) :
    (mergeBlocks bs₁ bs₂).filter Q = bs₁ ∧
    (mergeBlocks bs₁ bs₂).filter (fun B => !Q B) = bs₂ := by
  induction bs₁ generalizing bs₂ with
  | nil =>
    simp only [mergeBlocks]
    exact ⟨List.filter_eq_nil_iff.mpr fun b hb => by simp [h2 b hb],
      List.filter_eq_self.mpr fun b hb => by simp [h2 b hb]⟩
  | cons a as ih₁ =>
    induction bs₂ with
    | nil =>
      simp only [mergeBlocks]
      exact ⟨List.filter_eq_self.mpr h1,
        List.filter_eq_nil_iff.mpr fun x hx => by simp [h1 x hx]⟩
    | cons b bs ih₂ =>
      have hQa := h1 a List.mem_cons_self
      have hQb := h2 b List.mem_cons_self
      have h1' : ∀ x ∈ as, Q x = true := fun x hx => h1 x (List.mem_cons_of_mem _ hx)
      have h2' : ∀ x ∈ bs, Q x = false := fun x hx => h2 x (List.mem_cons_of_mem _ hx)
      unfold mergeBlocks
      split_ifs
      · have ⟨ha, hb⟩ := ih₁ (b :: bs) h1' h2
        simp [hQa, ha, hb]
      · have ⟨ha, hb⟩ := ih₂ h2'
        simp [hQb, ha, hb]

lemma mergeBlocks_pairwise (g : ℕ) (bs₁ bs₂ : List (D4.Block d))
    (h1 : bs₁.Pairwise fun a b => a.span.2 + g < b.span.1)
    (h2 : bs₂.Pairwise fun a b => a.span.2 + g < b.span.1)
    (hord1 : ∀ a ∈ bs₁, a.span.1 ≤ a.span.2)
    (hord2 : ∀ b ∈ bs₂, b.span.1 ≤ b.span.2)
    (hsep : ∀ a ∈ bs₁, ∀ b ∈ bs₂, a.span.2 + g < b.span.1 ∨ b.span.2 + g < a.span.1) :
    (mergeBlocks bs₁ bs₂).Pairwise fun a b => a.span.2 + g < b.span.1 := by
  induction bs₁ generalizing bs₂ with
  | nil => simpa using h2
  | cons a as ih₁ =>
    induction bs₂ with
    | nil => simpa using h1
    | cons b bs ih₂ =>
      have ⟨ha1, has⟩ := List.pairwise_cons.mp h1
      have ⟨hb1, hbs⟩ := List.pairwise_cons.mp h2
      have hoa := hord1 a List.mem_cons_self
      have hob := hord2 b List.mem_cons_self
      have hord1' : ∀ x ∈ as, x.span.1 ≤ x.span.2 := fun x hx => hord1 x (List.mem_cons_of_mem _ hx)
      have hord2' : ∀ x ∈ bs, x.span.1 ≤ x.span.2 := fun x hx => hord2 x (List.mem_cons_of_mem _ hx)
      unfold mergeBlocks
      split_ifs with hle
      · refine List.pairwise_cons.mpr ⟨fun x hx => ?_,
          ih₁ (b :: bs) has h2 hord1' hord2 fun x hx y hy => hsep x (List.mem_cons_of_mem _ hx) y hy⟩
        rcases (mergeBlocks_mem_iff as (b :: bs) x).mp hx with hx | hx
        · exact ha1 x hx
        · rcases List.mem_cons.mp hx with hxb | hx'
          · subst hxb
            rcases hsep a List.mem_cons_self x List.mem_cons_self with h | h
            · exact h
            · omega
          · have hab : a.span.2 + g < b.span.1 := by
              rcases hsep a List.mem_cons_self b List.mem_cons_self with h | h
              · exact h
              · omega
            have hbx := hb1 x hx'
            omega
      · refine List.pairwise_cons.mpr ⟨fun x hx => ?_,
          ih₂ hbs hord2' fun x hx y hy => hsep x hx y (List.mem_cons_of_mem _ hy)⟩
        rcases (mergeBlocks_mem_iff (a :: as) bs x).mp hx with hx | hx
        · rcases List.mem_cons.mp hx with hxa | hx'
          · subst hxa
            rcases hsep x List.mem_cons_self b List.mem_cons_self with h | h
            · omega
            · exact h
          · have hba : b.span.2 + g < a.span.1 := by
              rcases hsep a List.mem_cons_self b List.mem_cons_self with h | h
              · omega
              · exact h
            have hax := ha1 x hx'
            omega
        · exact hb1 x hx

lemma mergeBlocks_eq_of_pairwise (g : ℕ) (bs : List (D4.Block d)) (Q : D4.Block d → Bool)
    (hpw : bs.Pairwise fun a b => a.span.2 + g < b.span.1)
    (hord : ∀ a ∈ bs, a.span.1 ≤ a.span.2) :
    mergeBlocks (bs.filter Q) (bs.filter fun B => !Q B) = bs := by
  induction bs with
  | nil => simp
  | cons x rest ih =>
    have ⟨hx1, hrest⟩ := List.pairwise_cons.mp hpw
    have hox := hord x List.mem_cons_self
    have hord' : ∀ a ∈ rest, a.span.1 ≤ a.span.2 := fun a ha => hord a (List.mem_cons_of_mem _ ha)
    have hih := ih hrest hord'
    cases hQx : Q x with
    | true =>
      simp only [List.filter_cons, hQx, ↓reduceIte, Bool.not_true, Bool.false_eq_true]
      cases h2 : rest.filter (fun B => !Q B) with
      | nil =>
        have h1 : rest.filter Q = rest := by
          conv_rhs => rw [← hih]
          rw [h2, mergeBlocks_nil_right]
        simp [h1]
      | cons b bs₂ =>
        have hb_mem : b ∈ rest := (List.mem_filter.mp (h2 ▸ List.mem_cons_self)).1
        have hlt : x.span.1 ≤ b.span.1 := by have := hx1 b hb_mem; omega
        simp only [mergeBlocks, hlt, ↓reduceIte]
        rw [← h2, hih]
    | false =>
      simp only [List.filter_cons, hQx, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
      cases h1 : rest.filter Q with
      | nil =>
        have h2 : rest.filter (fun B => !Q B) = rest := by
          conv_rhs => rw [← hih]
          rw [h1, mergeBlocks_nil_left]
        simp [h2]
      | cons a as₁ =>
        have ha_mem : a ∈ rest := (List.mem_filter.mp (h1 ▸ List.mem_cons_self)).1
        have hlt : ¬ (a.span.1 ≤ x.span.1) := by have := hx1 a ha_mem; omega
        simp only [mergeBlocks, hlt, ↓reduceIte]
        rw [← h1, hih]

lemma mergeParts_perm (c₁ c₂ : List (Part d t)) :
    (mergeParts c₁ c₂).Perm (c₁ ++ c₂) := by
  induction c₁ generalizing c₂ with
  | nil => simp
  | cons I c₁ ih₁ =>
    induction c₂ with
    | nil => simp
    | cons J c₂ ih₂ =>
      unfold mergeParts
      split_ifs
      · exact (ih₁ (J :: c₂)).cons I
      · exact (ih₂.cons J).trans (by
          simpa only [List.cons_append] using
            (List.perm_middle (l₁ := I :: c₁) (a := J) (l₂ := c₂)).symm)

lemma mergeParts_filter (P : Part d t → Bool) (c₁ c₂ : List (Part d t))
    (h1 : ∀ I ∈ c₁, P I = true) (h2 : ∀ I ∈ c₂, P I = false) :
    (mergeParts c₁ c₂).filter P = c₁ ∧
    (mergeParts c₁ c₂).filter (fun I => !P I) = c₂ := by
  induction c₁ generalizing c₂ with
  | nil =>
    simp only [mergeParts]
    exact ⟨List.filter_eq_nil_iff.mpr fun J hJ => by simp [h2 J hJ],
      List.filter_eq_self.mpr fun J hJ => by simp [h2 J hJ]⟩
  | cons I c₁ ih₁ =>
    induction c₂ with
    | nil =>
      simp only [mergeParts]
      exact ⟨List.filter_eq_self.mpr h1,
        List.filter_eq_nil_iff.mpr fun J hJ => by simp [h1 J hJ]⟩
    | cons J c₂ ih₂ =>
      have hPI := h1 I List.mem_cons_self
      have hPJ := h2 J List.mem_cons_self
      have h1' : ∀ K ∈ c₁, P K = true := fun K hK => h1 K (List.mem_cons_of_mem _ hK)
      have h2' : ∀ K ∈ c₂, P K = false := fun K hK => h2 K (List.mem_cons_of_mem _ hK)
      unfold mergeParts
      split_ifs
      · have ⟨ha, hb⟩ := ih₁ (J :: c₂) h1' h2
        simp [hPI, ha, hb]
      · have ⟨ha, hb⟩ := ih₂ h2'
        simp [hPJ, ha, hb]

lemma mergeParts_map_hist {L : Plan d} {p : Par} {a : Replay d t}
    (c₁ c₂ : List (Part d t)) (bs₁ bs₂ : List (D4.Block d))
    (h1 : List.Forall₂ (fun I B => I.recd.base.first = B.span.1 ∧
        I.hist = D4.restrictTo L.block.g p.R a B) c₁ bs₁)
    (h2 : List.Forall₂ (fun I B => I.recd.base.first = B.span.1 ∧
        I.hist = D4.restrictTo L.block.g p.R a B) c₂ bs₂) :
    (mergeParts c₁ c₂).map Part.hist =
      (mergeBlocks bs₁ bs₂).map (D4.restrictTo L.block.g p.R a) := by
  induction h1 generalizing c₂ bs₂ with
  | nil =>
    simp only [mergeParts, mergeBlocks]
    induction h2 with
    | nil => rfl
    | cons hJ _ ih => simp [hJ.2, ih]
  | @cons I B c₁ bs₁ hIB h1' ih₁ =>
    induction h2 with
    | nil =>
      simp only [mergeParts, mergeBlocks, List.map_cons, hIB.2]
      congr 1
      simpa using ih₁ [] [] .nil
    | @cons J B' c₂ bs₂ hJB h2' ih₂ =>
      unfold mergeParts mergeBlocks
      rw [hIB.1, hJB.1]
      split_ifs
      · simp only [List.map_cons, hIB.2]
        congr 1
        exact ih₁ (J :: c₂) (B' :: bs₂) (.cons hJB h2')
      · simp only [List.map_cons, hJB.2, ih₂]

/-- Exact gap separation from disjoint padded intervals (at least one non-wall, so `1 ≤ first`). -/
lemma gap_of_pad_disjoint {g f₁ l₁ f₂ l₂ : ℕ} (hg : 1 ≤ g)
    (h1 : f₁ ≤ l₁) (h2 : f₂ ≤ l₂) (hf2 : 1 ≤ f₂)
    (hdj : Disjoint (padIv g f₁ l₁) (padIv g f₂ l₂)) :
    l₁ + g < f₂ ∨ l₂ + g < f₁ := by
  by_contra h
  push Not at h
  have ⟨h12, h21⟩ := h
  by_cases hle : f₁ ≤ f₂
  · have hm : f₂ - 1 ∈ padIv g f₁ l₁ ∧ f₂ - 1 ∈ padIv g f₂ l₂ := by
      unfold padIv ell0
      exact ⟨mem_Icc.mpr ⟨by omega, by omega⟩, mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
    exact disjoint_left.mp hdj hm.1 hm.2
  · have hm : f₁ - 1 ∈ padIv g f₁ l₁ ∧ f₁ - 1 ∈ padIv g f₂ l₂ := by
      unfold padIv ell0
      exact ⟨mem_Icc.mpr ⟨le_rfl, by omega⟩, mem_Icc.mpr ⟨by omega, by omega⟩⟩
    exact disjoint_left.mp hdj hm.1 hm.2

/-- Exact non-wall permanent separation from `obstacles` (generalizing `P21.Extraction.clear`
by dropping `implicitShape = true` to `tkind ≠ .wall`). -/
lemma clear_of_ne_wall {L : Plan d} {x : Instc d} {w : Word d x.t} {B : D4.Block d}
    {I : Part d x.t} (hg : 2 ≤ L.block.g)
    (hf : I.recd.base.first = B.span.1) (hl : I.recd.base.last = B.span.2)
    (hnw : I.recd.base.tkind ≠ .wall)
    (hwf : WF4 L.block x.t I.recd) (ho : D4.obstacles L.block (permanents x.P w) I.recd) :
    ∀ n ∈ permanents x.P w, n + L.block.g < B.span.1 ∨ B.span.2 + L.block.g < n := by
  have h := ho.2
  rw [if_neg hnw] at h
  have he := hwf.2.2.1
  intro n hn
  by_contra hc
  push Not at hc
  let j := max (I.recd.base.first - 1) (n - 1)
  refine disjoint_left.mp h (show j ∈ I.recd.base.pad L.block.toV1 from ?_) ?_
  · change j ∈ padIv L.block.g _ _
    simp only [padIv, mem_Icc, ell0, j]
    omega
  · apply mem_biUnion.mpr
    refine ⟨n, hn, ?_⟩
    simp only [padIv, mem_Icc, ell0, j]
    omega

/-- Pairwise block-span gap ordering for any `Grouped` occurrence. -/
lemma pairwise_of_grouped (hd : 2 ≤ d) (L : Plan d) (p : Par) (x : Instc d)
    (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) (w : Word d x.t) {bs : List (D4.Block d)}
    (gi : Slice.Grouped L p x (permanents x.P w) bs) :
    bs.Pairwise (fun b₁ b₂ => b₁.span.2 + L.block.g < b₂.span.1) ∧
    ∀ B ∈ bs, B.span.1 ≤ B.span.2 := by
  let P := permanents x.P w
  let a := Path.replayAt L p x P gi.val
  have ha : a ∈ P3.layer L p x w (rounds L p x P) := Slice.final_mem gi.property.1
  have hv := (P3.layer_valid p x L w hr hg ha).1
  obtain ⟨hs, _⟩ := P4.grouped_slices (by omega : 1 ≤ L.block.g) hv
    (Gap.bounded hr hg ha) (P4.accounts hd p x L w hr hg ha)
    (ws := []) (xs := a.work) (by simp) (by simp)
    (P3.separated hv.gap hv.lohi) gi.property.2
  refine ⟨List.pairwise_map.mp (P4.grouped_gaps (P4.Slices.sep hs)), fun B hB => ?_⟩
  have ho : ∀ y ∈ B.work, y.lo ≤ y.hi := fun y hy =>
    P4.Slices.ord hs y (List.mem_flatMap.mpr ⟨B, hB, hy⟩)
  have ht : B.terminal ∈ B.work := by simp [D4.Block.work]
  have h1 := P4.piece_bounds (P4.piece_gap (P4.Slices.sep hs) hB) ho ht
  exact h1.1.trans (ho _ ht)

end MergeOrder

end CritFPTAS.CA1V2J.P16.altAgy.W2
end
