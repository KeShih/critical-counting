import CritFPTAS.CA1V2_P16K3_TrimClass
import CritFPTAS.CA1V2_P16K_P1_Raw
import CritFPTAS.CA1V2_P16_alt_agy_W2ReqComp
import CritFPTAS.CA1V2_P21_Marks
import CritFPTAS.CA1V2_P21_alt_agy_Values
import CritFPTAS.CA1V2_P22K_A2_2b1_cx

/-!
# Singleton labels in actual required components

A non-wall block can be isolated even if other blocks are walls. Replaying
its clean history preserves the list of initial free spans up to permutation.
Each centered time belongs to exactly one of these spans. This counts the
multiplicity in the retained list before taking any products of row weights.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.Principal.Mixed.Trim
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 P16K
open scoped Classical
open altAgy altAgy.W2
open private P21.altAgy.trace_run_clean from CritFPTAS.CA1V2_P21_alt_agy_Values
open private P21.Gap.single_region from CritFPTAS.CA1V2_P21_Gap
open private P21.Slice.clean from CritFPTAS.CA1V2_P21_Single
open private P22.K.A22.CX.terminal_bounds from CritFPTAS.CA1V2_P22K_A2_2b1_cx
set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 4096
variable {d m t : ℕ}

section Single
open D3 SC.Phi.N.lemmaB_inj_aux P21
variable {L : Plan d} {p : Par} {x : Instc d} {B : D4.Block d}

/-- The spans of a clean isolated block are exactly its initial free spans,
including multiplicities. -/
theorem single_spans (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (hn : D4.kind B.terminal ≠ .wall) (idx : Slice.Grouped L p x ∅ [B]) :
    let y := Path.replayAt L p x ∅ idx.val
    let K := D4.restrictTo L.block.g p.R y B
    K.src = y.src ∧ (ReplayScale.spans L p K).Perm
      ((words (CA1V2J.start L p x ∅ y.src).work).map fun u => (u.s, u.e)) := by
  let y := Path.replayAt L p x ∅ idx.val
  let K := D4.restrictTo L.block.g p.R y B
  have hy : y ∈ finals L p x ∅ := Slice.final_mem idx.property.1
  obtain ⟨v,hv⟩ : ∃ v, B.terminal = .wd v := by
    cases ht : B.terminal with
    | ob => exact (hn (by rw [ht]; rfl)).elim
    | wd => exact ⟨_,rfl⟩
  obtain ⟨hw,_,hc,hs⟩ := P23.single_free hd L p x hr hg hy idx.property.2 hv
  change y ∈ P23.sentinel L p x (rounds L p x ∅) at hy
  have hz := P21.Gap.single_region hd hr hg hn idx
  have site (i : ℕ) (hi : ∃ u ∈ words y.work, i ∈ Icc u.s u.e) :
      D4.inside B.span i = true := by
    obtain ⟨u,hu,hi⟩ := hi
    rw [hw] at hu
    have hm : Item.wd u ∈ B.work := by
      rcases List.mem_append.mp hu with hu | hu
      · exact List.mem_append_left _ (List.mem_map_of_mem hu)
      rw [List.mem_singleton.mp hu,D4.Block.work,hv]
      simp
    exact decide_eq_true ⟨(hz.mid _ hm).1.trans (mem_Icc.mp hi).1,
      (mem_Icc.mp hi).2.trans (hz.mid _ hm).2⟩
  obtain ⟨hstep,hfix⟩ := P23.clean_steps hd L p x hr hg hy hc
  have hsrc : K.src = y.src := P23.restrict_all (P23.sentinel_reach L p x hy).1
    (R := p.R) (fun i hi => site _ (hs i hi))
  have hsteps : K.steps = y.steps :=
    List.filter_eq_self.mpr (fun e he => site _ (hstep _ he))
  have hfixed : K.fixed = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro z hz
    obtain ⟨hz,hz'⟩ := List.mem_filter.mp hz
    simp only [Bool.and_eq_true,Bool.not_eq_true',decide_eq_false_iff_not] at hz'
    have he : D4.restrictSource y.src B.span = y.src := hsrc
    exact hz'.2 (he.symm ▸ hfix _ hz)
  have hbl : D4.blockers y = insert 0 (insert x.t ∅) :=
    (P23.local_clean L p x hd hr hg hy hc).1
  have hb : insert 0 (insert x.t (D4.blockers K)) = insert 0 (insert x.t ∅) := by
    unfold K
    rw [P23.blockers_restrict,hbl]
    ext i
    simp
    tauto
  have hwK : words K.work = words y.work := by
    rw [hw]
    change words (B.stretch.map Item.wd ++ [B.terminal]) = _
    simp [words,hv,List.filterMap_map]
  obtain ⟨hfr,hperm⟩ := P21.altAgy.trace_run_clean hd L p x hr hg hy hc
  have hP : insert 0 (insert x.t (insert 0 (insert x.t (∅ : Finset ℕ)))) =
      insert 0 (insert x.t ∅) := by ext; simp
  have hbeg : D2.beginReplay L.block.g p.R (D4.blockers K) K.src =
      D2.beginReplay L.block.g p.R (insert 0 (insert x.t ∅)) y.src := by
    simp only [D2.beginReplay,hsrc,hb,hP]
  have he : CA1V2J.start L p x ∅ y.src =
      D2.beginReplay L.block.g p.R (insert 0 (insert x.t ∅)) y.src := by
    simp only [CA1V2J.start,D2.beginReplay,hP]
  refine ⟨hsrc,?_⟩
  change (ReplayScale.spans L p K).Perm ((words (CA1V2J.start L p x ∅ y.src).work).map _)
  unfold ReplayScale.spans ReplayScale.Trace.output
  dsimp only
  rw [he,hbeg,hfixed,hsteps,hwK,hfr,List.append_nil]
  exact hperm

/-- A covered time in a separated list of spans contributes exactly once. -/
theorem collect_once (s : Source d t) (k : Fin t) {g : ℕ} {ls : List D4.Span}
    (hp : ls.Pairwise (fun a b => a.2 + g < b.1))
    (hc : ∃ z ∈ ls, k.val ∈ Icc z.1 z.2) :
    ReplayScale.collect s ls k = ReplayScale.entry s k := by
  obtain ⟨z,hz,hkz⟩ := hc
  induction ls with
  | nil => cases hz
  | cons a ls ih =>
    obtain ⟨ha,hls⟩ := List.pairwise_cons.mp hp
    simp only [ReplayScale.collect,List.flatMap_cons]
    rcases List.mem_cons.mp hz with he | hz
    · subst a
      rw [if_pos hkz]
      have hnil : ReplayScale.collect s ls k = [] := by
        apply List.flatMap_eq_nil_iff.mpr
        intro u hu
        have hlt := ha u hu
        rw [if_neg]
        intro hku
        rw [mem_Icc] at hkz hku
        omega
      change ReplayScale.entry s k ++ ReplayScale.collect s ls k = _
      rw [hnil,List.append_nil]
    · have hnot : k.val ∉ Icc a.1 a.2 := by
        intro hka
        have hlt := ha z hz
        rw [mem_Icc] at hkz hka
        omega
      rw [if_neg hnot,List.nil_append]
      exact ih hls hz

/-- Every centered time of the isolated source has a free initial word.
The only initial obstacles are the two surviving sentinels. -/
theorem single_collect (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (hn : D4.kind B.terminal ≠ .wall) (idx : Slice.Grouped L p x ∅ [B]) :
    let y := Path.replayAt L p x ∅ idx.val
    let K := D4.restrictTo L.block.g p.R y B
    ∀ k ∈ K.src.centered, ReplayScale.collect K.src (ReplayScale.spans L p K) k =
      [(true,D2.row K.src k)] := by
  let y := Path.replayAt L p x ∅ idx.val
  let K := D4.restrictTo L.block.g p.R y B
  let b := CA1V2J.start L p x ∅ y.src
  have hy : y ∈ finals L p x ∅ := Slice.final_mem idx.property.1
  obtain ⟨v,hv⟩ : ∃ v, B.terminal = .wd v := by
    cases ht : B.terminal with
    | ob => exact (hn (by rw [ht]; rfl)).elim
    | wd => exact ⟨_,rfl⟩
  obtain ⟨_,_,hc,_⟩ := P23.single_free hd L p x hr hg hy idx.property.2 hv
  change y ∈ P23.sentinel L p x (rounds L p x ∅) at hy
  obtain ⟨z,hz⟩ := Slice.recover_single hd hr hg idx.property.1 hn idx.property.2
  have hw : y.work = Slice.Guarded x.t B := by
    unfold y
    rw [← hz]
    exact z.val.property.2.1
  have hsrc := (P23.sentinel_reach L p x hy).1
  have hi := (P23.sentinel_valid L p x hr hg (n := 0)
    (List.mem_map.mpr ⟨y.src,hsrc,rfl⟩)).1
  let zs := (words b.work).map (fun u => (u.s,u.e))
  have hp : zs.Pairwise (fun a b => a.2 + L.block.g < b.1) := by
    unfold zs
    rw [List.pairwise_map]
    have hgap := P3.Barrier.all_gaps hi.gap hi.lohi
    change b.work.Pairwise _ at hgap
    generalize b.work = ws at hgap
    induction ws with
    | nil => simp [words]
    | cons a as ih =>
      obtain ⟨ha,has⟩ := List.pairwise_cons.mp hgap
      cases a with
      | ob => exact ih has
      | wd u =>
        refine List.pairwise_cons.mpr ⟨fun u' hu' => ?_,ih has⟩
        obtain ⟨q,hq,hq'⟩ := List.mem_filterMap.mp hu'
        cases q <;> simp at hq'
        subst u'
        exact ha _ hq
  obtain ⟨he,hperm⟩ := single_spans hd hr hg hn idx
  change K.src = y.src at he
  change ∀ k ∈ K.src.centered, ReplayScale.collect K.src (ReplayScale.spans L p K) k =
    [(true,D2.row K.src k)]
  intro k hk
  have hkin := of_decide_eq_true (mem_filter.mp (show
    k ∈ y.src.centered.filter fun k => D4.inside B.span k.val from hk)).2
  rw [he] at hk ⊢
  have hcover : ∃ z ∈ zs, k.val ∈ Icc z.1 z.2 := by
    obtain ⟨a,ha,hcarr⟩ := P3.Marks.start_covered L.block.g p.R ∅ hsrc k hk
    cases a with
    | wd u =>
      exact ⟨(u.s,u.e),List.mem_map.mpr ⟨u,mem_words ha,rfl⟩,
        mem_Icc.mpr ⟨hcarr.1,hcarr.2.1⟩⟩
    | ob l r os =>
      have hm : Item.ob l r os ∈ b.work.filter isOb := List.mem_filter.mpr ⟨ha,rfl⟩
      change Item.ob l r os ∈ (CA1V2J.start L p x ∅ y.src).work.filter isOb at hm
      rw [← (P21.Slice.clean hr hg hy hc).1,hw] at hm
      have hm' := (List.mem_filter.mp hm).1
      simp only [Slice.Guarded,Path.guardAt,D4.Block.work,hv,List.mem_append,
        List.mem_singleton,List.mem_map] at hm'
      have hl := (P21.Gap.single_region hd hr hg hn idx).zone.west
      rcases hm' with ((h|h|h)|h)
      · cases h
        have : k.val ≤ 0 := hcarr.2.1
        omega
      · obtain ⟨u,_,hu⟩ := h
        cases hu
      · cases h
      · cases h
        have : x.t ≤ k.val := hcarr.1
        omega
  have hc' : (ReplayScale.collect y.src (ReplayScale.spans L p K) k).Perm
      (ReplayScale.collect y.src zs k) := hperm.flatMap (fun _ _ => List.Perm.refl _)
  rw [collect_once y.src k hp hcover,ReplayScale.entry,if_pos hk] at hc'
  exact List.perm_singleton.mp hc'

end Single

open private W2.defaultRho' from CritFPTAS.CA1V2_P16_alt_agy_W2ReqComp

section Placed
open P21
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
local notation "L₀" => (plan hd Q ε h)
local notation "P₀" => (permanents x.P w)

/-- Isolate this block alone. The rest of the placement may include walls. -/
theorem placed_isolate (hr : 1 ≤ p.R) (z : Placed hd Q ε h p x w)
    {I : Part d x.t} (hI : I ∈ z.1.2) (hn : I.recd.base.tkind ≠ .wall) :
    ∃ B : D4.Block d, ∃ idx : Slice.Grouped L₀ p x ∅ [B],
      I.recd.base.tkind = D4.kind B.terminal ∧
      HistEquiv L₀ p I.hist
        (D4.restrictTo (L₀).block.g p.R (Path.replayAt L₀ p x ∅ idx.val) B) ∧
      ∀ n ∈ P₀, n + (L₀).block.g < I.recd.base.first ∨
        I.recd.base.last + (L₀).block.g < n := by
  have hg : 2 ≤ (L₀).block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  obtain ⟨bs,gi,hgi,hlay⟩ := placed_layout hd Q ε h p x w z
  have hc := ((Occurrence.placed_mem L₀ p x w).mp z.2).2
  obtain ⟨hf,ho⟩ := (hc.resolve_left (List.ne_nil_of_mem hI)).2.1 I hI
  rw [← hgi] at hlay
  obtain ⟨B,hB,hf₁,hf₂,hk,hh⟩ := forall2_mem_left (forall2_shape_of_layout hlay hc) hI
  have hnB : D4.kind B.terminal ≠ .wall := hk ▸ hn
  have hclear := clear_of_ne_wall (w := w) (I := I) (B := B) (L := L₀) hg hf₁ hf₂ hn hf ho
  obtain ⟨U,V,rfl⟩ := List.append_of_mem hB
  have hu := List.pairwise_append.mp (pairwise_of_grouped hd L₀ p x hr hg w gi).1
  have hv := List.pairwise_cons.mp hu.2.1
  have hfits : Gap.Fits (L₀).block.g P₀ U B V :=
    ⟨hclear,fun b hb => hu.2.2 b hb B List.mem_cons_self,hv.1⟩
  obtain ⟨e,he⟩ := Gap.factor_fits hd hr hg hnB hfits
  refine ⟨B,(e gi).2,hk,?_,?_⟩
  · rw [hh]
    exact (histEquiv_of_cut_internal hd Q L₀ p x hr hg w (W2.defaultRho' Q x)
      hnB hfits gi (e gi).1 (e gi).2 (he gi)).2
  · rw [hf₁,hf₂]
    exact hclear

/-- The original and the restricted sources both support each centered time. -/
theorem placed_centered (z : Placed hd Q ε h p x w)
    {I : Part d x.t} (hI : I ∈ z.1.2) (k : Fin x.t) (hk : k ∈ I.hist.src.centered) :
    k.val ∈ Icc I.recd.base.first I.recd.base.last ∧
    k.val ∈ D2.support p.R (Path.replayAt L₀ p x P₀ z.1.1).src ∧
    k.val ∈ D2.support p.R I.hist.src := by
  obtain ⟨bs,gi,hgi,hlay⟩ := placed_layout hd Q ε h p x w z
  have hc := ((Occurrence.placed_mem L₀ p x w).mp z.2).2
  obtain ⟨B,_,hf₁,hf₂,_,hh⟩ := forall2_mem_left (forall2_shape_of_layout hlay hc) hI
  let a := Path.replayAt L₀ p x P₀ z.1.1
  have hs : a.src ∈ D2.sources d x.t := by
    have ht : a ∈ P3.layer L₀ p x w (rounds L₀ p x P₀) := by
      unfold a
      rw [← hgi]
      exact Slice.final_mem gi.property.1
    exact (P3.layer_reach p x L₀ w ht).1
  have he : I.hist.src = D4.restrictSource a.src B.span := by rw [hh]; rfl
  rw [he] at hk ⊢
  obtain ⟨hk',hi⟩ := mem_filter.mp
    (show k ∈ a.src.centered.filter fun k => D4.inside B.span k.val from hk)
  rw [hf₁,hf₂]
  refine ⟨mem_Icc.mpr (of_decide_eq_true hi),P3.used_mem hs k (P3.centered_used hs k hk'),?_⟩
  have hlab : (D2.labels (D2.row a.src k)).Nonempty := by
    obtain ⟨pin,f,e,v,C,hc,_,hsub⟩ := P3.source_mem hs
    rw [hc] at hk' ⊢
    obtain ⟨j,hj⟩ := (mem_filter.mp (hsub hk')).2
    rw [D2.row_source]
    exact ⟨j,mem_filter.mpr ⟨mem_univ _,by simp [D2.selected,hj]⟩⟩
  refine mem_union_right _ (mem_biUnion.mpr ⟨k,mem_univ _,?_⟩)
  rw [D4.restrictSource,D2.row_source,if_pos hi,if_pos hlab]
  exact mem_singleton_self _

/-- Pull both the mark invariant and the exact singleton list back along the cut. -/
theorem placed_nonwall (hr : 1 ≤ p.R) (z : Placed hd Q ε h p x w)
    {I : Part d x.t} (hI : I ∈ z.1.2) (hn : I.recd.base.tkind ≠ .wall) :
    (I.recd.base.tkind = .P → I.hist.src.centered.Nonempty) ∧
    (I.recd.base.tkind = .D → I.hist.src.centered = ∅) ∧
    ∀ k ∈ I.hist.src.centered, k.val ∉ P₀ ∧
      partKeep (canonPart L₀ p I) k = [D2.row I.hist.src k] := by
  have hg : 2 ≤ (L₀).block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  obtain ⟨B,idx,hk,he,hclear⟩ := placed_isolate hd Q ε h p x w hr z hI hn
  have hnB : D4.kind B.terminal ≠ .wall := hk ▸ hn
  obtain ⟨hP,hD⟩ := P21.Marks.centered hd hr hg hnB idx
  refine ⟨?_,?_,?_⟩
  · rw [hk,he.src]
    exact hP
  · rw [hk,he.src]
    exact hD
  intro k hkc
  refine ⟨fun hp => ?_,?_⟩
  · have hb := mem_Icc.mp (placed_centered hd Q ε h p x w z hI k hkc).1
    rcases hclear k.val hp with hh | hh <;> omega
  · rw [partKeep_canonPart,he.src,he.spans]
    rw [he.src] at hkc
    rw [single_collect hd hr hg hnB idx k hkc]
    rfl

end Placed

section Components
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
  (η : D6.Sample (plan hd Q ε h) p x)
local notation "L₀" => (plan hd Q ε h)
local notation "P₀" => (permanents x.P w)
local notation "C₀" => (allReqComps hd Q ε h p x w η)
attribute [local irreducible] allReqComps

/-- Recover an actual occurrence of the part at a node. -/
theorem node_placed (γ : CanonComp d x.t) (hγ : γ ∈ C₀)
    (nd : CanonNode d x.t) (hn : nd ∈ γ) :
    ∃ z : Placed hd Q ε h p x w, ∃ I ∈ z.1.2, nd.1 = canonPart L₀ p I := by
  obtain ⟨r,f,_,hc⟩ := (mem_allReqComps_iff hd Q ε h p x w η γ).mp hγ
  unfold mkComp at hc
  obtain ⟨i,_,rfl⟩ := mem_image.mp hc
  obtain ⟨j,_,rfl⟩ := mem_image.mp hn
  exact ⟨r.1,_,List.get_mem _ j,rfl⟩

/-- A centered time of a non-wall node is a free singleton in the component. -/
theorem node_nonwall (hr : 1 ≤ p.R) (γ : CanonComp d x.t) (hγ : γ ∈ C₀)
    (nd : CanonNode d x.t) (hn : nd ∈ γ) (hnw : nd.1.core.recd.base.tkind ≠ .wall) :
    (nd.1.core.recd.base.tkind = .P → nd.1.src.centered.Nonempty) ∧
    (nd.1.core.recd.base.tkind = .D → nd.1.src.centered = ∅) ∧
    ∀ k ∈ nd.1.src.centered, k.val ∉ P₀ ∧ partKeep nd.1 k = [D2.row nd.1.src k] ∧
      k.rev ∈ compSingles x w γ := by
  obtain ⟨z,I,hI,he⟩ := node_placed hd Q ε h p x w η γ hγ nd hn
  rw [he] at hnw ⊢
  obtain ⟨hp,hd',hkeep⟩ := placed_nonwall hd Q ε h p x w hr z hI hnw
  refine ⟨hp,hd',fun k hk => ?_⟩
  obtain ⟨hfree,hl⟩ := hkeep k hk
  refine ⟨hfree,hl,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
  rw [Fin.rev_rev]
  refine ⟨hfree,nd,hn,?_⟩
  rw [he,hl]
  rfl

/-- A P terminal guarantees a centered row and hence a singleton. -/
theorem P_single (hr : 1 ≤ p.R) (γ : CanonComp d x.t) (hγ : γ ∈ C₀)
    (nd : CanonNode d x.t) (hn : nd ∈ γ) (hp : nd.1.core.recd.base.tkind = .P) :
    ∃ k ∈ nd.1.src.centered, k.rev ∈ compSingles x w γ := by
  have hh := node_nonwall hd Q ε h p x w η hr γ hγ nd hn (by rw [hp]; decide)
  obtain ⟨k,hk⟩ := hh.1 hp
  exact ⟨k,hk,(hh.2.2 k hk).2.2⟩

/-- D contributes no retained row. -/
theorem D_no_keep (hr : 1 ≤ p.R) (γ : CanonComp d x.t) (hγ : γ ∈ C₀)
    (nd : CanonNode d x.t) (hn : nd ∈ γ) (hd' : nd.1.core.recd.base.tkind = .D) :
    nd.1.src.centered = ∅ ∧ ∀ k, partKeep nd.1 k = [] := by
  have he := (node_nonwall hd Q ε h p x w η hr γ hγ nd hn (by rw [hd']; decide)).2.1 hd'
  exact ⟨he,fun k => P1.keep_collect_nil x (by rw [he]; simp) nd.1.spans⟩

/-- A permanent retained label belongs to the terminal wall itself.
No point in the preceding stretch or its intervening gaps can carry it. -/
theorem keep_permanent (hr : 1 ≤ p.R) (γ : CanonComp d x.t) (hγ : γ ∈ C₀)
    (nd : CanonNode d x.t) (hn : nd ∈ γ) (k : Fin x.t)
    (hk : partKeep nd.1 k ≠ []) (hp : k.val ∈ P₀) :
    nd.1.core.recd.base.tkind = .wall ∧
    k.val ∈ Icc nd.1.core.recd.base.term.s nd.1.core.recd.base.term.e ∧
    k.val ∈ D2.support p.R nd.1.src := by
  have hc := P1.mem_centered_of_keep x hk
  have hw : nd.1.core.recd.base.tkind = .wall := by
    by_contra hnw
    exact ((node_nonwall hd Q ε h p x w η hr γ hγ nd hn hnw).2.2 k hc).1 hp
  refine ⟨hw,?_⟩
  obtain ⟨z,I,hI,he⟩ := node_placed hd Q ε h p x w η γ hγ nd hn
  rw [he] at hc hw ⊢
  change I.recd.base.tkind = .wall at hw
  have hcomp := ((P21.Occurrence.placed_mem L₀ p x w).mp z.2).2
  have ho := ((hcomp.resolve_left (List.ne_nil_of_mem hI)).2.1 I hI).2.2
  rw [if_pos hw] at ho
  obtain ⟨hb,_,hs⟩ := placed_centered hd Q ε h p x w z hI k hc
  obtain ⟨hl,hu⟩ := mem_Icc.mp hb
  exact ⟨mem_Icc.mpr ⟨le_of_not_gt (fun hlt => ho.2.2.2 _ hp ⟨hl,hlt⟩),hu⟩,hs⟩

/-- Every terminal wall contains a permanent time, possibly the endpoint.
This need not be the time of a retained row. -/
theorem wall_time (hr : 1 ≤ p.R) (γ : CanonComp d x.t) (hγ : γ ∈ C₀)
    (nd : CanonNode d x.t) (hn : nd ∈ γ) (hw : nd.1.core.recd.base.tkind = .wall) :
    ∃ i ∈ Chosen.time L₀ γ, i.val ∈ P₀ ∧
      i.val ∈ Icc nd.1.core.recd.base.term.s nd.1.core.recd.base.term.e := by
  obtain ⟨z,I,hI,he⟩ := node_placed hd Q ε h p x w η γ hγ nd hn
  rw [he] at hw ⊢
  change I.recd.base.tkind = .wall at hw
  have hcomp := ((P21.Occurrence.placed_mem L₀ p x w).mp z.2).2
  have ho := ((hcomp.resolve_left (List.ne_nil_of_mem hI)).2.1 I hI).2.2
  rw [if_pos hw] at ho
  obtain ⟨i,hi,hl,hu⟩ := ho.2.1
  have hg : 2 ≤ (L₀).block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  obtain ⟨hb,_,ht⟩ := P22.K.A22.CX.terminal_bounds hr hg z.2 hI
  have hlow := hb.trans hl
  have hhigh : i ≤ I.recd.base.last := hu
  let j : Fin (x.t+1) := ⟨i,Nat.lt_succ_of_le (hhigh.trans ht)⟩
  refine ⟨j,mem_biUnion.mpr ⟨nd,hn,?_⟩,hi,mem_Icc.mpr ⟨hl,hu⟩⟩
  rw [he]
  unfold Fibre.sites
  refine mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,?_⟩)
  change i ∈ I.recd.base.supp (L₀).block.toV1
  unfold IRec.supp IRec.pad padIv
  refine mem_union_left _ (mem_union_left _ (mem_Icc.mpr ?_))
  unfold ell0
  have hg' : 1 ≤ (L₀).block.toV1.g := (by decide : 1 ≤ 2).trans hg
  omega

/-- A retained component without free singleton labels contains a wall or an O. -/
theorem wall_or_O (hr : 1 ≤ p.R) (γ : CanonComp d x.t) (hγ : γ ∈ C₀)
    (hm : main γ) (hsing : compSingles x w γ = ∅) :
    ∃ nd ∈ γ, nd.1.core.recd.base.tkind = .wall ∨ nd.1.core.recd.base.tkind = .O := by
  obtain ⟨nd,hn,hh⟩ := hm
  refine ⟨nd,hn,?_⟩
  cases he : nd.1.core.recd.base.tkind with
  | wall => exact Or.inl rfl
  | O => exact Or.inr rfl
  | P =>
    obtain ⟨k,_,hk⟩ := P_single hd Q ε h p x w η hr γ hγ nd hn he
    rw [hsing] at hk
    exact (notMem_empty _ hk).elim
  | D =>
    rcases hh with hne | ⟨k,hk⟩
    · exact (hne he).elim
    · exact (hk ((D_no_keep hd Q ε h p x w η hr γ hγ nd hn he).2 k)).elim

/-- In the absence of O the time footprint must contain a permanent point. -/
theorem permanent_of_no_O (hr : 1 ≤ p.R) (γ : CanonComp d x.t) (hγ : γ ∈ C₀)
    (hm : main γ) (hsing : compSingles x w γ = ∅)
    (hO : ∀ nd ∈ γ, nd.1.core.recd.base.tkind ≠ .O) :
    ∃ i ∈ Chosen.time L₀ γ, i.val ∈ P₀ := by
  obtain ⟨nd,hn,hw⟩ := wall_or_O hd Q ε h p x w η hr γ hγ hm hsing
  obtain ⟨i,hi,hp,_⟩ := wall_time hd Q ε h p x w η hr γ hγ nd hn (hw.resolve_right (hO nd hn))
  exact ⟨i,hi,hp⟩

end Components
end CritFPTAS.CA1V2J.P16.P16K3.Principal.Mixed.Trim
end
