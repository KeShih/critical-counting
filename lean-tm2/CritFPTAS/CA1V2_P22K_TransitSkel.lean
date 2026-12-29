import CritFPTAS.CA1V2_P22K_TransitClock
import CritFPTAS.CA1V2_P22K_FacReplay_cx
import CritFPTAS.CA1V2_P22K_FacReplay_Lock
import CritFPTAS.CA1V2_P21_Ranges
import CritFPTAS.CA1V2_P7K_S4_b_Walls
import CritFPTAS.CA1V2_P25_alt_agy_ConfigsInv

/-! # P22K. Retiming the undecorated D4 skeleton (CA1V2_D4.lean:154–205)

On a grouped replay, the source is the restriction to the closed block span.
A positive translation of that span rotates the source rows, including both
end flags used in the sign. All record windows remain inside the same span.
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P22.K.A1.P2.Transit.Wire
open Finset AH AH.N ReadoutAsm CA2 SC.Phi SC.Words P21 SC.Phi.N.lemmaB_inj_aux
open private P4.Has P4.region P4.loc P4.has_loc P4.Account P4.accounts P4.Account.cover
  P4.Slices P4.Slices.sep P4.Slices.free P4.Slices.cover P4.grouped_slices P4.grouped_gaps
  P4.Apart from CritFPTAS.CA1V2_P4
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
variable {d m t g R k : ℕ}

theorem work_ne {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
    {z : Deck d x.t} (hz : grouped L p x w z) {b} (hb : b ∈ z.2) : b.work ≠ [] := by
  obtain ⟨_,bs,_,he⟩ := hz
  rw [he] at hb
  obtain ⟨B,_,rfl⟩ := List.mem_map.mp hb
  simp [D4.restrictTo,D4.Block.work]

namespace Skel
open P7.Shuffle P3 ReplayCx
variable {a b : CA2.Replay d t} {z : D2.Span}

/-- The endpoints read by a record, including its internal windows. -/
def Within (z : D2.Span) (u : SC.Phi.Rec d) : Prop :=
  u.s ∈ Icc z.1 z.2 ∧ u.e ∈ Icc z.1 z.2 ∧
    ∀ y ∈ u.wint, y.1 ∈ Icc z.1 z.2 ∧ y.2 ∈ Icc z.1 z.2

structure Fits (R : ℕ) (z : D2.Span) (a : CA2.Replay d t) : Prop where
  nonempty : a.work ≠ []
  extent : Transport.span a = z
  restricted : ∃ s, a.src = D4.restrictSource s z
  source : a.src ∈ D2.sources d t
  supp : ∀ i ∈ D2.support R a.src, i ∈ Icc z.1 z.2
  cd : ∀ v ∈ D4.stretch a, ∃ i, v.st = .CD i
  time : (D4.terminal a).hi = z.2
  mark : D4.mark (D4.terminal a) ∈ Icc z.1 z.2
  piv : ∀ v ∈ D4.stretch a, v.st.cdPiv.getD 0 ∈ Icc z.1 z.2
  str : ∀ v ∈ D4.stretch a, Within z v.toRec
  term : Within z (D4.termRec R a.src (D4.terminal a))

section
variable {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}

theorem fits_block (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    {i : Path.Index d x.t} (hi : i ∈ Path.indices L p x (permanents x.P w))
    {bs : List (D4.Block d)}
    (hbs : let r := Path.replayAt L p x (permanents x.P w) i;
            bs ∈ D4.group L.block.g r r.work [])
    {B : D4.Block d} (hb : B ∈ bs) :
    Fits p.R B.span (D4.restrictTo L.block.g p.R
      (Path.replayAt L p x (permanents x.P w) i) B) := by
  let r := Path.replayAt L p x (permanents x.P w) i
  change bs ∈ D4.group L.block.g r r.work [] at hbs
  let b := D4.restrictTo L.block.g p.R r B
  have ha : r ∈ layer L p x w (rounds L p x (permanents x.P w)) := Slice.final_mem hi
  have hgr := Extraction.placed_regular (w := w) (L := L) (p := p) (x := x) (bs := bs)
    hd hr hg ⟨i,hi,hbs⟩
  have hreg := hgr B hb
  obtain ⟨hsrc,hreach⟩ := layer_reach p x L w ha
  have hP : ∀ n ∈ insert 0 (insert x.t (permanents x.P w)), n ≤ x.t := by
    simp only [mem_insert]
    rintro n (rfl|rfl|hn)
    · exact Nat.zero_le _
    · exact le_rfl
    · exact perm_bound x w n hn
  have hinit := initial_ok hsrc hr (show 1 ≤ L.block.g by omega) hP (by simp) (by simp)
  have hinv := (layer_valid p x L w hr hg ha).1
  have hacc := P4.accounts hd p x L w hr hg ha
  have hs := (P4.grouped_slices (by omega : 1 ≤ L.block.g) hinv
    (P7.Stretch.bounds_layer hr hg ha) hacc (ws := []) (xs := r.work)
    (by simp) (by simp) (P3.separated hinv.gap hinv.lohi) hbs).1
  have cov : ∀ n ∈ D2.support p.R r.src, P4.Has (bs.map D4.Block.span) n := by
    intro n hn
    obtain ⟨y,hy,hy'⟩ := P4.has_loc.mp (P4.Slices.cover hs _ hn (P4.Account.cover hacc _ hn))
    obtain ⟨C,hC,hcy⟩ := List.mem_flatMap.mp hy
    obtain ⟨hl,hu⟩ := (hgr C hC).bounds y hcy
    exact ⟨C.span,List.mem_map_of_mem hC,Icc_subset_Icc hl hu hy'⟩
  have wt (v : WWord d) (hv : Item.wd v ∈ B.work) : Within B.span v.toRec := by
    have hmem : Item.wd v ∈ r.work := P4.Slices.free hs v
      (List.mem_flatMap.mpr ⟨B,hb,hv⟩)
    have hw := (SC.Phi.N.lemmaN_reach SC.Phi.N.lemmaI hinit hg hreach v
      (mem_words hmem)).1.2.1
    have hse : v.s ≤ v.e := hreg.ord _ hv
    have hv' : B.span.1 ≤ v.s ∧ v.e ≤ B.span.2 := hreg.bounds _ hv
    refine ⟨mem_Icc.mpr (by omega),mem_Icc.mpr (by omega),fun y hy => ?_⟩
    have := hw y hy
    simp only [mem_Icc]
    omega
  have htt : D4.terminal b = B.terminal := by
    simp [b,D4.terminal,D4.restrictTo,D4.Block.work]
  have hst : D4.stretch b = B.stretch := Extraction.stretch_eq ..
  change Fits p.R B.span b
  refine ⟨?_,Transport.span_restrict ..,⟨r.src,rfl⟩,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp [b,D4.restrictTo,D4.Block.work]
  · change D4.restrictSource r.src B.span ∈ D2.sources d x.t
    change r.src ∈ D2.sources d x.t at hsrc
    rw [← P3.Cut.Recipe.all_map] at hsrc
    obtain ⟨s,hs,he⟩ := List.mem_map.mp hsrc
    rw [← he,← SourceCut.mask_src]
    exact (SourceCut.mask_valid _ (P3.Cut.Recipe.mem_all.mp hs)).mem
  · intro j hj
    exact ((support_restrict hsrc (by omega : 1 ≤ L.block.g) (P4.grouped_gaps (P4.Slices.sep hs))
      cov (List.mem_map_of_mem hb) j).mp hj).2
  · rw [hst]
    exact hreg.cd
  · rw [htt]
    rfl
  · rw [htt]
    exact hreg.marks (mem_insert_self _ _)
  · rw [hst]
    intro v hv
    exact hreg.marks (mem_insert_of_mem (List.mem_toFinset.mpr (List.mem_map_of_mem hv)))
  · rw [hst]
    exact fun v hv => wt v (by simp [D4.Block.work,hv])
  · rw [htt]
    have hm : B.terminal ∈ B.work := by simp [D4.Block.work]
    have hse := hreg.ord _ hm
    have hl := hreg.bounds _ hm
    cases ht : B.terminal with
    | wd v => exact wt v (ht ▸ hm)
    | ob lo hi att =>
      rw [ht] at hse hl
      change lo ≤ hi at hse
      change B.span.1 ≤ lo ∧ hi ≤ B.span.2 at hl
      obtain ⟨f,e,att₀,_,ho,_,he⟩ := P7K.S4.wall_terminal _ _ _ hbs B hb lo hi att ht
      have hatt := ((P25.altAgy.Configs.obsOK_reach hinit hg hreach).2 f e att₀ ho).1
      simp only [Within,D4.termRec,D4.wallRec,mem_Icc]
      refine ⟨by omega,by omega,?_⟩
      intro y hy
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hy
      rw [he] at hu
      obtain ⟨hu,hen⟩ := List.mem_filter.mp hu
      have := (hatt u hu).2.1
      simp only [D4.enclosed,decide_eq_true_eq] at hen
      dsimp
      omega

theorem fits_grouped (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    {z : Deck d x.t} (hz : grouped L p x w z) {b} (hb : b ∈ z.2) :
    Fits p.R (Transport.span b) b := by
  obtain ⟨hi,bs,hbs,he⟩ := hz
  rw [he] at hb
  obtain ⟨B,hB,rfl⟩ := List.mem_map.mp hb
  rw [Transport.span_restrict]
  exact fits_block hd hr hg hi hbs hB

theorem fits_placement (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    {c : List (Part d x.t)} {I : Part d x.t}
    (hc : c ∈ D8.placements L p x w) (hI : I ∈ c) : Fits p.R (spanOf I) I.hist := by
  rw [← Occurrence.placed_map] at hc
  obtain ⟨⟨i,u⟩,hz,rfl⟩ := List.mem_map.mp hc
  obtain ⟨⟨hj,hc⟩,ha⟩ := (Occurrence.placed_mem L p x w).mp hz
  obtain ⟨bs,hbs,hL⟩ := Occurrence.layout_of_split (perm_bound x w) hj hc
  have hd' := (ha.resolve_left (List.ne_nil_of_mem hI)).1
  have hm : I.hist ∈ u.map Part.hist := List.mem_map_of_mem hI
  rw [show u.map Part.hist = _ from hL] at hm
  obtain ⟨B,hB,he⟩ := List.mem_map.mp hm
  obtain ⟨hf,hlast,_⟩ := Extraction.shape hd' hI he.symm
  rw [show spanOf I = B.span from Prod.ext hf hlast,← he]
  exact fits_block hd hr hg hj hbs hB

end

section Shift

theorem totals {e : Equiv.Perm (Fin t)} (h : Room g t k z) (he : Rot k e)
    (ha : Fits R z a) :
    (srcShift k a.src).degree R = a.src.degree R ∧ (srcShift k a.src).sign = a.src.sign := by
  /- After rotating the time indices, the only wrapped positions read the default row. -/
  have reindex_rot {α : Type} (dflt : α) (f : Fin t → α)
      (hf : ∀ i : Fin t, z.2 < i.val → f i = dflt) (i : Fin t) :
      reindex k dflt f (e i) = f i := by
    by_cases ht : i.val + k < t
    · exact reindex_eq dflt f i (e i) (he i ht)
    have hi : z.2 < i.val := by
      by_contra! h'
      exact ht (h.lt (i := i) h')
    have hl : ¬ k ≤ (e i).val := by
      intro hl
      let j : Fin t := ⟨(e i).val-k,by omega⟩
      have hj : j.val = (e i).val-k := rfl
      have heq : j = i := e.injective (Fin.ext ((he j (by omega)).trans (by omega)))
      have := congrArg Fin.val heq
      omega
    rw [reindex,dif_neg hl,hf i hi]
  have rawEq : (D2.raw R (srcShift k a.src)).card = (D2.raw R a.src).card := by
    rw [raw_image h ha.source ha.supp,card_image_of_injective]
    exact fun _ _ heq => Nat.add_right_cancel heq
  have hr : ∀ i, reindex k (fun _ => (false,none)) (D2.row a.src) (e i) = D2.row a.src i := by
    apply reindex_rot
    obtain ⟨s,hs⟩ := ha.restricted
    intro i hi
    rw [hs,row_restrict,if_neg (by simp [D4.inside,hi.not_ge])]
  have hn : ∀ i, reindex k (false,false) (ends a.src) (e i) = ends a.src i := by
    apply reindex_rot
    obtain ⟨s,hs⟩ := ha.restricted
    intro i hi
    rw [hs]
    simp only [ends,D4.restrictSource,D2.source,read_ends,D4.inside,decide_eq_true_eq]
    rw [if_neg (by omega)]
  have axis (c : Bool) :
      (∑ i, (D2.axisLabels (reindex k (fun _ => (false,none)) (D2.row a.src) i) c).card) =
        ∑ i, (D2.axisLabels (D2.row a.src i) c).card := by
    symm
    exact Fintype.sum_equiv e _ _ (fun i => by rw [hr])
  have neg : D2.negCount (reindex k (false,false) (ends a.src))
        (reindex k (fun _ => (false,none)) (D2.row a.src)) =
      D2.negCount (ends a.src) (D2.row a.src) := by
    unfold D2.negCount
    symm
    exact Fintype.sum_equiv e _ _ (fun i => by rw [hr,hn])
  have decomp : a.src.xdegree = ∑ i, (D2.axisLabels (D2.row a.src i) false).card ∧
      a.src.wdegree = ∑ i, (D2.axisLabels (D2.row a.src i) true).card ∧
      a.src.sign = decide (D2.negCount (ends a.src) (D2.row a.src) % 2 = 1) := by
    obtain ⟨p,f,u,v,c,hs,_⟩ := source_mem ha.source
    have hu : ends (D2.source p f u v c) = u := funext fun i => read_ends _ (v i)
    rw [hs,hu,show D2.row (D2.source p f u v c) = v from funext (D2.row_source p f u v c)]
    exact ⟨rfl,rfl,rfl⟩
  refine ⟨congrArg₂ Prod.mk rawEq (congrArg₂ Prod.mk ?_ ?_),?_⟩
  · exact (axis false).trans decomp.1.symm
  · exact (axis true).trans decomp.2.1.symm
  · rw [decomp.2.2,← neg]
    rfl

theorem translated_span (ha : Fits R z a) (hs : HistShift k a b) :
    Transport.span b = spanShift k z := by
  rw [← ha.extent,Transport.span,Transport.span,hs.work,List.head?_map,List.getLast?_map]
  cases hf : a.work.head? with
  | none => exact (ha.nonempty (List.head?_eq_none_iff.mp hf)).elim
  | some y =>
    cases hl : a.work.getLast? with
    | none => exact (ha.nonempty (List.getLast?_eq_none_iff.mp hl)).elim
    | some u => simp only [spanShift,Option.map_some,Option.getD_some,shI_lo,shI_hi]

theorem translated_terminal (ha : Fits R z a) (hs : HistShift k a b) :
    D4.terminal b = shI k (D4.terminal a) := by
  rw [D4.terminal,D4.terminal,hs.work,List.getLast?_map]
  cases hl : a.work.getLast? with
  | none => exact (ha.nonempty (List.getLast?_eq_none_iff.mp hl)).elim
  | some u => rfl

theorem translated_stretch (hs : HistShift k a b) :
    D4.stretch b = (D4.stretch a).map (shW k) := by
  rw [D4.stretch,D4.stretch,hs.work,← List.map_dropLast,SC.Phi.words,SC.Phi.words,
    List.filterMap_map,List.map_filterMap]
  exact List.filterMap_congr rfl fun v _ => by cases v <;> rfl

theorem translated_added (ha : Fits R z a) (hs : HistShift k a b) :
    D4.added b = D4.added a := by
  rw [D4.added,D4.added,translated_terminal ha hs,hs.blockers]
  cases D4.terminal a with
  | wd => rfl
  | ob lo hi att =>
    have hinj : Function.Injective (fun i : ℕ => i+k) := fun _ _ => Nat.add_right_cancel
    have he : Icc (lo+k) (hi+k) = (Icc lo hi).image (· + k) := by
      ext n
      simp only [mem_Icc,mem_image]
      exact ⟨fun h => ⟨n-k,by omega,by omega⟩,by rintro ⟨i,h,rfl⟩; omega⟩
    simp only [shI,he,← image_sdiff _ _ hinj,card_image_of_injective _ hinj]

theorem translated_term {e : Equiv.Perm (Fin t)} (h : Room g t k z) (he : Rot k e)
    (ha : Fits R z a) (hs : HistShift k a b) :
    D4.termRec R b.src (D4.terminal b) = shR k (D4.termRec R a.src (D4.terminal a)) := by
  rw [translated_terminal ha hs,hs.src]
  have hlo := ha.time
  cases ht : D4.terminal a with
  | wd => rfl
  | ob lo hi att =>
    rw [ht] at hlo
    have de := degree_eq (u := (lo,hi)) h he ha.source ha.supp (le_of_eq hlo)
    change D2.degreeAt R (srcShift k a.src) (lo+k,hi+k) = _ at de
    simp only [D4.termRec,shI,de,D4.wallRec,List.map_map,List.flatMap_map,shR,Function.comp_def]

theorem translated (h : Room g t k z) (ha : Fits R z a) (hs : HistShift k a b) (s : Fin d) :
    D4.skeleton R b s = irecShift k (D4.skeleton R a s) := by
  obtain ⟨e,he⟩ := rotation t k
  have hdeg := totals h he ha
  have ht := translated_term h he ha hs
  have hkind : D4.kind (D4.terminal b) = D4.kind (D4.terminal a) := by
    rw [translated_terminal ha hs]
    cases D4.terminal a with
    | ob => rfl
    | wd v => cases hst : v.st <;> simp [D4.kind,shI,shW_st,hst,shSt,kindOf]
  have hmark : D4.mark (D4.terminal b) = D4.mark (D4.terminal a) + k := by
    rw [translated_terminal ha hs]
    cases D4.terminal a with
    | ob => rfl
    | wd v =>
      simp only [D4.mark,shI,shW_st,shW_s,shSt_cdPiv]
      cases v.st.cdPiv <;> rfl
  have hp : (D4.stretch b).map (fun v => v.st.cdPiv.getD 0) =
      ((D4.stretch a).map fun v => v.st.cdPiv.getD 0).map (· + k) := by
    rw [translated_stretch hs,List.map_map,List.map_map]
    apply List.map_congr_left
    intro v hv
    obtain ⟨i,hi⟩ := ha.cd v hv
    simp only [Function.comp,shW_st,hi,shSt,WSt.cdPiv,Option.getD_some]
  simp only [D4.skeleton,irecShift,hkind,hmark,hp,ht,translated_added ha hs,List.map_nil]
  simp only [translated_stretch hs,hs.src,hdeg.1,hdeg.2,List.map_map,Function.comp_def,
    shW_toRec]

end Shift

section Clock

theorem shift_zero (a : CA2.Replay d t) (R : ℕ) (s : Fin d) :
    irecShift 0 (D4.skeleton R a s) = D4.skeleton R a s := by
  have hz : shR (d := d) 0 = id := funext shR_zero
  simp [irecShift,hz,D4.skeleton]

theorem rebase {l r : ℕ} {σ : Equiv.Perm ℕ} (ha : Fits R z a)
    (hσ : ∀ i ∈ Icc z.1 z.2, σ i + l = i + r) (s : Fin d)
    (he : irecShift l (D4.skeleton R b s) = irecShift r (D4.skeleton R a s)) :
    D4.skeleton R b s = base σ (D4.skeleton R a s) := by
  have rt (u : SC.Phi.Rec d) (hu : Within z u) :
      shR l (recTime σ u) = shR r u := by
    simp only [recTime,shR,List.map_map,hσ _ hu.1,hσ _ hu.2.1]
    congr 1
    exact List.map_congr_left fun y hy =>
      Prod.ext (hσ _ (hu.2.2 _ hy).1) (hσ _ (hu.2.2 _ hy).2)
  have cancel_shift {k : ℕ} {I J : IRec d} (hi : I.rows = []) (hj : J.rows = [])
      (he : irecShift k I = irecShift k J) : I = J := by
    cases I
    cases J
    simp only [irecShift,IRec.mk.injEq] at he
    obtain ⟨hs,hp,ht,hk,hm,hf,_,hd,hu,ha,hsg⟩ := he
    have hinj : Function.Injective (fun i : ℕ => i+k) := fun _ _ => Nat.add_right_cancel
    simp only [IRec.mk.injEq]
    exact ⟨List.map_injective_iff.mpr (shR_inj k) hs,
      List.map_injective_iff.mpr hinj hp,shR_inj k ht,hk,hinj hm,hf,hi.trans hj.symm,
      hd,hu,ha,hsg⟩
  apply cancel_shift (k := l) rfl rfl
  rw [he]
  simp only [base,irecShift,D4.skeleton,List.map_nil,List.map_map,Function.comp_def,
    rt _ ha.term,hσ _ ha.mark]
  congr 1
  · exact List.map_congr_left fun v hv => (rt _ (ha.str v hv)).symm
  · exact List.map_congr_left fun v hv => (hσ _ (ha.piv v hv)).symm

variable {L : Plan d} {p : Par} {x : Instc d} {v w : Word d x.t} {σ : Equiv.Perm ℕ}
    {q : D11.Record L p x} {I : Part d x.t}

theorem margins (P : Pass L p x v w q σ) (hg : 1 ≤ L.block.g) (hI : I ∈ q.parts)
    (hn : σ I.recd.base.first ≠ I.recd.base.first) :
    L.block.g < I.recd.base.first ∧ L.block.g < σ I.recd.base.first ∧
      I.recd.base.last + L.block.g < x.t ∧ σ I.recd.base.last + L.block.g < x.t := by
  have hw := wf4_of_records L p x hg P.record hI
  have hfl : I.recd.base.first ≤ I.recd.base.last := hw.2.2.1
  have ht := hw.last_le hg
  obtain ⟨_,e₁,s₁,_⟩ := P.window hg hI le_rfl (by omega)
  obtain ⟨h₂,e₂,s₂,_⟩ := P.window hg hI (by omega) le_rfl
  have l := Dictionary.left_edge x w v e₁
  have r := Dictionary.right_edge x w v e₂
  have s := (P.window (i := I.recd.base.last) hg hI (by omega) (by omega)).2.2.1
  omega

theorem transfer (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (P : Pass L p x v w q σ) {b : CA2.Replay d x.t}
    (hI : I ∈ q.parts) (hH : Hist σ I b) {z : Deck d x.t}
    (hz : grouped L p x w z) (hb : b ∈ z.2) (s : Fin d) :
    D4.skeleton p.R b s = base σ (D4.skeleton p.R I.hist s) := by
  have ha := fits_placement hd hr hg (placement_of_records L p x P.record) hI
  have hg' : 1 ≤ L.block.g := by omega
  have wf := wf4_of_records L p x hg' P.record hI
  have hfl : I.recd.base.first ≤ I.recd.base.last := wf.2.2.1
  have ht := wf.last_le hg'
  have shift (i) (hi : i ∈ Icc I.recd.base.first I.recd.base.last) :
      σ i + I.recd.base.first = σ I.recd.base.first + i := by
    rw [mem_Icc] at hi
    exact (P.window hg' hI (by omega) (by omega)).2.2.1
  have sl := shift I.recd.base.last (mem_Icc.mpr ⟨hfl,le_rfl⟩)
  rcases hH with ⟨k,he,hs⟩ | ⟨k,he,hs⟩
  · have room : Room L.block.g x.t k (spanOf I) := by
      refine ⟨hfl,ht,hg,?_⟩
      by_cases h0 : k = 0
      · exact .inl h0
      have hm := margins P hg' hI (by omega)
      right
      dsimp [spanOf]
      omega
    apply rebase (l := 0) (r := k) ha _ s
    · rw [shift_zero]
      exact translated room ha hs s
    · intro i hi
      have := shift i hi
      omega
  · have hb' := fits_grouped hd hr hg hz hb
    have hh := (translated_span hb' hs).symm.trans ha.extent
    have hf : (Transport.span b).1 + k = I.recd.base.first := congrArg Prod.fst hh
    have hl : (Transport.span b).2 + k = I.recd.base.last := congrArg Prod.snd hh
    have room : Room L.block.g x.t k (Transport.span b) := by
      refine ⟨by omega,by omega,hg,?_⟩
      by_cases h0 : k = 0
      · exact .inl h0
      have hm := margins P hg' hI (by omega)
      right
      omega
    apply rebase (l := k) (r := 0) ha _ s
    · rw [shift_zero]
      exact (translated room hb' hs s).symm
    · intro i hi
      have := shift i hi
      omega

end Clock
#print axioms fits_block
#print axioms fits_grouped
#print axioms fits_placement
#print axioms totals
#print axioms translated_span
#print axioms translated_terminal
#print axioms translated_stretch
#print axioms translated_added
#print axioms translated_term
#print axioms translated
#print axioms shift_zero
#print axioms rebase
#print axioms margins
#print axioms transfer
end Skel

variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)

theorem skeleton_eq (hx : OK (L₀).K ε p x) {v w : Word d x.t} {σ : Equiv.Perm ℕ}
    {q : D11.Record L₀ p x} (P : Pass L₀ p x v w q σ) {I : Part d x.t}
    {b : CA2.Replay d x.t} (hI : I ∈ q.parts) (hH : Hist σ I b)
    {z : Deck d x.t} (hz : grouped L₀ p x w z) (hb : b ∈ z.2) (s : Fin d) :
    D4.skeleton p.R b s = base σ (D4.skeleton p.R I.hist s) :=
  Skel.transfer hd hx.1 ((show 2 ≤ 6 by decide).trans (le_max_left _ _)) P hI hH hz hb s

#print axioms work_ne
#print axioms skeleton_eq

end CritFPTAS.CA1V2J.P22.K.A1.P2.Transit.Wire
end
