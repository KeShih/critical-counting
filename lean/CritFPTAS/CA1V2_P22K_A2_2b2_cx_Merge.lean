import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P22K_A2_2_Split
import CritFPTAS.CA1V2_P22K_T
import CritFPTAS.CA1V2_P22_Components
import CritFPTAS.CA1V2_P16_alt_agy_W2Split

/-!
# Joining two placements for P22K A2.2c

The remaining history obligation `WallJoin` only involves D2–D4, before
decoration. We use the grouped split of P16 whenever one side is free.
Each pair of ordered block lists has its own injection of replay indices.
The two block lists are recovered on the output side by restricting its
layout. No equality of the external frontier tapes is assumed.

Sources: words.md:136–142, packets.md:46, CA1V2_P16_alt_agy_W2Split.lean:569–654,816–905.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P22.K.A22.Back
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words P21 P16 P16.altAgy.W2
open P21.Occurrence P21.Slice P21.Path P21.Transport
open private P16.altAgy.W2.groupedMergeEquiv from CritFPTAS.CA1V2_P16_alt_agy_W2Split
open private P22.K.m_pos from CritFPTAS.CA1V2_P22K_T
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

variable {d m t : ℕ} (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)

abbrev Pl := {z // z ∈ Occurrence.placed L p x w}
abbrev Gp := Slice.Grouped L p x (permanents x.P w)
abbrev runAt := Path.replayAt L p x (permanents x.P w)

def Carries (bs : List (D4.Block d)) (i j : Path.Index d x.t) : Prop :=
  ∀ B ∈ bs, changeTape (runAt L p x w j)
    (D4.restrictTo L.block.g p.R (runAt L p x w i) B) =
    D4.restrictTo L.block.g p.R (runAt L p x w j) B

def Join (bs cs : List (D4.Block d)) : Prop :=
  ∃ f : Gp L p x w bs × Gp L p x w cs → Gp L p x w (mergeBlocks bs cs),
    Function.Injective f ∧ ∀ z, Carries L p x w bs z.1.val (f z).val ∧
      Carries L p x w cs z.2.val (f z).val

def Separated (bs cs : List (D4.Block d)) : Prop :=
  (mergeBlocks bs cs).Pairwise (fun a b => a.span.2 + L.block.g < b.span.1) ∧
  (∀ B ∈ mergeBlocks bs cs, B.span.1 ≤ B.span.2) ∧ (∀ B ∈ bs, B ∉ cs)

def ClearFree (bs : List (D4.Block d)) : Prop :=
  ∀ B ∈ bs, D4.kind B.terminal ≠ .wall →
    ∀ n ∈ permanents x.P w, n + L.block.g < B.span.1 ∨ B.span.2 + L.block.g < n

def HasWall (bs : List (D4.Block d)) : Prop :=
  ∃ B ∈ bs, D4.kind B.terminal = .wall

/-- The two-wall case of the history splice (words.md:142). -/
def WallJoin : Prop :=
  ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d),
    OK (plan hd Q ε h).K ε p x → ∀ w : Word d x.t, x.P.live w →
    ∀ bs cs : List (D4.Block d), Separated (plan hd Q ε h) bs cs →
    ClearFree (plan hd Q ε h) x w bs → ClearFree (plan hd Q ε h) x w cs →
    HasWall bs → HasWall cs → Join (plan hd Q ε h) p x w bs cs

def Joins : Prop :=
  ∀ bs cs : List (D4.Block d), Separated L bs cs →
    ClearFree L x w bs → ClearFree L x w cs → Join L p x w bs cs

variable {L p x w}

private theorem merge_flip {bs cs : List (D4.Block d)} (hs : Separated L bs cs) :
    mergeBlocks cs bs = mergeBlocks bs cs := by
  classical
  let sel := fun B => decide (B ∈ bs)
  have h := mergeBlocks_filter sel bs cs
    (fun B hB => decide_eq_true hB) (fun B hB => decide_eq_false (fun hb => hs.2.2 B hb hB))
  exact by
    have he := mergeBlocks_eq_of_pairwise L.block.g (mergeBlocks bs cs) (fun B => !sel B) hs.1 hs.2.1
    simp only [Bool.not_not, h.1, h.2] at he
    exact he

private theorem flip_join {bs cs : List (D4.Block d)} (hs : Separated L bs cs)
    (hj : Join L p x w cs bs) : Join L p x w bs cs := by
  unfold Join at hj
  rw [merge_flip hs] at hj
  obtain ⟨f, hf, hm⟩ := hj
  exact ⟨fun z => f z.swap, hf.comp (Equiv.prodComm _ _).injective,
    fun z => (hm z.swap).symm⟩

section Free
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par)
  (x : Instc d) (w : Word d x.t)
local notation "L₀" => plan hd Q ε h

theorem join_free (hx : OK (L₀).K ε p x) (hw : x.P.live w)
    {bs cs : List (D4.Block d)} (hs : Separated L₀ bs cs) (hc : ClearFree L₀ x w cs)
    (hn : ¬ HasWall cs) : Join L₀ p x w bs cs := by
  have hf (B) (hB : B ∈ cs) : D4.kind B.terminal ≠ .wall := fun he => hn ⟨B,hB,he⟩
  let e := P16.altAgy.W2.groupedMergeEquiv hd Q ε h p x w hx hw (fun _ => ⟨0,P22.K.m_pos Q⟩)
    bs cs hs.1 hs.2.2 (fun B hB => ⟨hf B hB,hc B hB (hf B hB)⟩)
  refine ⟨e.val.symm, e.val.symm.injective, fun z => ?_⟩
  have he := e.property (e.val.symm z)
  rw [e.val.apply_symm_apply] at he
  exact ⟨fun B hb => (he.1 B hb).2.1, fun B hb => (he.2 B hb).2.1⟩

theorem joins_of_wall (hwj : WallJoin) (hx : OK (L₀).K ε p x) (hw : x.P.live w) :
    Joins L₀ p x w := by
  intro bs cs hs hb hc
  by_cases hcs : HasWall cs
  · by_cases hbs : HasWall bs
    · exact hwj hd Q ε h p x hx w hw bs cs hs hb hc hbs hcs
    · apply flip_join hs
      apply join_free hd Q ε h p x w hx hw _ hb hbs
      exact ⟨by rw [merge_flip hs]; exact hs.1, by rw [merge_flip hs]; exact hs.2.1,
        fun B hB hB' => hs.2.2 B hB' hB⟩
  exact join_free hd Q ε h p x w hx hw hs hc hcs

end Free

open private P16.altAgy.W2.mem_product_forall P16.altAgy.W2.block_bounds_of_group
  from CritFPTAS.CA1V2_P16_alt_agy_W2Decor

/-- Recover the extra site inserted by `Fibre.sites` from the block geometry.
Adapted from CA1V2_P16_alt_agy_W2Decor.lean:697–747. -/
private theorem term_span (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    {idx : Path.Index d x.t} {c : List (Part d x.t)}
    (hpl : (idx,c) ∈ Occurrence.placed L p x w) {I : Part d x.t} (hI : I ∈ c) :
    I.recd.base.first ≤ I.recd.base.term.s ∧ I.recd.base.term.s ≤ I.recd.base.last := by
  obtain ⟨⟨hidx, hsp⟩, hcomp⟩ := (P21.Occurrence.placed_mem L p x w).mp hpl
  have hne : c ≠ [] := fun he => by simp [he] at hI
  obtain ⟨hc, _⟩ := hcomp.resolve_left hne
  let P := permanents x.P w
  let a := P21.Path.replayAt L p x P idx
  obtain ⟨bs, hbs, hlay⟩ := P21.Occurrence.layout_of_split (P3.perm_bound x w) hidx hsp
  have hImem : I.hist ∈ bs.map (D4.restrictTo L.block.g p.R a) := by
    rw [← hlay]; exact List.mem_map_of_mem hI
  obtain ⟨B, hB, hBI⟩ := List.mem_map.mp hImem
  obtain ⟨hfirst, hlast, _, _, _, _⟩ := P21.Extraction.shape hc hI hBI.symm
  have ha_mem : a ∈ P3.layer L p x w (rounds L p x P) := P21.Slice.final_mem hidx
  have ha_inv := (P3.layer_valid p x L w hr hg ha_mem).1
  obtain ⟨_, _, hterm⟩ := P16.altAgy.W2.block_bounds_of_group a a.work []
    (P3.separated ha_inv.gap ha_inv.lohi) ha_inv.lohi
    (fun u hu => (ha_inv.pos u hu).2) (by simp) (by simp) (by simp) hbs B hB
  have hterm_s : I.recd.base.term.s = B.terminal.lo := by
    obtain ⟨fs, hfs, h1⟩ := List.mem_flatMap.mp hc
    obtain ⟨wired, hwire, h2⟩ := List.mem_filterMap.mp h1
    dsimp only at h2
    split at h2
    · cases h2
      obtain ⟨G, hG, rfl⟩ := List.mem_map.mp hI
      obtain ⟨F, hF, hGF⟩ := P16.altAgy.W2.mem_product_forall hwire G hG
      obtain ⟨h', _, hFh⟩ := P16.altAgy.W2.mem_product_forall hfs F hF
      obtain ⟨qs, _, hGeq⟩ := List.mem_map.mp hGF
      obtain ⟨slot, _, hF1⟩ := List.mem_flatMap.mp hFh
      obtain ⟨front, _, hF2⟩ := List.mem_flatMap.mp hF1
      obtain ⟨back, _, hFeq⟩ := List.mem_map.mp hF2
      have hheq : h' = D4.restrictTo L.block.g p.R a B := by
        have : (D4.emit L x w (D4.matrix wired) G).hist = h' := by
          show G.hist = h'; rw [← hGeq, ← hFeq]
        exact this.symm.trans hBI.symm
      have ht_eq : D4.terminal h' = B.terminal := by
        rw [hheq]; simp [D4.terminal, D4.restrictTo, D4.Block.work]
      show G.recd.base.term.s = B.terminal.lo
      rw [← hGeq, ← hFeq]
      change (D4.termRec p.R h'.src (D4.terminal h')).s = B.terminal.lo
      rw [ht_eq]
      cases B.terminal <;> rfl
    · simp at h2
  rw [hfirst, hlast, hterm_s]
  exact hterm

theorem site_mem (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (z : Pl L p x w) {I : Part d x.t} (hi : I ∈ z.val.2)
    {k : Fin (x.t+1)} (hk : k ∈ Fibre.sites L I) :
    D6.vertex x w k.val ∈ Components.partSites L p x w I := by
  have hcomp := ((Occurrence.placed_mem L p x w).mp z.property).2
  have hv := ((hcomp.resolve_left (List.ne_nil_of_mem hi)).2.1 I hi).1
  have hs : k.val ∈ I.recd.base.supp L.block.toV1 := by
    rcases mem_insert.mp hk with rfl | hk
    · obtain ⟨ha,hb⟩ := term_span hr hg z.property hi
      have hg1 : 1 ≤ L.block.g := by omega
      have ht := hv.last_le hg1
      exact mem_union_left _ (mem_union_left _
        (mem_pad_of_Icc hg1 (le_min (ha.trans (hb.trans ht)) ha) ((min_le_right ..).trans hb)))
    exact (mem_filter.mp hk).2
  have hraw : k.val ∈ D11.raw L x I :=
    mem_union_right _ (mem_inter.mpr ⟨mem_union_left _ hs, mem_range.mpr k.isLt⟩)
  exact mem_union_left _ (mem_union_right _ (mem_union_left _ (mem_image_of_mem _ hraw)))

private theorem sep_of_placed (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    {bs cs : List (D4.Block d)} (i : Gp L p x w bs) (j : Gp L p x w cs)
    {u v : List (Part d x.t)} (hu : Layout L p (runAt L p x w i.val) bs u)
    (hv : Layout L p (runAt L p x w j.val) cs v)
    (hu' : compatible L p x w u) (hv' : compatible L p x w v)
    (hdj : Disjoint (Fibre.footprint L u) (Fibre.footprint L v)) :
    Separated L bs cs := by
  have ⟨huo,huo'⟩ := pairwise_of_grouped hd L p x hr hg w i
  have ⟨hvo,hvo'⟩ := pairwise_of_grouped hd L p x hr hg w j
  have hg1 : 1 ≤ L.block.g := by omega
  have hsep : ∀ a ∈ bs, ∀ b ∈ cs, a.span.2 + L.block.g < b.span.1 ∨
      b.span.2 + L.block.g < a.span.1 := by
    intro a ha b hb
    obtain ⟨I,hI,hf,hl,_⟩ := forall2_mem_right (forall2_shape_of_layout hu hu') ha
    obtain ⟨J,hJ,hf',hl',_⟩ := forall2_mem_right (forall2_shape_of_layout hv hv') hb
    have hp := pad_disjoint_of_sites hg1
      (((hu'.resolve_left (List.ne_nil_of_mem hI)).2.1 I hI).1)
      (((hv'.resolve_left (List.ne_nil_of_mem hJ)).2.1 J hJ).1)
      (sites_disjoint_of_footprint hdj hI hJ)
    change Disjoint (padIv L.block.g _ _) (padIv L.block.g _ _) at hp
    rw [hf,hl,hf',hl'] at hp
    have ho := huo' a ha
    have ho' := hvo' b hb
    by_cases h : 1 ≤ b.span.1
    · exact gap_of_pad_disjoint hg1 ho ho' h hp
    by_cases h' : 1 ≤ a.span.1
    · exact (gap_of_pad_disjoint hg1 ho' ho h' hp.symm).symm
    exact (disjoint_left.mp hp (mem_pad_of_Icc hg1 (show a.span.1 ≤ 0 by omega) (Nat.zero_le _))
      (mem_pad_of_Icc hg1 (by omega) (Nat.zero_le _))).elim
  refine ⟨mergeBlocks_pairwise _ bs cs huo hvo huo' hvo' hsep, fun B hB =>
    ((mergeBlocks_mem_iff bs cs B).mp hB).elim (huo' B) (hvo' B), ?_⟩
  intro a ha ha'
  have ho := huo' a ha
  rcases hsep a ha a ha' with h|h <;> omega

private theorem clear_placed {bs : List (D4.Block d)} (hg : 2 ≤ L.block.g)
    {a : CA2.Replay d x.t} {u : List (Part d x.t)}
    (hu : Layout L p a bs u) (hu' : compatible L p x w u) : ClearFree L x w bs := by
  intro B hB hn
  obtain ⟨I,hI,hf,hl,hk,_⟩ := forall2_mem_right (forall2_shape_of_layout hu hu') hB
  have ⟨hwf,hob⟩ := (hu'.resolve_left (List.ne_nil_of_mem hI)).2.1 _ hI
  exact clear_of_ne_wall hg hf hl (fun h => hn (hk.symm.trans h)) hwf hob


/-- Erase only the external step data for comparing supports and costs.
The replay index is kept separately throughout. -/
def plain (I : Part d t) : Part d t :=
  {I with hist := {I.hist with steps := []}}

theorem plain_part (a : CA2.Replay d t) (I : Part d t) : plain (part a I) = plain I := rfl

theorem plain_sites (I : Part d x.t) :
    Components.partSites L p x w (plain I) = Components.partSites L p x w I := rfl

def Inside (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)
    (M : Finset x.V) (z : Pl L p x w) : Prop :=
  ∀ I ∈ z.val.2, Components.partSites L p x w I ⊆ M

def Outside (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)
    (M : Finset x.V) (z : Pl L p x w) : Prop :=
  ∀ I ∈ z.val.2, Disjoint M (Components.partSites L p x w I)

private theorem getLayout (z : Pl L p x w) :
    ∃ bs : List (D4.Block d), ∃ g : Gp L p x w bs, g.val = z.val.1 ∧
      Layout L p (runAt L p x w z.val.1) bs z.val.2 := by
  obtain ⟨⟨hi,hsp⟩,_⟩ := (Occurrence.placed_mem L p x w).mp z.property
  obtain ⟨bs,hbs,hl⟩ := layout_of_split (P3.perm_bound x w) hi hsp
  exact ⟨bs,⟨z.val.1,hi,hbs⟩,rfl,hl⟩

private theorem layout_update {a b : CA2.Replay d t} {bs : List (D4.Block d)}
    {u : List (Part d t)} (hl : Layout L p a bs u)
    (he : ∀ B ∈ bs, changeTape b (D4.restrictTo L.block.g p.R a B) =
      D4.restrictTo L.block.g p.R b B) : Layout L p b bs (u.map (part b)) := by
  have h := congrArg (List.map (changeTape b)) hl
  rw [List.map_map,List.map_map] at h
  unfold Layout
  rw [List.map_map]
  exact h.trans (List.map_congr_left he)

private theorem recover_side {z z' : Pl L p x w} {a : CA2.Replay d x.t}
    {bs cs : List (D4.Block d)}
    (hl : Layout L p (runAt L p x w z.val.1) bs z.val.2)
    (hl' : Layout L p (runAt L p x w z'.val.1) cs z'.val.2)
    (e : z.val.1 = z'.val.1) (eq : z.val.2.map (part a) = z'.val.2.map (part a)) :
    z = z' := by
  have h := congrArg (List.map (part (runAt L p x w z.val.1))) eq
  simp only [List.map_map,Function.comp_def,twice_part] at h
  rw [map_part_eq_self hl,e,map_part_eq_self hl'] at h
  exact Subtype.ext (Prod.ext e h)

private theorem make_placement (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    {bs cs : List (D4.Block d)} (z y : Pl L p x w)
    (hl : Layout L p (runAt L p x w z.val.1) bs z.val.2)
    (hk : Layout L p (runAt L p x w y.val.1) cs y.val.2)
    (g : Gp L p x w (mergeBlocks bs cs))
    (h1 : Carries L p x w bs z.val.1 g.val)
    (h2 : Carries L p x w cs y.val.1 g.val)
    (sel : Part d x.t → Bool) (hs : ∀ a I, sel (part a I) = sel I)
    (hz : ∀ I ∈ z.val.2, sel I = true) (hy : ∀ I ∈ y.val.2, sel I = false)
    (hdj : Disjoint (Fibre.footprint L z.val.2) (Fibre.footprint L y.val.2)) :
    let a := runAt L p x w g.val
    let c := (mergeParts z.val.2 y.val.2).map (part a)
    (g.val,c) ∈ Occurrence.placed L p x w ∧
    Layout L p a bs (c.filter sel) ∧ Layout L p a cs (c.filter fun I => !sel I) ∧
    c.filter sel = z.val.2.map (part a) ∧
    c.filter (fun I => !sel I) = y.val.2.map (part a) := by
  let a := runAt L p x w g.val
  let c := (mergeParts z.val.2 y.val.2).map (part a)
  have hcz := ((Occurrence.placed_mem L p x w).mp z.property).2
  have hcy := ((Occurrence.placed_mem L p x w).mp y.property).2
  have he : c = mergeParts (z.val.2.map (part a)) (y.val.2.map (part a)) :=
    (mergeParts_map_part a _ _).symm
  have lc : Layout L p a (mergeBlocks bs cs) c := by
    rw [he]
    exact mergeParts_map_hist _ _ _ _
      (forall2_shape_map_part (forall2_shape_of_layout hl hcz) h1)
      (forall2_shape_map_part (forall2_shape_of_layout hk hcy) h2)
  have fl : c.filter sel = z.val.2.map (part a) ∧
      c.filter (fun I => !sel I) = y.val.2.map (part a) := by
    rw [he]
    apply mergeParts_filter
    · intro J hJ
      obtain ⟨I,hI,rfl⟩ := List.mem_map.mp hJ
      rw [hs,hz I hI]
    · intro J hJ
      obtain ⟨I,hI,rfl⟩ := List.mem_map.mp hJ
      rw [hs,hy I hI]
  refine ⟨?_,fl.1.symm ▸ layout_update hl h1,fl.2.symm ▸ layout_update hk h2,fl⟩
  have hIp : ∀ I ∈ c, InPad L I := by
    intro I hI
    obtain ⟨J,hJ,rfl⟩ := List.mem_map.mp hI
    have hp : InPad L J := by
      rcases List.mem_append.mp ((mergeParts_perm _ _).subset hJ) with h|h
      · exact inPad_of_placed hr hg z.property h
      · exact inPad_of_placed hr hg y.property h
    exact ⟨hp.marks_sub,hp.pos_sub,hp.rid_div,hp.words_sub⟩
  have hc : compatible L p x w c := by
    have hd' : Disjoint (Fibre.footprint L (c.filter sel))
        (Fibre.footprint L (c.filter fun I => !sel I)) := by
      rw [fl.1,fl.2,footprint_map_part,footprint_map_part]
      exact hdj
    rw [compatible_split_iff (by omega : 1 ≤ L.block.g) c sel hd' hIp,fl.1,fl.2]
    exact ⟨compatible_map L p x w a hcz,compatible_map L p x w a hcy⟩
  exact (Occurrence.placed_mem L p x w).mpr
    ⟨⟨g.property.1,split_of_compatible hd hr hg g lc hc⟩,hc⟩


/-- A single choice of joins over *all* eligible block pairs permits
recovery after the two block lists are inferred from the output. -/
private theorem join_indices (hj : Joins L p x w) :
    ∃ f : ∀ bs cs, Separated L bs cs → ClearFree L x w bs → ClearFree L x w cs →
        Gp L p x w bs × Gp L p x w cs → Gp L p x w (mergeBlocks bs cs),
      (∀ bs cs hs hb hc z, Carries L p x w bs z.1.val (f bs cs hs hb hc z).val ∧
        Carries L p x w cs z.2.val (f bs cs hs hb hc z).val) ∧
      ∀ bs cs hs hb hc z bs' cs' hs' hb' hc' z',
        bs = bs' → cs = cs' →
        (f bs cs hs hb hc z).val = (f bs' cs' hs' hb' hc' z').val →
          z.1.val = z'.1.val ∧ z.2.val = z'.2.val := by
  unfold Joins Join at hj
  choose f hi he using hj
  refine ⟨f,he,?_⟩
  rintro bs cs hs hb hc z _ _ hs' hb' hc' z' rfl rfl heq
  have hzz := hi bs cs hs hb hc (Subtype.ext heq)
  rw [hzz]
  exact ⟨rfl,rfl⟩

/-- Merge pairs separated by a fixed physical region, retaining every
list position. The input parameter type can itself be a family of records. -/
theorem binary (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (hj : Joins L p x w) {α : Type} (M : Finset x.V) (u v : α → Pl L p x w)
    (hu : ∀ i, Inside L p x w M (u i)) (hv : ∀ i, Outside L p x w M (v i)) :
    ∃ r : α → Pl L p x w,
      (∀ i, ((r i).val.2.map plain).Perm (((u i).val.2 ++ (v i).val.2).map plain)) ∧
      ∀ i j, r i = r j → u i = u j ∧ v i = v j := by
  classical
  obtain ⟨f,hf,hrev⟩ := join_indices hj
  let sel (I : Part d x.t) := decide (Components.partSites L p x w I ⊆ M)
  have hs (a : CA2.Replay d x.t) (I) : sel (part a I) = sel I := rfl
  have hs1 (i) (I) (hi : I ∈ (u i).val.2) : sel I = true := decide_eq_true (hu i I hi)
  have hs2 (i) (I) (hi : I ∈ (v i).val.2) : sel I = false := by
    obtain ⟨k,hk⟩ := sites_nonempty L I
    have hm := site_mem hr hg (v i) hi hk
    exact decide_eq_false (fun h => disjoint_left.mp (hv i I hi) (h hm) hm)
  have hdj (i) : Disjoint (Fibre.footprint L (u i).val.2) (Fibre.footprint L (v i).val.2) := by
    refine disjoint_left.mpr fun k hk hk' => ?_
    obtain ⟨I,hI,hi⟩ := (mem_footprint_iff _ _ _).mp hk
    obtain ⟨J,hJ,hj⟩ := (mem_footprint_iff _ _ _).mp hk'
    exact disjoint_left.mp (hv i J hJ) (hu i I hI (site_mem hr hg (u i) hI hi))
      (site_mem hr hg (v i) hJ hj)
  choose bs gs his hbs using fun i => getLayout (u i)
  choose cs js hjs hcs using fun i => getLayout (v i)
  have huc (i) := ((Occurrence.placed_mem L p x w).mp (u i).property).2
  have hvc (i) := ((Occurrence.placed_mem L p x w).mp (v i).property).2
  have hsep (i) : Separated L (bs i) (cs i) :=
    sep_of_placed hd hr hg (gs i) (js i) (by rw [his]; exact hbs i)
      (by rw [hjs]; exact hcs i) (huc i) (hvc i) (hdj i)
  have hbf (i) := clear_placed hg (hbs i) (huc i)
  have hcf (i) := clear_placed hg (hcs i) (hvc i)
  let g (i) := f (bs i) (cs i) (hsep i) (hbf i) (hcf i) (gs i,js i)
  let a (i) := runAt L p x w (g i).val
  have hh (i) : Carries L p x w (bs i) (u i).val.1 (g i).val ∧
      Carries L p x w (cs i) (v i).val.1 (g i).val := by
    rw [← his i,← hjs i]
    exact hf _ _ _ _ _ _
  have hpl (i) := make_placement hd hr hg (u i) (v i) (hbs i) (hcs i) (g i)
    (hh i).1 (hh i).2 sel hs (hs1 i) (hs2 i) (hdj i)
  let r (i) : Pl L p x w :=
    ⟨((g i).val,(mergeParts (u i).val.2 (v i).val.2).map (part (a i))), (hpl i).1⟩
  refine ⟨r, fun i => ?_, fun i j e => ?_⟩
  · change (((mergeParts _ _).map (part (a i))).map plain).Perm _
    rw [List.map_map]
    exact (mergeParts_perm _ _).map plain
  · have el (i) : Layout L p (runAt L p x w (r i).val.1) (bs i) ((r i).val.2.filter sel) :=
      (hpl i).2.1
    have er (i) : Layout L p (runAt L p x w (r i).val.1) (cs i)
        ((r i).val.2.filter fun I => !sel I) := (hpl i).2.2.1
    have eb : bs i = bs j := layout_unique (el i) (by rw [e]; exact el j)
    have ec : cs i = cs j := layout_unique (er i) (by rw [e]; exact er j)
    have eg : (g i).val = (g j).val := congrArg (fun z => z.val.1) e
    have ⟨ei,ej⟩ := hrev _ _ (hsep i) (hbf i) (hcf i) (gs i,js i)
      _ _ (hsep j) (hbf j) (hcf j) (gs j,js j) eb ec eg
    have ea : a i = a j := congrArg (runAt L p x w) eg
    have ef (i) : (r i).val.2.filter sel = (u i).val.2.map (part (a i)) :=
      (hpl i).2.2.2.1
    have ef' (i) : (r i).val.2.filter (fun I => !sel I) = (v i).val.2.map (part (a i)) :=
      (hpl i).2.2.2.2
    exact ⟨recover_side (a := a i) (hbs i) (hbs j) ((his i).symm.trans (ei.trans (his j)))
        (by rw [← ef,e,ef,ea]),
      recover_side (a := a i) (hcs i) (hcs j) ((hjs i).symm.trans (ej.trans (hjs j)))
        (by rw [← ef',e,ef',ea])⟩

end CritFPTAS.CA1V2J.P22.K.A22.Back
end
