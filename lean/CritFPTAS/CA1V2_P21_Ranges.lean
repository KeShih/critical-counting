import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P21_Union
import CritFPTAS.CA1V2_P7_Address
import CritFPTAS.RD4V4N_valid_union

/-!
# P21. Disjoint numerical names have disjoint incidences

Decode the pivot from the identifier on each wired row. A stop is
issued by its stretch word and a terminal row by the terminal word.
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P21.Extraction
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words D4
open CritFPTAS.CA1V2J.P21.Path Slice
open private P4.grouped_slices P4.accounts P4.Slices.sep P4.Slices.ord P4.Slices.free
  P4.Closed P4.piece_gap P4.Gap P4.Account P4.piece_bounds from CritFPTAS.CA1V2_P4
open private P5.terminal_local P5.in_product from CritFPTAS.CA1V2_P5
open private P7.terms_pos P7.slot_info P7.side_info P7.arrows_keep P7.row_project
  from CritFPTAS.CA1V2_P7_Address
open private RD4V4.words_subset_marks from CritFPTAS.RD4V4N_valid_union

set_option maxHeartbeats 400000
set_option maxRecDepth 4096

variable {d t g : ℕ} {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
  {I : Part d x.t} {c : List (Part d x.t)} {n : Name L p x}
  {B : Block d} {bs : List (Block d)} {a : Replay d x.t}

structure Regular (g : ℕ) (B : Block d) : Prop where
  sep : B.work.Pairwise (fun u v => u.hi + g < v.lo)
  ord : ∀ y ∈ B.work, y.lo ≤ y.hi
  word : ∀ v, .wd v ∈ B.work → v.StPos
  cd : ∀ v ∈ B.stretch, ∃ i, v.st = .CD i

private theorem regular (hg : 2 ≤ g) (ha : SC.Phi.Inv g a.work)
    (ht : ∀ y ∈ a.work, y.hi ≤ x.t) (hc : P4.Account p.R a)
    (hb : bs ∈ group g a a.work []) : ∀ B ∈ bs, Regular g B := by
  obtain ⟨hs,hcl⟩ := P4.grouped_slices (by omega : 1 ≤ g) ha ht hc
    (ws := []) (xs := a.work) (by simp) (by simp)
    (P3.separated ha.gap ha.lohi) hb
  intro B hB
  have hsub : B.work ⊆ bs.flatMap Block.work := fun _ h => List.mem_flatMap.mpr ⟨B,hB,h⟩
  refine ⟨P4.piece_gap (P4.Slices.sep hs) hB,fun _ h => P4.Slices.ord hs _ (hsub h),
    fun u hu => ?_,(hcl B hB).1⟩
  have h : Item.wd u ∈ a.work := P4.Slices.free hs u (hsub hu)
  exact (ha.pos u (mem_words h)).2

theorem placed_regular (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (i : Grouped L p x (permanents x.P w) bs) : ∀ B ∈ bs, Regular L.block.g B := by
  let P := permanents x.P w
  have ha : replayAt L p x P i.val ∈ P3.layer L p x w (rounds L p x P) :=
    final_mem i.property.1
  exact regular (x := x) (p := p) hg (P3.layer_valid p x L w hr hg ha).1
    (Gap.bounded hr hg ha) (P4.accounts hd p x L w hr hg ha) i.property.2

theorem single_regular (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (hk : D4.kind B.terminal ≠ .wall) (i : Grouped L p x ∅ [B]) : Regular L.block.g B := by
  have ha : replayAt L p x ∅ i.val ∈ P23.sentinel L p x (rounds L p x ∅) :=
    final_mem i.property.1
  obtain ⟨z,hz⟩ := recover_single hd hr hg i.property.1 hk i.property.2
  have he := z.val.property.2.1
  rw [hz] at he
  have hv := (P23.sentinel_valid L p x hr hg ha).1
  have hgap := P3.separated hv.gap hv.lohi
  rw [he] at hgap
  have hsub : B.work ⊆ (replayAt L p x ∅ i.val).work := by
    rw [he]
    intro y hy
    simp [hy]
  obtain ⟨v,hv'⟩ : ∃ v, B.terminal = .wd v := by
    cases h : B.terminal with
    | ob => exact (hk (by rw [h]; rfl)).elim
    | wd v => exact ⟨_,rfl⟩
  have hc := (P23.single_free hd L p x hr hg ha i.property.2 hv').2.1
  refine ⟨(List.pairwise_append.mp (List.pairwise_append.mp hgap).1).2.1,
    fun _ h => hv.lohi _ (hsub h),fun u hu => (hv.pos _ (mem_words (hsub hu))).2,?_⟩
  intro u hu
  have h := hc u hu
  cases e : u.st <;> simp [e,WSt.cdPiv] at h ⊢

def pivot (v : WWord d) := v.st.cdPiv.getD 0

theorem Regular.piv (hb : Regular g B) {v : WWord d} (hv : v ∈ B.stretch) :
    v.s ≤ pivot v ∧ pivot v ≤ v.e := by
  obtain ⟨i,hi⟩ := hb.cd _ hv
  have h := hb.word v (by simp [Block.work,hv])
  simpa [WWord.StPos,pivot,hi,WSt.cdPiv] using h

theorem Regular.term (hb : Regular g B) :
    B.terminal.lo ≤ D4.mark B.terminal ∧ D4.mark B.terminal ≤ B.terminal.hi := by
  have ho := hb.ord B.terminal (by simp [Block.work])
  cases he : B.terminal with
  | ob => rw [he] at ho; exact ⟨le_rfl,ho⟩
  | wd v =>
    have hp := hb.word v (by simp [Block.work,he])
    rw [he] at ho
    change v.s ≤ v.e at ho
    cases hv : v.st <;> simp [WWord.StPos,hv,WSt.cdPiv,D4.mark,Item.lo,Item.hi,ho] at hp ⊢
    exact hp

theorem Regular.bounds (hb : Regular g B) (y) (hy : y ∈ B.work) :
    B.span.1 ≤ y.lo ∧ y.hi ≤ B.span.2 :=
  P4.piece_bounds (g := g) hb.sep hb.ord hy

theorem stretch_eq (g R : ℕ) (a : Replay d t) (b : Block d) :
    stretch (restrictTo g R a b) = b.stretch := by
  change SC.Phi.words (b.stretch.map Item.wd ++ [b.terminal]).dropLast = _
  rw [List.dropLast_concat]
  simp [SC.Phi.words,List.filterMap_map]

theorem rid_pos {q : Inc d} (hq : P7.Labelled q) : q.2.rid / (d+5) = q.1.pos := by
  have hu : P7.roleField q < d+5 := by
    unfold P7.roleField
    cases h : q.2.nm with
    | none => simp
    | some r => cases h' : r.role <;> simp [roleNo,h']
  rw [hq,Nat.add_comm,Nat.add_mul_div_right _ _ (by omega),Nat.div_eq_of_lt hu,zero_add]

private theorem terminal_range {h : Replay d x.t} (ha : ∀ v, terminal h = .wd v → v.StPos)
    {s : Fin d} {l : List (Inc d)} (hl : l ∈ terminalRows L x w h s)
    {q : Inc d} (hq : q ∈ l) : P7.Labelled q ∧ (terminal h).lo ≤ q.1.pos ∧
      q.1.pos ≤ (terminal h).hi := by
  unfold terminalRows at hl
  split at hl
  · simp at hl; simp [hl] at hq
  · rename_i u hu
    have hp := ha u hu
    rw [hu]
    have hs {r : Inc d} {R : Role} {b : Side d} (hc : r ∈ sideMenu L x w h u R b)
        (hb : u.s ≤ b.piv) (he : b.piv ≤ u.e) :
        P7.Labelled r ∧ u.s ≤ r.1.pos ∧ r.1.pos ≤ u.e := by
      obtain ⟨hr,heq,_⟩ := P7.side_info L x w _ _ _ _ _ hc
      exact ⟨hr,heq.symm ▸ hb,heq.symm ▸ he⟩
    split at hl
    · rename_i i hst
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hl
      cases List.mem_singleton.mp hq
      obtain ⟨hr,_,heq⟩ := P7.slot_info L x w _ _ _ _ _ hb
      simp only [WWord.StPos,hst] at hp
      rw [heq]; exact ⟨hr,hp⟩
    · rename_i b hst
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hl
      cases List.mem_singleton.mp hq
      simp only [WWord.StPos,hst] at hp
      exact hs hz hp.1 hp.2
    · rename_i b b' hst
      obtain ⟨r,hr,hm⟩ := List.mem_flatMap.mp hl
      obtain ⟨z,hz,he⟩ := List.mem_filterMap.mp hm
      split at he
      · cases he
        simp only [WWord.StPos,hst] at hp
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
        rcases hq with rfl|rfl
        · exact hs hr hp.2.1 hp.2.2.1
        · exact hs hz hp.2.2.2.1 hp.2.2.2.2
      · contradiction
    · contradiction


theorem Regular.marks (hb : Regular g B) :
    insert (D4.mark B.terminal) (B.stretch.map pivot).toFinset ⊆ Icc B.span.1 B.span.2 := by
  intro i hi
  apply mem_Icc.mpr
  rcases mem_insert.mp hi with rfl|hi
  · obtain ⟨hl,hr⟩ := hb.bounds B.terminal (by simp [Block.work])
    exact ⟨hl.trans hb.term.1,hb.term.2.trans hr⟩
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hi)
  obtain ⟨hl,hr⟩ := hb.bounds (.wd v) (by simp [Block.work,hv])
  exact ⟨hl.trans (hb.piv hv).1,(hb.piv hv).2.trans hr⟩

private theorem frame_range (hb : Regular L.block.g B) {F : Frame d x.t}
    (hF : F ∈ frames L p x w (restrictTo L.block.g p.R a B)) :
    F.recd.base.marks ⊆ Icc B.span.1 B.span.2 ∧
    ∀ r ∈ D4.rows F.recd, r.2.rid / (d+5) ∈ Icc B.span.1 B.span.2 := by
  let h := restrictTo L.block.g p.R a B
  obtain ⟨s,_,hs⟩ := List.mem_flatMap.mp hF
  obtain ⟨front,hfront,hf⟩ := List.mem_flatMap.mp hs
  obtain ⟨back,hback,rfl⟩ := List.mem_map.mp hf
  have he : (skeleton p.R h s).marks ⊆ Icc B.span.1 B.span.2 := by
    simp only [IRec.marks,skeleton,h,P5.terminal_local,stretch_eq]
    exact hb.marks
  refine ⟨he,?_⟩
  intro r hr
  change r ∈ D4.rows (D4.project _ (front ++ back)) at hr
  rw [P7.row_project] at hr
  rcases List.mem_append.mp hr with hr|hr
  · unfold stopMenus at hfront
    obtain ⟨ij,hij,hj⟩ := P5.in_product hfront hr
    simp only [stopped] at hj
    split at hj
    · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hj
      rw [rid_pos (show P7.Labelled (annotate ij.1 none u) from rfl)]
      change u.pos ∈ _
      rw [P7.terms_pos L x w _ _ _ _ _ hu]
      exact he (mem_insert_of_mem (List.mem_toFinset.mpr (List.of_mem_zip hij).1))
    · contradiction
  · obtain ⟨hl,hl',hr'⟩ := terminal_range (fun v hv => hb.word v (by
      rw [P5.terminal_local] at hv
      simp [Block.work,hv])) hback hr
    rw [P5.terminal_local] at hl' hr'
    obtain ⟨hl₀,hr₀⟩ := hb.bounds B.terminal (by simp [Block.work])
    rw [rid_pos hl]
    exact mem_Icc.mpr ⟨hl₀.trans hl',hr'.trans hr₀⟩

structure Localized (K : PhiConst2) (I : IRec2 d) : Prop where
  marks : I.base.marks ⊆ I.base.pad K.toV1
  ids : ∀ i ∈ I.rids, i / (d+5) ∈ I.base.pad K.toV1

theorem localized (hg : 2 ≤ L.block.g) (hb : Regular L.block.g B)
    (hc : c ∈ D4.decorate L p x w (c.map Part.hist)) (hi : I ∈ c)
    (he : I.hist = restrictTo L.block.g p.R a B) : Localized L.block I.recd := by
  obtain ⟨hf,hl,_⟩ := shape hc hi he
  have hs : Icc B.span.1 B.span.2 ⊆ I.recd.base.pad L.block.toV1 := by
    intro i h
    obtain ⟨ha,hb⟩ := mem_Icc.mp h
    change i ∈ padIv L.block.g _ _
    simp only [padIv,mem_Icc,ell0]
    omega
  obtain ⟨fs,hfs,hw⟩ := List.mem_flatMap.mp hc
  obtain ⟨wired,hwire,hm⟩ := List.mem_filterMap.mp hw
  dsimp only at hm
  split at hm
  · cases hm
    obtain ⟨G,hG,rfl⟩ := List.mem_map.mp hi
    obtain ⟨F,hF,hG⟩ := P5.in_product hwire hG
    obtain ⟨r,_,hF⟩ := P5.in_product hfs hF
    obtain ⟨qs,hqs,rfl⟩ := List.mem_map.mp hG
    change F.hist = _ at he
    have he' : F.hist = r := by
      obtain ⟨slot,_,h⟩ := List.mem_flatMap.mp hF
      obtain ⟨front,_,h⟩ := List.mem_flatMap.mp h
      obtain ⟨back,_,rfl⟩ := List.mem_map.mp h
      rfl
    rw [← he',he] at hF
    obtain ⟨h₁,h₂⟩ := frame_range hb hF
    refine ⟨Subset.trans h₁ hs,?_⟩
    intro i hi
    change i ∈ (qs.map Prod.snd).map RowX.rid at hi
    rw [List.map_map] at hi
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hi
    obtain ⟨r,hr,hqr⟩ := P5.in_product hqs hq
    have hid := (P7.arrows_keep x w _ _ _ _ hqr).2.2
    apply hs
    change q.2.rid / _ ∈ _
    rw [hid]
    exact h₂ _ hr
  · contradiction

theorem Localized.apart {K : PhiConst2} {I J : IRec2 d} (hi : Localized K I)
    (hj : Localized K J) (wi : WF4 K t I) (wj : WF4 K t J)
    (h : Disjoint (I.base.pad K.toV1) (J.base.pad K.toV1)) :
    I.base.tmark ≠ J.base.tmark ∧ Disjoint I.rids.toFinset J.rids.toFinset ∧
      Disjoint I.words J.words := by
  have hh := Disjoint.mono hi.marks hj.marks h
  refine ⟨fun he => disjoint_left.mp hh (mem_insert_self _ _) (by rw [he]; exact mem_insert_self _ _),
    disjoint_left.mpr ?_,Disjoint.mono (RD4V4.words_subset_marks wi)
      (RD4V4.words_subset_marks wj) hh⟩
  intro k hi' hj'
  exact disjoint_left.mp h (hi.ids k (List.mem_toFinset.mp hi')) (hj.ids k (List.mem_toFinset.mp hj'))

end CritFPTAS.CA1V2J.P21.Extraction
end
