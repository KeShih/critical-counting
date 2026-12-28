import CritFPTAS.CA1V2_P16K3_ReqStopFibre
import CritFPTAS.CA1V2_P16K3_ReqLayout
import CritFPTAS.CA1V2_P21_Length

import CritFPTAS.CA1V2_P16K3_WallCover
import CritFPTAS.CA1V2_P16K3_WallLengths
import CritFPTAS.CA1V2_P7K_S4_c_StopRow
import CritFPTAS.SCWordsFinal

/-! Sum widths before and after the projection of a replay. The spans of
different slices of one obstacle are disjoint. Each attachment occurs at
most once, and each preceding stretch can cost one additional left pad. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqStop
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words
open D2 D3 D4 P3 Spread P21.Path
open private Frozen.hoursI Frozen.route_hours from CritFPTAS.CA1V2_P16K3_WallLengths
open private Spread.spans_cover from CritFPTAS.CA1V2_P16K3_WallCover
open private CritFPTAS.CA1V2J.P4.slice_flat from CritFPTAS.CA1V2_P4
set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 4096
variable {d m t g R : ℕ} {a : Replay d t} {C : Finset ℕ}

def width (y : Item d) := y.hi + 1 - y.lo
def effort (y : Item d) := width y + Frozen.hoursI y
def occupied (C : Finset ℕ) (y : Item d) := (C ∩ Icc y.lo y.hi).card

private theorem disjoint_card {X : Type} (ys : List X) (f : X → Finset ℕ)
    (hp : ys.Pairwise (fun u v => Disjoint (f u) (f v))) (S : Finset ℕ)
    (hs : ∀ y ∈ ys, f y ⊆ S) : (ys.map fun y => (f y).card).sum ≤ S.card := by
  induction ys generalizing S with
  | nil => simp
  | cons y ys ih =>
    obtain ⟨h₁,h₂⟩ := List.pairwise_cons.mp hp
    have hk := ih h₂ (S \ f y) fun z hz => subset_sdiff.mpr
      ⟨hs z (List.mem_cons_of_mem _ hz),(h₁ z hz).symm⟩
    rw [List.map_cons,List.sum_cons]
    refine (Nat.add_le_add_left hk _).trans_eq ?_
    rw [Nat.add_comm,card_sdiff_add_card_eq_card (hs _ List.mem_cons_self)]

theorem occupied_sum (C : Finset ℕ) {xs : List (Item d)}
    (hp : xs.Pairwise (fun u v => u.hi < v.lo)) :
    (xs.map (occupied C)).sum ≤ C.card := by
  refine disjoint_card xs (fun y => C ∩ Icc y.lo y.hi) (hp.imp ?_) C fun _ _ => inter_subset_left
  intro u v h
  exact disjoint_left.mpr fun i hi hi' =>
    (not_le_of_gt h) ((mem_Icc.mp (mem_inter.mp hi').2).1.trans (mem_Icc.mp (mem_inter.mp hi).2).2)

private theorem charge_once (r : SC.Phi.Rec d) (hr : r.s ≤ r.e)
    (zs : List D2.Span) (hp : zs.Pairwise (fun u v => u.2 < v.1)) :
    (zs.map fun u => if enclosed u (r.s,r.e) then r.l else 0).sum ≤ r.l := by
  let f := fun u : D2.Span => if enclosed u (r.s,r.e) then range r.l else ∅
  have hdis : zs.Pairwise (fun u v => Disjoint (f u) (f v)) := by
    refine hp.imp fun {u v} huv => ?_
    unfold f
    split_ifs with h h'
    · simp only [enclosed,decide_eq_true_eq] at h h'
      omega
    all_goals simp
  have hsub : ∀ u ∈ zs, f u ⊆ range r.l := by
    intro u _
    unfold f
    split <;> simp
  simpa only [f,apply_ite Finset.card,card_range,card_empty] using
    disjoint_card _ _ hdis _ hsub

private theorem sliced_hours (att : List (SC.Phi.Rec d)) (ho : ∀ r ∈ att, r.s ≤ r.e)
    (zs : List D2.Span) (hp : zs.Pairwise (fun u v => u.2 < v.1)) :
    ((zs.map (sliceItem att)).map Frozen.hoursI).sum ≤ (att.map (·.l)).sum := by
  induction att with
  | nil => simp [List.map_map,Function.comp_def,sliceItem,Frozen.hoursI]
  | cons r rs ih =>
    have he : ((zs.map (sliceItem (r::rs))).map Frozen.hoursI).sum =
        (zs.map fun z => if enclosed z (r.s,r.e) then r.l else 0).sum +
          ((zs.map (sliceItem rs)).map Frozen.hoursI).sum := by
      clear hp ih
      induction zs with
      | nil => simp
      | cons z zs ih =>
        simp only [List.map_cons,List.sum_cons,ih]
        simp only [sliceItem,Frozen.hoursI,List.filter_cons]
        split <;> (try simp only [List.map_cons,List.sum_cons]) <;> omega
    rw [he,List.map_cons,List.sum_cons]
    exact Nat.add_le_add (charge_once r (ho _ List.mem_cons_self) _ hp)
      (ih fun u hu => ho u (List.mem_cons_of_mem _ hu))


private theorem width_sum {ys : List (Item d)} (S : Finset ℕ)
    (hp : ys.Pairwise (fun u v => u.hi < v.lo))
    (hh : ∀ y ∈ ys, Icc y.lo y.hi ⊆ C ∪ S) :
    (ys.map width).sum ≤ (ys.map (occupied C)).sum + S.card := by
  refine le_trans ?_ (Nat.add_le_add_left (occupied_sum S hp) _)
  clear hp
  induction ys with
  | nil => simp
  | cons y ys ih =>
    have h₁ := ih fun z hz => hh z (List.mem_cons_of_mem _ hz)
    have h₂ : width y ≤ occupied C y + occupied S y := by
      rw [width,← Nat.card_Icc]
      apply le_trans _ (card_union_le _ _)
      refine card_le_card fun i hi => ?_
      rcases mem_union.mp (hh y List.mem_cons_self hi) with h|h
      · exact mem_union.mpr (.inl (mem_inter.mpr ⟨h,hi⟩))
      · exact mem_union.mpr (.inr (mem_inter.mpr ⟨h,hi⟩))
    simp only [List.map_cons,List.sum_cons]
    omega

private theorem sliced_width (hC : Encloses g a C)
    (lo hi : ℕ) (att : List (SC.Phi.Rec d)) (ws : List (WWord d))
    (hp : ((wallSpans g a lo hi (!ws.isEmpty)).map (sliceItem att)).Pairwise
      (fun u v => u.hi < v.lo)) :
    (((wallSpans g a lo hi (!ws.isEmpty)).map (sliceItem att)).map width).sum ≤
    (((wallSpans g a lo hi (!ws.isEmpty)).map (sliceItem att)).map (occupied C)).sum +
      (g+1)*ws.length := by
  let S := if !ws.isEmpty then Icc lo (lo+g) else ∅
  have hb : S.card ≤ (g+1)*ws.length := by
    cases ws with
    | nil => simp [S]
    | cons w ws =>
      simp only [S,List.isEmpty_cons,Bool.not_false,if_true,Nat.card_Icc,List.length_cons,
        Nat.mul_succ]
      omega
  refine le_trans (width_sum S hp ?_) (Nat.add_le_add_left hb _)
  intro y hy
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
  change Icc z.1 z.2 ⊆ _
  refine (Icc_subset_Icc (le_refl z.1) (Nat.le_add_right z.2 g)).trans ?_
  unfold D4.wallSpans at hz
  refine Spread.spans_cover ?_ hz
  intro i hi'
  have hpaid : ∀ y ∈ a.walls, i ∈ Icc y.1 y.2 → Icc i (i+g) ⊆ C ∪ S := by
    intro y hy hiy
    rw [mem_Icc] at hiy
    exact ((Icc_subset_Icc hiy.1 (Nat.add_le_add_right hiy.2 _)).trans (hC.wall _ hy)).trans
      subset_union_left
  split at hi'
  · rename_i hstop
    rcases mem_insert.mp hi' with rfl | hw
    · unfold S
      rw [if_pos hstop]
      exact subset_union_right
    obtain ⟨y,hy,hiy⟩ := mem_biUnion.mp hw
    exact hpaid _ (List.mem_filter.mp (List.mem_toFinset.mp hy)).1 hiy
  · obtain ⟨y,hy,hiy⟩ := mem_biUnion.mp hi'
    exact hpaid _ (List.mem_filter.mp (List.mem_toFinset.mp hy)).1 hiy

private theorem word_eq (hC : Encloses g a C) (ws : List (WWord d))
    (hws : ∀ v ∈ ws, Item.wd v ∈ a.work) :
    ((ws.map Item.wd).map width).sum = ((ws.map Item.wd).map (occupied C)).sum := by
  refine congrArg List.sum (List.map_congr_left ?_)
  intro y hy
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hy
  have h : Icc v.s v.e ⊆ C :=
    (Icc_subset_Icc (le_refl v.s) (Nat.le_add_right v.e g)).trans (hC.word _ (hws _ hv))
  change v.e + 1 - v.s = (C ∩ Icc v.s v.e).card
  rw [inter_eq_right.mpr h,Nat.card_Icc]


private theorem group_width (hC : Encloses g a C)
    (ht : ∀ y ∈ a.work, y.lo ≤ t)
    (hrec : ∀ r ∈ attached a.work, r.s ≤ r.e)
    {xs : List (Item d)} {ws : List (WWord d)} {bs : List (Block d)}
    (hxs : xs ⊆ a.work) (hws : ∀ v ∈ ws, Item.wd v ∈ a.work)
    (hb : bs ∈ group g a xs ws)
    (hp : (bs.flatMap Block.work).Pairwise (fun u v => u.hi < v.lo)) :
    ((bs.flatMap Block.work).map width).sum ≤ ((bs.flatMap Block.work).map (occupied C)).sum +
      (g+1)*(ws.length + (words xs).length) ∧
    ((bs.flatMap Block.work).map Frozen.hoursI).sum ≤
      ((ws.map Item.wd).map Frozen.hoursI).sum + (xs.map Frozen.hoursI).sum := by
  induction xs generalizing ws bs with
  | nil =>
    cases ws <;> simp [group] at hb
    subst bs
    simp
  | cons y xs ih =>
    have htail : xs ⊆ a.work := fun _ hz => hxs (List.mem_cons_of_mem _ hz)
    have hy : y ∈ a.work := hxs List.mem_cons_self
    clear hxs
    have hrest {l : List (Block d)} (hl : l ∈ group g a xs []) :=
      ih htail (by simp) hl
    cases y with
    | ob lo hi att =>
      rw [group] at hb
      obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hb
      rw [List.flatMap_append,CritFPTAS.CA1V2J.P4.slice_flat g a lo hi att ws (ht _ hy)] at hp ⊢
      obtain ⟨hpre,hpost,_⟩ := List.pairwise_append.mp hp
      have hw := (List.pairwise_append.mp hpre).2.1
      obtain ⟨h₁,h₂⟩ := hrest hl hpost
      have h₃ := sliced_width hC lo hi att ws hw
      have ho : ∀ r ∈ att, r.s ≤ r.e := fun r hr =>
        hrec r (List.mem_flatMap.mpr ⟨_,hy,hr⟩)
      have h₄ := sliced_hours att ho (wallSpans g a lo hi (!ws.isEmpty)) (List.pairwise_map.mp hw)
      have hw' : (words (.ob lo hi att :: xs)).length = (words xs).length := rfl
      rw [hw']
      simp only [List.map_append,List.sum_append,List.map_cons,List.sum_cons,
        List.map_nil,List.sum_nil,List.length_nil,Nat.zero_add,Nat.mul_add,word_eq hC ws hws] at h₁ h₂ ⊢
      have hdef : Frozen.hoursI (.ob lo hi att) = (att.map (·.l)).sum := rfl
      omega
    | wd w =>
      have hw' : (words (.wd w :: xs)).length = (words xs).length + 1 := rfl
      rw [hw',List.map_cons,List.sum_cons]
      rw [group] at hb
      split at hb
      · contradiction
      have close (h : bs ∈ (group g a xs []).map (⟨ws,.wd w⟩ :: ·)) :
          ((bs.flatMap Block.work).map width).sum ≤
            ((bs.flatMap Block.work).map (occupied C)).sum + (g+1)*(ws.length + ((words xs).length+1)) ∧
          ((bs.flatMap Block.work).map Frozen.hoursI).sum ≤
            ((ws.map Item.wd).map Frozen.hoursI).sum +
            (Frozen.hoursI (.wd w) + (xs.map Frozen.hoursI).sum) := by
        obtain ⟨l,hl,rfl⟩ := List.mem_map.mp h
        rw [List.flatMap_cons] at hp ⊢
        obtain ⟨h₁,h₂⟩ := hrest hl (List.pairwise_append.mp hp).2.1
        have he := word_eq hC [w] (by simpa using hy)
        simp only [Block.work,List.map_append,List.sum_append,List.map_cons,List.sum_cons,
          List.map_nil,List.sum_nil,List.length_nil,Nat.zero_add,Nat.add_zero,Nat.mul_add,
          Nat.mul_one,word_eq hC ws hws] at h₁ h₂ he ⊢
        omega
      split at hb
      · rcases List.mem_append.mp hb with h|h
        · exact close h
        have hws' : ∀ v ∈ ws ++ [w], Item.wd v ∈ a.work := by
          intro v hv
          rcases List.mem_append.mp hv with h'|h'
          · exact hws v h'
          · rw [List.mem_singleton.mp h']
            exact hy
        simpa only [List.length_append,List.length_singleton,List.map_append,List.sum_append,
          List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,Nat.zero_add,
          Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using ih htail hws' h hp
      · exact close hb

theorem work_sum (hC : Encloses g a C)
    (ht : ∀ y ∈ a.work, y.lo ≤ t)
    (hrec : ∀ r ∈ attached a.work, r.s ≤ r.e)
    {bs : List (Block d)} (hb : bs ∈ group g a a.work [])
    (hp : (bs.flatMap Block.work).Pairwise (fun u v => u.hi < v.lo)) :
    ((bs.flatMap Block.work).map width).sum ≤ C.card + (g+1)*(words a.work).length ∧
    ((bs.flatMap Block.work).map Frozen.hoursI).sum ≤ (a.work.map Frozen.hoursI).sum := by
  obtain ⟨h₁,h₂⟩ := group_width hC ht hrec (List.Subset.refl _) (by simp) hb hp
  simp only [List.length_nil,Nat.zero_add,List.map_nil,List.sum_nil] at h₁ h₂
  exact ⟨h₁.trans (Nat.add_le_add_right (occupied_sum _ hp) _),h₂⟩

end CritFPTAS.CA1V2J.P16.P16K3.ReqStop
end

/-! The cost of a genuine required placement, with all row costs removed,
is bounded by its degree, chronological run duration, and stop gaps. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqStop
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 P16K P16K2 P16K2S
open scoped Classical
open D2 D3 D4 P3 P3.Cut P21.Path P21.Slice Spread ReqLayout
open private Frozen.hoursI Frozen.route_hours from CritFPTAS.CA1V2_P16K3_WallLengths
open private CritFPTAS.CA1V2J.P4.grouped_slices CritFPTAS.CA1V2J.P4.accounts CritFPTAS.CA1V2J.P4.Slices.sep from CritFPTAS.CA1V2_P4
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
set_option autoImplicit false

variable {d m t g : ℕ}

def allGaps (c : List (Part d t)) := ((listEntries c).map fun e => (query e).2).sum
/-- Only the changed rows remain after the active menu was summed. -/
def zGaps (c : List (Part d t)) :=
  (((listEntries c).filter (fun e => !ReqLayout.live e)).map fun e => (query e).2).sum

theorem allGaps_eq (c : List (Part d t)) :
    allGaps c = (∑ i : Fin (ReqLayout.active c).length, (query ((ReqLayout.active c).get i)).2) +
      zGaps c := by
  let F := fun e : P7.Entry d => (query e).2
  have h (l : List (P7.Entry d)) : (l.map F).sum =
      ((l.filter ReqLayout.live).map F).sum +
      ((l.filter (fun e => !ReqLayout.live e)).map F).sum := by
    induction l with
    | nil => simp
    | cons e es ih =>
      cases he : ReqLayout.live e <;> simp only [List.map_cons,List.sum_cons,List.filter_cons,
        he,Bool.not_true,Bool.not_false,if_true,Bool.false_eq_true,if_false] <;> omega
  rw [allGaps,h (listEntries c)]
  change ((ReqLayout.active c).map F).sum + zGaps c = _
  rw [← List.ofFn_getElem_eq_map,Fin.sum_ofFn]
  rfl

def slope (z : D2.Span) := z.2 - z.1
def hullStart (vs : List (WWord d)) (y : Item d) :=
  match vs with
  | [] => y.lo
  | v :: _ => v.s

def geo (g : ℕ) (r : Replay d t) :=
  let y := terminal r
  let first := hullStart (stretch r) y
  let pad := if D4.kind y = .wall then D4.mark y + ell0 - first else (padIv g first y.hi).card
  ((stretch r).map (·.l)).sum + Frozen.hoursI y + pad + added r

private theorem marked {b : Block d} (hb : P7K.S3w.BlockOK g t b) :
    b.terminal.lo ≤ D4.mark b.terminal ∧ D4.mark b.terminal ≤ b.terminal.hi := by
  have hmem : b.terminal ∈ b.work := by simp [Block.work]
  cases ht : b.terminal with
  | ob lo hi att =>
    have := hb.ord _ hmem
    rw [ht] at this
    exact ⟨le_rfl,this⟩
  | wd u =>
    have hpos := (hb.words u (by rw [← ht]; exact hmem)).2
    simp only [D4.mark, Item.lo, Item.hi]
    unfold WWord.StPos at hpos
    cases hst : u.st <;> rw [hst] at hpos <;> simp only [WSt.cdPiv,Option.getD_some,Option.getD_none] <;>
      omega

private theorem hull {b : Block d} (hb : P7K.S3w.BlockOK g t b) (R : ℕ) (a : Replay d t) :
    b.terminal.hi + 1 - hullStart b.stretch b.terminal ≤
      (b.work.map width).sum + ((links (restrictTo g R a b)).map slope).sum := by
  have telescopes (i j : ℕ) (is : List ℕ) :
      j - i ≤ (((i :: is).zip (is ++ [j])).map slope).sum := by
    induction is generalizing i with
    | nil => simp [slope]
    | cons k ks ih =>
      have h := ih k
      simp only [List.cons_append,List.zip_cons_cons,List.map_cons,List.sum_cons,slope] at h ⊢
      omega
  have ht := (marked hb).1
  rw [links,ReqLayout.pivots,P7K.S3w.restrict_stretch,P7K.S3w.restrict_terminal,Block.work]
  cases hs : b.stretch with
  | nil => simp [hullStart,width]
  | cons v vs =>
    have hv : v ∈ b.stretch := by simp [hs]
    obtain ⟨i,hi⟩ := hb.stretchCD v hv
    have hpos := (hb.words v (by
      rw [Block.work]; exact List.mem_append_left _ (List.mem_map_of_mem hv))).2
    unfold WWord.StPos at hpos
    have he : v.st.cdPiv.getD 0 ≤ v.e := by rw [hi] at hpos ⊢; exact hpos.2
    have htel := telescopes (v.st.cdPiv.getD 0) (D4.mark b.terminal)
      (vs.map fun w => w.st.cdPiv.getD 0)
    simp only [hullStart,List.map_cons,List.map_append,List.sum_append,List.map_nil,
      List.sum_cons,List.sum_nil,List.tail_cons,width,Item.hi,Item.lo,Nat.add_zero] at ht ⊢
    omega

private theorem pad_le {b : Block d} (hb : P7K.S3w.BlockOK g t b) (j : ℕ) :
    (if D4.kind b.terminal = .wall then D4.mark b.terminal + ell0 - j else
      (padIv g j b.terminal.hi).card) ≤ b.terminal.hi + 1 - j + (g+1)*b.terminal.free := by
  have hm := (marked hb).2
  rw [ell0]
  split
  · omega
  · rename_i h
    have hf : b.terminal.free = 1 := by
      cases ht : b.terminal with
      | wd => rfl
      | ob => rw [ht] at h; exact (h rfl).elim
    rw [hf,Nat.mul_one,padIv,Nat.card_Icc,ell0]
    omega

private theorem added_le (r : Replay d t) : added r ≤ width (terminal r) := by
  unfold added
  cases terminal r with
  | wd => exact Nat.zero_le _
  | ob lo hi att =>
    change (Icc lo hi \ blockers r).card ≤ hi + 1 - lo
    rw [← Nat.card_Icc]
    exact card_le_card sdiff_subset

private theorem geo_le {b : Block d} (hb : P7K.S3w.BlockOK g t b) (R : ℕ) (a : Replay d t) :
    geo g (restrictTo g R a b) ≤ (b.work.map Frozen.hoursI).sum + 2*(b.work.map width).sum +
      (g+1)*slotsUsed (restrictTo g R a b) + ((links (restrictTo g R a b)).map slope).sum := by
  have h₁ := hull hb R a
  have h₂ := pad_le hb (hullStart b.stretch b.terminal)
  have h₃ := added_le (restrictTo g R a b)
  have hw : width b.terminal ≤ (b.work.map width).sum := by
    simp only [Block.work,List.map_append,List.sum_append,List.map_cons,List.map_nil,List.sum_cons,
      List.sum_nil]; omega
  have hh : (b.work.map Frozen.hoursI).sum =
      (b.stretch.map (·.l)).sum + Frozen.hoursI b.terminal := by
    simp [Block.work,List.map_map,Function.comp_def,Frozen.hoursI]
  unfold geo
  dsimp only
  rw [slotsUsed,hh,P7K.S3w.restrict_terminal,P7K.S3w.restrict_stretch,Nat.mul_add]
  rw [P7K.S3w.restrict_terminal] at h₃
  omega

private theorem geo_sum (bs : List (Block d)) (R : ℕ) (a : Replay d t)
    (hb : ∀ b ∈ bs, P7K.S3w.BlockOK g t b) :
    ((bs.map (restrictTo g R a)).map (geo g)).sum ≤
      ((bs.flatMap Block.work).map Frozen.hoursI).sum +
      2*((bs.flatMap Block.work).map width).sum +
      (g+1)*((bs.map (restrictTo g R a)).map slotsUsed).sum +
      (((bs.map (restrictTo g R a)).flatMap links).map slope).sum := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    have h₁ := geo_le (hb _ List.mem_cons_self) R a
    have h₂ := ih (fun B hB => hb _ (List.mem_cons_of_mem _ hB))
    simp only [List.map_cons,List.sum_cons,List.flatMap_cons,List.map_append,List.sum_append,
      Nat.mul_add]
    omega

private theorem geometry_of {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
    {c : List (Part d x.t)} {hist : List (Replay d x.t)}
    (hc : c ∈ decorate L p x w hist) {I : Part d x.t} (hI : I ∈ c) :
    basePart L I = altAgy.degTotal I.intrinsic + geo L.block.g I.hist +
      (front I).length + (back I).length := by
  have hlen : (front I).length + (back I).length = (D4.rows I.recd).length := by
    rw [front,back,← List.length_append,List.take_append_drop]
  rw [Nat.add_assoc _ (front I).length (back I).length,hlen]
  have he := (front_spec hc hI).2.2.2.1
  rw [he]
  unfold ReqLayout.proto
  have hrow : D4.rows (emit L x w (mRows c) (ReqLayout.proto p I)).recd = D4.rows I.recd :=
    P7K.S4.rows_project (skeleton p.R I.hist I.recd.base.tslot) (D4.rows I.recd)
  unfold ReqLayout.proto at hrow
  rw [hrow]
  let r := I.hist
  have hh : (termRec p.R r.src (terminal r)).l = Frozen.hoursI (terminal r) := by
    cases terminal r <;> rfl
  have hl : (termRec p.R r.src (terminal r)).e = (terminal r).hi := by
    cases terminal r <;> rfl
  have hf : (skeleton p.R r I.recd.base.tslot).first = hullStart (stretch r) (terminal r) := by
    unfold IRec.first skeleton
    dsimp only
    cases stretch r with
    | nil => cases terminal r <;> rfl
    | cons => rfl
  let B := skeleton p.R r I.recd.base.tslot
  change altAgy.degTotal B.udeg + ((B.str.map (·.l)).sum + B.term.l) +
    (if B.tkind = .wall then B.tmark + ell0 - B.first else (padIv L.block.g B.first B.term.e).card) +
    B.dec + ((D4.rows I.recd).map Prod.fst).length =
    altAgy.degTotal B.udeg + geo L.block.g r + (D4.rows I.recd).length
  have hstr : (B.str.map (·.l)).sum = ((stretch r).map (·.l)).sum := by
    change (((stretch r).map WWord.toRec).map (·.l)).sum = _
    rw [List.map_map]; rfl
  change B.term.l = _ at hh
  change B.term.e = _ at hl
  change B.first = _ at hf
  rw [hstr,hh,hf,hl,List.length_map]
  simp only [geo, B,skeleton, Nat.add_assoc]

private theorem geometry_sum {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
    {c : List (Part d x.t)} {hist : List (Replay d x.t)}
    (hc : c ∈ decorate L p x w hist) :
    baseGrade L c = altAgy.degTotal (D8.uGrade c) + ((c.map Part.hist).map (geo L.block.g)).sum +
      (listEntries c).length + (c.flatMap back).length := by
  have hh : ∀ I ∈ c, basePart L I = altAgy.degTotal I.intrinsic + geo L.block.g I.hist +
      (front I).length + (back I).length := fun _ hI => geometry_of hc hI
  clear hc
  unfold baseGrade listEntries D8.uGrade
  induction c with
  | nil => rfl
  | cons I c ih =>
    have h₁ := hh I List.mem_cons_self
    have h₂ := ih (fun J hJ => hh J (List.mem_cons_of_mem _ hJ))
    rw [List.map_cons,List.sum_cons,h₁,h₂]
    simp only [List.map_cons,List.sum_cons,List.flatMap_cons,List.length_append,List.length_map,
      altAgy.degTotal,Prod.fst_add,Prod.snd_add]
    omega

private theorem route_duration (L : Plan d) (p : Par) (x : Instc d) (P : Finset ℕ)
    {i : P21.Path.Index d x.t} (hi : i ∈ indices L p x P) :
    ((replayAt L p x P i).work.map Frozen.hoursI).sum = duration i.2 ∧
      unfinishedAny (replayAt L p x P i).work = false := by
  obtain ⟨_,ys,hr,he⟩ := (mem_indices L p x P).mp hi
  have heq : (replayAt L p x P i).work = ys := hr.work (a := start L p x P i.1.src) P
  have hz : ((start L p x P i.1.src).work.map Frozen.hoursI).sum = 0 := by
    let S := insert 0 (insert x.t P)
    let U := D2.support p.R i.1.src
    change (((spans L.block.g x.t (U ∪ S)).map (item p.R i.1.src S)).map Frozen.hoursI).sum = 0
    generalize spans L.block.g x.t (U ∪ S) = zs
    induction zs with
    | nil => rfl
    | cons z zs ih =>
      simp only [List.map_cons,List.sum_cons,ih,Nat.add_zero]
      unfold item
      split <;> rfl
  have ht := Frozen.route_hours hr
  rw [hz,zero_add] at ht
  rw [heq]
  exact ⟨ht,he⟩

private theorem full_width (hd : 2 ≤ d) (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)
    (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    {i : P21.Path.Index d x.t} (hi : i ∈ indices L p x (permanents x.P w))
    {bs : List (Block d)}
    (hb : bs ∈ group L.block.g (replayAt L p x (permanents x.P w) i)
      (replayAt L p x (permanents x.P w) i).work []) :
    let a := replayAt L p x (permanents x.P w) i
    ((bs.flatMap Block.work).map width).sum ≤
      allowance L.block.g (altCodex2.degree p.R a.src) + duration i.2 +
      (L.block.g+1)*(words a.work).length ∧
    ((bs.flatMap Block.work).map Frozen.hoursI).sum ≤ duration i.2 := by
  let a := replayAt L p x (permanents x.P w) i
  have ha : a ∈ P3.layer L p x w (rounds L p x (permanents x.P w)) := P21.Slice.final_mem hi
  have hv := (P3.layer_valid p x L w hr hg ha).1
  have hp := P3.separated hv.gap hv.lohi
  have hbound : ∀ y ∈ a.work, y.hi ≤ x.t := by
    obtain ⟨z,hz,_,he⟩ := (P3.Barrier.layer_protected p x L w hr hg ha).last
    obtain ⟨l,hl⟩ := List.getLast?_eq_some_iff.mp hz
    have hzo := hv.lohi z (by rw [hl]; simp)
    intro y hy
    have hp' := hp
    rw [hl] at hy hp'
    rcases List.mem_append.mp hy with hy|hy
    · have := (List.pairwise_append.mp hp').2.2 y hy z List.mem_cons_self
      omega
    · rw [List.mem_singleton.mp hy,he]
  have hP : ∀ i ∈ insert 0 (insert x.t (permanents x.P w)), i ≤ x.t := by
    simp only [mem_insert]
    rintro i (rfl|rfl|hi')
    · exact Nat.zero_le _
    · exact le_rfl
    · exact perm_bound x w i hi'
  obtain ⟨hm,hreach⟩ := P3.layer_reach p x L w ha
  have hinit := P21.initial_span hm hr (Nat.le_trans (by decide : 1 ≤ 2) hg) hP
    (mem_insert_self ..) (mem_insert_of_mem (mem_insert_self ..)) (le_rfl : L.block.g+2 ≤ L.block.g+2)
  obtain ⟨hDur,hend⟩ := route_duration L p x _ hi
  have ho : ∀ r ∈ attached a.work, r.s ≤ r.e := fun r hr' =>
    ((SC.Words.rec_off hinit hg (P21.final_of_reach hinit hg hreach hend)).2 r hr').1
  obtain ⟨hs,_⟩ := CritFPTAS.CA1V2J.P4.grouped_slices (by omega : 1 ≤ L.block.g) hv hbound
    (CritFPTAS.CA1V2J.P4.accounts hd p x L w hr hg ha)
    (ws := []) (xs := a.work) (by simp) (by simp) hp hb
  have hsep : (bs.flatMap Block.work).Pairwise (fun u v => u.hi < v.lo) :=
    (CritFPTAS.CA1V2J.P4.Slices.sep hs).imp
      fun {u v} huv => lt_of_le_of_lt (Nat.le_add_right _ _) huv
  obtain ⟨C,hC,hcard⟩ := coverage hd p x L w hr hg ha
  obtain ⟨h₁,h₂⟩ := work_sum hC (fun y hy => (hv.lohi y hy).trans (hbound _ hy)) ho hb hsep
  have htime : WallRun.time a = duration i.2 := ReqLayout.time_eq _ _ _ _ _
  rw [htime] at hcard
  exact ⟨h₁.trans (Nat.add_le_add_right hcard _),h₂.trans_eq hDur⟩

section Components
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par)
    (x : Instc d) (w : Word d x.t) (hx : OK (plan hd Q ε h).K ε p x)
local notation "L₀" => (plan hd Q ε h)
local notation "C₀" => (D8.placements L₀ p x w)
local notation "P₀" => (permanents x.P w)
local notation "Ω₀" => (Comp hd Q ε h p x w)
local notation "n₀" => (P4cx.degree hd Q ε h p x w)
local notation "Λ₀" => (ReqLayout.layout hd Q ε h p x w hx)
local notation "c₀" => (fun γ : Ω₀ => List.get C₀ (Subtype.val γ))

theorem grade_le (hw : x.P.live w) (γ : Ω₀) :
    baseGrade L₀ (c₀ γ) ≤
      (5+6*((L₀).block.g+1))*n₀ γ + 2*allowance (L₀).block.g (n₀ γ) + 3*duration (Λ₀ γ).1.2 + allGaps (c₀ γ) := by
  let i := (Λ₀ γ).1
  let a := replayAt L₀ p x P₀ i
  obtain ⟨ht,hc⟩ := Unmarked.tag_spec hd Q ε h p x w hx γ
  obtain ⟨bs,hbs,he⟩ := P21.Occurrence.layout_of_split (perm_bound x w) ht (List.mem_filter.mp hc).1
  have hhist : (Λ₀ γ).2 = bs.map (restrictTo (L₀).block.g p.R a) := he
  have hg := P1.g_two hd Q ε h
  have ha : a ∈ finals L₀ p x P₀ := P21.Slice.final_mem ht
  have hblock := (final_blocks hd hx.1 hg (w := w) ha hbs).1
  obtain ⟨hwid,hhours⟩ := full_width hd L₀ p x w hx.1 hg (i := i) ht hbs
  have hsrc : altCodex2.degree p.R a.src = n₀ γ := by
    unfold a
    rw [P21.Slice.source_eq]
    exact (source_grade hd Q ε h p x w hx hw γ).symm
  change _ ≤ allowance (L₀).block.g (altCodex2.degree p.R a.src) + duration i.2 +
    ((L₀).block.g+1)*(words a.work).length at hwid
  rw [hsrc] at hwid
  have hword := replay_bound hd Q ε h p x w hx hw γ
  have hslot := (accounting hd Q ε h p x w hx hw γ).1
  have hgeo := geo_sum bs p.R a hblock
  rw [← hhist] at hgeo
  have hdec := decorated hd Q ε h p x w hx γ
  have hq := query_eq hdec (arranged hd Q ε h p x w hx γ)
  have hgap : (((Λ₀ γ).2.flatMap links).map slope).sum = allGaps (c₀ γ) := by
    have heq := congrArg (fun qs => (qs.map Prod.snd).sum) hq
    simp only [List.map_map,Function.comp_def] at heq
    exact heq.symm
  rw [hgap] at hgeo
  have hrows := rows_bound hd Q ε h p x w hx hw γ
  have hsum := geometry_sum hdec
  change baseGrade L₀ (c₀ γ) = n₀ γ + ((Λ₀ γ).2.map (geo (L₀).block.g)).sum +
    (listEntries (c₀ γ)).length + ((c₀ γ).flatMap back).length at hsum
  have h₁ : ((L₀).block.g+1)*(words a.work).length ≤ 2*(((L₀).block.g+1)*n₀ γ) := by
    rw [mul_left_comm 2]
    exact Nat.mul_le_mul_left _ hword
  have h₂ : ((L₀).block.g+1)*((Λ₀ γ).2.map slotsUsed).sum ≤ 2*(((L₀).block.g+1)*n₀ γ) := by
    rw [mul_left_comm 2]
    exact Nat.mul_le_mul_left _ hslot
  change _ ≤ duration i.2 at hhours
  rw [Nat.add_mul,Nat.mul_assoc]
  change _ ≤ _ + 3*duration i.2 + _
  clear hbs he hhist hblock hq hsrc hgap
  omega

def hullLength (r : Replay d t) :=
  (terminal r).hi + 1 - hullStart (stretch r) (terminal r)

private theorem hull_estimate (bs : List (Block d)) (R : ℕ) (a : Replay d t)
    (hb : ∀ b ∈ bs, P7K.S3w.BlockOK g t b) :
    ((bs.map (restrictTo g R a)).map hullLength).sum ≤
      ((bs.flatMap Block.work).map width).sum +
      (((bs.map (restrictTo g R a)).flatMap links).map slope).sum := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    have h₁ := hull (hb _ List.mem_cons_self) R a
    have h₂ := ih (fun B hB => hb _ (List.mem_cons_of_mem _ hB))
    simp only [List.map_cons,List.sum_cons,List.flatMap_cons,List.map_append,List.sum_append]
    rw [hullLength,P7K.S3w.restrict_terminal,P7K.S3w.restrict_stretch]
    omega

private theorem projected_hull {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
    {c : List (Part d x.t)} {hist : List (Replay d x.t)}
    (hc : c ∈ decorate L p x w hist) :
    c.map (fun I => I.recd.base.last + 1 - I.recd.base.first) = (c.map Part.hist).map hullLength := by
  rw [List.map_map]
  refine List.map_congr_left fun I hI => ?_
  rw [(front_spec hc hI).2.2.2.1]
  let r := I.hist
  let B := skeleton p.R r I.recd.base.tslot
  change B.last + 1 - B.first = hullLength r
  have hl : B.last = (terminal r).hi := by
    change (termRec p.R r.src (terminal r)).e = _
    cases terminal r <;> rfl
  have hf : B.first = hullStart (stretch r) (terminal r) := by
    unfold IRec.first B skeleton
    dsimp only
    cases stretch r with
    | nil => cases terminal r <;> rfl
    | cons => rfl
  rw [hl,hf,hullLength]

theorem hull_sum_le (hw : x.P.live w) (γ : Ω₀) :
    ((c₀ γ).map (fun I => I.recd.base.last+1-I.recd.base.first)).sum ≤
    2*((L₀).block.g+1)*n₀ γ + allowance (L₀).block.g (n₀ γ) + duration (Λ₀ γ).1.2 + allGaps (c₀ γ) := by
  let i := (Λ₀ γ).1
  let a := replayAt L₀ p x P₀ i
  obtain ⟨ht,hc⟩ := Unmarked.tag_spec hd Q ε h p x w hx γ
  obtain ⟨bs,hbs,he⟩ := P21.Occurrence.layout_of_split (perm_bound x w) ht (List.mem_filter.mp hc).1
  have hhist : (Λ₀ γ).2 = bs.map (restrictTo (L₀).block.g p.R a) := he
  have hg := P1.g_two hd Q ε h
  have ha : a ∈ finals L₀ p x P₀ := P21.Slice.final_mem ht
  have hblock := (final_blocks hd hx.1 hg (w := w) ha hbs).1
  obtain ⟨hwid,_⟩ := full_width hd L₀ p x w hx.1 hg (i := i) ht hbs
  have hsrc : altCodex2.degree p.R a.src = n₀ γ := by
    unfold a
    rw [P21.Slice.source_eq]
    exact (source_grade hd Q ε h p x w hx hw γ).symm
  change _ ≤ allowance (L₀).block.g (altCodex2.degree p.R a.src) + duration i.2 +
    ((L₀).block.g+1)*(words a.work).length at hwid
  rw [hsrc] at hwid
  have hword := replay_bound hd Q ε h p x w hx hw γ
  have hh := hull_estimate bs p.R a hblock
  rw [← hhist] at hh
  have hdec := decorated hd Q ε h p x w hx γ
  have hq := query_eq hdec (arranged hd Q ε h p x w hx γ)
  have hgap : (((Λ₀ γ).2.flatMap links).map slope).sum = allGaps (c₀ γ) := by
    have heq := congrArg (fun qs => (qs.map Prod.snd).sum) hq
    simp only [List.map_map,Function.comp_def] at heq
    exact heq.symm
  rw [hgap] at hh
  have h₁ : ((L₀).block.g+1)*(words a.work).length ≤ 2*((L₀).block.g+1)*n₀ γ := by
    rw [mul_assoc,mul_left_comm 2]
    exact Nat.mul_le_mul_left _ hword
  rw [projected_hull hdec]
  exact hh.trans (Nat.add_le_add_right (hwid.trans ((Nat.add_le_add_left h₁ _).trans_eq
    (by rw [Nat.add_comm _ (2*((L₀).block.g+1)*n₀ γ), ← Nat.add_assoc]))) _)


end Components
end CritFPTAS.CA1V2J.P16.P16K3.ReqStop
end
