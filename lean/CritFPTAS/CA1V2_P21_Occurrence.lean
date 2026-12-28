import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P21_Gap
import CritFPTAS.CA1V2_D9

/-!
# P21. Positions of the two actual lists

Attach the D3 index before concatenating the menus, so that even when a
decoration occurs more than once, its different positions remain distinct.
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P21.Occurrence
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words SC.Phi.N.lemmaB_inj_aux D2 D3 D4 P3 P3.Cut
open CritFPTAS.CA1V2J.P21.Path SourceCut Slice
open private P4.unitRecipe P4.unit_occurrence P4.unit_unique P4.Has P4.loc
  P4.Account P4.accounts P4.Account.cover P4.Slices P4.Slices.cover P4.grouped_slices
  from CritFPTAS.CA1V2_P4
set_option maxHeartbeats 500000
set_option maxRecDepth 4096
variable {d t : ℕ} {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
  {P : Finset ℕ} {i : Path.Index d x.t} {bs : List (Block d)} {c : List (Part d x.t)}

private theorem silent (hp : ∀ n ∈ P, n ≤ x.t) (hi : i ∈ indices L p x P)
    (hu : (replayAt L p x P i).src.occurrence = [0]) :
    let a := replayAt L p x P i
    group L.block.g a a.work [] = [[]] := by
  rw [source_eq] at hu
  obtain ⟨hv,ys,hq,_⟩ := (mem_indices L p x P).mp hi
  let S := insert 0 (insert x.t P)
  have hs : ∀ n ∈ S, n ≤ x.t := by
    simp only [S,mem_insert]
    rintro n (rfl|rfl|hn)
    · exact Nat.zero_le _
    · exact le_rfl
    · exact hp _ hn
  have h₀ : support p.R i.1.src = ∅ := by
    rw [P4.unit_unique hv hu]
    simp only [P4.unitRecipe,Recipe.src,support,row_source]
    simp [source,D2.optional,raw,requested,armNeed,sideNeed,armSites,D2.labels,selected]
    constructor <;> ext <;> simp
  have ho : ∀ y ∈ (start L p x P i.1.src).work, ∃ l r att, y = .ob l r att := by
    intro y hy
    change y ∈ (spans L.block.g x.t (support p.R i.1.src ∪ S)).map (item p.R i.1.src S) at hy
    rw [h₀,empty_union] at hy
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
    have he := P3.mem_spans.mp hz
    have hn : ¬ Disjoint S (Icc z.1 z.2) := fun h =>
      disjoint_left.mp h (he.ends hs).1 (mem_Icc.mpr ⟨le_rfl,he.ord⟩)
    rw [item,if_neg hn]
    exact ⟨_,_,_,rfl⟩
  have hq' : i.2 = [] := by
    have hf : unfinishedAny (start L p x P i.1.src).work = false := by
      apply List.any_eq_false.mpr
      intro y hy
      obtain ⟨_,_,_,rfl⟩ := ho y hy
      exact Bool.false_ne_true
    generalize i.2 = q at hq ⊢
    cases hq with
    | nil => rfl
    | cons hm _ =>
      have := branch_mem hm
      simp [moves,no_focus hf] at this
  have he : replayAt L p x P i = start L p x P i.1.src := by rw [replayAt,hq']; rfl
  have hn : spans L.block.g x.t ∅ = [] := by simp [spans,runStarts,closeSet]
  have hw : (start L p x P i.1.src).walls = [] := by
    have hz (s : Finset D2.Span) : (s.biUnion fun _ => (∅ : Finset ℕ)) = ∅ := by ext; simp
    simp [start,beginReplay,paidWalls,h₀,hz,hn]
  suffices ∀ ys : List (Item d), (∀ y ∈ ys, ∃ l r att, y = .ob l r att) →
      group L.block.g (start L p x P i.1.src) ys [] = [[]] by
    dsimp only
    rw [he]
    exact this _ ho
  intro zs hz
  induction zs with
  | nil => rfl
  | cons y zs ih =>
    obtain ⟨l,r,att,rfl⟩ := hz y List.mem_cons_self
    simp [group,wallBlocks,wallSpans,hw,hn,ih (fun _ h => hz _ (List.mem_cons_of_mem _ h))]

private theorem empty_source (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (i : Grouped L p x (permanents x.P w) []) :
    (replayAt L p x (permanents x.P w) i.val).src.occurrence = [0] := by
  let P := permanents x.P w
  let a := replayAt L p x P i.val
  have ha : a ∈ layer L p x w (rounds L p x P) := final_mem i.property.1
  have hi := (layer_valid p x L w hr hg ha).1
  have hc := P4.accounts hd p x L w hr hg ha
  obtain ⟨hs,_⟩ := P4.grouped_slices (by omega : 1 ≤ L.block.g) hi (Gap.bounded hr hg ha) hc
    (ws := []) (xs := a.work) (by simp) (by simp) (P3.separated hi.gap hi.lohi) i.property.2
  have hf : Confined p.R (fun _ => false) i.val.1 := by
    intro n hn
    rw [← source_eq L p x P i.val] at hn
    obtain ⟨z,hz,_⟩ := P4.Slices.cover hs _ hn (P4.Account.cover hc _ hn)
    simp at hz
  have hm := mask_self ((mem_indices L p x P).mp i.property.1).1 hf
  have he : i.val.1 = P4.unitRecipe d x.t := by
    rw [← hm]
    simp [mask,P4.unitRecipe]
  rw [source_eq,he]
  exact P4.unit_occurrence

def Layout (L : Plan d) (p : Par) (a : Replay d t) (bs : List (Block d))
    (c : List (Part d t)) : Prop :=
  c.map Part.hist = bs.map (restrictTo L.block.g p.R a)

theorem layout_of_split (hp : ∀ n ∈ P, n ≤ x.t) (hi : i ∈ indices L p x P)
    (hc : c ∈ split L p x (replayAt L p x P i)) :
    let a := replayAt L p x P i
    ∃ bs ∈ group L.block.g a a.work [], Layout L p a bs c := by
  classical
  rw [split,if_neg (Bool.eq_false_iff.mp (done_mem hi))] at hc
  split at hc
  · rename_i h
    exact ⟨[],by rw [silent hp hi h]; simp,by rw [List.mem_singleton.mp hc]; rfl⟩
  obtain ⟨bs,hbs,hc⟩ := List.mem_flatMap.mp hc
  exact ⟨bs,hbs,P12.menu_hist L p x (mem_toList.mp (List.mem_filter.mp hc).1)⟩

theorem split_of_nonempty (hp : ∀ n ∈ P, n ≤ x.t) (j : Grouped L p x P bs)
    (hl : Layout L p (replayAt L p x P j.val) bs c) (hn : c ≠ [])
    (hc : c ∈ D4.menus L p x (c.map Part.hist)) :
    c ∈ split L p x (replayAt L p x P j.val) := by
  classical
  have hne : bs ≠ [] := by
    rintro rfl
    exact hn (List.map_eq_nil_iff.mp hl)
  have h₀ : (replayAt L p x P j.val).src.occurrence ≠ [0] := by
    intro hu
    have h := j.property.2
    dsimp only at h
    exact hne (List.mem_singleton.mp (by rwa [silent hp j.property.1 hu] at h))
  rw [split,if_neg (Bool.eq_false_iff.mp (done_mem j.property.1)),if_neg h₀]
  refine List.mem_flatMap.mpr ⟨bs,j.property.2,List.mem_filter.mpr ⟨mem_toList.mpr ?_,by simp [hn]⟩⟩
  rwa [← show _ = _ from hl]

theorem split_of_compatible (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (j : Grouped L p x (permanents x.P w) bs)
    (hl : Layout L p (replayAt L p x (permanents x.P w) j.val) bs c)
    (hc : compatible L p x w c) :
    c ∈ split L p x (replayAt L p x (permanents x.P w) j.val) := by
  classical
  by_cases hn : c = []
  · subst c
    have hb : bs = [] := List.map_eq_nil_iff.mp hl.symm
    subst bs
    rw [split,if_neg (Bool.eq_false_iff.mp (done_mem j.property.1)),if_pos (empty_source hd hr hg j)]
    simp
  exact split_of_nonempty (P3.perm_bound x w) j hl hn (mem_biUnion.mpr
    ⟨w,mem_univ _,List.mem_toFinset.mpr (hc.resolve_left hn).1⟩)


section Tags
variable (L : Plan d) (p : Par) (x : Instc d) (P : Finset ℕ)

abbrev Tag (d t : ℕ) := Path.Index d t × List (Part d t)

def tagged : List (Tag d x.t) :=
  (indices L p x P).flatMap fun i =>
    (split L p x (replayAt L p x P i)).map (i,·)

theorem tagged_map :
    (tagged L p x P).map Prod.snd = (finals L p x P).flatMap (split L p x) := by
  simp [tagged,List.map_flatMap,finals_eq,List.flatMap_map,Function.comp_def]

theorem tagged_mem {z : Tag d x.t} :
    z ∈ tagged L p x P ↔ z.1 ∈ indices L p x P ∧
      z.2 ∈ split L p x (replayAt L p x P z.1) := by
  rcases z with ⟨i,c⟩
  simp [tagged]

private theorem tagged_nd (hb : ∀ i ∈ indices L p x P,
    ∀ y ∈ (replayAt L p x P i).work, y.lo ≤ x.t) :
    (tagged L p x P).Nodup := by
  refine List.nodup_flatMap.mpr ⟨fun i hi => (P12.split_nd L p x (hb i hi)).map
    (by simp [Function.Injective]),?_⟩
  apply (indices_nd L p x P).imp
  intro i j hij z hi hj
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hi
  obtain ⟨_,_,he⟩ := List.mem_map.mp hj
  exact hij (congrArg Prod.fst he.symm)

variable (w : Word d x.t)

open Classical in
def placed : List (Tag d x.t) :=
  (tagged L p x (permanents x.P w)).filter fun z => decide (compatible L p x w z.2)

theorem placed_map : (placed L p x w).map Prod.snd = D8.placements L p x w := by
  classical
  rw [D8.placements,← tagged_map,List.filter_map]
  rfl

theorem placed_mem {z : Tag d x.t} :
    z ∈ placed L p x w ↔
      (z.1 ∈ indices L p x (permanents x.P w) ∧ z.2 ∈
        split L p x (replayAt L p x (permanents x.P w) z.1)) ∧ compatible L p x w z.2 := by
  classical
  simp only [placed,List.mem_filter,tagged_mem,decide_eq_true_eq]

theorem placed_nd (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) : (placed L p x w).Nodup := by
  refine (tagged_nd L p x _ ?_).filter _
  intro i hi y hy
  have ha : replayAt L p x (permanents x.P w) i ∈
      layer L p x w (rounds L p x (permanents x.P w)) := final_mem hi
  exact ((layer_valid p x L w hr hg ha).1.lohi _ hy).trans (Gap.bounded hr hg ha _ hy)

def single : Tag d x.t → Option (Path.Index d x.t × Part d x.t)
  | (i,[I]) => some (i,I)
  | _ => none

theorem single_eq {z : Tag d x.t} {q : Path.Index d x.t × Part d x.t} :
    single x z = some q ↔ z = (q.1,[q.2]) := by
  rcases q with ⟨i,I⟩
  rcases z with ⟨j,_|⟨J,_|⟨K,r⟩⟩⟩ <;> simp [single]

def isolated : List (Path.Index d x.t × Part d x.t) :=
  (tagged L p x ∅).filterMap (single x)

theorem isolated_map : (isolated L p x).map Prod.snd = D9.singles L p x := by
  rw [isolated,List.map_filterMap,D9.singles,← tagged_map,List.filterMap_map]
  apply List.filterMap_congr
  rintro ⟨j,_|⟨J,_|⟨K,r⟩⟩⟩ _ <;> rfl

theorem isolated_mem {z : Path.Index d x.t × Part d x.t} :
    z ∈ isolated L p x ↔ z.1 ∈ indices L p x ∅ ∧
      [z.2] ∈ split L p x (replayAt L p x ∅ z.1) := by
  simp only [isolated,List.mem_filterMap,single_eq,exists_eq_right,tagged_mem]

theorem isolated_nd (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) : (isolated L p x).Nodup := by
  refine List.Nodup.filterMap (fun z z' q h h' => (single_eq x |>.mp h).trans
    (single_eq x |>.mp h').symm) (tagged_nd L p x ∅ ?_)
  intro i hi y hy
  have ha := final_mem hi
  change _ ∈ P23.sentinel L p x (rounds L p x ∅) at ha
  have hv := (P23.sentinel_valid L p x hr hg ha).1
  have hp := P3.separated hv.gap hv.lohi
  obtain ⟨z,hz,_,he⟩ := (P23.sentinel_protected L p x hr hg ha).last
  obtain ⟨l,hl⟩ := List.getLast?_eq_some_iff.mp hz
  have hyo := hv.lohi _ hy
  have hzo := hv.lohi z (by rw [hl]; simp)
  rw [hl] at hy hp
  rcases List.mem_append.mp hy with hy|hy
  · have := (List.pairwise_append.mp hp).2.2 y hy z List.mem_cons_self
    omega
  · rw [List.mem_singleton.mp hy]
    omega

open Classical in
def localPositions (n : Name L p x) :=
  (isolated L p x).filter fun z => decide (D9.fits L p x n z.2)

theorem local_map (n : Name L p x) :
    (localPositions L p x n).map Prod.snd = fiber L p x n := by
  classical
  rw [fiber,← isolated_map,List.filter_map]
  rfl

theorem local_mem (n : Name L p x) {z : Path.Index d x.t × Part d x.t} :
    z ∈ localPositions L p x n ↔
      (z.1 ∈ indices L p x ∅ ∧ [z.2] ∈ split L p x (replayAt L p x ∅ z.1)) ∧
        D9.fits L p x n z.2 := by
  classical
  simp only [localPositions,List.mem_filter,isolated_mem,decide_eq_true_eq]

end Tags


section Positions

/-- Translate a list index through a forgetful map. The map need not
be injective on the list, which is why the original index matters. -/
theorem recover {α β : Type} {l : List (α × β)} {s : List β}
    (h : l.Nodup) (he : l.map Prod.snd = s) :
    ∃ e : Fin s.length ≃ {z // z ∈ l}, ∀ i, (e i).val.2 = s.get i := by
  classical
  subst s
  let u : Fin l.length → {z // z ∈ l} := fun i => ⟨l.get i,List.get_mem _ _⟩
  have hu : Function.Bijective u := by
    constructor
    · exact fun _ _ he => (List.nodup_iff_injective_get.mp h) (congrArg Subtype.val he)
    · rintro ⟨z,hz⟩
      obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hz
      exact ⟨i,rfl⟩
  refine ⟨(finCongr (List.length_map Prod.snd)).trans (Equiv.ofBijective u hu),?_⟩
  intro i
  change (l.get (Fin.cast (List.length_map Prod.snd) i)).2 = _
  simp

variable (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)

theorem placements (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) :
    ∃ e : Fin (D8.placements L p x w).length ≃ {z // z ∈ placed L p x w},
      ∀ i, (e i).val.2 = (D8.placements L p x w).get i :=
  recover (placed_nd L p x w hr hg) (placed_map L p x w)

theorem singles (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) :
    ∃ e : Fin (D9.singles L p x).length ≃ {z // z ∈ isolated L p x},
      ∀ i, (e i).val.2 = (D9.singles L p x).get i :=
  recover (isolated_nd L p x hr hg) (isolated_map L p x)

theorem fibers (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) (n : Name L p x) :
    ∃ e : Fin (fiber L p x n).length ≃ {z // z ∈ localPositions L p x n},
      ∀ i, (e i).val.2 = (fiber L p x n).get i :=
  recover ((isolated_nd L p x hr hg).filter _) (local_map L p x n)

open Classical in
def records := (placed L p x w).filter fun z =>
  decide (D8.zGrade z.2 ≤ H p x ∧ D9.allRecorded z.2)

theorem records_map :
    (records L p x w).map Prod.snd = recorded L p x w := by
  classical
  rw [recorded,← placed_map,List.filter_map]
  rfl

theorem recorded_positions (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) :
    ∃ e : Fin (recorded L p x w).length ≃ {z // z ∈ records L p x w},
      ∀ i, (e i).val.2 = (recorded L p x w).get i :=
  recover ((placed_nd L p x w hr hg).filter _) (records_map L p x w)

end Positions

end CritFPTAS.CA1V2J.P21.Occurrence
end
