import CritFPTAS.CA1V2_P16_alt_opusPI_Tube
import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P3
import CritFPTAS.CA1V2_P4
import CritFPTAS.CA1V2_P5
import CritFPTAS.CA1V2_P6
import CritFPTAS.CA1V2_P7_Reduction
import CritFPTAS.CA1V2_P16K3_Norm_cx_Prices
import CritFPTAS.CA1V2_P16_alt_codex2
import CritFPTAS.CA1V2_P16_alt_agy_Sources
import CritFPTAS.CA1V2_P16_alt_agy_W2ReqComp

/-! # Initial paid walls of arbitrary degree

The selected witness is in the g-enlargement of the original fixed span.
Closing the paid sites costs at most one further gap on the right. For an
initially finished source there are no rows, so two separated walls cannot
belong to one connected component. See words.md:136–142, combination.md:110.
The D4 grouping and menu lemmas adapt P7_alt_codex2 and P16K2S.Unmarked.
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.InitialWall
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words Predict P16 P16K P16K2 P16K2S
open scoped Classical
open D2 CA1V2J.P3.Cut P21.Path P21.Slice
set_option maxHeartbeats 1100000
set_option maxRecDepth 4096
set_option autoImplicit false
open Finset MeasureTheory AH ReadoutAsm CA2 SC.Phi SC.Words D2 P3

set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
variable {d m g t R i : ℕ} {U P : Finset ℕ} {s : Source d t} {u z : D2.Span}

abbrev region (z : D2.Span) := Icc z.1 z.2
def Apart (g : ℕ) (u v : D2.Span) := u.2 + g < v.1
def Within (u v : D2.Span) := v.1 ≤ u.1 ∧ u.2 ≤ v.2

private theorem Within.sub (h : Within u z) : region u ⊆ region z :=
  Icc_subset_Icc h.1 h.2

private theorem enclosed_iff : D4.enclosed z u = true ↔ Within u z := decide_eq_true_iff

private theorem inside_iff : D4.inside z i = true ↔ i ∈ region z := by
  simp [D4.inside,region]

private theorem separated_spans (hu : ∀ i ∈ U, i ≤ t) :
    (spans g t U).Pairwise (Apart g) := by
  have h : (spans g t U).Pairwise (fun a b => a.1 < b.1) := by
    unfold spans
    rw [List.pairwise_map]
    exact (runStarts _).sortedLT_sort.pairwise
  refine h.imp_of_mem ?_
  intro a b ha hb hab
  have ia := mem_spans.mp ha
  have ib := mem_spans.mp hb
  unfold Apart
  by_contra hn
  have he := ia.gap hu (ib.ends hu).1 ⟨by omega,by omega⟩
  exact hab.ne (congrArg Prod.fst (ia.unique ib he (mem_Icc.mpr ⟨le_rfl,ib.ord⟩)))

private theorem point_close (g : ℕ) (hi : i ∈ U) (ht : i ≤ t) : i ∈ closeSet g t U :=
  mem_filter.mpr ⟨mem_range.mpr (by omega),i,hi,i,hi,le_rfl,le_rfl,by omega⟩

private theorem expand_close {V : Finset ℕ} (hv : U ⊆ closeSet g t V) :
    closeSet g t U ⊆ closeSet g t V := by
  intro i hi
  obtain ⟨ht,a,ha,b,hb,hai,hib,hg⟩ := mem_filter.mp hi
  obtain ⟨_,c,hc,d,hd,hca,had,hcd⟩ := mem_filter.mp (hv ha)
  obtain ⟨_,e,he,f,hf,heb,hbf,hef⟩ := mem_filter.mp (hv hb)
  refine mem_filter.mpr ⟨ht,?_⟩
  by_cases h : i ≤ d
  · exact ⟨c,hc,d,hd,by omega,h,hcd⟩
  by_cases h' : e ≤ i
  · exact ⟨e,he,f,hf,h',by omega,hef⟩
  exact ⟨d,hd,e,he,by omega,by omega,by omega⟩

private theorem owner (hz : z ∈ spans g t U) {V : Finset ℕ} (hv : U ⊆ closeSet g t V) :
    ∃ b ∈ spans g t V, Within z b := by
  have e := mem_spans.mp hz
  have ht : z.1 ∈ region z := mem_Icc.mpr ⟨le_rfl,e.ord⟩
  obtain ⟨b,hb,h⟩ := exists_interval (expand_close hv (e.fill ht))
  exact ⟨b,hb,(mem_spans.mp hb).contains h ht (e.fill.trans (expand_close hv))⟩

def sliceSites (ws : List D2.Span) (b : D2.Span) :=
  (ws.filter (D4.enclosed b)).toFinset.biUnion region

private theorem slice_mem {ws : List D2.Span} {b : D2.Span} :
    i ∈ sliceSites ws b ↔ ∃ a ∈ ws, Within a b ∧ i ∈ region a := by
  simp [sliceSites,enclosed_iff,and_assoc]

private theorem reslice {b : D2.Span} :
    z ∈ spans g t (sliceSites (spans g t U) b) ↔ z ∈ spans g t U ∧ Within z b := by
  let S := sliceSites (spans g t U) b
  have hs : S ⊆ closeSet g t U := by
    intro j hj
    obtain ⟨a,ha,_,hj⟩ := slice_mem.mp hj
    exact (mem_spans.mp ha).fill hj
  have lim : ∀ i ∈ S, i ≤ t :=
    fun i h => Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp (hs h)).1)
  have incl {a} (ha : a ∈ spans g t U) (hab : Within a b) :
      region a ⊆ closeSet g t S := by
    intro j hj
    have hm : j ∈ S := slice_mem.mpr ⟨a,ha,hab,hj⟩
    exact point_close _ hm (lim j hm)
  constructor
  · intro hz
    obtain ⟨a,ha,hza⟩ := owner hz hs
    have iz := mem_spans.mp hz
    obtain ⟨y,hy,hyb,hly⟩ := slice_mem.mp (iz.ends lim).1
    have hll : z.1 ∈ region z := mem_Icc.mpr ⟨le_rfl,iz.ord⟩
    have e := (mem_spans.mp ha).unique (mem_spans.mp hy) (hza.sub hll) hly
    subst y
    have haz : Within a z := iz.contains hll hly (incl ha hyb)
    have he : z = a := Prod.ext (le_antisymm haz.1 hza.1) (le_antisymm hza.2 haz.2)
    rw [he]
    exact ⟨ha,hyb⟩
  · rintro ⟨hz,hzb⟩
    have iz := mem_spans.mp hz
    exact mem_spans.mpr ⟨iz.ord,incl hz hzb,
      iz.pred.imp_right fun h hh => h (expand_close hs hh), fun hh => iz.succ (expand_close hs hh)⟩


def attach (g : ℕ) (P U : Finset ℕ) (a : D2.Span) : Finset ℕ :=
  if Disjoint U (region a) then ∅
  else match witOf g P a with
  | some o => Icc (min a.1 o) (max a.2 o)
  | none => ∅

def paidSites (g t : ℕ) (P U : Finset ℕ) :=
  (fixedSpans g t P U).toFinset.biUnion (attach g P U)

def wallsAt (g t : ℕ) (P U : Finset ℕ) (b : D2.Span) :=
  spans g t (sliceSites (spans g t (paidSites g t P U)) b)

def pieces (g t : ℕ) (P U : Finset ℕ) :=
  (spans g t (U ∪ P)).flatMap (wallsAt g t P U)

structure Bounds (t : ℕ) (P U : Finset ℕ) : Prop where
  zero : 0 ∈ P
  last : t ∈ P
  ub : ∀ i ∈ U, i ≤ t
  pb : ∀ i ∈ P, i ≤ t

namespace Bounds
variable (h : Bounds t P U)
include h

private theorem ends : ∀ i ∈ insert 0 (insert t U), i ≤ t := by
  simp only [mem_insert]
  rintro i (rfl|rfl|hi)
  · omega
  · exact le_rfl
  · exact h.ub i hi

private theorem all : ∀ i ∈ U ∪ P, i ≤ t :=
  fun i hi => (mem_union.mp hi).elim (h.ub i) (h.pb i)

private theorem hull {a : D2.Span} (ha : a ∈ fixedSpans g t P U)
    (hm : ¬Disjoint U (region a)) :
    ∃ o ∈ P, attach g P U a = Icc (min a.1 o) (max a.2 o) ∧
      region a ⊆ attach g P U a ∧ attach g P U a ⊆ closeSet g t (U ∪ P) := by
  obtain ⟨ha,hw⟩ := List.mem_filter.mp ha
  obtain ⟨o,he⟩ := Option.isSome_iff_exists.mp hw
  have ho : o ∈ P ∧ InEnl g a o := by
    unfold witOf at he
    split at he
    · rename_i ht
      cases he
      exact mem_filter.mp (min'_mem _ ht)
    · contradiction
  have ia := mem_spans.mp ha
  have hsub : insert 0 (insert t U) ⊆ U ∪ P := by
    simp [insert_subset_iff,h.zero,h.last]
  obtain ⟨l,r⟩ := ia.ends h.ends
  have hp := mem_union_right U ho.1
  have ha' := ia.ord
  have ht := h.pb _ ho.1
  have hb := ia.le
  obtain ⟨h₁,h₂⟩ := ho.2
  refine ⟨o,ho.1,?_,?_,?_⟩
  · simp [attach,hm,he]
  · rw [attach,if_neg hm,he]
    exact Icc_subset_Icc (min_le_left _ _) (le_max_left _ _)
  · rw [attach,if_neg hm,he]
    intro j hj
    change j ∈ Icc (min a.1 o) (max a.2 o) at hj
    rw [mem_Icc] at hj
    rcases lt_or_ge j a.1 with hl|hl
    · exact mem_filter.mpr ⟨mem_range.mpr (by omega),o,hp,a.1,hsub l,by omega,by omega,h₁⟩
    rcases lt_or_ge a.2 j with hr|hr
    · exact mem_filter.mpr ⟨mem_range.mpr (by omega),a.2,hsub r,o,hp,by omega,by omega,h₂⟩
    obtain ⟨hj,u,hu,v,hv,hh⟩ := mem_filter.mp (ia.fill (mem_Icc.mpr ⟨hl,hr⟩))
    exact mem_filter.mpr ⟨hj,u,hsub hu,v,hsub hv,hh⟩

private theorem covered : paidSites g t P U ⊆ closeSet g t (U ∪ P) := by
  intro j hj
  obtain ⟨a,ha,hj⟩ := mem_biUnion.mp hj
  by_cases hm : Disjoint U (region a)
  · simp [attach,hm] at hj
  obtain ⟨_,_,_,_,hh⟩ := h.hull (List.mem_toFinset.mp ha) hm
  exact hh hj

private theorem paid_bound : ∀ i ∈ paidSites g t P U, i ≤ t :=
  fun _ hi => Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp (h.covered hi)).1)

private theorem piece_iff : z ∈ pieces g t P U ↔ z ∈ spans g t (paidSites g t P U) := by
  rw [pieces,List.mem_flatMap]
  constructor
  · rintro ⟨b,_,hz⟩
    exact (reslice.mp hz).1
  · intro hz
    obtain ⟨b,hb,hzb⟩ := owner hz h.covered
    exact ⟨b,hb,reslice.mpr ⟨hz,hzb⟩⟩

private theorem apart : (pieces g t P U).Pairwise (Apart g) := by
  have part (b) : (wallsAt g t P U b).Pairwise (Apart g) := by
    apply separated_spans
    intro i hi
    obtain ⟨a,ha,_,hj⟩ := slice_mem.mp hi
    exact (mem_Icc.mp hj).2.trans (mem_spans.mp ha).le
  have pair := separated_spans (g := g) h.all
  unfold pieces
  generalize spans g t (U ∪ P) = bs at pair ⊢
  induction bs with
  | nil => exact .nil
  | cons b bs ih =>
    obtain ⟨hh,ht⟩ := List.pairwise_cons.mp pair
    rw [List.flatMap_cons,List.pairwise_append]
    refine ⟨part _,ih ht,?_⟩
    intro a ha z hz
    obtain ⟨c,hc,hz⟩ := List.mem_flatMap.mp hz
    have hab := (reslice.mp ha).2
    have hzc := (reslice.mp hz).2
    have := hh c hc
    unfold Within at hab hzc
    unfold Apart at *
    omega

private theorem anchored (hz : z ∈ pieces g t P U) :
    z.1 ≤ z.2 ∧ z.2 ≤ t ∧ ∃ o ∈ P, o ∈ region z := by
  have iz := mem_spans.mp (h.piece_iff.mp hz)
  refine ⟨iz.ord,iz.le,?_⟩
  obtain ⟨a,ha,hi⟩ := mem_biUnion.mp (iz.ends h.paid_bound).1
  have hm : ¬ Disjoint U (region a) := by
    intro he
    simp [attach,he] at hi
  obtain ⟨o,ho,he,_⟩ := h.hull (List.mem_toFinset.mp ha) hm
  have sub : attach g P U a ⊆ paidSites g t P U := fun j hj => mem_biUnion.mpr ⟨a,ha,hj⟩
  have hc : attach g P U a ⊆ closeSet g t (paidSites g t P U) :=
    fun j hj => point_close _ (sub hj) (h.paid_bound j (sub hj))
  rw [he] at hi hc
  obtain ⟨hl,hr⟩ := iz.contains (mem_Icc.mpr ⟨le_rfl,iz.ord⟩) hi hc
  exact ⟨o,ho,mem_Icc.mpr ⟨hl.trans (min_le_right _ _),(le_max_right _ _).trans hr⟩⟩

private theorem assigned (ha : u ∈ fixedSpans g t P U) (hm : ¬Disjoint U (region u)) :
    ∃ z ∈ pieces g t P U, Within u z := by
  obtain ⟨_,_,_,sub,_⟩ := h.hull ha hm
  have hs := sub.trans (show attach g P U u ⊆ paidSites g t P U from
    fun j hj => mem_biUnion.mpr ⟨u,List.mem_toFinset.mpr ha,hj⟩)
  have h0 := (mem_spans.mp (List.mem_filter.mp ha).1).ord
  have hl : u.1 ∈ region u := mem_Icc.mpr ⟨le_rfl,h0⟩
  have hcl : region u ⊆ closeSet g t (paidSites g t P U) :=
    fun j hj => point_close _ (hs hj) (h.paid_bound j (hs hj))
  obtain ⟨z,hz,hj⟩ := exists_interval (hcl hl)
  exact ⟨z,h.piece_iff.mpr hz,(mem_spans.mp hz).contains hj hl hcl⟩

end Bounds

def Finished (g R : ℕ) (P : Finset ℕ) (s : Source d t) : Prop :=
  unfinishedAny ((spans g t (support R s ∪ P)).map (item R s P)) = false

private theorem Finished.blocked (hf : Finished g R P s)
    (hz : z ∈ spans g t (support R s ∪ P)) : ¬Disjoint P (region z) := by
  intro h
  have e := (List.any_eq_false.mp hf) _ (List.mem_map_of_mem hz)
  rw [item,if_pos h] at e
  change ¬ (lastState s z.2).unfinished = true at e
  unfold lastState at e
  split at e
  · dsimp only at e
    split at e <;> exact e rfl
  · exact e rfl

private theorem Finished.words (hf : Finished g R P s) :
    SC.Phi.words ((spans g t (support R s ∪ P)).map (item R s P)) = [] := by
  have hb := fun z hz => hf.blocked (z := z) hz
  generalize spans g t (support R s ∪ P) = l at hb ⊢
  induction l with
  | nil => rfl
  | cons a l ih =>
    have he := ih (fun z hz => hb z (List.mem_cons_of_mem _ hz))
    rw [List.map_cons,item,if_neg (hb _ (List.mem_cons_self ..))]
    exact he

private theorem Finished.locate (hf : Finished g R P s) (hg : 1 ≤ g)
    (h : Bounds t P (support R s)) (hi : i ∈ support R s) :
    ∃ z ∈ pieces g t P (support R s), i ∈ region z := by
  let B := insert 0 (insert t (support R s))
  have hm : i ∈ B := mem_insert_of_mem (mem_insert_of_mem hi)
  obtain ⟨a,ha,hia⟩ := exists_interval (point_close g hm (h.ub i hi))
  have hw : (witOf g P a).isSome := by
    by_contra hn
    have he := (free_iff hg h.ends h.pb).mpr ⟨ha,hn⟩
    have hBS : B ∪ P = support R s ∪ P := by
      ext j
      simp only [B,mem_union,mem_insert]
      have := h.zero
      have := h.last
      grind
    change a ∈ spans g t (B ∪ P) ∧ _ at he
    rw [hBS] at he
    exact hf.blocked he.1 he.2
  have haf : a ∈ fixedSpans g t P (support R s) := List.mem_filter.mpr ⟨ha,hw⟩
  obtain ⟨z,hz,haz⟩ := h.assigned haf (fun ht => disjoint_left.mp ht hi hia)
  exact ⟨z,hz,haz.sub hia⟩

def block (d : ℕ) (z : D2.Span) : D4.Block d := ⟨[],.ob z.1 z.2 []⟩

private theorem Finished.group (hf : Finished g R P s) {a : Replay d t}
    (hw : a.work = (spans g t (support R s ∪ P)).map (item R s P))
    (hp : a.walls = spans g t (paidSites g t P (support R s))) :
    D4.group g a a.work [] = [(pieces g t P (support R s)).map (block d)] := by
  have he (z : D2.Span) : D4.wallBlocks g a z.1 z.2 [] [] =
      (wallsAt g t P (support R s) z).map (block d) := by
    have hz : D4.wallSpans g a z.1 z.2 false = wallsAt g t P (support R s) z := by
      unfold D4.wallSpans
      rw [hp]
      rfl
    simp only [D4.wallBlocks,List.isEmpty_nil,Bool.not_true,hz]
    cases wallsAt g t P (support R s) z <;> rfl
  have hb := fun z hz => hf.blocked (z := z) hz
  rw [hw,pieces]
  generalize spans g t (support R s ∪ P) = l at hb ⊢
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ht := ih (fun z hz => hb z (List.mem_cons_of_mem _ hz))
    rw [List.map_cons,item,if_neg (hb _ (List.mem_cons_self ..)),D4.group]
    simp only [he,ht,List.flatMap_cons,List.map_append,List.map_singleton]

section Decorate
open D4 P7 P16.P16K2S.Unmarked
variable (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t) (hd : 2 ≤ d)
    (a : Replay d x.t)

private theorem product_singletons {α γ : Type} (f : α → γ) (l : List α) :
    D4.product (l.map fun z => [f z]) = [l.map f] := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [D4.product,ih]

private theorem decorate_eq (w' : Word d x.t) (zs : List D2.Span) :
    decorate L p x w' (zs.map (Unmarked.slice L.block.g p.R a)) = [zs.map (part L p x w hd a)] := by
  classical
  let F := frame L.block.g p.R a (slot0 hd)
  have hw (ds) (rs) (z) : wire x w' ds rs (F z) = [F z] := rfl
  have hm : matrix (zs.map F) = [] := by
    have he : ∀ z, D4.rows (F z).recd = [] := fun _ => rfl
    unfold matrix
    rw [List.flatMap_map]
    simp [he]
  have hc : cyclesOK ([] : List (Inc d)) := by simp [cyclesOK]
  have he (z) : emit L x w' [] (F z) = part L p x w hd a z := part_eq L p x w hd a w' z
  unfold decorate
  simp only [List.map_map,Function.comp_def,frame_eq L p x w' hd,product_singletons,
    List.flatMap_cons,List.flatMap_nil,List.append_nil]
  rw [show frame L.block.g p.R a (slot0 hd) = F from rfl]
  simp only [hw,product_singletons,List.filterMap_cons,hm,if_pos hc,List.map_map,
    Function.comp_def,he]
  rfl

private theorem menu_eq (zs : List D2.Span) :
    menus L p x (zs.map (Unmarked.slice L.block.g p.R a)) = {zs.map (part L p x w hd a)} := by
  classical
  ext c
  simp only [menus,mem_biUnion,mem_univ,true_and,List.mem_toFinset,
    fun w' => decorate_eq L p x w hd a w' zs,List.mem_singleton,mem_singleton]
  exact ⟨fun ⟨_,he⟩ => he, fun he => ⟨w,he⟩⟩

end Decorate
section Assembly
open D3 D4 P7

variable (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)
    (hd : 2 ≤ d) (Q : Quadrature d m) (ρ : Fin x.t → Fin m) (s : Source d x.t)

local notation "P₀" => (permanents x.P w)
local notation "B₀" => (insert 0 (insert x.t P₀))
local notation "a₀" => (start L p x P₀ s)
local notation "W₀" => (pieces L.block.g x.t B₀ (support p.R s))

private theorem bounds (hs : s ∈ original x) : Bounds x.t B₀ (support p.R s) := by
  obtain ⟨h0,ht⟩ := SCB25.mem_permBare_ends x.P w
  have he : B₀ = P₀ := by unfold permanents SCB25.piBare; rw [insert_eq_of_mem ht,insert_eq_of_mem h0]
  rw [he]
  exact ⟨h0,ht,support_bound hs,perm_bound x w⟩


end Assembly

private theorem near {i : ℕ} (h : Bounds t P U) (hi : i ∈ paidSites g t P U) :
    ∃ u ∈ insert 0 (insert t U), u ≤ i+g ∧ i ≤ u+g := by
  obtain ⟨a,ha,hi⟩ := mem_biUnion.mp hi
  obtain ⟨ha,hw⟩ := List.mem_filter.mp (List.mem_toFinset.mp ha)
  obtain ⟨o,he⟩ := Option.isSome_iff_exists.mp hw
  have ho : o ∈ P ∧ InEnl g a o := by
    unfold witOf at he
    split at he
    · rename_i ht
      cases he
      exact mem_filter.mp (min'_mem _ ht)
    · contradiction
  simp only [attach,he] at hi
  split at hi
  · contradiction
  rw [mem_Icc] at hi
  have ha' := P3.mem_spans.mp ha
  obtain ⟨hl,hr⟩ := ha'.ends h.ends
  have he' := ho.2
  unfold InEnl at he'
  by_cases hlo : i < a.1
  · exact ⟨a.1,hl,by omega,by omega⟩
  by_cases hhi : a.2 < i
  · exact ⟨a.2,hr,by omega,by omega⟩
  obtain ⟨_,u,hu,v,_,h₁,h₂,h₃⟩ := mem_filter.mp
    (ha'.fill (mem_Icc.mpr ⟨Nat.le_of_not_lt hlo,Nat.le_of_not_lt hhi⟩))
  exact ⟨u,hu,by omega,by omega⟩

theorem width (h : Bounds t P U) (hz : z ∈ pieces g t P U) :
    z.2+1-z.1 ≤ (U.card+2) * (3*g+1) := by
  let V := insert 0 (insert t U)
  have hsub : Icc z.1 z.2 ⊆ V.biUnion (fun j => Icc (j-g) (j+2*g)) := by
    intro i hi
    obtain ⟨_,a,ha,b,_,h₁,h₂,h₃⟩ := mem_filter.mp ((P3.mem_spans.mp (h.piece_iff.mp hz)).fill hi)
    obtain ⟨u,hu,h₄,h₅⟩ := near h ha
    exact mem_biUnion.mpr ⟨u,hu,mem_Icc.mpr ⟨by omega,by omega⟩⟩
  rw [← Nat.card_Icc]
  have hv : V.card ≤ U.card+2 := (card_insert_le ..).trans
    (Nat.add_le_add_right (card_insert_le ..) _)
  exact (card_le_card hsub).trans ((card_biUnion_le_card_mul _ _ (3*g+1)
    (fun j _ => by rw [Nat.card_Icc]; omega)).trans (Nat.mul_le_mul_right _ hv))


section Connectivity
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par)
    (x : Instc d) (w : Word d x.t) (a : Replay d x.t)
local notation "L₀" => (plan hd Q ε h)
local notation "I₀" => (Unmarked.part L₀ p x w hd a)

private theorem noRows (zs : List D2.Span) :
    P7.ordered x (zs.map I₀) = [] := by
  induction zs with
  | nil => rfl
  | cons y zs ih => exact ih

private theorem noReads (zs : List D2.Span) (c : List (Part d x.t)) :
    ¬Reads hd Q ε h x w (zs.map I₀) c := by
  rintro ⟨r,hr,_⟩
  rw [noRows] at hr
  contradiction

private theorem padded {i : Fin (x.t+1)} {y : D2.Span}
    (hy : y.1 ≤ y.2) (ht : y.2 ≤ x.t) (hi : i ∈ Fibre.sites L₀ (I₀ y)) :
    y.1 - 1 ≤ i.val ∧ i.val ≤ y.2 + (L₀).block.g - 1 := by
  have hg : 1 ≤ (L₀).block.g := le_trans (by decide : 1 ≤ 6) (le_max_left _ _)
  rcases mem_insert.mp hi with hi|hi
  · have he := congrArg Fin.val hi
    change i.val = min x.t y.1 at he
    omega
  have hs : i.val ∈ padIv (L₀).block.g y.1 y.2 ∪ ∅ ∪ ∅ := (mem_filter.mp hi).2
  rw [union_empty,union_empty] at hs
  exact mem_Icc.mp hs

private theorem footIn {i : Fin (x.t+1)} {zs : List D2.Span}
    (hi : i ∈ Fibre.footprint L₀ (zs.map I₀)) : ∃ y ∈ zs, i ∈ Fibre.sites L₀ (I₀ y) := by
  induction zs with
  | nil => contradiction
  | cons y ys ih =>
    rcases mem_union.mp hi with hi|hi
    · exact ⟨y,List.mem_cons_self,hi⟩
    obtain ⟨z,hz,h⟩ := ih hi
    exact ⟨z,List.mem_cons_of_mem _ hz,h⟩

theorem single {zs : List D2.Span} (hh : zs.Pairwise (Apart (L₀).block.g))
    (hv : ∀ y ∈ zs, y.1 ≤ y.2 ∧ y.2 ≤ x.t)
    (hc : IsComp hd Q ε h p x w (zs.map I₀)) : ∃ z, zs = [z] := by
  cases zs with
  | nil => exact (hc.1 rfl).elim
  | cons y ys =>
    by_cases hn : ys = []
    · exact ⟨y,by rw [hn]⟩
    have e := hc.2.2 ([y].map I₀) (ys.map I₀) (List.Perm.refl _) (by simp) (by simp [hn])
    rcases e with he|he|he
    · exfalso
      apply he
      apply (altAgy.disjoint_footprint'_iff ..).mpr
      refine ⟨disjoint_left.mpr ?_,?_⟩
      · intro i hi hj
        obtain ⟨u,hu,hi⟩ := footIn hd Q ε h p x w a hi
        rw [List.mem_singleton.mp hu] at hi
        obtain ⟨z,hz,hj⟩ := footIn hd Q ε h p x w a hj
        obtain ⟨hy,ht⟩ := hv y List.mem_cons_self
        obtain ⟨hzy,hzt⟩ := hv _ (List.mem_cons_of_mem _ hz)
        have h₁ := padded hd Q ε h p x w a hy ht hi
        have h₂ := padded hd Q ε h p x w a hzy hzt hj
        have hsep := (List.pairwise_cons.mp hh).1 z hz
        unfold Apart at hsep
        have hg : 1 ≤ (L₀).block.g := le_trans (by decide : 1 ≤ 6) (le_max_left _ _)
        obtain ⟨_,hm⟩ := h₁
        obtain ⟨hp,_⟩ := h₂
        omega
      · have hm : altAgy.matDarts x ([y].map I₀) = ∅ := rfl
        rw [hm]
        exact disjoint_empty_left _
    · exact (noReads hd Q ε h p x w a _ _ he).elim
    · exact (noReads hd Q ε h p x w a _ _ he).elim

end Connectivity

section Placement
open D3 D4 Unmarked
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par)
    (x : Instc d) (w : Word d x.t) (hx : OK (plan hd Q ε h).K ε p x)
local notation "L₀" => (plan hd Q ε h)
local notation "C₀" => (D8.placements L₀ p x w)
local notation "P₀" => (permanents x.P w)
local notation "B₀" => (insert 0 (insert x.t P₀))
local notation "Ω₀" => (Comp hd Q ε h p x w)
local notation "E₀" => (P1.ePl hd Q ε h p x w hx)
local notation "n₀" => (P4cx.degree hd Q ε h p x w)

def initial (γ : Ω₀) : Prop := (E₀ γ.1).1.1.2 = []

private def src (γ : Ω₀) := (E₀ γ.1).1.1.1.src
local notation "s₀" => (src hd Q ε h p x w hx)

private theorem split_initial (s : Source d x.t) (c : List (Part d x.t)) (hn : c ≠ [])
    (hc : c ∈ split L₀ p x (start L₀ p x P₀ s)) :
    let a := start L₀ p x P₀ s
    let zs := pieces (L₀).block.g x.t B₀ (support p.R s)
    Finished (L₀).block.g p.R B₀ s ∧ s.occurrence ≠ [0] ∧ c = zs.map (part L₀ p x w hd a) := by
  let a := start L₀ p x P₀ s
  let zs := pieces (L₀).block.g x.t B₀ (support p.R s)
  unfold split at hc
  split at hc
  · contradiction
  rename_i hf
  split at hc
  · exact (hn (List.mem_singleton.mp hc)).elim
  rename_i ha
  have hf' : Finished (L₀).block.g p.R B₀ s := Bool.eq_false_iff.mpr hf
  have hg' : group (L₀).block.g a a.work [] = [zs.map (block d)] := hf'.group rfl rfl
  have hr : (zs.map (block d)).map (restrictTo (L₀).block.g p.R a) =
      zs.map (Unmarked.slice (L₀).block.g p.R a) := by rw [List.map_map]; rfl
  obtain ⟨bs,hbs,hc⟩ := List.mem_flatMap.mp hc
  change bs ∈ group (L₀).block.g a a.work [] at hbs
  rw [hg'] at hbs
  obtain rfl := List.mem_singleton.mp hbs
  change c ∈ (D4.menus L₀ p x ((zs.map (block d)).map (D4.restrictTo (L₀).block.g p.R a))).toList.filter (fun c => !c.isEmpty) at hc
  rw [hr,menu_eq L₀ p x w hd,Finset.toList_singleton] at hc
  exact ⟨hf',ha,List.mem_singleton.mp (List.mem_filter.mp hc).1⟩

private theorem route (γ : Ω₀) (hi : initial hd Q ε h p x w hx γ) :
    s₀ γ ∈ original x ∧ (C₀).get γ.1 ∈ split L₀ p x (start L₀ p x P₀ (s₀ γ)) := by
  obtain ⟨ht,hc⟩ := tag_spec hd Q ε h p x w hx γ
  have he : replayAt L₀ p x P₀ (E₀ γ.1).1.1 = start L₀ p x P₀ (s₀ γ) := by
    unfold initial at hi
    rw [replayAt,hi]
    rfl
  rw [he] at hc
  exact ⟨((mem_indices L₀ p x P₀).mp ht).1.mem,(List.mem_filter.mp hc).1⟩

private theorem recover (γ β : Ω₀) (hγ : initial hd Q ε h p x w hx γ)
    (hβ : initial hd Q ε h p x w hx β) (he : s₀ γ = s₀ β) : γ = β := by
  have eq : (E₀ γ.1).1.1 = (E₀ β.1).1.1 :=
    Prod.ext (altAgy.W2.recipe_src_injective he) (hγ.trans hβ.symm)
  have h₁ := (route hd Q ε h p x w hx γ hγ).2
  have h₂ := (route hd Q ε h p x w hx β hβ).2
  rw [he] at h₁
  apply Subtype.ext
  apply (E₀).injective
  apply Subtype.ext
  refine Prod.ext eq ?_
  rw [P1.ePl_spec,P1.ePl_spec]
  exact (split_initial hd Q ε h p x w _ _ γ.2.1 h₁).2.2.trans
    (split_initial hd Q ε h p x w _ _ β.2.1 h₂).2.2.symm

def radius (g k : ℕ) := 4 * k * (3*g+1)

private theorem fit (hw : x.P.live w) (γ : Ω₀) (hi : initial hd Q ε h p x w hx γ) :
    0 < n₀ γ ∧ ∃ z : D2.Span, z.1 ≤ z.2 ∧ z.2 ≤ x.t ∧
      z.2+1-z.1 ≤ radius (L₀).block.g (n₀ γ) ∧ support p.R (s₀ γ) ⊆ region z ∧
      (∃ o ∈ P₀, o ∈ region z) ∧ (C₀).get γ.1 =
        [part L₀ p x w hd (start L₀ p x P₀ (s₀ γ)) z] := by
  obtain ⟨hs,hc⟩ := route hd Q ε h p x w hx γ hi
  obtain ⟨hf,hn,he⟩ := split_initial hd Q ε h p x w _ _ γ.2.1 hc
  obtain ⟨ht,hb⟩ := tag_spec hd Q ε h p x w hx γ
  have ha := (P7.placement_grade p x hd Q ε h hx w hw (P21.Slice.final_mem ht) hb).1
  rw [P21.Slice.source_eq] at ha
  have eq : n₀ γ = P16.altCodex2.degree p.R (s₀ γ) := congrArg altAgy.degTotal ha
  have hk : 0 < n₀ γ := eq.symm ▸ P16.altCodex2.degree_pos hx.1 hs hn
  have hg : 1 ≤ (L₀).block.g := le_trans (by decide : 1 ≤ 6) (le_max_left _ _)
  have H := bounds p x w (s₀ γ) hs
  have Hc := γ.2
  rw [he] at Hc
  obtain ⟨z,hz⟩ := single hd Q ε h p x w _ H.apart
    (fun y hy => ⟨(H.anchored hy).1,(H.anchored hy).2.1⟩) Hc
  have hz' : z ∈ pieces (L₀).block.g x.t B₀ (support p.R (s₀ γ)) := by simp [hz]
  obtain ⟨ho,hl,ho'⟩ := H.anchored hz'
  refine ⟨hk,z,ho,hl,?_,?_,?_,by rw [he,hz]; rfl⟩
  · have hm := P16.altCodex2.support_le hx.1 hs
    rw [← eq] at hm
    exact (width H hz').trans (Nat.mul_le_mul_right _ (by omega))
  · intro j hj
    obtain ⟨u,hu,hj⟩ := hf.locate hg H hj
    rw [hz] at hu
    rwa [← List.mem_singleton.mp hu]
  · have hp : B₀ = P₀ := by
      unfold permanents SCB25.piBare
      obtain ⟨h0,ht⟩ := SCB25.mem_permBare_ends x.P w
      rw [insert_eq_of_mem ht,insert_eq_of_mem h0]
    rwa [hp] at ho'

private theorem supported (V : Finset ℕ) :
    (univ.filter fun γ : Ω₀ =>
        initial hd Q ε h p x w hx γ ∧ support p.R (s₀ γ) ⊆ V).card ≤
      2 * (64 * 6 ^ (d - 1)) ^ V.card := by
  let S := univ.filter fun j : Fin x.t => j.val ∈ V
  have hs : S.card ≤ V.card := card_le_card_of_injOn Fin.val
    (fun _ h => (mem_filter.mp h).2) (fun _ _ _ _ h => Fin.ext h)
  apply le_trans _ ((altAgy.sources_supported_card_le (d := d) (t := x.t) p.R V).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by positivity) hs)))
  refine card_le_card_of_injOn s₀ (fun γ hγ => ?_) (fun γ hγ β hβ he => ?_)
  · obtain ⟨hi,hj⟩ := (mem_filter.mp hγ).2
    exact mem_filter.mpr ⟨List.mem_toFinset.mpr (route hd Q ε h p x w hx γ hi).1,hj⟩
  · exact recover hd Q ε h p x w hx γ β (mem_filter.mp hγ).2.1 (mem_filter.mp hβ).2.1 he

/-- At all degrees there is only one choice of anchor to sum over,
independently of the number of fixed spans in the wall. -/
theorem count (hw : x.P.live w) (k : ℕ) :
    (univ.filter fun γ : Ω₀ => initial hd Q ε h p x w hx γ ∧ n₀ γ = k).card ≤
      (P₀).card * (2 * (64 * 6 ^ (d - 1)) ^ (2 * radius (L₀).block.g k + 1)) := by
  let r := radius (L₀).block.g k
  let T := fun o : ℕ => univ.filter fun γ : Ω₀ =>
    initial hd Q ε h p x w hx γ ∧ support p.R (s₀ γ) ⊆ Icc (o-r) (o+r)
  apply le_trans _ (card_biUnion_le_card_mul P₀ T _ ?_)
  · apply card_le_card
    intro γ hγ
    obtain ⟨hi,hk⟩ := (mem_filter.mp hγ).2
    obtain ⟨_,z,hz,ht,hr,hU,⟨o,ho,ho'⟩,_⟩ := fit hd Q ε h p x w hx hw γ hi
    rw [hk] at hr
    change z.2+1-z.1 ≤ r at hr
    rw [mem_Icc] at ho'
    exact mem_biUnion.mpr ⟨o,ho,mem_filter.mpr ⟨mem_univ _,hi,hU.trans
      (Icc_subset_Icc (by omega) (by omega))⟩⟩
  · intro o _
    refine (supported hd Q ε h p x w hx _).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by positivity) ?_))
    rw [Nat.card_Icc]
    change _ ≤ 2*r+1
    omega

end Placement

section Price
open D4 Unmarked altAgy
open private P6.cap P6.Fits P6.Fits.card P6.stars_fit P6.price from CritFPTAS.CA1V2_P6
open private altAgy.unitStoppedRows_eq_listProd from CritFPTAS.CA1V2_P16_alt_agy_W2_Sites
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par)
    (x : Instc d) (w : Word d x.t) (hx : OK (plan hd Q ε h).K ε p x)
local notation "L₀" => (plan hd Q ε h)
local notation "C₀" => (D8.placements L₀ p x w)
local notation "P₀" => (permanents x.P w)
local notation "Ω₀" => (Comp hd Q ε h p x w)
local notation "n₀" => (P4cx.degree hd Q ε h p x w)
local notation "s₀" => (src hd Q ε h p x w hx)

/-- The disjoint spans are paid for by the length of their enclosing wall.
The position of a declaration in zipIdx has no effect on this estimate. -/
private theorem volume_packed (y : D2.Span) (fs : List D2.Span) (l n : ℕ)
    (hs : fs.Pairwise (Apart (L₀).block.g))
    (he : ∀ u ∈ fs, l ≤ u.1 ∧ u.1 ≤ u.2 ∧ u.2 ≤ y.2) :
    (((fs.map (2, ·)).zipIdx n).map fun ⟨(k,b),i⟩ =>
      (⟨y.1,Nat.pair y.1 (i+1),true,false,[k,b.1,b.2],stars x w none b,∅⟩ :
        D4.Declaration x.V).tags.2.card).sum ≤ (y.2+1-l) * P6.cap d (L₀).block.Dc := by
  induction fs generalizing l n with
  | nil => exact Nat.zero_le _
  | cons u fs ih =>
    obtain ⟨hu,hfs⟩ := List.pairwise_cons.mp hs
    obtain ⟨hl,ho,hr⟩ := he u List.mem_cons_self
    have ht := ih (u.2+1) (n+1) hfs (fun v hv =>
      ⟨by have hh := hu _ hv; unfold Apart at hh; omega,
        (he v (List.mem_cons_of_mem _ hv)).2⟩)
    let D : D4.Declaration x.V := ⟨y.1,Nat.pair y.1 (n+1),true,false,[2,u.1,u.2],
      D4.stars x w none u,∅⟩
    have hc := P6.Fits.card (D := D) (P6.stars_fit hd x w (r := (L₀).block.Dc)
      (Nat.succ_pos _) none u.1 u.2)
    simp only [List.map_cons,List.zipIdx_cons,List.sum_cons]
    refine (Nat.add_le_add hc ht).trans ?_
    rw [← Nat.add_mul]
    exact Nat.mul_le_mul_right _ (by omega)

private theorem volume (s : Source d x.t) (hs : s ∈ original x) (y : D2.Span) :
    (Outer.volume L₀ x w (part L₀ p x w hd (start L₀ p x P₀ s) y) : ℝ) ≤
      (L₀).Ctag * ((y.2 + 1 - y.1 : ℕ) : ℝ) := by
  let b := start L₀ p x P₀ s
  let f := fun u : D2.Span =>
    enclosed y u && !decide (Disjoint (support p.R (restrictSource s y)) (Icc u.1 u.2))
  let fs := b.fixed.filter f
  have hs' : fs.Pairwise (Apart (L₀).block.g) :=
    ((separated_spans (g := (L₀).block.g) (bounds p x w s hs).ends).filter
      (fun u => (witOf (L₀).block.g (insert 0 (insert x.t P₀)) u).isSome)).filter f
  have he : ∀ u ∈ fs, y.1 ≤ u.1 ∧ u.1 ≤ u.2 ∧ u.2 ≤ y.2 := by
    intro u hu
    obtain ⟨hm,hf⟩ := List.mem_filter.mp hu
    have ht := enclosed_iff.mp (Bool.and_eq_true_iff.mp hf).1
    exact ⟨ht.1,(P3.mem_spans.mp (List.mem_filter.mp hm).1).ord,ht.2⟩
  rw [Outer.volume,tags,D4.tagSets,decls_eq,← P6.price hd Q ε h,← Nat.cast_mul,Nat.cast_le]
  simp only [wallDecls,List.map_map,Function.comp_def]
  refine (volume_packed hd Q ε h x w y fs y.1 0 hs' he).trans ?_
  rw [mul_comm (y.2 + 1 - y.1)]
  exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))

private lemma deg_z {k : ℕ} (b : Replay d x.t) (y : D2.Span)
    (he : altAgy.degTotal (D8.uGrade [part L₀ p x w hd b y])  = k) :
    D8.zGrade [part L₀ p x w hd b y] ≤ y.2 + 1 - y.1 + k + 1 := by
  let I := part L₀ p x w hd b y
  let B := I.recd.base
  change D8.zGrade [I] ≤ _
  simp only [D8.zGrade,List.map_singleton,List.sum_singleton]
  change altAgy.degTotal (D8.uGrade [I])  = k at he
  simp only [D8.uGrade,List.map_singleton,List.sum_singleton] at he
  change B.udeg.1 + B.udeg.2.1 + B.udeg.2.2  = k at he
  have hl : B.lCont = 0 := rfl
  have hk : B.tkind = .wall := rfl
  have ht : B.tmark = B.first := rfl
  have hr : B.rows = [] := rfl
  have hc : B.dec ≤ y.2+1-y.1 := by
    change (Icc y.1 y.2 \ D4.blockers I.hist).card ≤ _
    exact (card_le_card sdiff_subset).trans (Nat.card_Icc ..).le
  change B.cost (L₀).block.toV1 ≤ _
  rw [IRec.cost,he,hl,if_pos hk,ht,ell0,hr]
  simp only [List.length_nil,List.map_nil,List.sum_nil]
  omega

variable (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
    (v : ℂ)


def bits (g k : ℕ) := 3 * radius g k + g + k + 2

private theorem cost_at (hx : OK (L₀).K ε p x) (γ : Ω₀) (k : ℕ) (hg : n₀ γ = k)
    (b : Replay d x.t) (y : D2.Span) (hc : (C₀).get γ.1 = [part L₀ p x w hd b y])
    (hy : y.1 ≤ y.2) (hl : y.2+1-y.1 ≤ radius (L₀).block.g k)
    (hv : (Outer.volume L₀ x w (part L₀ p x w hd b y) : ℝ) ≤
      (L₀).Ctag * ((y.2 + 1 - y.1 : ℕ) : ℝ)) :
    P4cx.cost hd Q ε h p x w η a v γ ≤
      altNamed.stageUnit d ^ k * 2 ^ bits (L₀).block.g k := by
  let I := part L₀ p x w hd b y
  let n := y.2 + 1 - y.1
  change (C₀).get γ.1 = [I] at hc
  unfold P4cx.degree at hg
  rw [hc] at hg
  have hm : [I] ∈ C₀ := hc ▸ List.get_mem _ γ.1
  have ho : P7.ordered x [I] = [] := rfl
  have hr : altAgy.unitStoppedRows L₀ p x w [I] hd η v = 1 := by
    rw [altAgy.unitStoppedRows_eq_listProd,ho]
    rfl
  have hdart : P7.Matrix.darts x (P7.matrixRows x [I]) = [] := rfl
  have hdt : altAgy.matDarts x [I] = ∅ := by rw [matDarts,hdart]; rfl
  have hdmd : Outer.demands L₀ x w I = 0 :=
    Nat.eq_zero_of_le_zero (Outer.demand_bound L₀ x w I)
  have hout : ‖Readers.outer L₀ p x w [I] η a‖ ≤ altNamed.stageUnit d ^ k * 2 ^ n := by
    have h1 := Outer.bound L₀ p x w (Outer.eps_pos hd Q ε h p x)
      (Readers.atTail L₀ p x η a (P8.basePoint L₀ p x).2.2.2) [I]
    have h2 := altAgy.outer_price_prod_le hd Q ε h p x w hx.1 hm η.1
    dsimp only at h2
    simp only [hg,List.map_singleton,List.sum_singleton,hdmd,pow_zero,one_mul] at h2
    exact (h1.trans h2).trans (mul_le_mul_of_nonneg_left
      (tag_exp hd Q ε h p x _ n hv)
      (pow_nonneg (altNamed.stageUnit_pos d).le _))
  have hz : Real.exp (D0.tube hd ε h) ^ D8.zGrade [I] ≤ (2:ℝ) ^ (n+k+1) :=
    (pow_le_pow_left₀ (Real.exp_pos _).le (Short.exp_le hd ε h) _).trans
      (pow_le_pow_right₀ (by norm_num) (deg_z hd Q ε h p x w b y hg))
  have hf : Real.exp (δK hd ε h * ((Fibre.footprint L₀ [I]).card : ℝ)) ≤
      (2:ℝ) ^ (n+(L₀).block.g+1) := by
    rw [mul_comm, Real.exp_nat_mul]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le (P2cx.Sites.exp_delta hd ε h) _).trans
      (pow_le_pow_right₀ (by norm_num) (support_le hd Q ε h p x w b y hy))
  unfold P4cx.cost P4cx.outside fp dts
  dsimp only
  rw [hc,hr,norm_one,mul_one,hdt,card_empty,pow_zero,mul_one,hdart,if_pos (by simp),
    norm_one,mul_one]
  refine (mul_le_mul (mul_le_mul hz hout (norm_nonneg _) (by positivity)) hf
    (Real.exp_pos _).le (by have := altNamed.stageUnit_pos d; positivity)).trans ?_
  rw [mul_left_comm, mul_assoc, ← pow_add, ← pow_add]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (altNamed.stageUnit_pos d).le _)
  apply pow_le_pow_right₀ (by norm_num)
  unfold bits n
  omega


theorem cost_bound (hw : x.P.live w) (γ : Ω₀) (hi : initial hd Q ε h p x w hx γ) :
    P4cx.cost hd Q ε h p x w η a v γ ≤
      altNamed.stageUnit d ^ n₀ γ * 2 ^ bits (L₀).block.g (n₀ γ) := by
  obtain ⟨_,y,hy,_,hl,_,_,hc⟩ := fit hd Q ε h p x w hx hw γ hi
  let b := start L₀ p x P₀ (s₀ γ)
  exact cost_at hd Q ε h p x w η a v hx γ _ rfl b y hc hy hl
    (volume hd Q ε h p x w (s₀ γ) (route hd Q ε h p x w hx γ hi).1 y)

end Price

section Rates
variable (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε)
local notation "r₀" => (D0.tube hd ε h)
local notation "c₀" => (altCore.cperm hd ε h)
local notation "E₀" => (D0.envelope hd ε h)
local notation "A₀" => (altNamed.stageUnit d)
local notation "Γ₀" => (altOpusPI.Γ_PI hd ε h)

def countBits (d g k : ℕ) := 1 + (6 + 3*d) * (2 * radius g k + 1)

private theorem count_le (d g k : ℕ) :
    2 * (64 * 6 ^ (d - 1)) ^ (2 * radius g k + 1) ≤ 2 ^ countBits d g k := by
  unfold countBits
  rw [pow_add 2 1,pow_one,pow_mul 2 (6+3*d)]
  refine Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _)
  rw [pow_add 2 6,pow_mul 2 3]
  exact Nat.mul_le_mul_left 64 ((Nat.pow_le_pow_left (by decide : 6 ≤ 2^3) _).trans
    (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)))

private theorem padding_aux (d g k : ℕ) (hg : 6 ≤ g) (hk : 1 ≤ k) :
    countBits d g k + 2*k + bits g k + 9*k ≤ (g+2*g+4)*(g+1)*(4*(d+2)+1)*k := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hg
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hk
  unfold countBits bits radius
  ring_nf
  omega

private theorem padding {k : ℕ} (hk : 1 ≤ k) :
    countBits d (D0.layout hd ε).g k + 2*k + bits (D0.layout hd ε).g k + 9*k ≤ D0.padding hd ε * k := by
  refine (padding_aux d (D0.layout hd ε).g k (le_max_left _ _) hk).trans (Nat.mul_le_mul_right _ ?_)
  unfold D0.padding D0.sitePrice D0.span D0.roles
  exact le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (show D0.gap d (D0.small hd ε) + 2*D0.gap d (D0.small hd ε) + 4 ≤ _ from
      Nat.add_le_add_right (Nat.add_le_add_right (Nat.le_add_left _ _) _) _)))
    (Nat.le_add_right _ _ |>.trans (Nat.le_add_right _ _))

private def unitCost := A₀ * (2:ℝ) ^ D0.padding hd ε

private theorem unit_pos : 0 < unitCost hd ε := mul_pos (altNamed.stageUnit_pos d) (by positivity)

private theorem unit_sig : unitCost hd ε ≤ sigPrice hd ε h := by
  have ht := altNamed.stageUnit_pos d
  have he := P16.altCodex2.envelope_ge hd ε h
  have hp : A₀ ≤ altOpusPI.C_PI hd ε h :=
    (le_mul_of_one_le_right ht.le (altOpusPI.one_le_Γ_PI hd ε h)).trans
      (le_mul_of_one_le_right (mul_nonneg ht.le
        (zero_le_one.trans (altOpusPI.one_le_Γ_PI hd ε h))) (le_max_left _ _))
  have hw := D0.envelope_pos hd ε h
  refine (mul_le_mul hp (he.trans (le_add_of_nonneg_left zero_le_one)) (by positivity)
    (ht.le.trans hp)).trans ?_
  have hm := ht.trans_le hp
  have := D0.small_pos hd h
  unfold sigPrice
  refine (le_mul_of_one_le_right (by positivity)
    (le_add_of_nonneg_left (Nat.cast_nonneg (α := ℝ) (altAgyR2.G_R2 hd ε)))).trans ?_
  exact le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity))

private theorem unit_budget : unitCost hd ε ≤ P4cx.budget hd ε h := by
  have hg := P4cx.Γ_pos hd ε h
  have hp : A₀ ≤ Γ₀ :=
    (altOpusPI.stage_le_envelope hd ε h).trans
      ((le_add_of_nonneg_left zero_le_one).trans (P4cx.envelope_le hd ε h))
  exact mul_le_mul (hp.trans (le_mul_of_one_le_left hg.le (by norm_num)))
    (P16.altCodex2.envelope_ge hd ε h) (by positivity) (by positivity)

private def rate := r₀ * max 1 c₀ * unitCost hd ε
local notation "R₀" => (rate hd ε h)

private theorem rate_nn : 0 ≤ R₀ :=
  mul_nonneg (mul_nonneg (D0.tube_pos hd ε h).le (le_max_of_le_left zero_le_one))
    (unit_pos hd ε).le

private theorem rate_le : R₀ ≤ 1/2 := by
  have hr := D0.tube_pos hd ε h
  have hb := P4cx.budget_pos hd ε h
  obtain ⟨hu,hc⟩ := P4cx.prices hd ε h
  refine (mul_le_mul_of_nonneg_left (unit_budget hd ε h)
    (mul_nonneg hr.le (show 0 ≤ max 1 c₀ from le_max_of_le_left zero_le_one))).trans ?_
  rcases le_total 1 c₀ with h₁|h₁
  · rwa [max_eq_right h₁]
  rw [max_eq_left h₁,mul_one]
  nlinarith only [hu,mul_pos hr hb]

private theorem carrier (hT : T3 hd ε h) :
    R₀ ≤ (D0.tolerance hd ε h).χ / (8 * cPiB25 d) := by
  have hr := D0.tube_pos hd ε h
  have hp : 0 < cPiB25 d := by unfold cPiB25; positivity
  have hs := sigPrice_pos hd ε h
  have hχ := (D0.tolerance_pos hd ε h).1
  refine (mul_le_mul_of_nonneg_left (unit_sig hd ε h)
    (mul_nonneg hr.le (show 0 ≤ max 1 c₀ from le_max_of_le_left zero_le_one))).trans ?_
  rcases le_total 1 c₀ with h₁|h₁
  · rw [max_eq_right h₁,mul_right_comm]
    exact P16K2Skeptic.sigSite_le hd ε h hT
  rw [max_eq_left h₁,mul_one,le_div_iff₀ (by positivity)]
  have hh := (le_div_iff₀ (by positivity : 0 < 8 * cPiB25 d * sigPrice hd ε h)).mp hT.1
  rw [mul_assoc,mul_comm (sigPrice hd ε h)]
  exact hh.trans (mul_le_of_le_one_right hχ.le (min_le_left _ _))

private theorem charge (hT : T3 hd ε h) {E : ℝ} {N : ℕ} (hN : (N : ℝ) ≤ cPiB25 d * E) :
    (N : ℝ) * R₀ ≤ (D0.tolerance hd ε h).χ * E / 8 := by
  have hc : 0 < cPiB25 d := by unfold cPiB25; positivity
  refine (mul_le_mul hN (carrier hd ε h hT) (rate_nn hd ε h)
    ((Nat.cast_nonneg _).trans hN)).trans ?_
  exact le_of_eq (by field_simp)

end Rates

section Sum
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par)
    (x : Instc d) (w : Word d x.t) (hx : OK (plan hd Q ε h).K ε p x)
    (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
    (v : ℂ) (H : Fin (x.t + 1) → ℝ)
local notation "L₀" => (plan hd Q ε h)
local notation "P₀" => (permanents x.P w)
local notation "Ω₀" => (Comp hd Q ε h p x w)
local notation "n₀" => (P4cx.degree hd Q ε h p x w)
local notation "σ₀" => (sigC hd Q ε h p x w)
local notation "r₀" => (D0.tube hd ε h)
local notation "c₀" => (altCore.cperm hd ε h)
local notation "R₀" => (rate hd ε h)
local notation "A₀" => (altNamed.stageUnit d)
local notation "M₀" => (NormCX.mass hd Q ε h p x v w η a H)
local notation "I₀" => (initial hd Q ε h p x w hx)

private theorem discounted {z r a c B : ℝ} {k u l : ℕ} (hz : 0 ≤ z)
    (hr : 0 < r) (ha : 0 < a) (hc : 0 < c) (hb : 0 ≤ B)
    (hm : c^u ≤ max 1 c ^ k) (hcost : B ≤ a^k * 2^l) :
    Real.exp (-z) * (r^k * B * c^u) ≤ (r * max 1 c * a)^k * 2^l := by
  refine (mul_le_of_le_one_left (by positivity : 0 ≤ r^k * B * c^u)
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hz))).trans ?_
  refine le_trans (mul_le_mul (mul_le_mul_of_nonneg_left hcost (pow_nonneg hr.le _)) hm
    (by positivity) (by positivity)) ?_
  simp only [mul_pow]
  exact le_of_eq (by ring)

private theorem individual (hw : x.P.live w) (hH : ∀ i, 0 ≤ H i)
    (γ : Ω₀) (hi : I₀ γ) :
    M₀ γ ≤ (r₀ * max 1 c₀ * A₀) ^ n₀ γ * 2 ^ bits (L₀).block.g (n₀ γ) := by
  have hr := D0.tube_pos hd ε h
  have hc := altCore.cperm_pos hd ε h
  have hm : c₀ ^ (σ₀ γ).card ≤ max 1 c₀ ^ n₀ γ :=
    (pow_le_pow_left₀ hc.le (le_max_right _ _) _).trans
      (pow_le_pow_right₀ (le_max_left _ _) ((Nat.le_add_right _ _).trans
        (P4cx.degree_le hd Q ε h p x w hx hw γ)))
  exact discounted (sum_nonneg fun j _ => hH j) hr (altNamed.stageUnit_pos d) hc
    (P4cx.cost_nonneg ..) hm (cost_bound hd Q ε h p x w hx η a v hw γ hi)

private theorem numeric {k : ℕ} (hk : 1 ≤ k) :
    (2 : ℝ) ^ countBits d (L₀).block.g k *
      (4^k * ((r₀ * max 1 c₀ * A₀)^k * 2^bits (L₀).block.g k)) ≤ R₀ ^ k / 512 := by
  have hr := D0.tube_pos hd ε h
  have ha := altNamed.stageUnit_pos d
  have h1 : 0 < max 1 c₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have he : countBits d (L₀).block.g k + 2*k + bits (L₀).block.g k + 9 ≤ D0.padding hd ε * k :=
    le_trans (Nat.add_le_add_left (show 9 ≤ 9*k by omega) _) (padding hd ε hk)
  rw [le_div_iff₀ (by norm_num)]
  calc
    _ = (r₀ * max 1 c₀ * A₀)^k * 2^(countBits d (L₀).block.g k + 2*k + bits (L₀).block.g k + 9) := by
      simp only [pow_add,pow_mul]
      norm_num
      ring
    _ ≤ (r₀ * max 1 c₀ * A₀)^k * 2^(D0.padding hd ε * k) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) he) (by positivity)
    _ = R₀^k := by rw [rate,unitCost,pow_mul,← mul_pow,mul_assoc]

private theorem at_degree (hw : x.P.live w) (hH : ∀ i, 0 ≤ H i)
    (k : ℕ) :
    ∑ γ ∈ univ.filter (fun γ : Ω₀ => I₀ γ ∧ n₀ γ = k+1), (4:ℝ)^n₀ γ * M₀ γ ≤
      ((P₀).card : ℝ) * R₀ / 512 * (1/2)^k := by
  let B := (4:ℝ)^(k+1)*((r₀ * max 1 c₀ * A₀)^(k+1) * 2^bits (L₀).block.g (k+1))
  let C := (2:ℝ) ^ countBits d (L₀).block.g (k+1)
  have hr := D0.tube_pos hd ε h
  have ha := altNamed.stageUnit_pos d
  have hB : 0 ≤ B := by unfold B; positivity
  refine (sum_le_card_nsmul _ _ B ?_).trans ?_
  · intro γ hγ
    obtain ⟨hi,hk⟩ := (mem_filter.mp hγ).2
    unfold B
    rw [← hk]
    exact mul_le_mul_of_nonneg_left (individual hd Q ε h p x w hx η a v H hw hH γ hi)
      (by positivity)
  rw [nsmul_eq_mul]
  have hn := (count hd Q ε h p x w hx hw (k+1)).trans
    (Nat.mul_le_mul_left _ (count_le d (L₀).block.g (k+1)))
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hn) hB).trans ?_
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_assoc]
  have hR := rate_nn hd ε h
  refine (mul_le_mul_of_nonneg_left (show C*B ≤ R₀^(k+1) / 512 from
    numeric hd Q ε h (k := k+1) (by omega)) (Nat.cast_nonneg _)).trans ?_
  rw [pow_succ]
  exact le_trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hR (rate_le hd ε h) _) hR) (by norm_num))
    (Nat.cast_nonneg _)) (le_of_eq (by ring))

open SCProb
/-- The entire empty-route family is small, without using any normalizing charge.
This includes walls at permanent sites and walls merely near a permanent site. -/
theorem initial_paid (hw : x.P.live w) (hH : ∀ i, 0 ≤ H i) (hT : T3 hd ε h)
    (f : Predict.Units hd Q ε h p x) (hf : Predict.Nonneg hd Q ε h p x f) :
    ∑ γ ∈ univ.filter I₀, (4:ℝ)^n₀ γ * M₀ γ ≤
      (D0.tolerance hd ε h).χ * altAgy.W2.scoreEOf hd Q ε h p x f w η a / 1024 := by
  have hE := scoreB26_ge (D6.Grid L₀ p x) x.P (D6.hidden x L₀ p)
    (Predict.pay hd Q ε h p x f)
    (fun b _ _ a => hf b a _) (P16.obstacle_ge hd ε) w η a
  have hN : ((P₀).card : ℝ) ≤ cPiB25 d * altAgy.W2.scoreEOf hd Q ε h p x f w η a :=
    (target_pi_count_rObs (by omega) x.P w (x.P.sdl_bareLive_of_live w hw)).2.2 _ hE
  have hfirst := charge hd ε h hT hN
  let F := univ.filter I₀
  let n := F.sup n₀
  have hm : ∀ γ ∈ F, n₀ γ - 1 ∈ range n := by
    intro γ hγ
    have hl : n₀ γ ≤ n := le_sup (f := n₀) hγ
    have hp := (fit hd Q ε h p x w hx hw γ (mem_filter.mp hγ).2).1
    exact mem_range.mpr (by omega)
  have he (k : ℕ) : F.filter (fun γ => n₀ γ - 1 = k) =
      univ.filter (fun γ : Ω₀ => I₀ γ ∧ n₀ γ = k+1) := by
    ext γ
    simp only [F,mem_filter,mem_univ,true_and]
    by_cases hγ : I₀ γ
    · have hp := (fit hd Q ε h p x w hx hw γ hγ).1
      simp only [hγ,true_and]
      omega
    simp [hγ]
  change ∑ γ ∈ F, (4:ℝ)^n₀ γ * M₀ γ ≤ _
  rw [← sum_fiberwise_of_maps_to (g := fun γ : Ω₀ => n₀ γ - 1) hm]
  simp_rw [he]
  refine (sum_le_sum fun k _ => at_degree hd Q ε h p x w hx η a v H hw hH k).trans ?_
  rw [← mul_sum]
  have hg : ∑ k ∈ range n, (1/2:ℝ)^k ≤ 2 := by
    rw [geom_sum_eq (by norm_num : (1/2:ℝ) ≠ 1)]
    rw [div_le_iff_of_neg (by norm_num : (1/2:ℝ) - 1 < 0)]
    linarith only [pow_nonneg (by norm_num : (0:ℝ) ≤ 1/2) n]
  have hr := rate_nn hd ε h
  have hn : 0 ≤ ((P₀).card : ℝ) * R₀ / 512 := by positivity
  refine (mul_le_mul_of_nonneg_left hg hn).trans ?_
  linarith only [hfirst,mul_nonneg (Nat.cast_nonneg (α := ℝ) (P₀).card) hr]


end Sum


end CritFPTAS.CA1V2J.P16.P16K3.InitialWall
end
