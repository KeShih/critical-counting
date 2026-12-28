import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P23_Run
import CritFPTAS.CA1V2_P16K2_Skeptic
import CritFPTAS.CA1V2_P16K_P4_cx
import CritFPTAS.CA1V2_P16K_P3b_cx_Base
import CritFPTAS.CA1V2_P16K_P2_cx_Sites
import CritFPTAS.CA1V2_P16_alt_codex2

/-!
# The first degree at permanent positions

A degree-one source with a permanent centred time has a single occupied
position. The forward history is finished immediately. Even if the obstacle
containing this position is long, the paid wall has one original span and
one witness. We keep multiplicity using the tagged placement equivalence.
See words.md §5 and P16K2-plan.md §1.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K2S.Unmarked
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words Predict P16 P16K P16K2
open Classical CA1V2J.P3.Cut P21.Path P21.Slice
open private Copies.side_budget from CritFPTAS.CA1V2_P16_Marks
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
set_option pp.proofs false

variable {d m g t R : ℕ}

section Point
open D2

/-- Capture all the variable data of the original recipe at a fixed departure. -/
def pointRecipe (j : Fin t) (a : D2.Row d) : Recipe d t :=
  ⟨false, fun _ => none, fun _ => (false,false), fun i => if i = j then a else
    fun _ => (false,none), {j}⟩

/-- Adapt the empty-request argument of P7.zero_occurrence, keeping the one priority row. -/
lemma point_of_one {r : Recipe d t} (hv : r.Valid) (hr : 1 ≤ R)
    (hdg : altAgy.degTotal (r.src.degree R) = 1) {j : Fin t} (hj : j ∈ r.cen) :
    r = pointRecipe j (r.side j) ∧ support R r.src = {j.val} := by
  have hs := hv.mem
  have hpri := hv.center hj
  have hpay : (priorityTimes r.side).card ≤ r.src.xdegree + r.src.wdegree :=
    Copies.side_budget (Subset.refl _)
  have hpos := card_pos.mpr (show (priorityTimes r.side).Nonempty from ⟨j,hpri⟩)
  change (raw R r.src).card + r.src.xdegree + r.src.wdegree = 1 at hdg
  have hh : (raw R r.src).card = 0 := by omega
  have hrow : priorityTimes r.side = {j} :=
    (eq_of_subset_of_card_le (singleton_subset_iff.mpr hpri) (by rw [card_singleton]; omega)).symm
  have hcen : r.cen = {j} := Subset.antisymm (hv.center.trans hrow.subset)
    (singleton_subset_iff.mpr hj)
  have hsite : j.val ∈ support R r.src := by
    apply Recipe.side_site
    obtain ⟨k,hk⟩ := (mem_filter.mp hpri).2
    exact ⟨k,mem_filter.mpr ⟨mem_univ _,by simp [selected,hk]⟩⟩
  rcases r with ⟨pin,f,e,v,C⟩
  change priorityTimes v = {j} at hrow
  change C = {j} at hcen
  change (raw R (source pin f e v C)).card = 0 at hh
  have he : requested pin f e v = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    have hu : i ∈ raw R (source pin f e v C) :=
      mem_biUnion.mpr ⟨i,hi,mem_Ico.mpr ⟨le_rfl,by omega⟩⟩
    rw [card_eq_zero.mp hh] at hu
    contradiction
  simp only [requested,union_eq_empty] at he
  have hp : pin = false := by
    by_contra! hn
    simpa [D2.optional,hn] using he.1.1
  have hf (k : Fin t) : f k = none := by
    have hem : armNeed k.val (e k) (f k) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro i hi
      have hu : i ∈ univ.biUnion (fun l => armNeed l.val (e l) (f l)) :=
        mem_biUnion.mpr ⟨k,mem_univ _,hi⟩
      rw [he.1.2] at hu
      contradiction
    cases z : f k with
    | none => rfl
    | some n =>
      rw [z] at hem
      match n with
      | 0 | 1 => simp [armNeed] at hem
      | r + 2 =>
        have hl := CA1V2J.P3.long_valid hs k (r := r) z
        have hu : k.val ∈ armNeed k.val (e k) (some (r+2)) :=
          mem_union_left _ (mem_union_left _ (mem_Ioc.mpr ⟨hl,le_rfl⟩))
        rw [hem] at hu
        contradiction

  have hen (i : Fin t) : e i = (false,false) := by
    have := hv.flags i
    change e i ∈ endOpts (f i) at this
    simpa [hf,endOpts] using this
  have hzero (i : Fin t) (hne : i ≠ j) : v i = fun _ => (false,none) := by
    have hn : i ∉ priorityTimes v := by simp [hrow,hne]
    funext k
    refine Prod.ext (Bool.eq_false_iff.mpr ?_) (Option.eq_none_iff_forall_not_mem.mpr ?_)
    · intro hk
      have hm : i.val ∈ univ.biUnion (fun l => sideNeed l.val (v l)) :=
        mem_biUnion.mpr ⟨i,mem_univ _,by simp [sideNeed, show ∃ a, (v i a).1 = true from ⟨k,hk⟩]⟩
      rw [he.2] at hm
      contradiction
    · intro b hb
      exact hn (mem_filter.mpr ⟨mem_univ _,k,Option.isSome_iff_exists.mpr ⟨b,hb⟩⟩)
  constructor
  · simp only [pointRecipe,Recipe.mk.injEq]
    refine ⟨hp,funext hf,funext hen,?_,hcen⟩
    funext i
    split
    · subst i; rfl
    · exact hzero i (by assumption)
  · refine Subset.antisymm ?_ (singleton_subset_iff.mpr hsite)
    change support R (source pin f e v C) ⊆ _
    simp only [support,card_eq_zero.mp hh,row_source,image_empty]
    intro k hk
    simp only [source,hp,hf,D2.optional,armSites,Bool.false_eq_true,if_false,empty_union,
      mem_union,mem_biUnion,notMem_empty,and_false,exists_false,false_or] at hk
    obtain ⟨i,_,hk⟩ := hk
    by_cases h : i = j
    · subst i; split at hk
      · exact hk
      · contradiction
    · simp [hzero i h,D2.labels,selected] at hk

end Point


section Geometry
open D2 D4 CA1V2J.P3
variable {P : Finset ℕ} {j : ℕ} {u z : D2.Span}

lemma spans_region (g : ℕ) (ho : z.1 ≤ z.2) (ht : z.2 ≤ t) :
    spans g t (Icc z.1 z.2) = [z] := by
  have he : closeSet g t (Icc z.1 z.2) = Icc z.1 z.2 := by
    ext i
    constructor
    · intro hi
      obtain ⟨a,ha,b,hb,h₁,h₂,_⟩ := (mem_filter.mp hi).2
      exact mem_Icc.mpr ⟨(mem_Icc.mp ha).1.trans h₁,h₂.trans (mem_Icc.mp hb).2⟩
    · intro hi
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ((mem_Icc.mp hi).2.trans ht)),
        i,hi,i,hi,le_rfl,le_rfl,by omega⟩
  have hz : Interval g t (Icc z.1 z.2) z :=
    ⟨ho,he.ge,by rw [he]; simp only [mem_Icc]; omega,by rw [he]; simp⟩
  by_contra hn
  rcases ((nodup_spans ..).ne_singleton_iff z).mp hn with h|⟨y,hy,hne⟩
  · exact List.ne_nil_of_mem (mem_spans.mpr hz) h
  · have hi := mem_spans.mp hy
    have hm := mem_Icc.mpr ⟨le_rfl,hi.ord⟩
    exact hne (hi.unique hz hm (he.subset (hi.fill hm)))

/-- One W9 witness and one paid span, independently of all idle permanent sites. -/
lemma one_paid (g : ℕ) (hp : ∀ n ∈ P, n ≤ t) (h0 : 0 ∈ P) (hend : t ∈ P) (hj : j ∈ P) :
    ∃ z : D2.Span, paidWalls g t P {j} (fixedSpans g t P {j}) = [z] ∧
      j ∈ Icc z.1 z.2 ∧ z.2 ≤ t ∧ z.2 + 1 - z.1 ≤ 4 * (g+1) ∧
      Icc z.1 z.2 ⊆ closeSet g t P := by
  let U : Finset ℕ := insert 0 (insert t {j})
  have ht := hp j hj
  obtain ⟨a,ha,hja⟩ := exists_interval (g := g) (t := t) (U := U)
    (i := j) (mem_filter.mpr ⟨mem_range.mpr (by omega),j,by simp [U],j,by simp [U],
      le_rfl,le_rfl,by omega⟩)
  have hh := mem_spans.mp ha
  have hw : (P.filter (InEnl g a)).Nonempty :=
    ⟨j, mem_filter.mpr ⟨hj,by rw [mem_Icc] at hja; unfold InEnl; omega⟩⟩
  let o := (P.filter (InEnl g a)).min' hw
  have hom : o ∈ P ∧ InEnl g a o := mem_filter.mp (min'_mem _ hw)
  have hwit : witOf g P a = some o := dif_pos hw
  let z : D2.Span := (min a.1 o, max a.2 o)
  have hs : a.1 ≤ a.2 := hh.ord
  have hr := hh.le
  have ho := hp o hom.1
  have hz : z.1 ≤ z.2 := by dsimp [z]; omega
  have hzt : z.2 ≤ t := max_le hr ho
  have hjz : j ∈ Icc z.1 z.2 :=
    Icc_subset_Icc (min_le_left ..) (le_max_left ..) hja
  have ha' : a ∈ fixedSpans g t P {j} := List.mem_filter.mpr ⟨ha,by simp [hwit]⟩
  have hsize : a.2 + 1 - a.1 ≤ 3 * (g+1) := by
    have hcard : U.card ≤ 3 := by
      refine (card_insert_le ..).trans ?_
      have ht' := card_insert_le t ({j} : Finset ℕ)
      rw [card_singleton] at ht'
      omega
    simpa [Nat.card_Icc] using (card_le_card hh.fill).trans
      ((altCodex2.close_le ..).trans (Nat.mul_le_mul_right _ hcard))
  refine ⟨z, ?_, hjz, hzt, ?_, ?_⟩
  · unfold paidWalls
    refine Eq.trans (congrArg (spans g t) ?_) (spans_region g hz hzt)
    ext i
    rw [mem_biUnion]
    constructor
    · rintro ⟨u,hu,hi⟩
      by_cases huj : j ∈ Icc u.1 u.2
      · have eu := (mem_spans.mp (List.mem_filter.mp (List.mem_toFinset.mp hu)).1).unique hh huj hja
        subst u
        simpa only [disjoint_singleton_left,not_not,if_neg (not_not.mpr hja),hwit] using hi
      · simp [huj] at hi
    · intro hi
      exact ⟨a,List.mem_toFinset.mpr ha',by simpa [hja,hwit,z] using hi⟩
  · have := hom.2
    unfold InEnl at this
    dsimp only [z]
    omega
  · intro i hi
    have hl : o ≤ j := min'_le _ _ (mem_filter.mpr ⟨hj,by
      unfold InEnl; rw [mem_Icc] at hja; omega⟩)
    have hu : U ⊆ P := by simp [U,insert_subset_iff,hj,h0,hend]
    have he := hh.ends (fun n hn => hp n (hu hn))
    have := hom.2
    unfold InEnl at this
    dsimp only [z] at hi
    rw [mem_Icc] at hi hja
    by_cases hm' : i < a.1
    · exact mem_filter.mpr ⟨mem_range.mpr (by omega),o,hom.1,a.1,hu he.1,by omega,by omega,by omega⟩
    have hmid := hh.fill (mem_Icc.mpr (show a.1 ≤ i ∧ i ≤ a.2 by omega))
    obtain ⟨hi',a',ha',b',hb',h'⟩ := mem_filter.mp hmid
    exact mem_filter.mpr ⟨hi',a',hu ha',b',hu hb',h'⟩

def wallBlock (d : ℕ) (z : D2.Span) : Block d := ⟨[],.ob z.1 z.2 []⟩

lemma wall_group {s : Source d t} {a : Replay d t}
    (hp : ∀ n ∈ P, n ≤ t) (hj : j ∈ Icc z.1 z.2) (ht : z.2 ≤ t)
    (hz : Icc z.1 z.2 ⊆ closeSet g t P) (hw : a.walls = [z])
    (ha : a.work = (spans g t P).map (item R s P)) :
    unfinishedAny a.work = false ∧ D4.group g a a.work [] = [[wallBlock d z]] := by
  have ho : z.1 ≤ z.2 := (mem_Icc.mp hj).1.trans (mem_Icc.mp hj).2
  have hi (u) (hu : u ∈ spans g t P) :
      item R s P u = .ob u.1 u.2 [] := by
    have hh := mem_spans.mp hu
    exact if_neg (fun h => disjoint_left.mp h (hh.ends hp).1 (mem_Icc.mpr ⟨le_rfl,hh.ord⟩))
  rw [ha]
  constructor
  · apply List.any_eq_false.mpr
    intro v hv
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hv
    rw [hi u hu]
    exact Bool.false_ne_true
  obtain ⟨y,hy,hjy⟩ := exists_interval (hz hj)
  have hb (u) (hu : u ∈ spans g t P) :
      wallBlocks g a u.1 u.2 [] [] = if u = y then [wallBlock d z] else [] := by
    have he : enclosed u z = true ↔ u = y := by
      rw [enclosed,decide_eq_true_eq]
      constructor
      · intro h
        exact (mem_spans.mp hu).unique (mem_spans.mp hy) (Icc_subset_Icc h.1 h.2 hj) hjy
      · rintro rfl
        exact (mem_spans.mp hu).contains hjy hj hz
    have he' : wallSpans g a u.1 u.2 false = if u = y then [z] else [] := by
      unfold wallSpans
      rw [hw]
      change spans g t (([z].filter (enclosed u)).toFinset.biUnion _) = _
      by_cases e : u = y
      · subst u
        simpa only [List.filter_cons,he.mpr rfl,if_true,List.filter_nil,List.toFinset_cons,
          List.toFinset_nil,biUnion_insert,biUnion_empty,union_empty] using spans_region g ho ht
      · have hne := Bool.eq_false_iff.mpr (mt he.mp e)
        simp [hne,e,spans,runStarts,closeSet]
    simp only [wallBlocks,List.isEmpty_nil,Bool.not_true,he']
    by_cases e : u = y
    · rw [if_pos e, if_pos e]; rfl
    · rw [if_neg e, if_neg e]
  suffices ∀ l : List D2.Span, l ⊆ spans g t P → l.Nodup →
      group g a (l.map (item R s P)) [] = [if y ∈ l then [wallBlock d z] else []] by
    simpa only [if_pos hy] using this _ (List.Subset.refl _) (nodup_spans ..)
  intro l hl hnd
  induction l with
  | nil => simp [group]
  | cons u l ih =>
    have hu := hl (List.mem_cons_self (a := u) (l := l))
    obtain ⟨hne,hnd⟩ := List.nodup_cons.mp hnd
    rw [List.map_cons,hi u hu,group,hb u hu,ih (fun _ h => hl (List.mem_cons_of_mem _ h)) hnd]
    by_cases hu' : u = y
    · subst u; simp [hne]
    · simp [hu',Ne.symm hu']

lemma fixed_length {s : Source d t} {a : Replay d t} (hs : support R s = {j})
    (hv : s ∈ sources d t) (hj : j ∈ Icc z.1 z.2)
    (ha : a.src = s) (hf : a.fixed = fixedSpans g t P {j}) :
    let b := restrictTo g R a (wallBlock d z)
    b.fixed = [] ∨ ∃ u, b.fixed = [u] ∧ z.1 ≤ u.1 ∧ u.2 ≤ z.2 := by
  let b := restrictTo g R a (wallBlock d z)
  have hsub : support R b.src ⊆ {j} := by
    have hu : D4.restrictSource s z = s :=
      P23.restrict_all hv (R := R) (by
        rw [hs]
        intro i hi
        rw [mem_singleton.mp hi]
        simpa [inside] using hj
        )
    change support R (D4.restrictSource a.src z) ⊆ _
    rw [ha,hu,hs]
  have hmem (u) (hu : u ∈ b.fixed) :
      u ∈ spans g t (insert 0 (insert t {j})) ∧ j ∈ Icc u.1 u.2 ∧
        z.1 ≤ u.1 ∧ u.2 ≤ z.2 := by
    obtain ⟨hm,hb⟩ := List.mem_filter.mp hu
    rw [hf] at hm
    obtain ⟨he,hd⟩ := Bool.and_eq_true_iff.mp hb
    change (!decide (Disjoint (support R b.src) (Icc u.1 u.2))) = true at hd
    simp only [Bool.not_eq_true',decide_eq_false_iff_not] at hd
    obtain ⟨i,hi,hi'⟩ := not_disjoint_iff.mp hd
    exact ⟨(List.mem_filter.mp hm).1,mem_singleton.mp (hsub hi) ▸ hi',of_decide_eq_true he⟩
  have hnd : b.fixed.Nodup := by
    have hnd : a.fixed.Nodup := by rw [hf]; exact (nodup_spans ..).filter _
    exact hnd.filter _
  by_cases h : b.fixed = []
  · exact Or.inl h
  obtain ⟨u,hu⟩ := List.exists_mem_of_ne_nil _ h
  have hm := hmem u hu
  refine Or.inr ⟨u, ?_, hm.2.2⟩
  by_contra hn
  obtain ⟨v,hv,hne⟩ := ((hnd.ne_singleton_iff u).mp hn).resolve_left h
  exact hne ((mem_spans.mp (hmem v hv).1).unique (mem_spans.mp hm.1) (hmem v hv).2.1 hm.2.1)

end Geometry

section Menu
open D4 P7

def slice (g R : ℕ) (a : Replay d t) (z : D2.Span) :=
  { restrictTo g R a (wallBlock d z) with steps := [] }

theorem slice_eq {a : Replay d t} (h : a.steps = []) (z : D2.Span) :
    restrictTo g R a (wallBlock d z) = slice g R a z := by
  simp only [slice,restrictTo,h,List.filter_nil]

def frame (g R : ℕ) (a : Replay d t) (j : Fin d) (z : D2.Span) : Frame d t :=
  ⟨slice g R a z,D4.project (skeleton R (slice g R a z) j) []⟩

variable (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t) (hd : 2 ≤ d)
    (a : Replay d x.t)

def part (z : D2.Span) : Part d x.t :=
  emit L x w [] (frame L.block.g p.R a (slot0 hd) z)

theorem frame_eq (z : D2.Span) :
    frames L p x w (slice L.block.g p.R a z) = [frame L.block.g p.R a (slot0 hd) z] := by
  have he : slots (slice L.block.g p.R a z) = [slot0 hd] := by
    change (List.finRange d).take 1 = _
    cases d with
    | zero => omega
    | succ d => rw [List.finRange_succ]; rfl
  unfold frames
  rw [he]
  rfl


def wallDecls (z : D2.Span) : List (Declaration x.V) :=
  let h := slice L.block.g p.R a z
  (h.fixed.map (2, ·)).zipIdx.map fun ⟨(k,b),n⟩ =>
    ⟨z.1, Nat.pair z.1 (n+1), true, false, [k,b.1,b.2], stars x w none b, ∅⟩

theorem decls_eq (z : D2.Span) :
    declarations L x w (part L p x w hd a z).hist (part L p x w hd a z).recd =
      wallDecls L p x w a z := by
  let I := part L p x w hd a z
  have hs : I.recd.base.strPiv = [] := rfl
  have ht : terminal I.hist = .ob z.1 z.2 [] := rfl
  change declarations L x w I.hist I.recd = _
  simp only [declarations,hs,ht,List.nil_append,List.map_nil,List.append_nil]
  rfl

theorem part_eq (w' : Word d x.t) (z : D2.Span) :
    emit L x w' [] (frame L.block.g p.R a (slot0 hd) z) = part L p x w hd a z := by
  have he : (part L p x w' hd a z).decl = (part L p x w hd a z).decl := by
    change (declarations L x w' (part L p x w' hd a z).hist
        (part L p x w' hd a z).recd).map _ =
      (declarations L x w (part L p x w hd a z).hist (part L p x w hd a z).recd).map _
    rw [decls_eq,decls_eq]
    simp only [wallDecls,List.map_map,Function.comp_def]
  unfold part emit
  exact congrArg (fun D => { part L p x w hd a z with decl := D }) he


lemma point_menus (z : D2.Span) :
    menus L p x [slice L.block.g p.R a z] = {[part L p x w hd a z]} := by
  have he (w' : Word d x.t) : decorate L p x w' [slice L.block.g p.R a z] =
      [[part L p x w hd a z]] := by
    let F := frame L.block.g p.R a (slot0 hd) z
    have hw (ds) (rs) : wire x w' ds rs F = [F] := rfl
    have hp {α : Type} (y : α) : D4.product [[y]] = [[y]] := rfl
    have hm : matrix [F] = [] := rfl
    have hc : cyclesOK ([] : List (Inc d)) := by simp [cyclesOK]
    unfold decorate
    rw [List.map_singleton,frame_eq L p x w' hd]
    change (D4.product [[F]]).flatMap _ = _
    simp only [hp,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.map_singleton,hw,
      List.filterMap_cons,hm,if_pos hc]
    exact congrArg (fun I => [[I]]) (part_eq L p x w hd a w' z)
  ext c
  simp only [menus,mem_biUnion,mem_univ,true_and,List.mem_toFinset,he,List.mem_singleton,
    mem_singleton]
  exact ⟨fun ⟨_,hc⟩ => hc, fun hc => ⟨w,hc⟩⟩

end Menu

section Placement
open D2 SC.Phi.N.lemmaB_inj_aux
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d) (w : Word d x.t)
local notation "L₀" => (plan hd Q ε h)
local notation "P₀" => (permanents x.P w)
local notation "C₀" => (D8.placements L₀ p x w)
local notation "Ω₀" => (Comp hd Q ε h p x w)

def SingleWall (c : List (Part d x.t)) : Prop :=
  ∃ (a : Replay d x.t) (z : D2.Span), c = [part L₀ p x w hd a z] ∧
    z.1 ≤ z.2 ∧ z.2 ≤ x.t ∧ z.2 + 1 - z.1 ≤ 4 * ((L₀).block.g+1) ∧
    ((slice (L₀).block.g p.R a z).fixed = [] ∨
      ∃ u, (slice (L₀).block.g p.R a z).fixed = [u] ∧ z.1 ≤ u.1 ∧ u.2 ≤ z.2)

lemma fixed_split {r : Recipe d x.t} (hv : r.Valid) {j : ℕ}
    (hj : j ∈ P₀) (hs : support p.R r.src = {j}) :
    let a := start L₀ p x P₀ r.src
    unfinishedAny a.work = false ∧
    ∃ c, SingleWall hd Q ε h p x w c ∧
      ∀ b ∈ split L₀ p x a, b ≠ [] → b = c := by
  let a := start L₀ p x P₀ r.src
  have hp := CA1V2J.P3.perm_bound x w
  obtain ⟨h0,ht⟩ := mem_permBare_ends x.P w
  change 0 ∈ P₀ at h0
  change x.t ∈ P₀ at ht
  have he : insert 0 (insert x.t P₀) = P₀ := by rw [insert_eq_of_mem ht,insert_eq_of_mem h0]
  obtain ⟨z,hz,hjz,htz,hl,hc⟩ := one_paid (L₀).block.g hp h0 ht hj
  have hwork : a.work = (spans (L₀).block.g x.t P₀).map (item p.R r.src P₀) := by
    change (spans (L₀).block.g x.t (support p.R r.src ∪ insert 0 (insert x.t P₀))).map
      (item p.R r.src (insert 0 (insert x.t P₀))) = _
    rw [he, hs,union_eq_right.mpr (singleton_subset_iff.mpr hj)]
  have hwalls : a.walls = [z] := by
    change paidWalls (L₀).block.g x.t (insert 0 (insert x.t P₀)) (support p.R r.src)
      (fixedSpans (L₀).block.g x.t (insert 0 (insert x.t P₀)) (support p.R r.src)) = _
    rwa [he,hs]
  have hfixed : a.fixed = fixedSpans (L₀).block.g x.t P₀ {j} := by
    change fixedSpans (L₀).block.g x.t (insert 0 (insert x.t P₀)) (support p.R r.src) = _
    rw [he,hs]
  obtain ⟨hf,hg⟩ := wall_group hp hjz htz hc hwalls hwork
  refine ⟨hf,_,⟨a,z,rfl,(mem_Icc.mp hjz).1.trans (mem_Icc.mp hjz).2,htz,hl,
    fixed_length hs hv.mem hjz (a := a) rfl hfixed⟩, ?_⟩
  intro b hb hn
  change b ∈ split L₀ p x a at hb
  rw [split,if_neg (Bool.eq_false_iff.mp hf)] at hb
  split at hb
  · exact (hn (List.mem_singleton.mp hb)).elim
  obtain ⟨bs,hbs,hb⟩ := List.mem_flatMap.mp hb
  rw [hg] at hbs
  rw [List.mem_singleton.mp hbs,List.map_singleton,slice_eq (a := a) rfl] at hb
  dsimp only at hb
  rw [point_menus L₀ p x w hd] at hb
  exact mem_singleton.mp (mem_toList.mp (List.mem_filter.mp hb).1)

variable (hx : OK (plan hd Q ε h).K ε p x)
local notation "E₀" => (P1.ePl hd Q ε h p x w hx)

lemma tag_spec (γ : Ω₀) :
    let y := (E₀ γ.1).1
    y.1 ∈ indices L₀ p x P₀ ∧ (C₀).get γ.1 ∈ P7.accepted L₀ p x w (replayAt L₀ p x P₀ y.1) := by
  have ht := (P21.Occurrence.placed_mem L₀ p x w).mp (E₀ γ.1).2
  rw [P1.ePl_spec] at ht
  exact ⟨ht.1.1,List.mem_filter.mpr ⟨ht.1.2,decide_eq_true ht.2⟩⟩

lemma center (γ : Ω₀) {j : Fin x.t} (hj : j.val ∈ sigC hd Q ε h p x w γ) :
    j ∈ (E₀ γ.1).1.1.1.cen := by
  let i := (E₀ γ.1).1.1
  have hm := (mem_filter.mp hj).2
  rw [dif_pos j.isLt] at hm
  have hh := Copies.owns_mark L₀ p ((C₀).get γ.1) j hm
  have hex (c : List (Part d x.t)) (hc : j ∈ Copies.reserved c) :
      ∃ I ∈ c, j ∈ I.hist.src.centered := by
    induction c with
    | nil => contradiction
    | cons I l ih =>
      rcases mem_union.mp hc with ha|ha
      · exact ⟨I,List.mem_cons_self,ha⟩
      obtain ⟨J,hJ,hj'⟩ := ih ha
      exact ⟨J,List.mem_cons_of_mem _ hJ,hj'⟩
  obtain ⟨I,hI,hij⟩ := hex _ hh
  obtain ⟨hi, hb⟩ := tag_spec hd Q ε h p x w hx γ
  obtain ⟨bs,_,he⟩ := P21.Occurrence.layout_of_split (CA1V2J.P3.perm_bound x w)
    hi (List.mem_filter.mp hb).1
  have hf := List.mem_map_of_mem (f := Part.hist) hI
  rw [he] at hf
  obtain ⟨B,_,hb'⟩ := List.mem_map.mp hf
  rw [← hb', P1.centered_restrictTo, P21.Slice.source_eq] at hij
  exact (mem_filter.mp hij).1

lemma labelled (hw : x.P.live w) (γ : Ω₀)
    (hdeg : P4cx.degree hd Q ε h p x w γ = 1)
    {j : Fin x.t} (hj : j.val ∈ sigC hd Q ε h p x w γ) :
    let i := (E₀ γ.1).1.1
    i = (pointRecipe j (i.1.side j), []) ∧ SingleWall hd Q ε h p x w ((C₀).get γ.1) ∧
      ∀ b ∈ split L₀ p x (replayAt L₀ p x P₀ i), b ≠ [] → b = (C₀).get γ.1 := by
  let i := (E₀ γ.1).1.1
  obtain ⟨hi,hb⟩ := tag_spec hd Q ε h p x w hx γ
  have ha := (P7.placement_grade p x hd Q ε h hx w hw (P21.Slice.final_mem hi) hb).1
  rw [P21.Slice.source_eq] at ha
  have hdeg' : altAgy.degTotal (i.1.src.degree p.R) = 1 := by rw [← ha]; exact hdeg
  obtain ⟨hv,ys,hq,_⟩ := (mem_indices L₀ p x P₀).mp hi
  obtain ⟨hp,hs⟩ := point_of_one hv hx.1 hdeg' (center hd Q ε h p x w hx γ hj)
  obtain ⟨hf,c,hc,he⟩ := fixed_split hd Q ε h p x w hv (mem_filter.mp hj).1 hs
  have hq' : i.2 = [] := by
    change Route (L₀).block.g (start L₀ p x P₀ i.1.src).work i.2 ys at hq
    generalize i.2 = q at hq ⊢
    cases hq with
    | nil => rfl
    | cons hm _ =>
      have := branch_mem hm
      change unfinishedAny (start L₀ p x P₀ i.1.src).work = false at hf
      simp [D3.moves,no_focus hf] at this
  have hre : replayAt L₀ p x P₀ i = start L₀ p x P₀ i.1.src := by rw [replayAt,hq']; rfl
  have hm := (List.mem_filter.mp hb).1
  change (C₀).get γ.1 ∈ split L₀ p x (replayAt L₀ p x P₀ i) at hm
  rw [hre] at hm
  refine ⟨Prod.ext hp hq',?_,?_⟩
  · rw [he _ hm γ.2.1]; exact hc
  · change ∀ b ∈ split L₀ p x (replayAt L₀ p x P₀ i), _
    rw [hre,he _ hm γ.2.1]
    exact he

include hx in
/-- At a given permanent departure, even the unfiltered index count costs at most
one priority row. This bound counts duplicates of the same placement separately. -/
lemma count_at (hw : x.P.live w) (j : Fin x.t) :
    (univ.filter fun γ : Ω₀ => P4cx.degree hd Q ε h p x w γ = 1 ∧
      j.val ∈ sigC hd Q ε h p x w γ).card ≤ Fintype.card (D2.Row d) := by
  rw [← card_univ]
  refine card_le_card_of_injOn (fun γ => (E₀ γ.1).1.1.1.side j)
    (fun _ _ => mem_univ _) ?_
  intro γ hγ β hβ he
  obtain ⟨hg,hj⟩ := (mem_filter.mp hγ).2
  obtain ⟨hb,hj'⟩ := (mem_filter.mp hβ).2
  obtain ⟨ei,_,hu⟩ := labelled hd Q ε h p x w hx hw γ hg hj
  have ej := (labelled hd Q ε h p x w hx hw β hb hj').1
  have eq : (E₀ γ.1).1.1 = (E₀ β.1).1.1 := ei.trans
    ((congrArg (fun y => (pointRecipe j y, [])) he).trans ej.symm)
  have hm := (List.mem_filter.mp (tag_spec hd Q ε h p x w hx β).2).1
  rw [← eq] at hm
  apply Subtype.ext
  apply (E₀).injective
  apply Subtype.ext
  refine Prod.ext eq ?_
  rw [P1.ePl_spec,P1.ePl_spec]
  exact (hu _ hm β.2.1).symm

end Placement

section Price
open altAgy
open private P6.cap P6.Fits P6.Fits.card P6.stars_fit P6.price from CritFPTAS.CA1V2_P6
open private altAgy.unitStoppedRows_eq_listProd from CritFPTAS.CA1V2_P16_alt_agy_W2_Sites
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d) (w : Word d x.t)
local notation "L₀" => (plan hd Q ε h)
local notation "K₀" => (D6.Grid L₀ p x)
local notation "C₀" => (D8.placements L₀ p x w)
local notation "Ω₀" => (Comp hd Q ε h p x w)

lemma volume_le (b : Replay d x.t) (y : D2.Span)
    (hb : (slice (L₀).block.g p.R b y).fixed = [] ∨
      ∃ u, (slice (L₀).block.g p.R b y).fixed = [u] ∧ y.1 ≤ u.1 ∧ u.2 ≤ y.2) :
    (Outer.volume L₀ x w (part L₀ p x w hd b y) : ℝ) ≤
      (L₀).Ctag * ((y.2 + 1 - y.1 : ℕ) : ℝ) := by
  rw [Outer.volume,tags,D4.tagSets,decls_eq,← P6.price hd Q ε h,← Nat.cast_mul, Nat.cast_le]
  rcases hb with he | ⟨u,he,hl,hr⟩
  · simp [wallDecls,he]
  let D : D4.Declaration x.V := ⟨y.1,Nat.pair y.1 1,true,false,[2,u.1,u.2],
    D4.stars x w none u,∅⟩
  have hs : wallDecls L₀ p x w b y = [D] := by
    simp only [wallDecls,he]
    rfl
  rw [hs,List.map_singleton,List.map_singleton,List.sum_singleton]
  refine (P6.Fits.card (D := D) (P6.stars_fit hd x w (r := (L₀).block.Dc)
    (Nat.succ_pos _) none u.1 u.2)).trans ?_
  rw [mul_comm (u.2 + 1 - u.1)]
  exact Nat.mul_le_mul (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) (by omega)

lemma tag_exp (n y : ℕ) (hv : (n : ℝ) ≤ (L₀).Ctag * y) :
    Real.exp ((K₀).ε0 * n) ≤ 2 ^ y := by
  have hp : 0 < (L₀).Ctag := D0.tagPrice_pos hd _
  have he := Outer.eps_pos hd Q ε h p x
  have ha : (K₀).ε0 * (L₀).Ctag = D0.small hd ε / 2 := by
    change D0.small hd ε / (2 * (L₀).Ctag) * (L₀).Ctag = _
    field_simp
  refine (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hv he.le)).trans ?_
  rw [← mul_assoc,ha,mul_comm,Real.exp_nat_mul]
  apply pow_le_pow_left₀ (Real.exp_pos _).le
  apply (Real.le_log_iff_exp_le (by norm_num : (0:ℝ) < 2)).mp
  have hm := mul_nonneg (thetaW_pos hd).le (Real.sqrt_nonneg (d : ℝ))
  linarith only [hm,altNamed.small_le_quarter hd ε h,Real.log_two_gt_d9]

lemma support_le (b : Replay d x.t) (y : D2.Span) (hy : y.1 ≤ y.2) :
    (Fibre.footprint L₀ [part L₀ p x w hd b y]).card ≤ y.2 + 1 - y.1 + (L₀).block.g + 1 := by
  let I := part L₀ p x w hd b y
  have hs : I.recd.base.supp (L₀).block.toV1 = padIv (L₀).block.g y.1 y.2 ∪ ∅ ∪ ∅ := rfl
  change (Fibre.footprint L₀ [I]).card ≤ _
  simp only [Fibre.footprint,List.map_singleton,List.foldr_cons,List.foldr_nil,union_empty,
    Fibre.sites,hs]
  refine (card_insert_le ..).trans (Nat.add_le_add_right ?_ _)
  refine (card_le_card_of_injOn Fin.val (fun j hj => (mem_filter.mp hj).2)
    Fin.val_injective.injOn).trans ?_
  rw [padIv,Nat.card_Icc,ell0]
  omega

lemma z_le (b : Replay d x.t) (y : D2.Span)
    (he : altAgy.degTotal (D8.uGrade [part L₀ p x w hd b y]) = 1) :
    D8.zGrade [part L₀ p x w hd b y] ≤ y.2 + 1 - y.1 + 2 := by
  let I := part L₀ p x w hd b y
  let B := I.recd.base
  change D8.zGrade [I] ≤ _
  simp only [D8.zGrade,List.map_singleton,List.sum_singleton]
  change altAgy.degTotal (D8.uGrade [I]) = 1 at he
  simp only [D8.uGrade,List.map_singleton,List.sum_singleton] at he
  change B.udeg.1 + B.udeg.2.1 + B.udeg.2.2 = 1 at he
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

def wallBits (g : ℕ) := 3 * (4*(g+1)) + g + 3

theorem wall_cost (hx : OK (L₀).K ε p x) (γ : Ω₀)
    (hg : P4cx.degree hd Q ε h p x w γ = 1)
    (hs : SingleWall hd Q ε h p x w ((C₀).get γ.1)) :
    P4cx.cost hd Q ε h p x w η a v γ ≤
      altNamed.stageUnit d * 2 ^ wallBits (L₀).block.g := by
  obtain ⟨b,y,hc,hy,_,hl,hb⟩ := hs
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
  have hout : ‖Readers.outer L₀ p x w [I] η a‖ ≤ altNamed.stageUnit d * 2 ^ n := by
    have h1 := Outer.bound L₀ p x w (Outer.eps_pos hd Q ε h p x)
      (Readers.atTail L₀ p x η a (P8.basePoint L₀ p x).2.2.2) [I]
    have h2 := altAgy.outer_price_prod_le hd Q ε h p x w hx.1 hm η.1
    dsimp only at h2
    simp only [hg,pow_one,List.map_singleton,List.sum_singleton,hdmd,pow_zero,one_mul] at h2
    exact (h1.trans h2).trans (mul_le_mul_of_nonneg_left
      (tag_exp hd Q ε h p x _ n (volume_le hd Q ε h p x w b y hb))
      (altNamed.stageUnit_pos d).le)
  have hz : Real.exp (D0.tube hd ε h) ^ D8.zGrade [I] ≤ (2:ℝ) ^ (n+2) :=
    (pow_le_pow_left₀ (Real.exp_pos _).le (Short.exp_le hd ε h) _).trans
      (pow_le_pow_right₀ (by norm_num) (z_le hd Q ε h p x w b y hg))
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
  apply mul_le_mul_of_nonneg_left _ (altNamed.stageUnit_pos d).le
  apply pow_le_pow_right₀ (by norm_num)
  unfold wallBits n
  omega

lemma row_price :
    (Fintype.card (D2.Row d) : ℝ) *
      (altNamed.stageUnit d * 2 ^ wallBits (D0.layout hd ε).g) ≤ sigPrice hd ε h := by
  let g := (D0.layout hd ε).g
  have hc : Fintype.card (D2.Row d) ≤ 2 ^ (3*d) := by
    simp only [D2.Row,D2.SideChoice,Fintype.card_fun,Fintype.card_fin,
      Fintype.card_prod,Fintype.card_bool,Fintype.card_option,pow_mul]
    exact (Nat.pow_le_pow_left (by decide : 2 * (2+1) ≤ 2^3) _).trans
      (Nat.pow_le_pow_right (by decide) (Nat.sub_le d 1))
  have hb : 3*d + wallBits g ≤ D0.padding hd ε := by
    have hs := altCodex2.span_price hd ε (t := 4*g+3) (n := 1) (by dsimp [g]; omega)
    rw [mul_one] at hs
    refine le_trans ?_ hs
    unfold wallBits altCodex2.bits Short.valueBits
    nlinarith
  have ht := altNamed.stageUnit_pos d
  have he := altCodex2.envelope_ge hd ε h
  have hp : altNamed.stageUnit d ≤ altOpusPI.C_PI hd ε h :=
    (le_mul_of_one_le_right ht.le (altOpusPI.one_le_Γ_PI hd ε h)).trans
      (le_mul_of_one_le_right (mul_nonneg ht.le
        (zero_le_one.trans (altOpusPI.one_le_Γ_PI hd ε h))) (le_max_left _ _))
  have hw : 0 ≤ D0.envelope hd ε h := (by positivity : 0 ≤ (2:ℝ) ^ D0.padding hd ε).trans he
  rw [mul_left_comm]
  refine (mul_le_mul hp (show (Fintype.card (D2.Row d) : ℝ) * 2 ^ wallBits g ≤
    1 + D0.envelope hd ε h from ?_) (by positivity) (ht.le.trans hp)).trans ?_
  · refine le_trans (mul_le_mul_of_nonneg_right
      (show (Fintype.card (D2.Row d) : ℝ) ≤ 2 ^ (3*d) by exact_mod_cast hc) (by positivity)) ?_
    rw [← pow_add]
    exact (pow_le_pow_right₀ (by norm_num) hb).trans
      (he.trans (le_add_of_nonneg_left zero_le_one))
  · have hm := ht.trans_le hp
    have := D0.small_pos hd h
    unfold sigPrice
    refine (le_mul_of_one_le_right (by positivity)
      (le_add_of_nonneg_left (Nat.cast_nonneg (α := ℝ) (altAgyR2.G_R2 hd ε)))).trans ?_
    exact le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity))

end Price
