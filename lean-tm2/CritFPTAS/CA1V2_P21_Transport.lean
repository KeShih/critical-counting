import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P21_Gap
import CritFPTAS.CA1V2_P21_Menu

/-!
# P21. Transport of actual restricted decorations

Keep the global path's step tape on each of its own parts. At a
separated cut this is the only change to a restricted history, on both
the exterior and isolated sides. The D4 menu is equivariant for this
change, including signs and incidence declarations.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P21.Transport
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words D4
open CritFPTAS.CA1V2J.P21.Path SourceCut
set_option maxHeartbeats 500000
set_option maxRecDepth 4096
variable {d t g R : ℕ} {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
  {P : Finset ℕ} {B C : Block d} {U V : List (Block d)}
  {i j k : Path.Index d x.t}

def span (h : Replay d t) : D2.Span :=
  ((h.work.head?.map Item.lo).getD 0,(h.work.getLast?.map Item.hi).getD 0)

def changeTape (a h : Replay d t) : Replay d t :=
  {h with steps := a.steps.filter fun e => D4.inside (span h) e.origin}

def part (a : Replay d t) (I : Part d t) : Part d t :=
  {I with hist := changeTape a I.hist}

def frame (a : Replay d t) (F : Frame d t) : Frame d t :=
  {F with hist := changeTape a F.hist}

@[simp] theorem twice (a b h : Replay d t) :
    changeTape a (changeTape b h) = changeTape a h := rfl

@[simp] theorem twice_part (a b : Replay d t) (I : Part d t) :
    part a (part b I) = part a I := rfl

@[simp] theorem span_restrict (g R : ℕ) (a : Replay d t) (B : Block d) :
    span (restrictTo g R a B) = B.span := by
  have e : (restrictTo g R a B).work.getLast? = some B.terminal := by
    simp [restrictTo,Block.work]
  rw [span,e]
  rcases B with ⟨_|⟨u,us⟩,y⟩ <;> rfl

@[simp] theorem change_restrict (g R : ℕ) (a : Replay d t) (B : Block d) :
    changeTape a (restrictTo g R a B) = restrictTo g R a B := by
  simp only [changeTape,span_restrict]
  rfl

theorem exterior (h : Slice.Cut L p x P B i j k)
    (hC : Disjoint (Icc C.span.1 C.span.2) (Icc B.span.1 B.span.2)) :
    let a := replayAt L p x P i
    let b := replayAt L p x P j
    changeTape b (restrictTo L.block.g p.R a C) = restrictTo L.block.g p.R b C := by
  have hs : D4.restrictSource (replayAt L p x P j).src C.span =
      D4.restrictSource (replayAt L p x P i).src C.span := by
    rw [Slice.source_eq,Slice.source_eq,h.project.stripped]
    apply restrict_mask
    intro n hn
    have hh : n ∉ Icc B.span.1 B.span.2 := disjoint_left.mp hC hn
    simp [SourceCut.compl,D4.inside] at hh ⊢
    omega
  dsimp only
  simp only [changeTape,span_restrict]
  simp only [restrictTo,hs,h.fixed,D4.blockers,h.boundary]

def Clear (g t : ℕ) (P : Finset ℕ) (B : Block d) :=
  ∀ n ∈ P3.Cut.blockers t P, n + g < B.span.1 ∨ B.span.2 + g < n

private theorem clean (h : Clear L.block.g x.t P B) (i : Path.Index d x.t) :
    let a := replayAt L p x P i
    let r := restrictTo L.block.g p.R a B
    r.fixed = [] ∧ r.boundary = D4.boundary L.block.g ∅ B.span [] x.t := by
  let a := replayAt L p x P i
  let S := P3.Cut.blockers x.t P
  have hb : D4.blockers a = S := by
    have he : a.boundary = (D2.beginReplay L.block.g p.R P i.1.src).boundary :=
      (perform_data _ _ _ _).2.2.1
    rw [← show D4.blockers (D2.beginReplay L.block.g p.R P i.1.src) = S from
      P23.blockers_start _ _ _ _]
    simp only [D4.blockers,he]
  have hs : S.filter (fun n => D4.inside B.span n) = ∅ := by
    ext n
    simp only [mem_filter,D4.inside,decide_eq_true_eq,notMem_empty,iff_false]
    rintro ⟨hn,h'⟩
    have := h _ hn
    omega
  have hf : (restrictTo L.block.g p.R a B).fixed = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro z hz
    have he : a.fixed = D2.fixedSpans L.block.g x.t S (D2.support p.R i.1.src) :=
      (perform_data _ _ _ _).2.1
    rw [he] at hz
    have he' := (List.mem_filter.mp hz).2
    unfold witOf at he'
    split at he'
    · rename_i hh
      obtain ⟨n,hn⟩ := hh
      obtain ⟨hn,hl,hr⟩ := mem_filter.mp hn
      have h' := h _ hn
      have hz' : enclosed B.span z = false := by
        simp only [enclosed,decide_eq_false_iff_not]
        omega
      simp [hz']
    · contradiction
  refine ⟨hf,?_⟩
  change D4.boundary L.block.g (D4.blockers a) B.span (restrictTo L.block.g p.R a B).fixed x.t = _
  simp only [hf,hb,D4.boundary,hs,filter_empty,List.filterMap_nil]

theorem internal (h : Slice.Cut L p x P B i j k) (hc : Clear L.block.g x.t P B) :
    let a := replayAt L p x P i
    let b := replayAt L p x ∅ k
    changeTape b (restrictTo L.block.g p.R a B) = restrictTo L.block.g p.R b B := by
  have h₀ : Clear L.block.g x.t ∅ B := by
    intro n hn
    apply hc
    simp [P3.Cut.blockers] at hn ⊢
    tauto
  have hs : D4.restrictSource (replayAt L p x ∅ k).src B.span =
      D4.restrictSource (replayAt L p x P i).src B.span := by
    rw [Slice.source_eq,Slice.source_eq,h.project.isolated]
    apply restrict_mask
    intro n hn
    simpa [D4.inside] using hn
  have hf := clean (p := p) hc i
  have hf' := clean (p := p) h₀ k
  dsimp only
  simp only [changeTape,span_restrict]
  have eq (a : Replay d x.t) : restrictTo L.block.g p.R a B =
      { src := D4.restrictSource a.src B.span
        work := B.work
        steps := a.steps.filter (fun e => D4.inside B.span e.origin)
        walls := match B.terminal with
          | .ob l r _ => [(l,r)]
          | .wd _ => []
        fixed := (restrictTo L.block.g p.R a B).fixed
        boundary := (restrictTo L.block.g p.R a B).boundary } := rfl
  rw [eq (replayAt L p x P i),eq (replayAt L p x ∅ k),hs,hf.1,hf.2,hf'.1,hf'.2]


section Menus
variable (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)
  (a : Replay d x.t)

private theorem frames_map (h : Replay d x.t) :
    frames L p x w (changeTape a h) = (frames L p x w h).map (frame a) := by
  simp only [frames,List.map_flatMap,List.map_map]
  rfl

private theorem wire_map (f : Frame d x.t) (ds : List (Declaration x.V)) (rs : List (Inc d)) :
    wire x w ds rs (frame a f) = (wire x w ds rs f).map (frame a) := by
  rw [wire,wire,List.map_map]
  rfl

private theorem prod_map {α β : Type} (f : α → α) (g : β → β) (u : α → List β)
    (hu : ∀ z, u (f z) = (u z).map g) {l : List α} {v : List β}
    (hv : v ∈ D4.product (l.map u)) :
    v.map g ∈ D4.product ((l.map f).map u) := by
  induction l generalizing v with
  | nil => simpa [D4.product] using hv
  | cons z l ih =>
    rw [List.map_cons,D4.product] at hv
    obtain ⟨y,hy,hv⟩ := List.mem_flatMap.mp hv
    obtain ⟨v,hv',rfl⟩ := List.mem_map.mp hv
    rw [List.map_cons,List.map_cons,List.map_cons,D4.product,hu]
    exact List.mem_flatMap.mpr ⟨_,List.mem_map_of_mem hy,List.mem_map.mpr ⟨_,ih hv',rfl⟩⟩

theorem decorate {c : List (Part d x.t)} {hs : List (Replay d x.t)}
    (h : c ∈ D4.decorate L p x w hs) :
    c.map (part a) ∈ D4.decorate L p x w (hs.map (changeTape a)) := by
  obtain ⟨fs,hf,h⟩ := List.mem_flatMap.mp h
  obtain ⟨gs,hg,h⟩ := List.mem_filterMap.mp h
  dsimp only at h
  split at h
  · rename_i hcy
    cases h
    refine List.mem_flatMap.mpr ⟨_,prod_map _ _ _ (frames_map L p x w a) hf,?_⟩
    have hm : matrix (gs.map (frame a)) = matrix gs := by
      rw [matrix,matrix,List.flatMap_map]
      rfl
    refine List.mem_filterMap.mpr ⟨gs.map (frame a),?_,?_⟩
    · simp only [List.flatMap_map]
      exact prod_map _ _ _ (fun f => wire_map x w a f _ _) hg
    · dsimp only
      rw [hm,if_pos hcy,List.map_map,List.map_map]
      rfl
  · contradiction

theorem menus {c : List (Part d x.t)} {hs : List (Replay d x.t)}
    (h : c ∈ D4.menus L p x hs) :
    c.map (part a) ∈ D4.menus L p x (hs.map (changeTape a)) := by
  classical
  obtain ⟨w,hw,h⟩ := mem_biUnion.mp h
  exact mem_biUnion.mpr ⟨w,hw,List.mem_toFinset.mpr
    (decorate L p x w a (List.mem_toFinset.mp h))⟩

private def Good (r : List (IRec2 d)) :=
  (∀ I ∈ r, WF4 L.block x.t I ∧ D4.obstacles L.block (permanents x.P w) I) ∧
  SelfNarrow (fun i : Fin r.length => r.get i) univ ∧
  SC.KID.ValidR2NoL3 L.block (fun i : Fin r.length => r.get i) (filterPair L x w) univ

private theorem good (c : List (Part d x.t)) :
    D4.valid L x w c ↔ Good L x w (c.map Part.recd) := by
  unfold D4.valid Good
  simp only [List.forall_mem_map]
  let G (n : ℕ) (f : Fin n → IRec2 d) := SelfNarrow f univ ∧
    SC.KID.ValidR2NoL3 L.block f (filterPair L x w) univ
  have eq {n m : ℕ} (e : n = m) (f : Fin n → IRec2 d) (g : Fin m → IRec2 d)
      (h : ∀ i, f i = g (Fin.cast e i)) : G n f ↔ G m g := by
    subst m
    have he : f = g := funext h
    rw [he]
  refine and_congr Iff.rfl (eq (by simp) (placed c) (c.map Part.recd).get ?_)
  intro i
  simp [placed]

theorem valid {c : List (Part d x.t)} :
    D4.valid L x w (c.map (part a)) ↔ D4.valid L x w c := by
  rw [good,good,List.map_map]
  rfl

theorem compatible_map {c : List (Part d x.t)} (hc : compatible L p x w c) :
    compatible L p x w (c.map (part a)) := by
  rcases hc with rfl|⟨h,hv⟩
  · exact Or.inl rfl
  refine Or.inr ⟨?_,(valid L x w a).mpr hv⟩
  have hh := decorate L p x w a h
  rw [List.map_map] at hh ⊢
  exact hh

end Menus


section Positions

structure Triple (d t : ℕ) where
  before : List (Part d t)
  mid : Part d t
  after : List (Part d t)

namespace Triple

variable {c : Triple d x.t} {a b u : Replay d x.t}

def all (s : Triple d t) := s.before ++ s.mid :: s.after
def rest (s : Triple d t) := s.before ++ s.after

def move (b u : Replay d t) (s : Triple d t) : Triple d t :=
  ⟨s.before.map (part b),part u s.mid,s.after.map (part b)⟩

def Ready (L : Plan d) (x : Instc d) (w : Word d x.t) (s : Triple d x.t) :=
  D4.valid L x w s.all ∧ s.mid.recd.base.implicitShape = true ∧
    ∀ I ∈ s.all, s.mid.recd.base.tmark ∉ I.recd.base.tgts

def Aligned (L : Plan d) (p : Par) (a u : Replay d t)
    (U : List (Block d)) (B : Block d) (V : List (Block d)) (s : Triple d t) :=
  s.before.map Part.hist = U.map (restrictTo L.block.g p.R a) ∧
  s.mid.hist = restrictTo L.block.g p.R u B ∧
  s.after.map Part.hist = V.map (restrictTo L.block.g p.R a)

def Full (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)
    (a : Replay d x.t) (U : List (Block d)) (B : Block d) (V : List (Block d))
    (s : Triple d x.t) :=
  Aligned L p a a U B V s ∧ Ready L x w s ∧
    s.all ∈ D4.decorate L p x w (s.all.map Part.hist)

def Pair (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)
    (b u : Replay d x.t) (U : List (Block d)) (B : Block d) (V : List (Block d))
    (s : Triple d x.t) :=
  Aligned L p b u U B V s ∧ Ready L x w s ∧
    s.rest ∈ D4.decorate L p x w (s.rest.map Part.hist) ∧
    [s.mid] ∈ D4.decorate L p x w [s.mid.hist]

private theorem nodup {r : List (Part d x.t)} (hv : D4.valid L x w r) : r.Nodup := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hu,_⟩ := hv
  apply List.nodup_iff_injective_get.mpr
  intro i j he
  exact hu i (mem_univ _) j (mem_univ _) (congrArg (fun I : Part d x.t => I.recd.base.tmark) he)

theorem Ready.erase (h : Ready L x w c)
    (hd : c.all ∈ D4.decorate L p x w (c.all.map Part.hist)) :
    c.rest ∈ D4.decorate L p x w (c.rest.map Part.hist) := by
  classical
  let P : Part d x.t → Bool := fun I => decide (I ≠ c.mid)
  have hne : c.mid ∉ c.rest := (List.nodup_cons.mp (List.nodup_middle.mp (nodup h.1))).1
  have hkeep {l : List (Part d x.t)} (hl : l ⊆ c.rest) : l.filter P = l :=
    List.filter_eq_self.mpr fun _ hm => decide_eq_true fun he => hne (he ▸ hl hm)
  have he : c.all.filter P = c.rest := by
    rw [all,List.filter_append,List.filter_cons,hkeep (fun _ hm => List.mem_append_left _ hm),
      hkeep (fun _ hm => List.mem_append_right _ hm)]
    simp [P,rest]
  rw [← he]
  apply decorate_filter L p x w hd h.1
  intro I _ hi
  have hi' : I = c.mid := by simpa [P] using hi
  rw [hi']
  exact h.2

theorem Ready.move (h : Ready L x w c) (b u : Replay d x.t) :
    Ready L x w (c.move b u) := by
  have he : (c.move b u).all.map Part.recd = c.all.map Part.recd := by
    simp only [Triple.move,all,List.map_append,List.map_cons,List.map_map]
    rfl
  refine ⟨(good _ _ _ _).mpr (he.symm ▸ (good _ _ _ _).mp h.1),h.2.1,?_⟩
  intro I hi
  have hm : I.recd ∈ c.all.map Part.recd := he ▸ List.mem_map_of_mem hi
  obtain ⟨J,hJ,he'⟩ := List.mem_map.mp hm
  rw [← he']
  exact h.2.2 _ hJ

theorem move_twice (a u b v : Replay d t) (s : Triple d t) :
    (s.move a u).move b v = s.move b v := by
  simp only [move,List.map_map]
  rfl

private theorem self_list {r : List (Part d t)} {a : Replay d t} {bs : List (Block d)}
    (h : r.map Part.hist = bs.map (restrictTo g R a)) : r.map (part a) = r := by
  apply List.map_congr_left (g := id) (f := part a) (l := r) ?_ |>.trans (List.map_id _)
  intro I hi
  have hm : I.hist ∈ bs.map (restrictTo g R a) := h ▸ List.mem_map_of_mem hi
  obtain ⟨B,_,he⟩ := List.mem_map.mp hm
  simp only [part,← he,change_restrict]
  rw [he]
  rfl

theorem Aligned.self (h : Aligned L p b u U B V c) : c.move b u = c := by
  have hm : part u c.mid = c.mid := by
    simp only [part,h.2.1,change_restrict]
    rw [← h.2.1]
  rw [Triple.move,self_list h.1,hm,self_list h.2.2]

private theorem change_list {r : List (Part d t)} {a b : Replay d t} {bs : List (Block d)}
    (h : r.map Part.hist = bs.map (restrictTo g R a))
    (he : ∀ C ∈ bs, changeTape b (restrictTo g R a C) = restrictTo g R b C) :
    (r.map (part b)).map Part.hist = bs.map (restrictTo g R b) := by
  have hh : (r.map (part b)).map Part.hist = (r.map Part.hist).map (changeTape b) := by
    rw [List.map_map,List.map_map]
    rfl
  rw [hh,h,List.map_map]
  exact List.map_congr_left he

def Transfers (L : Plan d) (p : Par) (a b u v : Replay d t)
    (U : List (Block d)) (B : Block d) (V : List (Block d)) :=
  (∀ C ∈ U ++ V, changeTape b (restrictTo L.block.g p.R a C) = restrictTo L.block.g p.R b C) ∧
  changeTape v (restrictTo L.block.g p.R u B) = restrictTo L.block.g p.R v B

theorem Transfers.symm {v : Replay d x.t} (h : Transfers L p a b u v U B V) :
    Transfers L p b a v u U B V := by
  constructor
  · intro C hc
    rw [← h.1 _ hc,twice,change_restrict]
  · rw [← h.2,twice,change_restrict]

theorem Aligned.transfer {v : Replay d x.t} (h : Aligned L p a u U B V c)
    (he : Transfers L p a b u v U B V) : Aligned L p b v U B V (c.move b v) := by
  refine ⟨change_list h.1 (fun _ hc => he.1 _ (List.mem_append_left _ hc)),?_,
    change_list h.2.2 (fun _ hc => he.1 _ (List.mem_append_right _ hc))⟩
  change changeTape v c.mid.hist = _
  rw [h.2.1,he.2]


private theorem own {r : List (Part d x.t)}
    (h : r ∈ D4.decorate L p x w (r.map Part.hist)) (a : Replay d x.t) :
    r.map (part a) ∈ D4.decorate L p x w ((r.map (part a)).map Part.hist) := by
  have he := decorate L p x w a h
  rw [List.map_map] at he ⊢
  exact he

theorem Pair.transfer {v : Replay d x.t} (h : Pair L p x w a u U B V c)
    (he : Transfers L p a b u v U B V) : Pair L p x w b v U B V (c.move b v) := by
  refine ⟨Aligned.transfer h.1 he,Ready.move h.2.1 _ _,?_,own (r := [c.mid]) h.2.2.2 v⟩
  have hr : (c.move b v).rest = c.rest.map (part b) := (List.map_append).symm
  rw [hr]
  exact own h.2.2.1 b

theorem Full.pair (h : Full L p x w a U B V c) : Pair L p x w a a U B V c := by
  refine ⟨h.1,h.2.1,Ready.erase h.2.1 h.2.2,?_⟩
  exact decorate_static L p x w h.2.2 (by simp [all]) h.2.1.2.1

theorem Pair.full (h : Pair L p x w a a U B V c) : Full L p x w a U B V c :=
  ⟨h.1,h.2.1,decorate_insert L p x w (a := c.before) (b := c.after) h.2.2.1 h.2.1.2.1 h.2.2.2⟩

def equiv (w : Word d x.t) (he : Transfers L p a b a u U B V) :
    {s // Full L p x w a U B V s} ≃ {s // Pair L p x w b u U B V s} where
  toFun s := ⟨s.val.move b u,Pair.transfer (Full.pair s.property) he⟩
  invFun s := ⟨s.val.move a a,Pair.full (Pair.transfer s.property he.symm)⟩
  left_inv s := Subtype.ext ((move_twice _ _ _ _ _).trans (Aligned.self s.property.1))
  right_inv s := Subtype.ext ((move_twice _ _ _ _ _).trans (Aligned.self s.property.1))

open Slice
open private Gap.single_region from CritFPTAS.CA1V2_P21_Gap

private theorem transfers (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (hk : D4.kind B.terminal ≠ .wall) (h : Gap.Fits L.block.g (permanents x.P w) U B V)
    (k : Grouped L p x ∅ [B])
    (he : Slice.Cut L p x (permanents x.P w) B i j k.val) :
    let P := permanents x.P w
    let a := replayAt L p x P i
    Transfers L p a (replayAt L p x P j) a (replayAt L p x ∅ k.val) U B V := by
  constructor
  · intro C hc
    apply exterior he
    apply disjoint_left.mpr
    intro n hn hn'
    simp only [mem_Icc] at hn hn'
    rcases List.mem_append.mp hc with hu|hv
    · have := h.2.1 _ hu
      omega
    · have := h.2.2 _ hv
      omega
  · apply internal he
    have hz := (Gap.single_region hd hr hg hk k).zone
    intro n hn
    simp only [P3.Cut.blockers,mem_insert] at hn
    rcases hn with rfl|rfl|hn
    · have := hz.west
      omega
    · exact Or.inr (lt_of_lt_of_le hz.east hz.bound)
    · exact h.1 _ hn

abbrev Joint (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)
    (U : List (Block d)) (B : Block d) (V : List (Block d)) :=
  Σ i : Grouped L p x (permanents x.P w) (U ++ B :: V),
    {s // Full L p x w (replayAt L p x (permanents x.P w) i.val) U B V s}

abbrev Separate (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)
    (U : List (Block d)) (B : Block d) (V : List (Block d)) :=
  Σ z : Grouped L p x (permanents x.P w) (U ++ V) × Grouped L p x ∅ [B],
    {s // Pair L p x w (replayAt L p x (permanents x.P w) z.1.val)
      (replayAt L p x ∅ z.2.val) U B V s}

/-- Isolating a static interval respects both branch multiplicities and
the actual decoration at the given word. The validity test on the pair
is the test on the union of its records. -/
theorem factor (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (hk : D4.kind B.terminal ≠ .wall) (h : Gap.Fits L.block.g (permanents x.P w) U B V) :
    let P := permanents x.P w
    ∃ e : Joint L p x w U B V ≃ Separate L p x w U B V, ∀ i,
      Slice.Cut L p x P B i.1.val (e i).1.1.val (e i).1.2.val ∧
      (e i).2.val = i.2.val.move (replayAt L p x P (e i).1.1.val)
        (replayAt L p x ∅ (e i).1.2.val) := by
  obtain ⟨e,he⟩ := Gap.factor_fits hd hr hg hk h
  refine ⟨Equiv.sigmaCongr e (fun i => equiv w (transfers hd hr hg hk h (e i).2 (he i))),?_⟩
  exact fun i => ⟨he i.1,rfl⟩

end Triple
end Positions

end CritFPTAS.CA1V2J.P21.Transport
end
