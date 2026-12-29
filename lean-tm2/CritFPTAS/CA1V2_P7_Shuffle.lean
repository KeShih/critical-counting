import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P7_Blockers
import CritFPTAS.CA1V2_P7_Slots

/-!
# P7. Disjoint permutation coordinates in the original replay

Allocate every nonconstant frozen factor to its paid interval, before
evaluating any restricted table. The P3 support invariant is stated on
the full layer. It allows that layer to be used with the individual
centering masks and independent permutations of the parts.
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P7.Shuffle
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words D2 D3 D4 P3 P3.Barrier
open SC.Phi.N SC.Phi.N.lemmaB_inj_aux
open private P4.Account P4.accounts P4.Account.inside P4.Has P4.Apart P4.region P4.loc
  P4.at_ob P4.cover_spans P4.contains_of_cover P4.sep_work P4.has_loc
  P4.slice_flat P4.grouped_slices P4.Slices P4.Slices.free P4.Slices.cover P4.Account.cover P4.Slices.sep P4.Slices.ord
  P4.grouped_gaps P4.piece_bounds P4.piece_gap P4.compare_spans P4.last_mem
  from CritFPTAS.CA1V2_P4

set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
variable {d m t g R : ℕ} {s : Source d t} {u : D2.Span}
  {a : Replay d t} {l : Layer d} {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}

/-- Idle fixed spans contribute the constant one. See P3.Initial and
the wall-only calculation in CA1V2_P7_alt_codex2. -/
private theorem idle (Q : Quadrature d m) (e : D3.Draw d m t) (hs : s ∈ sources d t)
    (hu : Disjoint (support R s) (P4.region u)) (θ : Spins d) :
    initialTable Q s e u [] [] θ = 1 := by
  have hp : u.1 = 0 → s.initial = false := by
    intro h
    by_contra! h'
    exact disjoint_left.mp hu (show 0 ∈ support R s by simp [support,D2.optional,h'])
      (mem_Icc.mpr ⟨h.le,Nat.zero_le _⟩)
  have he (k : Fin t) (hk : k.val ∈ P4.region u) : ¬ Used s k :=
    fun h => disjoint_left.mp hu (used_mem hs k h) hk
  let ks := univ.filter fun k : Fin t => k.val ∈ P4.region u
  have ha : ∏ k ∈ ks, armWeight s [] θ k = 1 := by
    apply prod_eq_one
    intro k hk
    have hn : s.transition k = none := by_contra fun h =>
      he k (mem_filter.mp hk).2 (Or.inl h)
    simp [armWeight,hn,transitionVal]
  have hr : ∏ k ∈ ks, rowWeight Q s e [] θ k = 1 := by
    apply prod_eq_one
    intro k hk
    have h := he k (mem_filter.mp hk).2
    have hn : k ∉ s.centered := fun h' => h (centered_used hs k h')
    have hv : ¬ (D2.labels (D2.row s k)).Nonempty := fun h' => h (Or.inr h')
    have hj (j : Fin (d-1)) : selected (D2.row s k j) ≠ true :=
      fun h' => hv ⟨j,mem_filter.mpr ⟨mem_univ _,h'⟩⟩
    simp [rowWeight,hn,hv,sideVal,hj]
  unfold initialTable
  change _ * (∏ k ∈ ks, armWeight s [] θ k) * (∏ k ∈ ks, rowWeight Q s e [] θ k) = _
  rw [ha,hr]
  split
  · rename_i h0
    simp [initialVal,hp h0]
  · simp

/-- A new frozen table carries exactly the span used to update
the paid wall list. This also handles a join of two old obstacles. -/
theorem frozen_paid (Q : Quadrature d m) (ρ : Fin x.t → Fin m)
    {n : ℕ} {b : Replay d x.t} {l : Layer d}
    (hb : b ∈ layer L p x w n)
    (he : replay Q L.block.g p.R (permanents x.P w) (draw w ρ) b = some l) :
    ∀ z ∈ l.frozen, (∀ θ, z.2 θ = 1) ∨
      ∀ i ∈ P4.region z.1, i ≤ x.t → P4.Has b.walls i := by
  induction n generalizing b l with
  | zero =>
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hb
    change some (D3.initial Q (draw w ρ) (start L p x (permanents x.P w) s)) = some l at he
    obtain rfl := Option.some.inj he
    let U := support p.R s
    let S := insert 0 (insert x.t (permanents x.P w))
    let F := fixedSpans L.block.g x.t S U
    intro z hz
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hz
    by_cases h : Disjoint U (P4.region u)
    · exact .inl (idle Q _ hs h)
    right
    intro i hi ht
    change u ∈ F at hu
    change i ∈ Icc u.1 u.2 at hi
    change P4.Has (paidWalls L.block.g x.t S U F) i
    unfold paidWalls
    apply P4.cover_spans _ _ ht
    refine mem_biUnion.mpr ⟨u,List.mem_toFinset.mpr hu,?_⟩
    obtain ⟨o,hw⟩ := Option.isSome_iff_exists.mp (List.mem_filter.mp hu).2
    rw [if_neg h,hw]
    exact mem_Icc.mpr ⟨min_le_of_left_le (mem_Icc.mp hi).1,le_max_of_le_left (mem_Icc.mp hi).2⟩
  | succ n ih =>
    rw [layer_succ] at hb
    obtain ⟨b,hprev,h⟩ := List.mem_flatMap.mp hb
    unfold reduce at h
    split at h
    · obtain ⟨⟨r,j⟩,hj,rfl⟩ := List.mem_map.mp h
      obtain ⟨l',hl',hw⟩ := layer_replay Q L p x w ρ n hprev
      obtain rfl := Option.some.inj
        ((advance_ok Q r j hl' hw (List.mem_zipIdx_iff_getElem?.mp hj)).symm.trans he)
      have old (z) (hz : z ∈ l'.frozen) :
          (∀ θ, z.2 θ = 1) ∨ ∀ i ∈ P4.region z.1, i ≤ x.t →
            P4.Has (r.walls L.block.g x.t b.walls) i := by
        rcases ih hprev hl' z hz with hh|hh
        · exact .inl hh
        right
        intro i hi ht
        unfold Move.walls
        split
        · obtain ⟨u,hu,hui⟩ := hh i hi ht
          exact P4.cover_spans _ (mem_biUnion.mpr
            ⟨u,List.mem_toFinset.mpr (List.mem_cons_of_mem _ hu),hui⟩) ht
        · exact hh i hi ht
      intro z hz
      unfold Layer.applyMove at hz
      cases hres : r.result with
      | wd => exact old z (by simpa [hres] using hz)
      | ob =>
        simp only [hres,List.mem_cons] at hz
        rcases hz with rfl|hz
        · right
          intro i hi ht
          change P4.Has (r.walls L.block.g x.t b.walls) i
          rw [Move.walls,if_pos (by simp [hres,isOb])]
          exact P4.cover_spans _ (mem_biUnion.mpr
            ⟨_,List.mem_toFinset.mpr List.mem_cons_self,hi⟩) ht
        · exact old z hz
    · rw [List.mem_singleton.mp h] at he ⊢
      exact ih hprev he


structure Transfer (a : Replay d t) (xs ys : List (Item d)) : Prop where
  free : words ys = words xs
  cover : ∀ i, P4.Has a.walls i → (∃ y ∈ xs, Holds y i) → ∃ y ∈ ys, Holds y i

variable {xs ys us vs : List (Item d)}
theorem Transfer.refl (a : Replay d t) (xs : List (Item d)) : Transfer a xs xs :=
  ⟨rfl,fun _ _ h => h⟩

theorem Transfer.append (hu : Transfer a xs ys) (hv : Transfer a us vs) :
    Transfer a (xs ++ us) (ys ++ vs) := by
  constructor
  · have hw (p q : List (Item d)) : words (p ++ q) = words p ++ words q := by
      simp [words]
    rw [hw,hw,hu.free,hv.free]
  · rintro i hi ⟨y,hy,hh⟩
    rcases List.mem_append.mp hy with h|h
    · obtain ⟨z,hz,h⟩ := hu.cover i hi ⟨y,h,hh⟩
      exact ⟨z,List.mem_append_left _ hz,h⟩
    · obtain ⟨z,hz,h⟩ := hv.cover i hi ⟨y,h,hh⟩
      exact ⟨z,List.mem_append_right _ hz,h⟩

private theorem wall_transfer (hg : 1 ≤ g) (ha : SC.Phi.Inv g a.work)
    (hc : P4.Account R a) {lo hi : ℕ} {att : List (SC.Phi.Rec d)}
    (hy : .ob lo hi att ∈ a.work) (ht : hi ≤ t) (stop : Bool) :
    Transfer a [.ob lo hi att] ((wallSpans g a lo hi stop).map (sliceItem att)) := by
  constructor
  · simp [words,List.filterMap_map,Function.comp_def,sliceItem]
  · rintro i ⟨z,hz,hzi⟩ ⟨y,hy',hi'⟩
    rw [List.mem_singleton.mp hy'] at hi'
    have hm : i ∈ Icc lo hi := mem_Icc.mpr hi'
    have he := P4.contains_of_cover hg (P4.sep_work ha) (List.mem_map_of_mem hy) hm hzi
      (fun j hj => by
        obtain ⟨v,hv,h⟩ := P4.Account.inside hc _ ⟨z,hz,hj⟩
        exact P4.has_loc.mpr ⟨v,hv,(P4.at_ob.mp h).2⟩)
    let Y := (a.walls.filter (enclosed (lo,hi))).toFinset.biUnion fun z => Icc z.1 z.2
    have hy : i ∈ Y := mem_biUnion.mpr ⟨z,List.mem_toFinset.mpr
      (List.mem_filter.mpr ⟨hz,decide_eq_true he⟩),hzi⟩
    have h : i ∈ (if stop then insert lo Y else Y) := by split <;> simp [hy]
    obtain ⟨u,hu,hu'⟩ := P4.cover_spans g h ((mem_Icc.mp hm).2.trans ht)
    exact ⟨_,List.mem_map.mpr ⟨u,hu,rfl⟩,mem_Icc.mp hu'⟩

private theorem grouped_transfer (hg : 1 ≤ g) (ha : SC.Phi.Inv g a.work)
    (hc : P4.Account R a) (ht : ∀ y ∈ a.work, y.hi ≤ t)
    {ws : List (WWord d)} {bs : List (Block d)} (hs : xs ⊆ a.work)
    (hb : bs ∈ D4.group g a xs ws) :
    Transfer a (ws.map Item.wd ++ xs) (bs.flatMap Block.work) := by
  induction xs generalizing ws bs with
  | nil =>
    cases ws <;> simp [D4.group] at hb
    subst bs
    exact Transfer.refl _ _
  | cons y xs ih =>
    have hy := hs List.mem_cons_self
    have hs' : xs ⊆ a.work := fun _ hz => hs (List.mem_cons_of_mem _ hz)
    cases y with
    | ob lo hi att =>
      rw [D4.group] at hb
      obtain ⟨bs',hb',rfl⟩ := List.mem_map.mp hb
      have he := wall_transfer hg ha hc hy (ht _ hy) (!ws.isEmpty)
      have h := (Transfer.refl a (ws.map Item.wd)).append he
      rw [List.flatMap_append,P4.slice_flat g a lo hi att ws ((ha.lohi _ hy).trans (ht _ hy))]
      simpa using h.append (ih hs' hb')
    | wd v =>
      rw [D4.group] at hb
      split at hb
      · contradiction
      have close_case (h : bs ∈ (D4.group g a xs []).map (⟨ws,.wd v⟩ :: ·)) :
          Transfer a (ws.map Item.wd ++ Item.wd v :: xs) (bs.flatMap Block.work) := by
        obtain ⟨bs',hb',rfl⟩ := List.mem_map.mp h
        have hxs : Transfer a xs (bs'.flatMap Block.work) := ih hs' hb'
        have h' := (Transfer.refl a (ws.map Item.wd ++ [.wd v])).append hxs
        rw [List.append_assoc,List.singleton_append,List.append_assoc,List.singleton_append] at h'
        rw [List.flatMap_cons,Block.work,List.append_assoc,List.singleton_append]
        exact h'
      split at hb
      · rcases List.mem_append.mp hb with hh|hh
        · exact close_case hh
        simpa using ih hs' hh
      exact close_case hb

/-- Keep all frozen entries in their original order, with multiplicity. -/
def allocated (l : Layer d) (b : Block d) :=
  l.frozen.filter fun z => enclosed b.span z.1

def piece (l : Layer d) (θ : Spins d) (b : Block d) : ℝ :=
  ((words b.work).map fun v => l.free v θ).prod *
    ((allocated l b).map fun z => z.2 θ).prod

private theorem across {α : Type} (f : α → ℝ) (p : Block d → α → Bool)
    (xs : List α) (bs : List (Block d)) :
    (bs.map (fun b => ((xs.filter (p b)).map f).prod)).prod =
      (xs.map fun z => (bs.map (fun b => if p b z then f z else 1)).prod).prod := by
  induction xs with
  | nil => simp
  | cons z xs ih =>
    have h (b : Block d) : (((z :: xs).filter (p b)).map f).prod =
        (if p b z then f z else 1) * ((xs.filter (p b)).map f).prod := by
      cases e : p b z <;> simp [e]
    simp only [List.map_cons,List.prod_cons,h,List.prod_map_mul,ih]

private theorem unique_value (u : D2.Span) (hu : u.1 ≤ u.2) (z : ℝ)
    {bs : List (Block d)} (hg : (bs.map Block.span).Pairwise (P4.Apart g))
    (he : ∃ b ∈ bs, enclosed b.span u = true) :
    (bs.map fun b => if enclosed b.span u then z else 1).prod = z := by
  induction bs with
  | nil => simp at he
  | cons b bs ih =>
    rw [List.map_cons,List.pairwise_cons] at hg
    rw [List.map_cons,List.prod_cons]
    by_cases hb : enclosed b.span u = true
    · have hh : ∀ b' ∈ bs, (if enclosed b'.span u then z else 1) = 1 := by
        intro b' h'
        apply if_neg
        intro h
        have hs : b.span.2 + g < b'.span.1 := hg.1 _ (List.mem_map_of_mem h')
        simp only [enclosed,decide_eq_true_eq] at hb h
        omega
      rw [if_pos hb,List.prod_eq_one (fun _ h => by
        obtain ⟨b',h',rfl⟩ := List.mem_map.mp h
        exact hh _ h'),mul_one]
    · rw [if_neg hb,one_mul]
      obtain ⟨b',hb',hz⟩ := he
      exact ih hg.2 ⟨b',(List.mem_cons.mp hb').resolve_left (by rintro rfl; contradiction),hz⟩

variable {bs : List (Block d)} {b : Block d}

structure Allocation (g : ℕ) (a : Replay d t) (l : Layer d) (bs : List (Block d)) : Prop where
  sorted : (bs.map Block.span).Pairwise (fun u z => u.2 + g < z.1)
  order : ∀ b ∈ bs, b.span.1 ≤ b.span.2
  inside : ∀ b ∈ bs, ∀ y ∈ b.work, b.span.1 ≤ y.lo ∧ y.hi ≤ b.span.2
  covers : ∀ k, Used a.src k → ∃ b ∈ bs, k.val ∈ P4.region b.span
  source_mem : a.src ∈ sources d t
  full : l.work = a.work
  free : words (bs.flatMap Block.work) = words l.work
  inv : SC.Phi.Inv g l.work
  valid : Coordinates.Valid a.src l
  frozen : ∀ z ∈ l.frozen, (∀ θ, z.2 θ = 1) ∨ ∃ b ∈ bs, enclosed b.span z.1 = true

/-- W9 accounting for the tables of any final replay, before projecting
to a decorated row menu. -/
theorem allocate (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (Q : Quadrature d m) (ρ : Fin x.t → Fin m)
    {a : Replay d x.t} (ha : a ∈ finals L p x (permanents x.P w))
    (hl : replay Q L.block.g p.R (permanents x.P w) (draw w ρ) a = some l)
    (hbs : bs ∈ D4.group L.block.g a a.work []) :
    Allocation L.block.g a l bs := by
  let n := rounds L p x (permanents x.P w)
  change a ∈ layer L p x w n at ha
  obtain ⟨l',hl',hw⟩ := layer_replay Q L p x w ρ n ha
  obtain rfl := Option.some.inj (hl'.symm.trans hl)
  have hv := Coordinates.layer_valid_of_outputs Q p x L w ρ hr hg ha hl'
    (Coordinates.outputs hd Q p x L w ρ hr hg n)
  have ht := Stretch.bounds_layer hr hg ha
  have hi := (layer_valid p x L w hr hg ha).1
  have hc := P4.accounts hd p x L w hr hg ha
  have hp : 1 ≤ L.block.g := by omega
  have htr : Transfer a a.work (bs.flatMap Block.work) :=
    grouped_transfer hp hi hc ht (List.Subset.refl _) hbs
  have hcut := (P4.grouped_slices hp hi ht hc (ws := []) (xs := a.work)
    (by simp) (by simp) (all_gaps hi.gap hi.lohi) hbs).1
  have hs := P4.grouped_gaps (P4.Slices.sep hcut)
  have all (b : Block d) (hb : b ∈ bs) (y) (hy : y ∈ b.work) : y ∈ bs.flatMap Block.work :=
    List.mem_flatMap.mpr ⟨b,hb,hy⟩
  have bounds (b : Block d) (hb : b ∈ bs) (y) (hy : y ∈ b.work) :=
    P4.piece_bounds (P4.piece_gap (P4.Slices.sep hcut) hb) (fun v hv => P4.Slices.ord hcut v (all b hb v hv)) hy
  refine ⟨hs,?_,bounds,?_,(layer_reach p x L w ha).1,hw,htr.free.trans (congrArg words hw.symm),hw.symm ▸ hi,hv,?_⟩
  · intro b hb
    exact (bounds b hb _ (P4.last_mem b)).1.trans (P4.Slices.ord hcut _ (all b hb _ (P4.last_mem b)))
  · intro k hk
    have hk' := used_mem (R := p.R) (layer_reach p x L w ha).1 k hk
    obtain ⟨y,hy,hky⟩ := P4.has_loc.mp (P4.Slices.cover hcut _ hk' (P4.Account.cover hc _ hk'))
    obtain ⟨b,hb,hby⟩ := List.mem_flatMap.mp hy
    obtain ⟨hl,hr⟩ := bounds b hb y hby
    exact ⟨b,hb,mem_Icc.mpr ⟨hl.trans (mem_Icc.mp hky).1,(mem_Icc.mp hky).2.trans hr⟩⟩
  · intro z hz
    rcases frozen_paid Q ρ ha hl' z hz with h|h
    · exact .inl h
    right
    obtain ⟨_,hord,hhold⟩ := hv.fixed _ hz
    rw [hw] at hhold
    have cover (i) (hi : i ∈ P4.region z.1) : P4.Has (bs.map Block.span) i := by
      have hh := hhold i hi
      obtain ⟨y,hy,hy'⟩ := hh
      have hi' := (mem_Icc.mp (P4.at_ob.mp hy').2).2
      obtain ⟨u,hu,hu'⟩ := htr.cover i (h _ hi (hi'.trans (ht _ hy))) ⟨y,hy,hy'⟩
      obtain ⟨b,hb,hub⟩ := List.mem_flatMap.mp hu
      obtain ⟨hl,hr⟩ := bounds b hb u hub
      have hu'' := mem_Icc.mp (P4.at_ob.mp hu').2
      exact ⟨_,List.mem_map_of_mem hb,mem_Icc.mpr ⟨hl.trans hu''.1,hu''.2.trans hr⟩⟩
    have hleft : z.1.1 ∈ P4.region z.1 := mem_Icc.mpr ⟨le_rfl,hord⟩
    obtain ⟨u,hu,hu'⟩ := cover _ hleft
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hu
    exact ⟨b,hb,decide_eq_true (P4.contains_of_cover hp hs (List.mem_map_of_mem hb)
      hu' hleft cover)⟩

theorem Allocation.frozen_prod (h : Allocation g a l bs) (θ : Spins d) :
    (bs.map (fun b => ((allocated l b).map fun z => z.2 θ).prod)).prod =
      (l.frozen.map fun z => z.2 θ).prod := by
  unfold allocated
  rw [across (fun z : D2.Span × Table d => z.2 θ) (fun b z => enclosed b.span z.1)]
  apply congrArg List.prod
  refine List.map_congr_left fun z hz => ?_
  rcases h.frozen z hz with h₁|h₁
  · simp [h₁]
  · exact unique_value _ (h.valid.fixed z hz).2.1 _ h.sorted h₁

theorem Allocation.prod (h : Allocation g a l bs) (θ : Spins d) :
    (bs.map (piece l θ)).prod = ((words l.work).map fun v => l.free v θ).prod *
      (l.frozen.map fun z => z.2 θ).prod := by
  unfold piece
  rw [List.prod_map_mul,h.frozen_prod,← h.free]
  congr 1
  clear h
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [List.map_cons,List.prod_cons,ih,List.flatMap_cons]
    simp [words]

theorem branch_pieces {a : Replay d x.t} (h : Allocation g a l bs) (σ : Finset x.V)
    (β : Beta d x.t) (U : Stretch.Links x) :
    let θ := physical x w a.src β σ
    Stretch.branch x w a l σ β U bs =
      (bs.map (fun b => (piece l θ b : ℂ) * Stretch.block a (Stretch.exposed θ) (U σ) b)).prod := by
  dsimp only
  have cast (f : Block d → ℝ) :
      ((bs.map f).prod : ℂ) = (bs.map fun b => (f b : ℂ)).prod := by
    have e : ((bs.map f).prod : ℂ) = ((bs.map f).map Complex.ofReal).prod :=
      map_list_prod Complex.ofRealHom _
    rw [e,List.map_map]
    rfl
  rw [List.prod_map_mul,← cast,h.prod,Complex.ofReal_mul]
  rfl

/-! ## Dependence on the joint permutation -/

def window (t : ℕ) (b : Block d) : Finset (Fin t) :=
  univ.filter fun k : Fin t => k.val ∈ P4.region b.span

theorem Allocation.disjoint (h : Allocation g a l bs) :
    bs.Pairwise (fun b b' => Disjoint (window t b) (window t b')) := by
  refine (List.pairwise_map.mp h.sorted).imp ?_
  intro b b' hbb
  change b.span.2 + g < b'.span.1 at hbb
  apply disjoint_left.mpr
  intro k hk hk'
  have h₁ := (mem_Icc.mp (mem_filter.mp hk).2).2
  have h₂ := (mem_Icc.mp (mem_filter.mp hk').2).1
  omega

private theorem word_mem {v : WWord d} (hv : v ∈ words xs) : Item.wd v ∈ xs := by
  obtain ⟨y,hy,h⟩ := List.mem_filterMap.mp hv
  cases y with
  | ob => contradiction
  | wd v' => exact (Option.some.inj (show some v' = some v from h)) ▸ hy

theorem Allocation.word {v : WWord d} (h : Allocation g a l bs)
    (hb : b ∈ bs) (hv : v ∈ words b.work) :
    Item.wd v ∈ l.work ∧ b.span.1 ≤ v.s ∧ v.e ≤ b.span.2 := by
  have hm := word_mem hv
  refine ⟨word_mem ?_,h.inside b hb _ hm⟩
  rw [← h.free]
  exact mem_words (List.mem_flatMap.mpr ⟨b,hb,hm⟩)

theorem Allocation.issuer {v : WWord d} (h : Allocation g a l bs)
    (hb : b ∈ bs) (hv : v ∈ words b.work) {j : Side d} (hj : j ∈ keptSides v.st) :
    j.piv ∈ P4.region b.span := by
  obtain ⟨hw,h₁,h₂⟩ := h.word hb hv
  have hh := (h.inv.pos v (mem_words hw)).2
  have hk := Coordinates.Box.expose (h.valid.mult v hw) hh
  obtain ⟨hl,hr⟩ := hk.side _ hj
  exact mem_Icc.mpr ⟨h₁.trans hl,hr.trans h₂⟩

variable {a : Replay d x.t} {β γ : Beta d x.t}

theorem Allocation.piece_eq (h : Allocation g a l bs)
    (hb : b ∈ bs) {θ τ : Spins d} (ha : θ.a = τ.a)
    (hz : ∀ i ∈ P4.region b.span, ∀ j, θ.z i j = τ.z i j) :
    piece l θ b = piece l τ b := by
  apply congrArg₂ (· * ·)
  · apply congrArg List.prod
    refine List.map_congr_left fun v hv => ?_
    obtain ⟨hw,hl,hr⟩ := h.word hb hv
    exact h.valid.mult v hw θ τ (fun i _ _ _ => congrFun ha i)
      (fun i j h₁ h₂ _ _ => hz i (mem_Icc.mpr ⟨hl.trans h₁,h₂.trans hr⟩) j)
  · apply congrArg List.prod
    refine List.map_congr_left fun z hz' => ?_
    obtain ⟨hm,he⟩ := List.mem_filter.mp hz'
    obtain ⟨hl,hr⟩ := of_decide_eq_true he
    exact (h.valid.fixed z hm).1 θ τ (fun i _ _ _ => congrFun ha i)
      (fun i j h₁ h₂ _ _ => hz i (mem_Icc.mpr ⟨hl.trans h₁,h₂.trans hr⟩) j)

variable (x : Instc d) (w : Word d x.t) (σ : Finset x.V)

private theorem restrict_spin (s : Source d x.t) (b : Block d) (β γ : Beta d x.t)
    (he : ∀ k ∈ window x.t b, β k = γ k) (i : ℕ) (hi : i ∈ P4.region b.span) (j : Fin (d-1)) :
    (physical x w s β σ).z i j = (physical x w (restrictSource s b.span) γ σ).z i j := by
  have h : D4.inside b.span i = true := decide_eq_true (mem_Icc.mp hi)
  by_cases ht : i < x.t
  · let k : Fin x.t := ⟨i,ht⟩
    have hk := he k (mem_filter.mpr ⟨mem_univ _,hi⟩)
    dsimp only [k] at hk
    simp only [D3.physical,ht,↓reduceDIte,restrictSource,source,mem_filter,h,and_true,hk]
  · simp [D3.physical,ht]

/-- Every side of the terminal sees the same local centering mask.
This includes two names with a common pivot. -/
theorem Allocation.restrict_joint {a : Replay d x.t} (h : Allocation g a l bs)
    (hb : b ∈ bs) (β γ : Beta d x.t) (he : ∀ k ∈ window x.t b, β k = γ k) :
    joint x w a.src (words b.work) β =
    joint x w (restrictSource a.src b.span) (words b.work) γ := by
  refine List.map_congr_left fun j hj => ?_
  obtain ⟨v,hv,hj⟩ := List.mem_flatMap.mp hj
  have hi := h.issuer hb hv hj
  by_cases ht : j.piv < x.t
  · have hk := he ⟨j.piv,ht⟩ (mem_filter.mpr ⟨mem_univ _,hi⟩)
    have hh : D4.inside b.span j.piv = true := decide_eq_true (mem_Icc.mp hi)
    simp [D8.imageSlot,restrictSource,source,ht,hk,hh]
  · simp [D8.imageSlot,ht]

theorem Allocation.restrict_piece {a : Replay d x.t} (h : Allocation g a l bs)
    (hb : b ∈ bs) (β γ : Beta d x.t) (he : ∀ k ∈ window x.t b, β k = γ k) :
    piece l (physical x w a.src β σ) b =
    piece l (physical x w (restrictSource a.src b.span) γ σ) b :=
  h.piece_eq hb rfl (restrict_spin x w σ a.src b β γ he)

def independent (a : Replay d x.t) (l : Layer d) (U : Stretch.Links x)
    (b : Block d) (β : Beta d x.t) : ℂ :=
  let θ := physical x w a.src β σ
  (piece l θ b : ℂ) * Stretch.block a (Stretch.exposed θ) (U σ) b

theorem Allocation.support {a : Replay d x.t} (h : Allocation g a l bs)
    (U : Stretch.Links x) (hb : b ∈ bs) :
    readsOnly (window x.t b) (independent x w σ a l U b) := by
  intro β γ he
  have hs : piece l (physical x w a.src β σ) b = piece l (physical x w a.src γ σ) b :=
    (h.restrict_piece x w σ hb β γ he).trans
      (h.restrict_piece x w σ hb γ γ fun _ _ => rfl).symm
  unfold independent
  dsimp only
  rw [hs]
  unfold Stretch.block
  cases ht : b.terminal with
  | ob => rfl
  | wd v =>
    have hv : v ∈ words b.work := mem_words (ht ▸ P4.last_mem b)
    have exp : Stretch.exposed (physical x w a.src β σ) v =
        Stretch.exposed (physical x w a.src γ σ) v := by
      unfold Stretch.exposed
      congr 2
      · apply congrArg List.prod
        refine List.map_congr_left fun j hj => ?_
        have hj' := h.issuer hb hv hj
        have hβ := restrict_spin x w σ a.src b β γ he j.piv hj' j.lab
        have hγ := restrict_spin x w σ a.src b γ γ (fun _ _ => rfl) j.piv hj' j.lab
        exact congrArg (yInc d ((physical x w a.src β σ).a j.piv)) (hβ.trans hγ.symm)
      · apply congrArg List.prod
        refine List.map_congr_left fun z hz => ?_
        rw [forward_image x w a.src σ β,forward_image x w a.src σ γ]
    simp only [Stretch.close,exp]

theorem Allocation.permutations {a : Replay d x.t} (h : Allocation g a l bs)
    (U : Stretch.Links x) :
    betaMean (fun β => Stretch.branch x w a l σ β U bs) =
      (bs.map fun b => betaMean (independent x w σ a l U b)).prod := by
  rw [beta_product _ _ h.disjoint (fun _ hb => h.support x w σ U hb)]
  exact congrArg betaMean (funext fun β => branch_pieces h σ β U)

def independentTest (a : Replay d x.t) (l : Layer d) (U : Stretch.Links x)
    (bs : List (Block d)) : ℂ :=
  ∑ σ ∈ indepSets x.P.G x.P.S, (gibbsW x.P σ : ℂ) *
    (PhiIn.sgnC a.src.sign *
      (bs.map fun b => betaMean (independent x w σ a l U b)).prod)

theorem test_eq (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (Q : Quadrature d m) (ρ : Fin x.t → Fin m)
    {a : Replay d x.t} (ha : a ∈ finals L p x (permanents x.P w))
    (hbs : bs ∈ D4.group L.block.g a a.work []) (U : Stretch.Links x) :
    Stretch.test L p x w Q ρ a U bs =
      ((D4.localLayer Q L.block.g p.R (draw w ρ) a).map fun l =>
        independentTest x w a l U bs).getD 0 := by
  obtain ⟨l,hl,he,_⟩ := local_replay Q hd L p x _ (draw w ρ) a ha
  have h := allocate hd hr hg Q ρ ha he hbs
  simp only [Stretch.test,hl,Option.map_some,Option.getD_some,independentTest]
  refine sum_congr rfl fun τ _ => ?_
  rw [← h.permutations x w τ U,betaMean,div_eq_mul_inv,mul_comm _ (Fintype.card _ : ℂ)⁻¹]

-- Adapted from the sign decomposition in CA1V2_P7_alt_codex2.
private theorem inside_iff {z : D2.Span} {i : ℕ} :
    D4.inside z i = true ↔ i ∈ P4.region z := by simp [D4.inside,P4.region]

theorem sign_pow (pin : Bool) (f : Transitions t) (e : Fin t → Ends) (v : Sides d t)
    (C : Finset (Fin t)) :
    PhiIn.sgnC (source pin f e v C).sign = (-1 : ℂ) ^ negCount e v := by
  rw [neg_one_pow_eq_pow_mod_two]
  rcases Nat.mod_two_eq_zero_or_one (negCount e v) with h|h <;>
    simp [PhiIn.sgnC,source,h]

theorem read_ends (e : Ends) (v : Row d) :
    (decide ((D2.branch e v)[0]? = some 1), decide ((D2.branch e v)[1]? = some 1)) = e := by
  rcases e with ⟨a,b⟩
  cases a <;> cases b <;> rfl

def switches (e : Ends) (v : Row d) := e.1.toNat + e.2.toNat + sideNeg v

theorem sign_local (pin : Bool) (f : Transitions t) (e : Fin t → Ends) (v : Sides d t)
    (C : Finset (Fin t)) (z : D2.Span) :
    PhiIn.sgnC (restrictSource (source pin f e v C) z).sign =
      (-1 : ℂ) ^ ∑ k : Fin t, if k.val ∈ P4.region z then switches (e k) (v k) else 0 := by
  rw [restrictSource,sign_pow]
  apply congrArg ((-1 : ℂ) ^ ·)
  unfold negCount
  apply sum_congr rfl
  intro k _
  simp only [row_source,show (source pin f e v C).branch k = D2.branch (e k) (v k) from rfl,
    read_ends,inside_iff]
  by_cases hk : k.val ∈ P4.region z
  · simp only [hk,if_true,switches]
  · simp [hk,sideNeg]

/-- The source sign factors across any separated family covering the used
sites, even if some unused sites have no owner. -/
theorem Allocation.signs {a : Replay d t} (h : Allocation g a l bs) :
    (bs.map fun b => PhiIn.sgnC (restrictSource a.src b.span).sign).prod =
      PhiIn.sgnC a.src.sign := by
  let zs := bs.map Block.span
  have hh : zs.Pairwise (P4.Apart g) := h.sorted
  have hn : zs.Nodup := by
    refine hh.imp_of_mem ?_
    intro u v hu _ hne he
    subst v
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hu
    have hbo := h.order b hb
    unfold P4.Apart at hne
    omega
  have hs := h.source_mem
  have hc : ∀ k, Used a.src k → P4.Has zs k.val := by
    intro k hk
    obtain ⟨b,hb,hk⟩ := h.covers k hk
    exact ⟨_,List.mem_map_of_mem hb,hk⟩
  have eq : (bs.map fun b => PhiIn.sgnC (restrictSource a.src b.span).sign) =
      (zs.map fun z => PhiIn.sgnC (restrictSource a.src z).sign) := by rw [List.map_map]; rfl
  rw [eq]
  generalize a.src = s at hs hc ⊢
  have parse : ∃ pin f e v C, s = source pin f e v C ∧ ∀ k, e k ∈ endOpts (f k) := by
    obtain ⟨pin,_,h⟩ := List.mem_flatMap.mp hs
    obtain ⟨f,_,h⟩ := List.mem_flatMap.mp h
    obtain ⟨e,he,h⟩ := List.mem_flatMap.mp h
    obtain ⟨v,_,h⟩ := List.mem_flatMap.mp h
    obtain ⟨C,_,hC⟩ := List.mem_map.mp h
    refine ⟨pin,f,e,v,C,hC.symm,?_⟩
    simpa only [endTables,tables,D2.ordered,mem_sort,Fintype.mem_piFinset] using he
  obtain ⟨pin,f,e,v,C,rfl,he⟩ := parse
  rw [← List.prod_toFinset _ hn,sign_pow]
  simp only [sign_local,Finset.prod_pow_eq_pow_sum]
  rw [sum_comm]
  apply congrArg ((-1 : ℂ) ^ ·)
  apply sum_congr rfl
  intro k _
  change _ = switches (e k) (v k)
  by_cases hk : switches (e k) (v k) = 0
  · simp [hk]
  have hu : Used (source pin f e v C) k := by
    by_contra hn
    have hf : f k = none := by_contra fun h => hn (Or.inl h)
    have he' : e k = (false,false) := by simpa [hf,endOpts] using he k
    have hv : ¬ (D2.labels (v k)).Nonempty := fun h =>
      hn (Or.inr (by rw [row_source]; exact h))
    have hz (j) : (v k j).1 = false := by
      by_contra! hj
      exact hv ⟨j,mem_filter.mpr ⟨mem_univ _,by simp [selected,hj]⟩⟩
    exact hk (by simp [switches,he',sideNeg,hz])
  obtain ⟨z,hz,hkz⟩ := hc k hu

  rw [sum_eq_single_of_mem z (List.mem_toFinset.mpr hz),if_pos hkz]
  intro y hy hne
  apply if_neg
  intro hky
  rw [mem_Icc] at hkz hky
  rcases P4.compare_spans hh (List.mem_toFinset.mp hy) hz with h|h|h
  · exact hne h
  · omega
  · omega

/-- The independent block product uses the sign and the permutation
mask of each restricted source and the original unexposed tables. -/
def signedBlock (a : Replay d x.t) (l : Layer d) (U : Stretch.Links x) (b : Block d) :=
  PhiIn.sgnC (restrictSource a.src b.span).sign *
    betaMean (independent x w σ a l U b)

def signedTest (a : Replay d x.t) (l : Layer d) (U : Stretch.Links x)
    (bs : List (Block d)) : ℂ :=
  ∑ σ ∈ indepSets x.P.G x.P.S, (gibbsW x.P σ : ℂ) *
    (bs.map (signedBlock x w σ a l U)).prod

theorem signed_eq {a : Replay d x.t} (h : Allocation g a l bs) (U : Stretch.Links x) :
    signedTest x w a l U bs = independentTest x w a l U bs := by
  unfold signedTest signedBlock independentTest
  simp only [List.prod_map_mul,h.signs]

theorem test_signed (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (Q : Quadrature d m) (ρ : Fin x.t → Fin m)
    {a : Replay d x.t} (ha : a ∈ finals L p x (permanents x.P w))
    (hbs : bs ∈ D4.group L.block.g a a.work []) (U : Stretch.Links x) :
    Stretch.test L p x w Q ρ a U bs =
      ((D4.localLayer Q L.block.g p.R (draw w ρ) a).map fun l =>
        signedTest x w a l U bs).getD 0 := by
  obtain ⟨l,hl,he,_⟩ := local_replay Q hd L p x _ (draw w ρ) a ha
  rw [test_eq x w hd hr hg Q ρ ha hbs U,hl]
  exact (signed_eq x w (allocate hd hr hg Q ρ ha he hbs) U).symm

open private test_images group_stopped leaves_restrict Stopped from CritFPTAS.CA1V2_P7_Slots

/-- A slot test at a terminal has the two roles of that word only.
The factors for stopped directions have already been reserved. -/
def score (a : Replay d x.t) (U : Stretch.Links x) (b : Block d)
    (js : List (Option ℕ)) : ℂ :=
  Stretch.block a (fun v => (slotTest x w a.src σ [v] js : ℂ)) (U σ) b

theorem score_joint {a : Replay d x.t} (U : Stretch.Links x)
    (hb : Stopped b.stretch) (β : Beta d x.t) :
    score x w σ a U b (joint x w a.src (words b.work) β) =
      Stretch.block a (Stretch.exposed (physical x w a.src β σ)) (U σ) b := by
  unfold score Stretch.block
  cases ht : b.terminal with
  | ob => rfl
  | wd v =>
    have he : leaves (words b.work) = leaves [v] := by
      have hh := leaves_restrict 0 0 a b hb
      change leaves (words b.work) = D8.sides (restrictTo 0 0 a b) at hh
      rw [hh,D8.sides]
      simp [terminal,restrictTo,Block.work,ht,leaves]
    have htst : (slotTest x w a.src σ [v] (joint x w a.src (words b.work) β) : ℂ) =
        Stretch.exposed (physical x w a.src β σ) v := by
      have hj : joint x w a.src (words b.work) β = joint x w a.src [v] β :=
        congrArg (List.map _) he
      rw [hj,test_images]
      simp [leaves,forwardList,Stretch.exposed]
    simp only [Stretch.close,htst]

/-- Match the output of a single restriction to the free and frozen
tables allocated to it in the original layer. No statement about the
spins at the two artificial sentinels is needed. -/
def Tables (L : Plan d) (p : Par) (Q : Quadrature d m) (ρ : Fin x.t → Fin m)
    (a : Replay d x.t) (l : Layer d) (b : Block d) : Prop :=
  let r := restrictTo L.block.g p.R a b
  ∃ k, localLayer Q L.block.g p.R (draw w ρ) r = some k ∧
    ∀ θ, ((words b.work).map fun v => k.free v θ).prod *
      (k.frozen.map fun z => z.2 θ).prod = piece l θ b

def localTest (L : Plan d) (p : Par) (Q : Quadrature d m) (ρ : Fin x.t → Fin m)
    (a : Replay d x.t) (U : Stretch.Links x) (b : Block d) : ℂ :=
  let r := restrictTo L.block.g p.R a b
  ∑ js ∈ images x w r.src (words r.work),
    jointWeight L p x w σ Q ρ r js * score x w σ a U b js

theorem localTest_eq (Q : Quadrature d m) (ρ : Fin x.t → Fin m)
    {a : Replay d x.t} (h : Allocation L.block.g a l bs) (hb : b ∈ bs)
    (hs : Stopped b.stretch) (ht : Tables x w L p Q ρ a l b) (U : Stretch.Links x) :
    localTest x w σ L p Q ρ a U b = signedBlock x w σ a l U b := by
  let r := restrictTo L.block.g p.R a b
  obtain ⟨k,hk,ht⟩ := ht
  have hi (β : Beta d x.t) := h.restrict_joint x w hb β β (fun _ _ => rfl)
  have hm (β : Beta d x.t) := h.restrict_piece x w σ hb β β (fun _ _ => rfl)
  change localLayer Q L.block.g p.R (draw w ρ) r = some k at hk
  change (∑ js ∈ images x w r.src (words r.work),
    jointWeight L p x w σ Q ρ r js * score x w σ a U b js) = _
  simp only [jointWeight,hk,atSlots,Complex.ofReal_div,Complex.ofReal_sum,Complex.ofReal_natCast,
    mul_assoc,← mul_sum,div_mul_eq_mul_div,← sum_div,sum_mul]
  unfold signedBlock betaMean
  rw [sum_comm]
  refine congrArg (PhiIn.sgnC r.src.sign * ·) (congrArg (· / _) ?_)
  refine sum_congr rfl fun β _ => ?_
  simp only [apply_ite Complex.ofReal,Complex.ofReal_zero,ite_mul,zero_mul,sum_ite_eq,images,
    mem_image_of_mem,mem_univ,if_true]
  change (((words b.work).map fun v => k.free v (physical x w r.src β σ)).prod *
    (k.frozen.map fun z => z.2 (physical x w r.src β σ)).prod : ℝ) *
    score x w σ a U b (joint x w (restrictSource a.src b.span) (words b.work) β) = _
  rw [ht,← hi β,score_joint x w σ U hs]
  unfold independent
  dsimp only
  rw [hm β]
  rfl

def restricted (L : Plan d) (p : Par) (Q : Quadrature d m) (ρ : Fin x.t → Fin m)
    (a : Replay d x.t) (U : Stretch.Links x) (bs : List (Block d)) : ℂ :=
  ∑ σ ∈ indepSets x.P.G x.P.S, (gibbsW x.P σ : ℂ) *
    (bs.map (localTest x w σ L p Q ρ a U)).prod

theorem restricted_eq (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (Q : Quadrature d m) (ρ : Fin x.t → Fin m)
    {a : Replay d x.t} (ha : a ∈ finals L p x (permanents x.P w))
    (hbs : bs ∈ D4.group L.block.g a a.work []) (U : Stretch.Links x)
    (ht : ∀ l, replay Q L.block.g p.R (permanents x.P w) (draw w ρ) a = some l →
      ∀ b ∈ bs, Tables x w L p Q ρ a l b) :
    restricted x w L p Q ρ a U bs = Stretch.test L p x w Q ρ a U bs := by
  obtain ⟨l,hl,he,_⟩ := local_replay Q hd L p x _ (draw w ρ) a ha
  rw [test_signed x w hd hr hg Q ρ ha hbs U,hl]
  simp only [Option.map_some,Option.getD_some,signedTest,restricted]
  refine sum_congr rfl fun τ _ => congrArg (_ * ·) (congrArg List.prod ?_)
  refine List.map_congr_left fun b hb => ?_
  exact localTest_eq x w τ Q ρ (allocate hd hr hg Q ρ ha he hbs) hb
    (group_stopped _ _ _ _ (by simp [Stopped]) _ hbs b hb) (ht l he b hb) U
end CritFPTAS.CA1V2J.P7.Shuffle
