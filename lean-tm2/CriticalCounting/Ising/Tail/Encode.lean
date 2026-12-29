import CriticalCounting.Ising.Tail.Orient

/-!
# The splice encoding of ordered trees of cycles into nonbacktracking words

Section 1.2 of *Critical Ising and Hard-Core Counting: compact self-contained proof* states:

> A child omits its parent's predecessor, so it must use the other two local edges. Orient it to
> depart first along the parent successor, and insert all children before that departure. The
> orientation choice does not change the formal coefficient, by the deletion product.
> Consecutive siblings start on the same edge and return along the other.
> ... Successful word cylinders are disjoint since they stop at the first outer-root return.

This file defines the spliced word of a tree and proves its deterministic properties: it is a
nonbacktracking walk in the residual, its weight is the product of the cycle weights, it enters the
root only at its last dart, and different trees give different words.

## Definitions

* `StepW W e f`: `f` is a present forward nonbacktracking continuation of `e` in the residual `W`
  (on the port expansion this is `Proposal.Step`); `IsWalkW W g w`: the word `w` continues `g` by
  such steps.
* `sword ds F`: the word of the stack `F` along the departure darts `ds` (`IsStackD` with the
  orientation `orientT`): at the slot left along `d`, every child (cycle `C`, descendants `K`) is
  the traversal `orientT d C = d :: ds_C` with its own descendants spliced in
  (`d :: sword ds_C K`), all children come before the departure `d` of the parent, and a skipped
  slot contributes its departure `d`.
* `rword x T`: the word of a tree `T` rooted at `x`: its first root dart followed by the stack word
  along the rest of the root cycle.
* `Good W R z a ds`: the invariant of a slot list: `ds` continues the predecessor dart `a` head to
  tail, ends at `z`, its slots are distinct and lie in the current residual `R`; `z` and the tail
  of `a` lie outside `R`; everything lies in the walk residual `W`.

## Main results

* `mem_of_child` (**a child omits its parent's predecessor, so it must use the other two local
  edges**): in a loopless multigraph with degrees `≤ 3`, every child cycle at the slot left along
  `d` contains the edge of `d`.
* `sword_props`: for a valid stack along a `Good` slot list, the word is `s ++ [last dart of ds]`
  with all heads of `s` in `R` (in particular the closing vertex `z ∉ R` is entered only by the last
  dart), it is a nonbacktracking walk in `W` after any dart that steps to its first dart, and its
  `w`-weight is the weight of `ds` times the weights of all cycles of the stack.
* `sword_inj`: valid stacks along `Good` slot lists with the same residual, closing vertex and
  predecessor and the same word are equal (the decoder recovers the tree).
* `rword_props`, `rword_inj`: for the trees of `treesD … W x k`, the word is a nonbacktracking
  walk from the loose root `x` in `W` whose only dart entering `x` is the last one, its weight is
  the product of the cycle weights of the tree, and distinct trees have distinct words.

## Deviations from the paper

The paper's decoder ("maintain the active list ... the decoder recovers all child lists and launch
positions") is used in two places: injectivity of the encoding, proved here directly by induction
(`sword_inj`), and the forced steps, in `CriticalCounting.Ising.Tail.Decode`.  Everything is
stated for an arbitrary loopless weighted multigraph with degrees `≤ 3` (the port expansion is one).
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CriticalCounting.Ising

/-- The last letter of `g :: w`. -/
def lastD {α : Type*} : α → List α → α
  | g, [] => g
  | _, f :: w => lastD f w

@[simp] lemma lastD_nil {α : Type*} (g : α) : lastD g [] = g := rfl

@[simp] lemma lastD_cons {α : Type*} (g f : α) (w : List α) : lastD g (f :: w) = lastD f w := rfl

lemma lastD_append {α : Type*} (g : α) (w w' : List α) :
    lastD g (w ++ w') = lastD (lastD g w) w' := by
  induction w generalizing g with
  | nil => rfl
  | cons f w ih => exact ih f

@[simp] lemma lastD_append_singleton {α : Type*} (g : α) (w : List α) (f : α) :
    lastD g (w ++ [f]) = f := by
  rw [lastD_append]; rfl

lemma lastD_mem {α : Type*} (g : α) (w : List α) : lastD g w ∈ g :: w := by
  induction w generalizing g with
  | nil => exact List.mem_cons_self
  | cons f w ih => exact List.mem_cons_of_mem _ (ih f)

/-- Splitting at the first letter with a property. -/
lemma append_split_unique {α : Type*} (P : α → Prop) :
    ∀ (s₁ s₂ r₁ r₂ : List α) (f₁ f₂ : α), (∀ f ∈ s₁, ¬ P f) → P f₁ → (∀ f ∈ s₂, ¬ P f) → P f₂ →
      s₁ ++ f₁ :: r₁ = s₂ ++ f₂ :: r₂ → s₁ = s₂ ∧ f₁ = f₂ ∧ r₁ = r₂
  | [], [], _, _, _, _, _, _, _, _, h => by simpa using h
  | [], g :: s₂, _, _, f₁, _, _, h1, h2, _, h => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    exact absurd (h.1 ▸ h1) (h2 g List.mem_cons_self)
  | g :: s₁, [], _, _, _, f₂, h1, _, _, h2, h => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    exact absurd (h.1 ▸ h2) (h1 g List.mem_cons_self)
  | g :: s₁, g' :: s₂, r₁, r₂, f₁, f₂, h1, h1', h2, h2', h => by
    simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, h⟩ := h
    obtain ⟨hs, hf, hr⟩ := append_split_unique P s₁ s₂ r₁ r₂ f₁ f₂
      (fun f hf => h1 f (List.mem_cons_of_mem _ hf)) h1'
      (fun f hf => h2 f (List.mem_cons_of_mem _ hf)) h2' h
    exact ⟨by rw [hs], hf, hr⟩

namespace WeightedMultigraph

open Proposal (dartTail dartHead rev)

variable {V E : Type*} (H : WeightedMultigraph V E)

/-! ### Walks in a residual -/

/-- `f` is a present forward nonbacktracking continuation of `e` in the residual `W`. -/
def StepW (W : Finset V) (e f : E × Bool) : Prop :=
  dartTail H f = dartHead H e ∧ f ≠ rev e ∧ dartTail H f ∈ W ∧ dartHead H f ∈ W

/-- The word `w` continues the dart `g` by present forward nonbacktracking steps in `W`. -/
def IsWalkW (W : Finset V) : E × Bool → List (E × Bool) → Prop
  | _, [] => True
  | e, f :: fs => H.StepW W e f ∧ IsWalkW W f fs

lemma isWalkW_append (W : Finset V) (g : E × Bool) (w w' : List (E × Bool)) :
    H.IsWalkW W g (w ++ w') ↔ H.IsWalkW W g w ∧ H.IsWalkW W (lastD g w) w' := by
  induction w generalizing g with
  | nil => simp [IsWalkW]
  | cons f w ih => simp only [List.cons_append, IsWalkW, ih, lastD_cons, and_assoc]

variable [DecidableEq V]

omit [DecidableEq V] in
lemma endsAt_iff (a : E × Bool) (ds : List (E × Bool)) (z : V) :
    H.EndsAt a ds z ↔ dartHead H (lastD a ds) = z := by
  induction ds generalizing a with
  | nil => rfl
  | cons f ds ih => exact ih f

variable [Fintype V] [Fintype E] [DecidableEq E]

/-! ### The words -/

/-- The spliced word of the stack `F` along the departure darts `ds`. -/
def sword : List (E × Bool) → CycleForest E → List (E × Bool)
  | [], _ => []
  | d :: _, .nil => [d]
  | d :: ds, .skip F => d :: sword ds F
  | d :: ds, .cons C K F => d :: (sword (H.orientT d C).tail K ++ sword (d :: ds) F)

/-- The spliced word of a tree `T` rooted at `x`: the first dart of the root cycle followed by the
stack word along the rest of the root cycle. -/
def rword (x : V) (T : (_ : Finset E) × CycleForest E) : List (E × Bool) :=
  (H.rootT x T.1).take 1 ++ H.sword (H.rootT x T.1).tail T.2

/-! ### The slot invariant -/

/-- The invariant of a slot list `ds` in the residual `R`, after the predecessor dart `a`, closing
at `z`, inside the walk residual `W`. -/
structure Good (W R : Finset V) (z : V) (a : E × Bool) (ds : List (E × Bool)) : Prop where
  chain : H.DChain a ds
  ends : H.EndsAt a ds z
  nodup : (H.dslots ds).Nodup
  slots : ∀ v ∈ H.dslots ds, v ∈ R
  zR : z ∉ R
  aR : dartTail H a ∉ R
  RW : R ⊆ W
  zW : z ∈ W
  aW : dartTail H a ∈ W

variable {H}

lemma Good.tail_mem {W R : Finset V} {z : V} {a d : E × Bool} {ds : List (E × Bool)}
    (hG : H.Good W R z a (d :: ds)) : dartTail H d ∈ R :=
  hG.slots _ List.mem_cons_self

lemma Good.tail_eq {W R : Finset V} {z : V} {a d : E × Bool} {ds : List (E × Bool)}
    (hG : H.Good W R z a (d :: ds)) : dartTail H d = dartHead H a :=
  hG.chain.1

/-- The head of a non-last slot dart is the next slot. -/
lemma Good.head_eq {W R : Finset V} {z : V} {a d d₂ : E × Bool} {ds : List (E × Bool)}
    (hG : H.Good W R z a (d :: d₂ :: ds)) : dartHead H d = dartTail H d₂ :=
  hG.chain.2.2.1.symm

lemma Good.head_mem {W R : Finset V} {z : V} {a d d₂ : E × Bool} {ds : List (E × Bool)}
    (hG : H.Good W R z a (d :: d₂ :: ds)) : dartHead H d ∈ R ∧ dartHead H d ≠ dartTail H d := by
  rw [hG.head_eq]
  refine ⟨hG.slots _ (List.mem_cons_of_mem _ List.mem_cons_self), fun h => ?_⟩
  have := hG.nodup
  simp only [dslots, List.map_cons, List.nodup_cons, List.mem_cons, List.mem_map] at this
  exact this.1 (Or.inl h.symm)

lemma Good.step {W R : Finset V} {z : V} {a d : E × Bool} {ds : List (E × Bool)}
    (hG : H.Good W R z a (d :: ds)) : H.StepW W a d := by
  obtain ⟨h1, h2, _⟩ := hG.chain
  refine ⟨h1, fun h => h2 (by rw [h, rev_fst]), hG.RW hG.tail_mem, ?_⟩
  rcases ds with _ | ⟨d₂, ds⟩
  · have := hG.ends
    simp only [EndsAt] at this
    rw [this]; exact hG.zW
  · exact hG.RW hG.head_mem.1

lemma Good.skip {W R : Finset V} {z : V} {a d : E × Bool} {ds : List (E × Bool)}
    (hG : H.Good W R z a (d :: ds)) : H.Good W (R.erase (dartTail H d)) z d ds := by
  have hnd := hG.nodup
  simp only [dslots, List.map_cons, List.nodup_cons] at hnd
  refine ⟨hG.chain.2.2, hG.ends, hnd.2, fun v hv => mem_erase.2 ⟨?_, ?_⟩, fun h => hG.zR
    (mem_of_mem_erase h), fun h => (notMem_erase _ _) h, (erase_subset _ _).trans hG.RW, hG.zW,
    hG.RW hG.tail_mem⟩
  · rintro rfl; exact hnd.1 hv
  · exact hG.slots v (List.mem_cons_of_mem _ hv)

variable (H) in
omit [Fintype V] in
/-- In a loopless multigraph, the number of edges of `F` at `v` is the degree of `v` in `F`. -/
lemma card_filter_inc_eq_degIn (hloop : H.IsLoopless) (F : Finset E) (v : V) :
    #(F.filter (H.Inc v)) = H.degIn F v := by
  rw [degIn, ← card_union_of_disjoint]
  · congr 1
    ext e
    rw [mem_filter, mem_union, mem_filter, mem_filter]
    exact and_or_left
  · refine disjoint_left.2 fun e h1 h2 => ?_
    rw [mem_filter] at h1 h2
    exact hloop e (h1.2.trans h2.2.symm)

/-- **A child omits its parent's predecessor, so it must use the other two local edges.** In a
loopless multigraph with degrees `≤ 3`, every polymer through the slot `tail d` in the residual `R`
(which excludes the tail of the predecessor `a`) contains the edge of the departure dart `d`. -/
lemma mem_of_child (hdeg : ∀ v, H.degree v ≤ 3) (hloop : H.IsLoopless) {W R : Finset V} {z : V}
    {a d : E × Bool} {ds : List (E × Bool)} (hG : H.Good W R z a (d :: ds)) {C : Finset E}
    (hC : C ∈ H.polymersThrough (dartTail H d) R) : d.1 ∈ C := by
  obtain ⟨hCR, hCe, hconn⟩ := mem_polymersThrough.1 hC
  set c := dartTail H d
  have h2 : #(C.filter (H.Inc c)) = 2 := card_filter_inc hdeg hloop hCe hconn.1
  have h3 : #(univ.filter (H.Inc c)) ≤ 3 := by
    rw [card_filter_inc_eq_degIn H hloop, degIn_univ]; exact hdeg c
  have ha : a.1 ∉ C := fun h => hG.aR ((mem_inside.1 (hCR h)).elim (fun h1 h2 => by
    rcases H.fst_snd_of_dart a with ⟨h1', _⟩ | ⟨_, h2'⟩
    · rwa [h1'] at h1
    · rwa [h2'] at h2))
  have hca : H.Inc c a.1 := by rw [show c = dartHead H a from hG.tail_eq]; exact H.inc_head a
  have had : a.1 ≠ d.1 := fun h => hG.chain.2.1 h.symm
  by_contra hd
  have hsub : C.filter (H.Inc c) ⊆ (univ.filter (H.Inc c)) \ {a.1, d.1} := by
    intro e he
    rw [mem_filter] at he
    rw [mem_sdiff, mem_filter, mem_insert, mem_singleton]
    exact ⟨⟨mem_univ _, he.2⟩, by rintro (rfl | rfl) <;> [exact ha he.1; exact hd he.1]⟩
  have hsub2 : ({a.1, d.1} : Finset E) ⊆ univ.filter (H.Inc c) := by
    intro e he
    rw [mem_insert, mem_singleton] at he
    rcases he with rfl | rfl
    · exact mem_filter.2 ⟨mem_univ _, hca⟩
    · exact mem_filter.2 ⟨mem_univ _, H.inc_tail d⟩
  have := card_le_card hsub
  rw [card_sdiff_of_subset hsub2, card_pair had] at this
  omega

/-- The traversal of a child cycle satisfies the slot invariant in the residual `R − tail d`,
closing at `tail d`. -/
lemma good_cyc (hdeg : ∀ v, H.degree v ≤ 3) (hloop : H.IsLoopless) {W R : Finset V}
    {d : E × Bool} {C : Finset E} (hC : C ∈ H.polymersThrough (dartTail H d) R) (hd : d.1 ∈ C)
    (hRW : R ⊆ W) :
    ∃ dsC, H.cycD C d = d :: dsC ∧ dsC ≠ [] ∧
      H.Good W (R.erase (dartTail H d)) (dartTail H d) d dsC ∧
      ((d :: dsC).map Prod.fst).Nodup ∧ ((d :: dsC).map Prod.fst).toFinset = C := by
  obtain ⟨hCR, hCe, hconn⟩ := mem_polymersThrough.1 hC
  obtain ⟨dsC, hcyc, hne, hch, hend, hnE, hE, hnS, hS⟩ := cycD_props hdeg hloop hCe hd hconn
  have hsupp : H.support C ⊆ R := subset_inside_iff.1 hCR
  have hcR : dartTail H d ∈ R := hsupp hconn.1
  refine ⟨dsC, hcyc, hne, ⟨hch, hend, hnS, fun v hv => ?_, notMem_erase _ _, notMem_erase _ _,
    (erase_subset _ _).trans hRW, hRW hcR, hRW hcR⟩, hcyc ▸ hnE, hcyc ▸ hE⟩
  have : v ∈ (H.dslots dsC).toFinset := List.mem_toFinset.2 hv
  rw [hS, mem_erase] at this
  exact mem_erase.2 ⟨this.1, hsupp this.2⟩

/-! ### Properties of the spliced words -/

/-- **The spliced word of a stack.** For a valid stack `F` along a `Good` slot list `d :: ds`:
the word ends with the last dart of `d :: ds` and all its other heads lie in `R`; after any dart
`g` stepping to `d` it is a nonbacktracking walk in `W`; its weight is the weight of `d :: ds`
times the cycle weights of `F`. -/
theorem sword_props (hdeg : ∀ v, H.degree v ≤ 3) (hloop : H.IsLoopless) (wE : E → ℝ) :
    ∀ (F : CycleForest E) (W R : Finset V) (z : V) (a d : E × Bool) (ds : List (E × Bool)),
      H.Good W R z a (d :: ds) → H.IsStackD H.orientT R (d :: ds) F →
      (∃ s, H.sword (d :: ds) F = s ++ [lastD d ds] ∧ ∀ f ∈ s, dartHead H f ∈ R) ∧
      (∀ g, H.StepW W g d → H.IsWalkW W g (H.sword (d :: ds) F)) ∧
      ((H.sword (d :: ds) F).map fun f => wE f.1).prod =
        ((d :: ds).map fun f => wE f.1).prod * F.weight wE := by
  intro F
  induction F with
  | nil => intro W R z a d ds _ h; exact absurd h (by simp [IsStackD])
  | skip F ih =>
    intro W R z a d ds hG hS
    rcases ds with _ | ⟨d₂, ds⟩
    · have hF : F = .nil := by simpa only [IsStackD] using hS
      subst hF
      refine ⟨⟨[], rfl, by simp⟩, fun g hg => ⟨hg, trivial⟩, by simp [sword, CycleForest.weight]⟩
    · have hG' := hG.skip
      obtain ⟨⟨s, hs, hsR⟩, hwalk, hwt⟩ := ih W _ z d d₂ ds hG' hS
      refine ⟨⟨d :: s, ?_, ?_⟩, ?_, ?_⟩
      · rw [sword, hs]; rfl
      · intro f hf
        rcases List.mem_cons.1 hf with rfl | hf
        · exact hG.head_mem.1
        · exact mem_of_mem_erase (hsR f hf)
      · intro g hg; exact ⟨hg, hwalk d hG'.step⟩
      · simp only [sword, List.map_cons, List.prod_cons, hwt, CycleForest.weight]
        ring
  | cons C K F ihK ihF =>
    intro W R z a d ds hG hS
    obtain ⟨hC, hK, hF⟩ := hS
    have hd : d.1 ∈ C := mem_of_child hdeg hloop hG hC
    obtain ⟨dsC, hcyc, hne, hGC, hnE, hE⟩ := good_cyc hdeg hloop hC hd hG.RW
    rw [orientT_of_mem hd, hcyc, List.tail_cons] at hK
    obtain ⟨d', dsC', rfl⟩ := List.exists_cons_of_ne_nil hne
    obtain ⟨⟨sK, hsK, hsKR⟩, hwK, hwtK⟩ := ihK W _ _ d d' dsC' hGC hK
    obtain ⟨⟨sF, hsF, hsFR⟩, hwF, hwtF⟩ := ihF W R z a d ds hG hF
    have hsw : H.sword (d :: ds) (.cons C K F) =
        d :: (H.sword (d' :: dsC') K ++ H.sword (d :: ds) F) := by
      rw [sword, orientT_of_mem hd, hcyc, List.tail_cons]
    set gl := lastD d' dsC' with hgl
    have hglh : dartHead H gl = dartTail H d := by
      have := hGC.ends
      rwa [endsAt_iff] at this
    have hglmem : gl ∈ d' :: dsC' := lastD_mem d' dsC'
    have hglC : gl.1 ∈ C := by
      rw [← hE, List.mem_toFinset]
      exact List.mem_map_of_mem (List.mem_cons_of_mem _ hglmem)
    have hgld : gl.1 ≠ d.1 := by
      intro h
      have := (List.nodup_cons.1 hnE).1
      exact this (h ▸ List.mem_map_of_mem hglmem)
    have hdW := hG.step
    have hstep : H.StepW W gl d :=
      ⟨hglh.symm, fun h => hgld (by rw [h, rev_fst]),
        hdW.2.2.1, hdW.2.2.2⟩
    have hdR : dartHead H d ∈ R := by
      rw [show dartHead H d = dartTail H d' from hGC.chain.1.symm]
      exact mem_of_mem_erase (hGC.slots _ List.mem_cons_self)
    refine ⟨⟨d :: (sK ++ gl :: sF), ?_, ?_⟩, ?_, ?_⟩
    · rw [hsw, hsK, hsF]; simp
    · intro f hf
      simp only [List.mem_cons, List.mem_append] at hf
      rcases hf with rfl | hf | rfl | hf
      · exact hdR
      · exact mem_of_mem_erase (hsKR f hf)
      · rw [hglh]; exact hG.tail_mem
      · exact hsFR f hf
    · intro g hg
      rw [hsw]
      refine ⟨hg, (H.isWalkW_append W d _ _).2 ⟨hwK d hGC.step, ?_⟩⟩
      rw [hsK, lastD_append_singleton]
      exact hwF gl hstep
    · rw [hsw, List.map_cons, List.prod_cons, List.map_append, List.prod_append, hwtK, hwtF]
      have hC' : ((d :: d' :: dsC').map fun f => wE f.1).prod = ∏ e ∈ C, wE e := by
        rw [← hE, List.prod_toFinset wE hnE, List.map_map]; rfl
      simp only [List.map_cons, List.prod_cons] at hC' ⊢
      rw [CycleForest.weight, ← hC']
      ring

lemma sword_cons_eq (d : E × Bool) (ds : List (E × Bool)) (F : CycleForest E) :
    ∃ t, H.sword (d :: ds) F = d :: t := by
  cases F with
  | nil => exact ⟨[], rfl⟩
  | skip F => exact ⟨_, rfl⟩
  | cons C K F => exact ⟨_, rfl⟩

/-- The data of a child at the slot left along `d`. -/
lemma cons_data (hdeg : ∀ v, H.degree v ≤ 3) (hloop : H.IsLoopless) {W R : Finset V} {z : V}
    {a d : E × Bool} {ds : List (E × Bool)} {C : Finset E} {K F : CycleForest E}
    (hG : H.Good W R z a (d :: ds)) (hS : H.IsStackD H.orientT R (d :: ds) (.cons C K F)) :
    ∃ d' dsC', d.1 ∈ C ∧ H.cycD C d = d :: d' :: dsC' ∧
      H.Good W (R.erase (dartTail H d)) (dartTail H d) d (d' :: dsC') ∧
      H.IsStackD H.orientT (R.erase (dartTail H d)) (d' :: dsC') K ∧
      H.IsStackD H.orientT R (d :: ds) F ∧
      ((d :: d' :: dsC').map Prod.fst).Nodup ∧ ((d :: d' :: dsC').map Prod.fst).toFinset = C ∧
      H.sword (d :: ds) (.cons C K F) = d :: (H.sword (d' :: dsC') K ++ H.sword (d :: ds) F) := by
  obtain ⟨hC, hK, hF⟩ := hS
  have hd : d.1 ∈ C := mem_of_child hdeg hloop hG hC
  obtain ⟨dsC, hcyc, hne, hGC, hnE, hE⟩ := good_cyc hdeg hloop hC hd hG.RW
  obtain ⟨d', dsC', rfl⟩ := List.exists_cons_of_ne_nil hne
  rw [orientT_of_mem hd, hcyc, List.tail_cons] at hK
  refine ⟨d', dsC', hd, hcyc, hGC, hK, hF, hnE, hE, ?_⟩
  rw [sword, orientT_of_mem hd, hcyc, List.tail_cons]

/-- The child word ends with its only dart entering the launch slot. -/
lemma child_word (hdeg : ∀ v, H.degree v ≤ 3) (hloop : H.IsLoopless) {W R : Finset V}
    {d d' : E × Bool} {dsC' : List (E × Bool)} {K : CycleForest E}
    (hGC : H.Good W (R.erase (dartTail H d)) (dartTail H d) d (d' :: dsC'))
    (hK : H.IsStackD H.orientT (R.erase (dartTail H d)) (d' :: dsC') K) :
    ∃ s gl, H.sword (d' :: dsC') K = s ++ [gl] ∧ dartHead H gl = dartTail H d ∧
      (∀ f ∈ s, dartHead H f ≠ dartTail H d) ∧ gl = lastD d' dsC' := by
  obtain ⟨⟨s, hs, hsR⟩, -, -⟩ := sword_props hdeg hloop (fun _ => 0) K _ _ _ _ _ _ hGC hK
  refine ⟨s, _, hs, ?_, fun f hf h => ?_, rfl⟩
  · have := hGC.ends
    rwa [endsAt_iff] at this
  · have := hsR f hf
    rw [h] at this
    exact notMem_erase _ _ this

/-- A skipped slot and a child at the same slot give different words. -/
lemma sword_skip_ne_cons (hdeg : ∀ v, H.degree v ≤ 3) (hloop : H.IsLoopless) {W R : Finset V}
    {z : V} {a d : E × Bool} {ds₁ ds₂ : List (E × Bool)} {F₁ C K F₂}
    (hG₁ : H.Good W R z a (d :: ds₁)) (hG₂ : H.Good W R z a (d :: ds₂))
    (hS₁ : H.IsStackD H.orientT R (d :: ds₁) (.skip F₁))
    (hS₂ : H.IsStackD H.orientT R (d :: ds₂) (.cons C K F₂)) :
    H.sword (d :: ds₁) (.skip F₁) ≠ H.sword (d :: ds₂) (.cons C K F₂) := by
  intro hw
  obtain ⟨d', dsC', -, -, hGC, hK, -, -, -, hsw⟩ := cons_data hdeg hloop hG₂ hS₂
  obtain ⟨s, gl, hs, hgl, -, -⟩ := child_word hdeg hloop hGC hK
  rw [hsw, hs] at hw
  have hmem : gl ∈ H.sword (d :: ds₁) (.skip F₁) := by
    rw [hw]; simp
  rcases ds₁ with _ | ⟨e, es⟩
  · have hF : F₁ = .nil := by simpa only [IsStackD] using hS₁
    subst hF
    simp only [sword, List.cons.injEq, List.nil_eq, List.append_eq_nil_iff, List.cons_ne_nil,
      and_false, false_and] at hw
  · have hS₁' : H.IsStackD H.orientT (R.erase (dartTail H d)) (e :: es) F₁ := hS₁
    obtain ⟨⟨s₁, hs₁, hs₁R⟩, -, -⟩ :=
      sword_props hdeg hloop (fun _ => 0) F₁ _ _ _ _ _ _ hG₁.skip hS₁'
    have hcR : dartTail H d ∈ R := hG₁.tail_mem
    simp only [sword, hs₁, List.mem_cons, List.mem_append] at hmem
    rcases hmem with rfl | hf | rfl | hf
    · exact H.tail_ne_head hloop _ hgl.symm
    · have := hs₁R gl hf
      rw [hgl] at this
      exact notMem_erase _ _ this
    · have := hG₁.skip.ends
      rw [endsAt_iff] at this
      simp only [lastD_cons] at this
      rw [this] at hgl
      exact hG₁.zR (hgl ▸ hcR)
    · simp at hf

/-- **The encoding is injective on stacks.** Valid stacks along `Good` slot lists with the same
residual, closing vertex and predecessor dart, and with the same spliced word, coincide (and so do
the slot lists). -/
theorem sword_inj (hdeg : ∀ v, H.degree v ≤ 3) (hloop : H.IsLoopless) :
    ∀ (F₁ F₂ : CycleForest E) (W R : Finset V) (z : V) (a d₁ d₂ : E × Bool)
      (ds₁ ds₂ : List (E × Bool)),
      H.Good W R z a (d₁ :: ds₁) → H.Good W R z a (d₂ :: ds₂) →
      H.IsStackD H.orientT R (d₁ :: ds₁) F₁ → H.IsStackD H.orientT R (d₂ :: ds₂) F₂ →
      H.sword (d₁ :: ds₁) F₁ = H.sword (d₂ :: ds₂) F₂ → d₁ :: ds₁ = d₂ :: ds₂ ∧ F₁ = F₂ := by
  intro F₁
  induction F₁ with
  | nil => intro _ W R z a d₁ _ ds₁ _ _ _ h; exact absurd h (by simp [IsStackD])
  | skip F₁ ih =>
    intro F₂ W R z a d₁ d₂ ds₁ ds₂ hG₁ hG₂ hS₁ hS₂ hw
    obtain ⟨t, ht⟩ := H.sword_cons_eq d₂ ds₂ F₂
    have hd : d₁ = d₂ := by
      rw [ht, sword] at hw; exact (List.cons.inj hw).1
    subst hd
    cases F₂ with
    | nil => exact absurd hS₂ (by simp [IsStackD])
    | cons C K F₂ => exact absurd hw (sword_skip_ne_cons hdeg hloop hG₁ hG₂ hS₁ hS₂)
    | skip F₂ =>
      simp only [sword, List.cons.injEq, true_and] at hw
      rcases ds₁ with _ | ⟨e₁, es₁⟩ <;> rcases ds₂ with _ | ⟨e₂, es₂⟩
      · have h1 : F₁ = .nil := by simpa only [IsStackD] using hS₁
        have h2 : F₂ = .nil := by simpa only [IsStackD] using hS₂
        rw [h1, h2]; exact ⟨rfl, rfl⟩
      · obtain ⟨t', ht'⟩ := H.sword_cons_eq e₂ es₂ F₂
        rw [ht'] at hw; simp [sword] at hw
      · obtain ⟨t', ht'⟩ := H.sword_cons_eq e₁ es₁ F₁
        rw [ht'] at hw; simp [sword] at hw
      · obtain ⟨h1, h2⟩ := ih F₂ W _ z d₁ e₁ e₂ es₁ es₂ hG₁.skip hG₂.skip hS₁ hS₂ hw
        rw [h1, h2]; exact ⟨rfl, rfl⟩
  | cons C₁ K₁ F₁ ihK ihF =>
    intro F₂ W R z a d₁ d₂ ds₁ ds₂ hG₁ hG₂ hS₁ hS₂ hw
    obtain ⟨t, ht⟩ := H.sword_cons_eq d₂ ds₂ F₂
    have hd : d₁ = d₂ := by
      rw [ht, sword] at hw; exact (List.cons.inj hw).1
    subst hd
    cases F₂ with
    | nil => exact absurd hS₂ (by simp [IsStackD])
    | skip F₂ => exact absurd hw.symm (sword_skip_ne_cons hdeg hloop hG₂ hG₁ hS₂ hS₁)
    | cons C₂ K₂ F₂ =>
      obtain ⟨d₁', dsC₁, -, hcyc₁, hGC₁, hK₁, hF₁, -, hE₁, hsw₁⟩ := cons_data hdeg hloop hG₁ hS₁
      obtain ⟨d₂', dsC₂, -, hcyc₂, hGC₂, hK₂, hF₂, -, hE₂, hsw₂⟩ := cons_data hdeg hloop hG₂ hS₂
      obtain ⟨s₁, gl₁, hs₁, hgl₁, hs₁c, -⟩ := child_word hdeg hloop hGC₁ hK₁
      obtain ⟨s₂, gl₂, hs₂, hgl₂, hs₂c, -⟩ := child_word hdeg hloop hGC₂ hK₂
      rw [hsw₁, hsw₂, List.cons.injEq, hs₁, hs₂, List.append_assoc, List.append_assoc,
        List.singleton_append, List.singleton_append] at hw
      obtain ⟨hs, hg, hr⟩ := append_split_unique (fun f => dartHead H f = dartTail H d₁)
        s₁ s₂ _ _ gl₁ gl₂ hs₁c hgl₁ hs₂c hgl₂ hw.2
      have hcw : H.sword (d₁' :: dsC₁) K₁ = H.sword (d₂' :: dsC₂) K₂ := by
        rw [hs₁, hs₂, hs, hg]
      obtain ⟨hl, hK⟩ := ihK K₂ W _ _ d₁ d₁' d₂' dsC₁ dsC₂ hGC₁ hGC₂ hK₁ hK₂ hcw
      obtain ⟨hl', hF⟩ := ihF F₂ W R z a d₁ d₁ ds₁ ds₂ hG₁ hG₂ hF₁ hF₂ hr
      have hC : C₁ = C₂ := by rw [← hE₁, ← hE₂, hl]
      rw [hC, hK, hF, hl']
      exact ⟨rfl, rfl⟩

/-! ### Root words -/

/-- The predecessor's edge is not in a child cycle. -/
lemma Good.fst_notMem {W R : Finset V} {z : V} {a d : E × Bool} {ds : List (E × Bool)}
    (hG : H.Good W R z a (d :: ds)) {C : Finset E} {c : V} (hC : C ∈ H.polymersThrough c R) :
    a.1 ∉ C := fun h => hG.aR ((mem_inside.1 ((mem_polymersThrough.1 hC).1 h)).elim fun h1 h2 => by
    rcases H.fst_snd_of_dart a with ⟨h1', _⟩ | ⟨_, h2'⟩
    · rwa [h1'] at h1
    · rwa [h2'] at h2)

/-- The data of a tree rooted at `x`. -/
lemma rword_data (hdeg : ∀ v, H.degree v ≤ 3) (hloop : H.IsLoopless) {W : Finset V} {x : V}
    {T : (_ : Finset E) × CycleForest E} (hC : T.1 ∈ H.polymersThrough x W)
    (hK : H.IsStackD H.orientT (W.erase x) (H.rootT x T.1).tail T.2) :
    ∃ d₀ d' ds', dartTail H d₀ = x ∧ H.cycD T.1 d₀ = d₀ :: d' :: ds' ∧
      H.Good W (W.erase x) x d₀ (d' :: ds') ∧ H.IsStackD H.orientT (W.erase x) (d' :: ds') T.2 ∧
      ((d₀ :: d' :: ds').map Prod.fst).Nodup ∧ ((d₀ :: d' :: ds').map Prod.fst).toFinset = T.1 ∧
      H.rword x T = d₀ :: H.sword (d' :: ds') T.2 := by
  obtain ⟨d₀, hd₀, ht, hr⟩ := rootT_spec (H := H) (mem_polymersThrough.1 hC).2.2.1
  have hC' : T.1 ∈ H.polymersThrough (dartTail H d₀) W := by rw [ht]; exact hC
  obtain ⟨ds, hcyc, hne, hG, hnE, hE⟩ := good_cyc hdeg hloop hC' hd₀ subset_rfl
  obtain ⟨d', ds', rfl⟩ := List.exists_cons_of_ne_nil hne
  rw [ht] at hG
  rw [hr, hcyc, List.tail_cons] at hK
  refine ⟨d₀, d', ds', ht, hcyc, hG, hK, hnE, hE, ?_⟩
  rw [rword, hr, hcyc]; rfl

/-- **The word of a tree.** For a valid tree rooted at `x` in `W`: the word starts with a dart
leaving `x` present in `W` and continues as a nonbacktracking walk in `W`; it is `s ++ [f]` where
`f` enters `x` and every head of `s` lies in `W − x` (the first outer-root return is the last
dart); its weight is the product of the cycle weights of the tree. -/
theorem rword_props (hdeg : ∀ v, H.degree v ≤ 3) (hloop : H.IsLoopless) (wE : E → ℝ)
    {W : Finset V} {x : V} {T : (_ : Finset E) × CycleForest E}
    (hC : T.1 ∈ H.polymersThrough x W)
    (hK : H.IsStackD H.orientT (W.erase x) (H.rootT x T.1).tail T.2) :
    ∃ d₀ rest, H.rword x T = d₀ :: rest ∧ dartTail H d₀ = x ∧ dartHead H d₀ ∈ W ∧
      H.IsWalkW W d₀ rest ∧
      (∃ s f, H.rword x T = s ++ [f] ∧ dartHead H f = x ∧ ∀ g ∈ s, dartHead H g ∈ W.erase x) ∧
      ((H.rword x T).map fun f => wE f.1).prod = (∏ e ∈ T.1, wE e) * T.2.weight wE := by
  obtain ⟨d₀, d', ds', ht, hcyc, hG, hK', hnE, hE, hw⟩ := rword_data hdeg hloop hC hK
  obtain ⟨⟨s, hs, hsR⟩, hwalk, hwt⟩ := sword_props hdeg hloop wE T.2 _ _ _ _ _ _ hG hK'
  have hd₀ : dartHead H d₀ ∈ W.erase x := by
    rw [show dartHead H d₀ = dartTail H d' from hG.chain.1.symm]
    exact hG.slots _ List.mem_cons_self
  refine ⟨d₀, _, hw, ht, mem_of_mem_erase hd₀, hwalk d₀ hG.step,
    ⟨d₀ :: s, lastD d' ds', by rw [hw, hs]; rfl, ?_, ?_⟩, ?_⟩
  · have := hG.ends
    rwa [endsAt_iff] at this
  · intro g hg
    rcases List.mem_cons.1 hg with rfl | hg
    · exact hd₀
    · exact hsR g hg
  · rw [hw, List.map_cons, List.prod_cons, hwt, ← hE, List.prod_toFinset wE hnE, List.map_map]
    simp only [List.map_cons, List.prod_cons, Function.comp_def]
    ring

/-- **Distinct trees have distinct words.** -/
theorem rword_inj (hdeg : ∀ v, H.degree v ≤ 3) (hloop : H.IsLoopless) {W : Finset V} {x : V}
    {T₁ T₂ : (_ : Finset E) × CycleForest E}
    (hC₁ : T₁.1 ∈ H.polymersThrough x W)
    (hK₁ : H.IsStackD H.orientT (W.erase x) (H.rootT x T₁.1).tail T₁.2)
    (hC₂ : T₂.1 ∈ H.polymersThrough x W)
    (hK₂ : H.IsStackD H.orientT (W.erase x) (H.rootT x T₂.1).tail T₂.2)
    (h : H.rword x T₁ = H.rword x T₂) : T₁ = T₂ := by
  obtain ⟨d₁, d₁', ds₁, -, hcyc₁, hG₁, hK₁', -, hE₁, hw₁⟩ := rword_data hdeg hloop hC₁ hK₁
  obtain ⟨d₂, d₂', ds₂, -, hcyc₂, hG₂, hK₂', -, hE₂, hw₂⟩ := rword_data hdeg hloop hC₂ hK₂
  rw [hw₁, hw₂, List.cons.injEq] at h
  obtain ⟨rfl, h⟩ := h
  obtain ⟨hl, hK⟩ := sword_inj hdeg hloop T₁.2 T₂.2 W _ x d₁ d₁' d₂' ds₁ ds₂ hG₁ hG₂ hK₁' hK₂' h
  have hC : T₁.1 = T₂.1 := by rw [← hE₁, ← hE₂, hl]
  exact Sigma.ext hC (heq_of_eq hK)

end WeightedMultigraph

end CriticalCounting.Ising
