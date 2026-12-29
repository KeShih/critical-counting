import CritFPTAS.CA1V2_P16K_P1_Raw

/-!
# P16K-P1 (p16k-P1). Peeling components off a placement

Index-level splits of a placement of `C₀ = D8.placements L₀ p x w` along a time-site set `T`
(the parts with `Fibre.sites ⊆ T` against the others):

* `peelA`: agy's exact split `W2.placed_split_equiv` (the side `T` must be wall-free);
* the open **wall split** `WallSplit` (both sides contain a wall part), the only case that
  agy's split does not cover; it enters here as a family `F` of maps with `WallSpec`;
* `peel`, `Dom`, `peel_rest`, `peel_comp`, `peel_injOn`: the combined split;
* `peelList`, `ValidL`, `peelList_injOn`: iterated peeling, injective on valid inputs;
* `peelList_spec`, `peelList_raw`, `peelList_fp`, `peelList_dts`: along the link components of
  the original placement, each peel is valid, returns the component up to `PartEquiv`, and the
  exact weight, time footprint and darts factor over the pieces.

No `sorry`, no new axioms.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K.P1
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16
open CritFPTAS.CA1V2J.P16.altAgy
open Classical

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
set_option autoImplicit false

section Defs
variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (x : Instc d)

/-- A wall part (terminal on an obstacle). -/
def IsWall (I : Part d x.t) : Prop := I.recd.base.tkind = .wall

/-- The side `T` of `c` is wall-free. -/
def CompFree (T : Finset (Fin (x.t + 1))) (c : List (Part d x.t)) : Prop :=
  ∀ I ∈ c, selT hd Q ε h x T I = true → ¬ IsWall x I

/-- A split of `c` along `T` with disjoint time footprints and a wall part on both sides. -/
def WallSplittable (T : Finset (Fin (x.t + 1))) (c : List (Part d x.t)) : Prop :=
  Disjoint (Fibre.footprint (plan hd Q ε h) (c.filter (selT hd Q ε h x T)))
      (Fibre.footprint (plan hd Q ε h) (c.filter fun I => !selT hd Q ε h x T I)) ∧
    (∃ I ∈ c, selT hd Q ε h x T I = true ∧ IsWall x I) ∧
    (∃ I ∈ c, selT hd Q ε h x T I = false ∧ IsWall x I)

end Defs

/-- **(WS) The wall split** (open; the case of the (W2) split not covered by agy's
`W2.placed_split_equiv`). Every placement whose parts inside and outside a time-site set `T`
have disjoint time footprints, with a wall part on both sides, splits injectively into two
placements carrying the two sides (in order, up to `altAgy.PartEquiv`). This is the hereditary
claim of words.md:136–140 for decorated obstacles at separated permanent sites. -/
def WallSplit : Prop :=
  ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d),
  OK (plan hd Q ε h).K ε p x → (plan hd Q ε h).block.g < x.t → x.t < x.P.S.card →
  ∀ w : Word d x.t, x.P.live w → maskBare x.P x.n x.T w ≠ 0 →
  ∀ T : Finset (Fin (x.t + 1)),
  ∃ f : Fin (D8.placements (plan hd Q ε h) p x w).length →
      Fin (D8.placements (plan hd Q ε h) p x w).length ×
        Fin (D8.placements (plan hd Q ε h) p x w).length,
    Set.InjOn f {i | WallSplittable hd Q ε h x T ((D8.placements (plan hd Q ε h) p x w).get i)} ∧
    ∀ i, WallSplittable hd Q ε h x T ((D8.placements (plan hd Q ε h) p x w).get i) →
      List.Forall₂ (altAgy.PartEquiv (plan hd Q ε h) p x w)
          (((D8.placements (plan hd Q ε h) p x w).get i).filter (selT hd Q ε h x T))
          ((D8.placements (plan hd Q ε h) p x w).get (f i).1) ∧
        List.Forall₂ (altAgy.PartEquiv (plan hd Q ε h) p x w)
          (((D8.placements (plan hd Q ε h) p x w).get i).filter fun I => !selT hd Q ε h x T I)
          ((D8.placements (plan hd Q ε h) p x w).get (f i).2)

section Peel
variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par)
  (x : Instc d) (w : Word d x.t)

local notation "L₀" => (plan hd Q ε h)
local notation "C₀" => (D8.placements (plan hd Q ε h) p x w)

/-- The specification of a wall-split family (what `WallSplit` provides at one `T`). -/
def WallSpec (f : Fin (C₀).length → Fin (C₀).length × Fin (C₀).length) (T : Finset (Fin (x.t + 1))) : Prop :=
  Set.InjOn f {i | WallSplittable hd Q ε h x T ((C₀).get i)} ∧
    ∀ i, WallSplittable hd Q ε h x T ((C₀).get i) →
      List.Forall₂ (altAgy.PartEquiv L₀ p x w) (((C₀).get i).filter (selT hd Q ε h x T)) ((C₀).get (f i).1) ∧
        List.Forall₂ (altAgy.PartEquiv L₀ p x w) (((C₀).get i).filter fun I => !selT hd Q ε h x T I) ((C₀).get (f i).2)

theorem g_two : 2 ≤ (L₀).block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)

variable (hx : OK (plan hd Q ε h).K ε p x) (hw : x.P.live w) (θ : Fin x.t → Fin m)

/-- The position equivalence of `C₀` with agy's tagged placements. -/
def ePl : Fin (C₀).length ≃ W2.Placed hd Q ε h p x w :=
  Classical.choose (P21.Occurrence.placements L₀ p x w hx.1 (g_two hd Q ε h))

theorem ePl_spec (i : Fin (C₀).length) : (ePl hd Q ε h p x w hx i).val.2 = (C₀).get i :=
  Classical.choose_spec (P21.Occurrence.placements L₀ p x w hx.1 (g_two hd Q ε h)) i

theorem get_ePl_symm (q : W2.Placed hd Q ε h p x w) :
    (C₀).get ((ePl hd Q ε h p x w hx).symm q) = q.val.2 := by
  rw [← ePl_spec hd Q ε h p x w hx, Equiv.apply_symm_apply]

theorem selNot_inv (T : Finset (Fin (x.t + 1))) :
    ∀ I J, W2.PartEquiv L₀ p I J →
      (fun I => !selT hd Q ε h x T I) I = (fun I => !selT hd Q ε h x T I) J := by
  intro I J hIJ
  simp only [selT_congr' p T hIJ]

/-- agy's exact split along `T`, with the component on the second side. -/
def agyE (T : Finset (Fin (x.t + 1))) :
    {z : W2.Placed hd Q ε h p x w //
        W2.Splittable hd Q ε h p x w (fun I => !selT hd Q ε h x T I) z} ≃
      {pr : W2.Placed hd Q ε h p x w × W2.Placed hd Q ε h p x w //
        W2.Mergeable hd Q ε h p x w (fun I => !selT hd Q ε h x T I) pr.1 pr.2} :=
  Classical.choose (W2.placed_split_equiv hd Q ε h p x w hx hw θ
    (fun I => !selT hd Q ε h x T I) (selNot_inv hd Q ε h p x T))

/-- Index-level agy split: `(rest, component)`. -/
def peelA (T : Finset (Fin (x.t + 1))) (i : Fin (C₀).length) : Fin (C₀).length × Fin (C₀).length :=
  if hs : W2.Splittable hd Q ε h p x w (fun I => !selT hd Q ε h x T I)
      (ePl hd Q ε h p x w hx i) then
    ((ePl hd Q ε h p x w hx).symm ((agyE hd Q ε h p x w hx hw θ T) ⟨_, hs⟩).1.1,
      (ePl hd Q ε h p x w hx).symm ((agyE hd Q ε h p x w hx hw θ T) ⟨_, hs⟩).1.2)
  else (i, i)

theorem splittable_iff (T : Finset (Fin (x.t + 1))) (i : Fin (C₀).length) :
    W2.Splittable hd Q ε h p x w (fun I => !selT hd Q ε h x T I) (ePl hd Q ε h p x w hx i) ↔
      Disjoint (Fibre.footprint L₀ (((C₀).get i).filter fun I => !selT hd Q ε h x T I))
          (Fibre.footprint L₀ (((C₀).get i).filter (selT hd Q ε h x T))) ∧
        CompFree hd Q ε h x T ((C₀).get i) := by
  unfold W2.Splittable CompFree IsWall
  rw [ePl_spec hd Q ε h p x w hx i]
  simp only [Bool.not_not]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun I hI hs => h2 I hI (by simp [hs])⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun I hI hs => h2 I hI (by simpa using hs)⟩

theorem peelA_spec (T : Finset (Fin (x.t + 1))) (i : Fin (C₀).length)
    (hs : W2.Splittable hd Q ε h p x w (fun I => !selT hd Q ε h x T I)
      (ePl hd Q ε h p x w hx i)) :
    List.Forall₂ (altAgy.PartEquiv L₀ p x w) (((C₀).get i).filter fun I => !selT hd Q ε h x T I)
        ((C₀).get (peelA hd Q ε h p x w hx hw θ T i).1) ∧
      List.Forall₂ (altAgy.PartEquiv L₀ p x w) (((C₀).get i).filter (selT hd Q ε h x T))
        ((C₀).get (peelA hd Q ε h p x w hx hw θ T i).2) := by
  have hsp := (Classical.choose_spec (W2.placed_split_equiv hd Q ε h p x w hx hw θ
    (fun I => !selT hd Q ε h x T I) (selNot_inv hd Q ε h p x T))) ⟨_, hs⟩
  obtain ⟨_, h1, h2, _, _⟩ := hsp
  change List.Forall₂ (altAgy.PartEquiv L₀ p x w) _ ((agyE hd Q ε h p x w hx hw θ T) ⟨_, hs⟩).1.1.1.2 at h1
  change List.Forall₂ (altAgy.PartEquiv L₀ p x w) _ ((agyE hd Q ε h p x w hx hw θ T) ⟨_, hs⟩).1.2.1.2 at h2
  unfold peelA
  rw [dif_pos hs, get_ePl_symm, get_ePl_symm]
  have he : (ePl hd Q ε h p x w hx i).val.2 = (C₀).get i := ePl_spec hd Q ε h p x w hx i
  simp only [Bool.not_not] at h2
  rw [he] at h1 h2
  exact ⟨h1, h2⟩

theorem peelA_injOn (T : Finset (Fin (x.t + 1))) {i i' : Fin (C₀).length}
    (hs : W2.Splittable hd Q ε h p x w (fun I => !selT hd Q ε h x T I)
      (ePl hd Q ε h p x w hx i))
    (hs' : W2.Splittable hd Q ε h p x w (fun I => !selT hd Q ε h x T I)
      (ePl hd Q ε h p x w hx i'))
    (he : peelA hd Q ε h p x w hx hw θ T i = peelA hd Q ε h p x w hx hw θ T i') : i = i' := by
  unfold peelA at he
  rw [dif_pos hs, dif_pos hs'] at he
  obtain ⟨he1, he2⟩ := Prod.mk.inj he
  have h1 := (ePl hd Q ε h p x w hx).symm.injective he1
  have h2 := (ePl hd Q ε h p x w hx).symm.injective he2
  have hE : (agyE hd Q ε h p x w hx hw θ T) ⟨_, hs⟩ = (agyE hd Q ε h p x w hx hw θ T) ⟨_, hs'⟩ :=
    Subtype.ext (Prod.ext h1 h2)
  have := congrArg Subtype.val ((agyE hd Q ε h p x w hx hw θ T).injective hE)
  exact (ePl hd Q ε h p x w hx).injective this

variable (F : Finset (Fin (x.t + 1)) → Fin (D8.placements (plan hd Q ε h) p x w).length →
    Fin (D8.placements (plan hd Q ε h) p x w).length × Fin (D8.placements (plan hd Q ε h) p x w).length)

/-- The combined split `(rest, component)`. -/
def peel (T : Finset (Fin (x.t + 1))) (i : Fin (C₀).length) : Fin (C₀).length × Fin (C₀).length :=
  if CompFree hd Q ε h x T ((C₀).get i) then peelA hd Q ε h p x w hx hw θ T i
  else ((F T i).2, (F T i).1)

/-- The domain of the combined split. -/
def Dom (T : Finset (Fin (x.t + 1))) (i : Fin (C₀).length) : Prop :=
  Disjoint (Fibre.footprint L₀ (((C₀).get i).filter (selT hd Q ε h x T)))
      (Fibre.footprint L₀ (((C₀).get i).filter fun I => !selT hd Q ε h x T I)) ∧
    (CompFree hd Q ε h x T ((C₀).get i) ∨
      (∃ I ∈ (C₀).get i, selT hd Q ε h x T I = true ∧ IsWall x I) ∧
        (∃ I ∈ (C₀).get i, selT hd Q ε h x T I = false ∧ IsWall x I))

variable {F}

theorem peel_spec (hF : ∀ T, WallSpec hd Q ε h p x w (F T) T)
    (T : Finset (Fin (x.t + 1))) {i : Fin (C₀).length} (hD : Dom hd Q ε h p x w T i) :
    List.Forall₂ (altAgy.PartEquiv L₀ p x w) (((C₀).get i).filter fun I => !selT hd Q ε h x T I)
        ((C₀).get (peel hd Q ε h p x w hx hw θ F T i).1) ∧
      List.Forall₂ (altAgy.PartEquiv L₀ p x w) (((C₀).get i).filter (selT hd Q ε h x T))
        ((C₀).get (peel hd Q ε h p x w hx hw θ F T i).2) := by
  unfold peel
  by_cases hc : CompFree hd Q ε h x T ((C₀).get i)
  · rw [if_pos hc]
    refine peelA_spec hd Q ε h p x w hx hw θ T i
      ((splittable_iff hd Q ε h p x w hx T i).mpr ⟨hD.1.symm, hc⟩)
  · rw [if_neg hc]
    have hW : WallSplittable hd Q ε h x T ((C₀).get i) :=
      ⟨hD.1, (hD.2.resolve_left hc).1, (hD.2.resolve_left hc).2⟩
    obtain ⟨h1, h2⟩ := (hF T).2 i hW
    exact ⟨h2, h1⟩

theorem wall_of_forall₂ {c c' : List (Part d x.t)} (hf : List.Forall₂ (altAgy.PartEquiv L₀ p x w) c c')
    {I : Part d x.t} (hI : I ∈ c) (hw' : IsWall x I) : ∃ J ∈ c', IsWall x J := by
  obtain ⟨J, hJ, hIJ⟩ := forall₂_mem_left' hf hI
  exact ⟨J, hJ, by unfold IsWall at hw' ⊢; rw [← hIJ.recd]; exact hw'⟩

theorem peel_injOn (hF : ∀ T, WallSpec hd Q ε h p x w (F T) T)
    (T : Finset (Fin (x.t + 1))) {i i' : Fin (C₀).length} (hD : Dom hd Q ε h p x w T i)
    (hD' : Dom hd Q ε h p x w T i')
    (he : peel hd Q ε h p x w hx hw θ F T i = peel hd Q ε h p x w hx hw θ F T i') :
    i = i' := by
  have hcomp := peel_spec hd Q ε h p x w hx hw θ hF T hD
  have hcomp' := peel_spec hd Q ε h p x w hx hw θ hF T hD'
  have hmixed : ∀ {j j' : Fin (C₀).length}, Dom hd Q ε h p x w T j' →
      CompFree hd Q ε h x T ((C₀).get j) → ¬ CompFree hd Q ε h x T ((C₀).get j') →
      List.Forall₂ (altAgy.PartEquiv L₀ p x w) (((C₀).get j).filter (selT hd Q ε h x T))
        ((C₀).get (peel hd Q ε h p x w hx hw θ F T j).2) →
      List.Forall₂ (altAgy.PartEquiv L₀ p x w) (((C₀).get j').filter (selT hd Q ε h x T))
        ((C₀).get (peel hd Q ε h p x w hx hw θ F T j').2) →
      (peel hd Q ε h p x w hx hw θ F T j).2 ≠ (peel hd Q ε h p x w hx hw θ F T j').2 := by
    intro j j' hDj' hc hc' hf hf' heq
    obtain ⟨I, hI, hsI, hwI⟩ := (hDj'.2.resolve_left hc').1
    obtain ⟨J, hJ, hwJ⟩ := wall_of_forall₂ hd Q ε h p x w hf'
      (List.mem_filter.mpr ⟨hI, hsI⟩) hwI
    rw [← heq] at hJ
    obtain ⟨K, hK, hKJ⟩ := forall₂_mem_right' hf hJ
    obtain ⟨hKc, hsK⟩ := List.mem_filter.mp hK
    exact hc K hKc hsK (by unfold IsWall at hwJ ⊢; rw [hKJ.recd]; exact hwJ)
  by_cases hc : CompFree hd Q ε h x T ((C₀).get i) <;>
    by_cases hc' : CompFree hd Q ε h x T ((C₀).get i')
  · unfold peel at he
    rw [if_pos hc, if_pos hc'] at he
    exact peelA_injOn hd Q ε h p x w hx hw θ T
      ((splittable_iff hd Q ε h p x w hx T i).mpr ⟨hD.1.symm, hc⟩)
      ((splittable_iff hd Q ε h p x w hx T i').mpr ⟨hD'.1.symm, hc'⟩) he
  · exact (hmixed hD' hc hc' hcomp.2 hcomp'.2 (congrArg Prod.snd he)).elim
  · exact (hmixed hD hc' hc hcomp'.2 hcomp.2 (congrArg Prod.snd he).symm).elim
  · unfold peel at he
    rw [if_neg hc, if_neg hc'] at he
    obtain ⟨he1, he2⟩ := Prod.mk.inj he
    have hW : WallSplittable hd Q ε h x T ((C₀).get i) :=
      ⟨hD.1, (hD.2.resolve_left hc).1, (hD.2.resolve_left hc).2⟩
    have hW' : WallSplittable hd Q ε h x T ((C₀).get i') :=
      ⟨hD'.1, (hD'.2.resolve_left hc').1, (hD'.2.resolve_left hc').2⟩
    exact (hF T).1 hW hW' (Prod.ext he2 he1)

variable (F)

/-- Iterated peeling along a list of time-site sets: `(pieces, residue)`. -/
def peelList : List (Finset (Fin (x.t + 1))) → Fin (C₀).length → List (Fin (C₀).length) × Fin (C₀).length
  | [], i => ([], i)
  | T :: Ts, i =>
    ((peel hd Q ε h p x w hx hw θ F T i).2 ::
        (peelList Ts (peel hd Q ε h p x w hx hw θ F T i).1).1,
      (peelList Ts (peel hd Q ε h p x w hx hw θ F T i).1).2)

/-- Every step of the iterated peeling is in the domain of its split. -/
def ValidL : List (Finset (Fin (x.t + 1))) → Fin (C₀).length → Prop
  | [], _ => True
  | T :: Ts, i => Dom hd Q ε h p x w T i ∧ ValidL Ts (peel hd Q ε h p x w hx hw θ F T i).1

variable {F}

theorem peelList_injOn (hF : ∀ T, WallSpec hd Q ε h p x w (F T) T) :
    ∀ (Ts : List (Finset (Fin (x.t + 1)))) {i i' : Fin (C₀).length},
      ValidL hd Q ε h p x w hx hw θ F Ts i → ValidL hd Q ε h p x w hx hw θ F Ts i' →
      peelList hd Q ε h p x w hx hw θ F Ts i = peelList hd Q ε h p x w hx hw θ F Ts i' →
      i = i'
  | [], i, i', _, _, he => by
    simp only [peelList, Prod.mk.injEq, true_and] at he
    exact he
  | T :: Ts, i, i', hv, hv', he => by
    simp only [peelList, Prod.mk.injEq, List.cons.injEq] at he
    obtain ⟨⟨h2, hl⟩, hr⟩ := he
    have hrest := peelList_injOn hF Ts hv.2 hv'.2 (Prod.ext hl hr)
    exact peel_injOn hd Q ε h p x w hx hw θ hF T hv.1 hv'.1 (Prod.ext hrest h2)

end Peel

/-! ## Peeling along the link components -/

section Spec
variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par)
  (x : Instc d) (w : Word d x.t)

local notation "L₀" => (plan hd Q ε h)
local notation "C₀" => (D8.placements (plan hd Q ε h) p x w)

/-- The parts of `c₀` outside all components listed in `R`. -/
def cRest (c₀ : List (Part d x.t)) (R : List (Finset (Fin (x.t + 1)))) : List (Part d x.t) :=
  c₀.filter fun A => R.all fun T => !selT hd Q ε h x T A

/-- The invariant of the peeling along the components of `c₀`. -/
structure Inv (c₀ : List (Part d x.t)) (R Ts : List (Finset (Fin (x.t + 1)))) (i : Fin (C₀).length) :
    Prop where
  rel : List.Forall₂ (altAgy.PartEquiv L₀ p x w) (cRest hd Q ε h x c₀ R) ((C₀).get i)
  comps : ∀ T ∈ R ++ Ts, T ∈ comps hd Q ε h x w c₀
  nodup : (R ++ Ts).Nodup
  wall : ∀ T ∈ Ts, CompFree hd Q ε h x T c₀ ∨
    ∃ A ∈ c₀, (R ++ Ts).all (fun T' => !selT hd Q ε h x T' A) = true ∧ IsWall x A

theorem selT_peers {c₀ : List (Part d x.t)} {R : List (Finset (Fin (x.t + 1)))}
    {T : Finset (Fin (x.t + 1))} (hR : ∀ T' ∈ R, T' ∈ comps hd Q ε h x w c₀)
    (hT : T ∈ comps hd Q ε h x w c₀) (hTR : T ∉ R) {A : Part d x.t} (hA : A ∈ c₀)
    (hs : selT hd Q ε h x T A = true) :
    R.all (fun T' => !selT hd Q ε h x T' A) = true := by
  rw [List.all_eq_true]
  intro T' hT'
  have hne : T' ≠ T := fun he => hTR (he ▸ hT')
  show (!selT hd Q ε h x T' A) = true
  cases hsT' : selT hd Q ε h x T' A
  · rfl
  · exact (hne (selT_unique (hR T' hT') hT hsT' hs)).elim

theorem cRest_sel {c₀ : List (Part d x.t)} {R : List (Finset (Fin (x.t + 1)))}
    {T : Finset (Fin (x.t + 1))} (hR : ∀ T' ∈ R, T' ∈ comps hd Q ε h x w c₀)
    (hT : T ∈ comps hd Q ε h x w c₀) (hTR : T ∉ R) :
    (cRest hd Q ε h x c₀ R).filter (selT hd Q ε h x T) = c₀.filter (selT hd Q ε h x T) := by
  unfold cRest
  rw [List.filter_filter]
  refine List.filter_congr fun A hA => ?_
  by_cases hs : selT hd Q ε h x T A = true
  · rw [hs, Bool.true_and]
    exact selT_peers hd Q ε h x w hR hT hTR hA hs
  · rw [Bool.eq_false_iff.mpr hs, Bool.false_and]

theorem cRest_not_sel (c₀ : List (Part d x.t)) (R : List (Finset (Fin (x.t + 1))))
    (T : Finset (Fin (x.t + 1))) :
    (cRest hd Q ε h x c₀ R).filter (fun I => !selT hd Q ε h x T I) =
      cRest hd Q ε h x c₀ (R ++ [T]) := by
  unfold cRest
  rw [List.filter_filter]
  refine List.filter_congr fun A _ => ?_
  rw [List.all_append, List.all_cons, List.all_nil, Bool.and_true, Bool.and_comm]

theorem mem_cRest {c₀ : List (Part d x.t)} {R : List (Finset (Fin (x.t + 1)))}
    {A : Part d x.t} (hA : A ∈ cRest hd Q ε h x c₀ R) :
    A ∈ c₀ ∧ R.all (fun T => !selT hd Q ε h x T A) = true :=
  List.mem_filter.mp hA

variable (hx : OK (plan hd Q ε h).K ε p x) (hw : x.P.live w) (θ : Fin x.t → Fin m)
  {F : Finset (Fin (x.t + 1)) → Fin (D8.placements (plan hd Q ε h) p x w).length →
    Fin (D8.placements (plan hd Q ε h) p x w).length × Fin (D8.placements (plan hd Q ε h) p x w).length}

/-- One step of the peeling along a component. -/
theorem peel_step (hF : ∀ T, WallSpec hd Q ε h p x w (F T) T) {c₀ : List (Part d x.t)}
    {R Ts : List (Finset (Fin (x.t + 1)))} {T : Finset (Fin (x.t + 1))} {i : Fin (C₀).length}
    (hI : Inv hd Q ε h p x w c₀ R (T :: Ts) i) :
    Dom hd Q ε h p x w T i ∧
      Inv hd Q ε h p x w c₀ (R ++ [T]) Ts (peel hd Q ε h p x w hx hw θ F T i).1 ∧
      List.Forall₂ (altAgy.PartEquiv L₀ p x w) (c₀.filter (selT hd Q ε h x T))
        ((C₀).get (peel hd Q ε h p x w hx hw θ F T i).2) ∧
      List.Forall₂ (altAgy.PartEquiv L₀ p x w) (cRest hd Q ε h x c₀ (R ++ [T]))
        ((C₀).get (peel hd Q ε h p x w hx hw θ F T i).1) := by
  have hT : T ∈ comps hd Q ε h x w c₀ := hI.comps T (by simp)
  have hR : ∀ T' ∈ R, T' ∈ comps hd Q ε h x w c₀ := fun T' h' => hI.comps T' (by simp [h'])
  have hTR : T ∉ R := by
    have := hI.nodup
    rw [List.nodup_append] at this
    exact fun hm => this.2.2 T hm T (by simp) rfl
  have hsel := cRest_sel hd Q ε h x w hR hT hTR
  have hnot := cRest_not_sel hd Q ε h x c₀ R T
  have hf₁ : List.Forall₂ (altAgy.PartEquiv L₀ p x w) (c₀.filter (selT hd Q ε h x T))
      (((C₀).get i).filter (selT hd Q ε h x T)) := by
    rw [← hsel]
    exact forall₂_filter hI.rel fun a b hab => selT_congr p T hab
  have hf₂ : List.Forall₂ (altAgy.PartEquiv L₀ p x w) (cRest hd Q ε h x c₀ (R ++ [T]))
      (((C₀).get i).filter fun I => !selT hd Q ε h x T I) := by
    rw [← hnot]
    exact forall₂_filter hI.rel fun a b hab => by
      simp only [selT_congr p T hab]
  have hsymm : ∀ a b, (altAgy.PartEquiv L₀ p x w) a b → (altAgy.PartEquiv L₀ p x w) b a := fun _ _ hab => hab.symm
  have htrans : ∀ a b c, (altAgy.PartEquiv L₀ p x w) a b → (altAgy.PartEquiv L₀ p x w) b c → (altAgy.PartEquiv L₀ p x w) a c := fun _ _ _ h1 h2 => h1.trans h2
  -- the domain
  have hD : Dom hd Q ε h p x w T i := by
    refine ⟨?_, ?_⟩
    · rw [← W2.footprint_of_forall2_sites hf₁, footprint_comp hT,
        ← W2.footprint_of_forall2_sites hf₂]
      rw [disjoint_comm, disjoint_left]
      intro s hs hsT
      obtain ⟨B, hB, hsB⟩ := (W2.mem_footprint_iff (plan hd Q ε h) _ s).mp hs
      obtain ⟨hBc, hBall⟩ := mem_cRest hd Q ε h x hB
      have hsel : selT hd Q ε h x T B = false := by
        rw [List.all_append, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hBall
        simpa using hBall.2
      exact disjoint_left.mp (sites_disjoint_of_not_sel (w := w) hT hBc hsel) hsB hsT
    · rcases hI.wall T (by simp) with hc | ⟨A, hA, hAall, hAw⟩
      · left
        intro I hI' hsI hwI
        obtain ⟨J, hJ, hJI⟩ := forall₂_mem_right' hf₁ (List.mem_filter.mpr ⟨hI', hsI⟩)
        obtain ⟨hJc, hsJ⟩ := List.mem_filter.mp hJ
        exact hc J hJc hsJ (by unfold IsWall at hwI ⊢; rw [hJI.recd]; exact hwI)
      · by_cases hc : CompFree hd Q ε h x T c₀
        · left
          intro I hI' hsI hwI
          obtain ⟨J, hJ, hJI⟩ := forall₂_mem_right' hf₁ (List.mem_filter.mpr ⟨hI', hsI⟩)
          obtain ⟨hJc, hsJ⟩ := List.mem_filter.mp hJ
          exact hc J hJc hsJ (by unfold IsWall at hwI ⊢; rw [hJI.recd]; exact hwI)
        · right
          refine ⟨?_, ?_⟩
          · unfold CompFree at hc
            push Not at hc
            obtain ⟨B, hB, hsB, hwB⟩ := hc
            obtain ⟨J, hJ, hwJ⟩ := wall_of_forall₂ hd Q ε h p x w hf₁
              (List.mem_filter.mpr ⟨hB, hsB⟩) hwB
            exact ⟨J, (List.mem_filter.mp hJ).1, (List.mem_filter.mp hJ).2, hwJ⟩
          · have hAR : A ∈ cRest hd Q ε h x c₀ (R ++ [T]) := by
              refine List.mem_filter.mpr ⟨hA, ?_⟩
              rw [List.all_eq_true] at hAall ⊢
              intro T' hT'
              exact hAall T' (by
                rcases List.mem_append.mp hT' with h1 | h1
                · exact List.mem_append_left _ h1
                · rw [List.mem_singleton.mp h1]; simp)
            obtain ⟨J, hJ, hwJ⟩ := wall_of_forall₂ hd Q ε h p x w hf₂ hAR hAw
            obtain ⟨hJc, hsJ⟩ := List.mem_filter.mp hJ
            exact ⟨J, hJc, by simpa using hsJ, hwJ⟩
  obtain ⟨hp₁, hp₂⟩ := peel_spec hd Q ε h p x w hx hw θ hF T hD
  have hres : List.Forall₂ (altAgy.PartEquiv L₀ p x w) (cRest hd Q ε h x c₀ (R ++ [T]))
      ((C₀).get (peel hd Q ε h p x w hx hw θ F T i).1) := forall₂_trans htrans hf₂ hp₁
  refine ⟨hD, ⟨hres, ?_, ?_, ?_⟩, forall₂_trans htrans hf₁ hp₂, hres⟩
  · intro T' hT'
    exact hI.comps T' (by simpa using hT')
  · simpa using hI.nodup
  · intro T' hT'
    rcases hI.wall T' (by simp [hT']) with hc | ⟨A, hA, hAall, hAw⟩
    · exact Or.inl hc
    · exact Or.inr ⟨A, hA, by simpa using hAall, hAw⟩

theorem peelList_spec (hF : ∀ T, WallSpec hd Q ε h p x w (F T) T) (c₀ : List (Part d x.t)) :
    ∀ (R Ts : List (Finset (Fin (x.t + 1)))) (i : Fin (C₀).length), Inv hd Q ε h p x w c₀ R Ts i →
      ValidL hd Q ε h p x w hx hw θ F Ts i ∧
      List.Forall₂ (fun T y => List.Forall₂ (altAgy.PartEquiv L₀ p x w) (c₀.filter (selT hd Q ε h x T)) ((C₀).get y))
        Ts (peelList hd Q ε h p x w hx hw θ F Ts i).1 ∧
      List.Forall₂ (altAgy.PartEquiv L₀ p x w) (cRest hd Q ε h x c₀ (R ++ Ts))
        ((C₀).get (peelList hd Q ε h p x w hx hw θ F Ts i).2)
  | R, [], i, hI => ⟨trivial, .nil, by simpa [peelList] using hI.rel⟩
  | R, T :: Ts, i, hI => by
    obtain ⟨hD, hI', hcomp, _⟩ := peel_step hd Q ε h p x w hx hw θ hF hI
    obtain ⟨hv, hf, hr⟩ := peelList_spec hF c₀ (R ++ [T]) Ts _ hI'
    refine ⟨⟨hD, hv⟩, .cons hcomp hf, ?_⟩
    have e : (R ++ [T]) ++ Ts = R ++ T :: Ts := by simp
    rw [e] at hr
    exact hr

variable (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x) (u : U3)
  (z v : ℂ)

theorem peelList_raw (hF : ∀ T, WallSpec hd Q ε h p x w (F T) T) (c₀ : List (Part d x.t)) :
    ∀ (R Ts : List (Finset (Fin (x.t + 1)))) (i : Fin (C₀).length), Inv hd Q ε h p x w c₀ R Ts i →
      rawExact hd Q ε h p x w η a u z v θ ((C₀).get i) =
        ((peelList hd Q ε h p x w hx hw θ F Ts i).1.map
            fun y => rawExact hd Q ε h p x w η a u z v θ ((C₀).get y)).prod *
          rawExact hd Q ε h p x w η a u z v θ
            ((C₀).get (peelList hd Q ε h p x w hx hw θ F Ts i).2)
  | R, [], i, _ => by simp [peelList]
  | R, T :: Ts, i, hI => by
    obtain ⟨_, hI', hcomp, hres⟩ := peel_step hd Q ε h p x w hx hw θ hF hI
    have hT : T ∈ comps hd Q ε h x w c₀ := hI.comps T (by simp)
    have hR : ∀ T' ∈ R, T' ∈ comps hd Q ε h x w c₀ := fun T' h' => hI.comps T' (by simp [h'])
    have hTR : T ∉ R := by
      have := hI.nodup
      rw [List.nodup_append] at this
      exact fun hm => this.2.2 T hm T (by simp) rfl
    have hperm : (cRest hd Q ε h x c₀ R).Perm (c₀.filter (selT hd Q ε h x T) ++
        cRest hd Q ε h x c₀ (R ++ [T])) := by
      rw [← cRest_sel hd Q ε h x w hR hT hTR, ← cRest_not_sel hd Q ε h x c₀ R T]
      exact W2.perm_filter_append_not _ _
    have hnl₀ : ¬ Linked hd Q ε h x w (c₀.filter (selT hd Q ε h x T))
        (cRest hd Q ε h x c₀ (R ++ [T])) := by
      refine comp_not_linked hT fun B hB => ?_
      obtain ⟨hBc, hBall⟩ := mem_cRest hd Q ε h x hB
      refine ⟨hBc, ?_⟩
      rw [List.all_append, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hBall
      simpa using hBall.2
    have hnl : ¬ Linked hd Q ε h x w ((C₀).get (peel hd Q ε h p x w hx hw θ F T i).2)
        ((C₀).get (peel hd Q ε h p x w hx hw θ F T i).1) := by
      rwa [← linked_congr hd Q ε h x w p hcomp hres]
    have h0 : rawExact hd Q ε h p x w η a u z v θ ((C₀).get i) =
        rawExact hd Q ε h p x w η a u z v θ (cRest hd Q ε h x c₀ R) :=
      (listForall2_rawExact hd Q ε h p x w η a u z v θ hI.rel).symm
    rw [h0, rawExact_mul_of_unlinked hd Q ε h p x w η v a u z θ hperm hcomp hres hnl,
      peelList_raw hF c₀ (R ++ [T]) Ts _ hI']
    simp only [peelList, List.map_cons, List.prod_cons]
    ring

theorem footprint_split (c c₁ c₂ c₁' c₂' : List (Part d x.t)) (hp : c.Perm (c₁' ++ c₂'))
    (hf₁ : List.Forall₂ (altAgy.PartEquiv L₀ p x w) c₁' c₁) (hf₂ : List.Forall₂ (altAgy.PartEquiv L₀ p x w) c₂' c₂) :
    Fibre.footprint L₀ c = Fibre.footprint L₀ c₁ ∪ Fibre.footprint L₀ c₂ := by
  rw [W2.footprint_perm _ hp, W2.footprint_append, W2.footprint_of_forall2_sites hf₁,
    W2.footprint_of_forall2_sites hf₂]

theorem matDarts_split (c c₁ c₂ c₁' c₂' : List (Part d x.t)) (hp : c.Perm (c₁' ++ c₂'))
    (hf₁ : List.Forall₂ (altAgy.PartEquiv L₀ p x w) c₁' c₁) (hf₂ : List.Forall₂ (altAgy.PartEquiv L₀ p x w) c₂' c₂) :
    matDarts x c = matDarts x c₁ ∪ matDarts x c₂ := by
  rw [W2.matDarts_perm x hp, matDarts_append, W2.matDarts_of_forall2_sites hf₁,
    W2.matDarts_of_forall2_sites hf₂]

theorem peelList_cards (hF : ∀ T, WallSpec hd Q ε h p x w (F T) T) (c₀ : List (Part d x.t)) :
    ∀ (R Ts : List (Finset (Fin (x.t + 1)))) (i : Fin (C₀).length), Inv hd Q ε h p x w c₀ R Ts i →
      (Fibre.footprint L₀ ((C₀).get i)).card ≤
          ((peelList hd Q ε h p x w hx hw θ F Ts i).1.map
              fun y => (Fibre.footprint L₀ ((C₀).get y)).card).sum +
            (Fibre.footprint L₀ ((C₀).get (peelList hd Q ε h p x w hx hw θ F Ts i).2)).card ∧
        (matDarts x ((C₀).get i)).card ≤
          ((peelList hd Q ε h p x w hx hw θ F Ts i).1.map
              fun y => (matDarts x ((C₀).get y)).card).sum +
            (matDarts x ((C₀).get (peelList hd Q ε h p x w hx hw θ F Ts i).2)).card
  | R, [], i, _ => by simp [peelList]
  | R, T :: Ts, i, hI => by
    obtain ⟨_, hI', hcomp, hres⟩ := peel_step hd Q ε h p x w hx hw θ hF hI
    have hT : T ∈ comps hd Q ε h x w c₀ := hI.comps T (by simp)
    have hR : ∀ T' ∈ R, T' ∈ comps hd Q ε h x w c₀ := fun T' h' => hI.comps T' (by simp [h'])
    have hTR : T ∉ R := by
      have := hI.nodup
      rw [List.nodup_append] at this
      exact fun hm => this.2.2 T hm T (by simp) rfl
    have hperm : (cRest hd Q ε h x c₀ R).Perm (c₀.filter (selT hd Q ε h x T) ++
        cRest hd Q ε h x c₀ (R ++ [T])) := by
      rw [← cRest_sel hd Q ε h x w hR hT hTR, ← cRest_not_sel hd Q ε h x c₀ R T]
      exact W2.perm_filter_append_not _ _
    obtain ⟨ih1, ih2⟩ := peelList_cards hF c₀ (R ++ [T]) Ts _ hI'
    have hfp : Fibre.footprint L₀ ((C₀).get i) =
        Fibre.footprint L₀ ((C₀).get (peel hd Q ε h p x w hx hw θ F T i).2) ∪
          Fibre.footprint L₀ ((C₀).get (peel hd Q ε h p x w hx hw θ F T i).1) := by
      rw [← W2.footprint_of_forall2_sites hI.rel]
      exact footprint_split hd Q ε h p x w _ _ _ _ _ hperm hcomp hres
    have hdt : matDarts x ((C₀).get i) =
        matDarts x ((C₀).get (peel hd Q ε h p x w hx hw θ F T i).2) ∪
          matDarts x ((C₀).get (peel hd Q ε h p x w hx hw θ F T i).1) := by
      rw [← W2.matDarts_of_forall2_sites hI.rel]
      exact matDarts_split hd Q ε h p x w _ _ _ _ _ hperm hcomp hres
    simp only [peelList, List.map_cons, List.sum_cons]
    constructor
    · rw [hfp]
      exact (card_union_le _ _).trans (by omega)
    · rw [hdt]
      exact (card_union_le _ _).trans (by omega)

end Spec

end CritFPTAS.CA1V2J.P16.P16K.P1
end
