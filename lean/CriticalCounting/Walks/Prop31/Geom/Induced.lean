import CriticalCounting.Walks.Prop31.Geom.Green

/-!
# The path matrix of the current graph is that of the induced subgraph

Paper (§4): "From here on `G` denotes the path matrix of the current graph"; (§5) "All estimates
hold on arbitrary induced subgraphs."

The lane works with `onSet G S` (the graph on all of `V` keeping only the edges inside `S`). This
file shows that between vertices of `S` its path matrix *is* the path matrix of the induced
subgraph `G.induce S` on the subtype: `green_onSet_eq_induce`, for every length separately
(`greenJ_onSet_eq_induce`). So every bound of this lane stated for `onSet G S` is a statement about
`G[S]`. (The bounds for `G[S]` with its own `n' = |S|` also follow directly by applying the
general theorems to `G.induce S`; using `onSet` keeps the `n` of the ambient graph.)
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CriticalCounting.Walks.Prop31.Geom

open CriticalCounting.HardCore.Walk CriticalCounting.HardCore.Geometry

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ}

instance induceDecAdj (S : Finset V) : DecidableRel (G.induce (S : Set V)).Adj := fun a b =>
  inferInstanceAs (Decidable (G.Adj a.1 b.1))

/-- Back from lists of vertices to lists of the subtype (dropping vertices outside `S`). -/
def toSub (S : Finset V) (l : List V) : List (S : Set V) :=
  l.filterMap fun a => if h : a ∈ S then some ⟨a, h⟩ else none

lemma map_val_toSub {S : Finset V} {l : List V} (hl : ∀ a ∈ l, a ∈ S) :
    (toSub S l).map Subtype.val = l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ha : a ∈ S := hl a List.mem_cons_self
    simp only [toSub, List.filterMap_cons, dif_pos ha, List.map_cons] at ih ⊢
    rw [ih fun b hb => hl b (List.mem_cons_of_mem a hb)]

lemma toSub_map_val {S : Finset V} (p : List (S : Set V)) : toSub S (p.map Subtype.val) = p := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    simp only [toSub, List.map_cons, List.filterMap_cons, dif_pos (show a.1 ∈ S from a.2)] at ih ⊢
    rw [ih]

lemma mem_of_chain_onSet {S : Finset V} {x : V} (hx : x ∈ S) :
    ∀ l : List V, [x] <:+ l → l.IsChain (onSet G S).Adj → ∀ a ∈ l, a ∈ S := by
  intro l
  induction l with
  | nil => simp
  | cons b l ih =>
    intro hsuf hc a ha
    cases l with
    | nil =>
      have : [x] = [b] := hsuf.eq_of_length (by simp)
      simp only [List.cons.injEq, and_true] at this
      rcases List.mem_singleton.1 ha with rfl
      rw [← this]; exact hx
    | cons c l' =>
      have hrel := List.isChain_cons_cons.1 hc
      have hsuf' : [x] <:+ c :: l' := by
        rcases List.suffix_cons_iff.1 hsuf with h | h
        · exfalso
          have := congrArg List.length h
          simp at this
        · exact h
      rcases List.mem_cons.1 ha with rfl | ha'
      · exact hrel.1.2.1
      · exact ih hsuf' hrel.2 a ha'

/-- Every vertex of a simple path of `onSet G S` starting in `S` lies in `S`. -/
lemma mem_of_spaths_onSet {S : Finset V} {x : V} (hx : x ∈ S) {j : ℕ} {l : List V}
    (hl : l ∈ spaths (onSet G S) j x) : ∀ a ∈ l, a ∈ S := by
  obtain ⟨-, hsuf, -, hc⟩ := mem_spaths.1 hl
  exact mem_of_chain_onSet hx l hsuf hc

theorem greenJ_onSet_eq_induce {S : Finset V} {x y : V} (hx : x ∈ S) (hy : y ∈ S) (j : ℕ) :
    greenJ (onSet G S) d j x y = greenJ (G.induce (S : Set V)) d j ⟨x, hx⟩ ⟨y, hy⟩ := by
  unfold greenJ
  symm
  refine sum_nbij' (fun p => p.map Subtype.val) (toSub S) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    rw [mem_spaths] at hp ⊢
    obtain ⟨hlen, hsuf, hnd, hc⟩ := hp
    refine ⟨by simpa using hlen, by simpa using hsuf.map Subtype.val, hnd.map Subtype.val_injective, ?_⟩
    rw [List.isChain_map]
    exact hc.imp fun a b h => ⟨h, a.2, b.2⟩
  · intro l hl
    have hS := mem_of_spaths_onSet hx hl
    rw [mem_spaths] at hl ⊢
    obtain ⟨hlen, hsuf, hnd, hc⟩ := hl
    have hmap := map_val_toSub hS
    refine ⟨?_, ?_, ?_, ?_⟩
    · have := congrArg List.length hmap; simp only [List.length_map] at this; omega
    · rw [← hmap] at hsuf
      obtain ⟨u, hu⟩ := hsuf
      refine ⟨toSub S u, ?_⟩
      have h1 : (toSub S u ++ [(⟨x, hx⟩ : (S : Set V))]).map Subtype.val =
          (toSub S l).map Subtype.val := by
        rw [List.map_append, hmap]
        have hu' : ∀ a ∈ u, a ∈ S := fun a ha =>
          hS a (by rw [← hmap, ← hu]; exact List.mem_append_left _ ha)
        rw [map_val_toSub hu', List.map_cons, List.map_nil, hu, hmap]
      exact List.map_injective_iff.2 Subtype.val_injective h1
    · rw [← hmap] at hnd; exact List.Nodup.of_map _ hnd
    · rw [← hmap, List.isChain_map] at hc
      exact hc.imp fun a b h => h.1
  · intro p _; exact toSub_map_val p
  · intro l hl
    exact map_val_toSub (mem_of_spaths_onSet hx hl)
  · intro p _
    cases p with
    | nil => simp
    | cons a p =>
      simp only [List.head?_cons, List.map_cons, Option.some.injEq, Subtype.ext_iff]

theorem green_onSet_eq_induce {S : Finset V} {x y : V} (hx : x ∈ S) (hy : y ∈ S) :
    green (onSet G S) d x y = green (G.induce (S : Set V)) d ⟨x, hx⟩ ⟨y, hy⟩ := by
  have hcard : Fintype.card (S : Set V) ≤ Fintype.card V := by
    exact Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  unfold green
  rw [← sum_range_add_sum_Ico _ hcard]
  have h0 : ∑ j ∈ Ico (Fintype.card (S : Set V)) (Fintype.card V),
      greenJ (onSet G S) d j x y = 0 :=
    sum_eq_zero fun j hj => by
      rw [greenJ_onSet_eq_induce hx hy]
      exact greenJ_eq_zero_of_card_le (mem_Ico.1 hj).1 _ _
  rw [h0, add_zero]
  exact sum_congr rfl fun j _ => greenJ_onSet_eq_induce hx hy j

end CriticalCounting.Walks.Prop31.Geom
