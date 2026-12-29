import CriticalCounting.Ising.EvenSubgraph

/-!
# The deletion identity behind equation (1)

Section 1.2 of *Critical Ising and Hard-Core Counting: compact self-contained proof* states:

> For residual `H` of the expanded graph, place a fugacity `z` on each nonempty connected even
> subgraph. These are simple cycles, since the residual is subcubic. Set
> `B_H(x) = Z_H(z)/Z_{H−x}(z) − 1`. ... Then `B_H(x) = z ∑_{C ∋ x} (∏_{e ∈ C} t_e)
> ∏_{v ∈ C \ {x}} (1 + B_{H_v}(v))^{-1}`. (1)
> The product telescopes to `Z_{H−V(C)}(z)/Z_{H−x}(z)`, independent of orientation.

Equation (1) is the telescoped form of the deletion identity
$$ Z_H(z) = Z_{H-x}(z) + z \sum_{C \ni x} w(C)\, Z_{H - V(C)}(z), $$
the sum running over the nonempty connected even subgraphs `C` of `H` containing `x`, with
`w(C) = ∏_{e ∈ C} t_e`.  This file proves that identity for every weighted multigraph, every
induced residual `H[U]`, and every real `z`; at `z = 1` the partition functions are the normalized
Ising partition functions of the residuals.

## Definitions

* `support F`: the vertex set `V(F)` of an edge set `F` (endpoints of its edges);
* `inside U`: the edges of the induced subgraph `H[U]` (both endpoints in `U`);
* `induce U`: the induced sub-multigraph `H[U]` itself (vertex type `U`);
* `Reach F x v`: `v` is reachable from `x` using edges of `F`;
* `comp F x`: the edges of the connected component of `x` in `(V, F)`; `comps F` the set of all
  components with at least one edge, and `ncomp F` their number;
* `IsConnAt C x`: `x ∈ V(C)` and the edge set `C` is connected (every edge of `C` is reachable
  from `x` inside `C`);
* `polymersThrough x U`: the nonempty connected even edge sets `C ⊆ E(H[U])` with `x ∈ V(C)`;
* `ZPoly z U = ∑_{F ⊆ E(H[U]) even} z ^ ncomp F ∏_{e ∈ F} t_e`: fugacity `z` on each connected
  component of an even subgraph (each component is a nonempty connected even subgraph,
  `isEven_isConnAt_of_mem_comps`);
* `ZEven U = ZPoly 1 U = ∑_{F ⊆ E(H[U]) even} ∏_{e ∈ F} t_e`.

## Main results

* `ZPoly_eq_add_sum` (the deletion identity): for every `z`, `x` and `U`,
  `ZPoly z U = ZPoly z (U.erase x) + z ∑_{C ∈ polymersThrough x U} (∏_{e ∈ C} t e) ZPoly z (U \ V(C))`.
  The proof is the bijection `F ↦ (component of x in F, rest of F)`, which removes exactly one
  component (`ncomp_eq_succ`).
* `ZEven_eq_add_sum`: the case `z = 1`.
* `Z_induce`: `(H.induce U).Z = ZEven U`, i.e. `ZEven U` is the normalized Ising partition function
  of `H[U]` (via `WeightedMultigraph.Z_eq_sum_isEven`); `Z_eq_ZEven_univ` is the case `U = univ`.
* `Z_induce_eq_add_sum`: the deletion identity for the Ising partition functions of the residuals,
  `Z_I(H[U]) = Z_I(H[U − x]) + ∑_{C ∋ x} w(C) Z_I(H[U − V(C)])`.
* `polymersThrough_degIn`: if all degrees of `H` are at most `3`, every `C ∈ polymersThrough x U`
  has degree exactly `2` at each vertex of `V(C)` and `0` elsewhere (a connected `2`-regular edge
  set, i.e. a cycle).

Deviations from the paper's wording: the paper's `Z_H(z)` (a polymer gas of nonempty connected even
subgraphs with fugacity `z`) is formalized as `ZPoly`, the sum over even edge sets weighted by
`z ^ (number of components)`; the bijection between even edge sets and vertex-disjoint families of
polymers is not formalized, only that every component is a polymer.  `z` is a real number rather
than a formal variable (both sides are polynomials in `z`, so the identity holds for formal `z` as
well, but this is not formalized).  "Simple cycle" is formalized as "connected, and every vertex of
`V(C)` has `C`-degree `2`".  The telescoping of the product in (1), which is elementary division,
is not formalized.
-/

noncomputable section

open Finset

namespace CriticalCounting.Ising

namespace WeightedMultigraph

variable {V E : Type*} (H : WeightedMultigraph V E)

/-! ### Reachability inside an edge set -/

/-- `u` and `v` are joined by an edge of `F`. -/
def Adj (F : Finset E) (u v : V) : Prop :=
  ∃ e ∈ F, (H.fst e = u ∧ H.snd e = v) ∨ (H.fst e = v ∧ H.snd e = u)

/-- `v` is reachable from `x` using edges of `F`. -/
abbrev Reach (F : Finset E) (x v : V) : Prop := Relation.ReflTransGen (H.Adj F) x v

variable {H}

lemma Adj.mono {F F' : Finset E} (h : F ⊆ F') {u v : V} (huv : H.Adj F u v) : H.Adj F' u v := by
  obtain ⟨e, he, hends⟩ := huv
  exact ⟨e, h he, hends⟩

lemma Reach.mono {F F' : Finset E} (h : F ⊆ F') {x v : V} (hxv : H.Reach F x v) :
    H.Reach F' x v := by
  induction hxv with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact ih.tail (Adj.mono h hbc)

lemma Adj.symm {F : Finset E} {u v : V} (h : H.Adj F u v) : H.Adj F v u := by
  obtain ⟨e, he, h | h⟩ := h
  exacts [⟨e, he, Or.inr h⟩, ⟨e, he, Or.inl h⟩]

lemma Reach.symm {F : Finset E} {u v : V} (h : H.Reach F u v) : H.Reach F v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head (Adj.symm hbc) ih

lemma reach_snd_of_reach_fst {F : Finset E} {x : V} {e : E} (he : e ∈ F)
    (h : H.Reach F x (H.fst e)) : H.Reach F x (H.snd e) :=
  h.tail ⟨e, he, Or.inl ⟨rfl, rfl⟩⟩

lemma reach_fst_of_reach_snd {F : Finset E} {x : V} {e : E} (he : e ∈ F)
    (h : H.Reach F x (H.snd e)) : H.Reach F x (H.fst e) :=
  h.tail ⟨e, he, Or.inr ⟨rfl, rfl⟩⟩

lemma reach_fst_of_incident {F : Finset E} {x v : V} {e : E} (he : e ∈ F)
    (hv : H.fst e = v ∨ H.snd e = v) (h : H.Reach F x v) : H.Reach F x (H.fst e) := by
  rcases hv with rfl | rfl
  · exact h
  · exact reach_fst_of_reach_snd he h

variable (H)

open scoped Classical in
/-- The edges of the connected component of `x` in the spanning subgraph `(V, F)`. -/
def comp (F : Finset E) (x : V) : Finset E :=
  F.filter fun e => H.Reach F x (H.fst e)

variable {H}

lemma mem_comp {F : Finset E} {x : V} {e : E} :
    e ∈ H.comp F x ↔ e ∈ F ∧ H.Reach F x (H.fst e) := by
  classical
  unfold comp
  exact mem_filter

lemma comp_subset (F : Finset E) (x : V) : H.comp F x ⊆ F := fun _ he => (mem_comp.1 he).1

lemma mem_comp_of_incident {F : Finset E} {x v : V} {e : E} (he : e ∈ F)
    (hv : H.fst e = v ∨ H.snd e = v) (h : H.Reach F x v) : e ∈ H.comp F x :=
  mem_comp.2 ⟨he, reach_fst_of_incident he hv h⟩

/-- A path in `F` from `x` stays inside the component of `x`. -/
lemma reach_comp {F : Finset E} {x v : V} (h : H.Reach F x v) : H.Reach (H.comp F x) x v := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c hxb hbc ih =>
    obtain ⟨e, he, hends⟩ := hbc
    refine ih.tail ⟨e, mem_comp_of_incident he ?_ hxb, hends⟩
    rcases hends with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact Or.inl h1
    · exact Or.inr h2

/-! ### Vertex supports and induced edge sets -/

section Support

variable [DecidableEq V]

variable (H) in
/-- The vertex set `V(F)` of an edge set: all endpoints of its edges. -/
def support (F : Finset E) : Finset V := F.image H.fst ∪ F.image H.snd

lemma mem_support {F : Finset E} {v : V} :
    v ∈ H.support F ↔ ∃ e ∈ F, H.fst e = v ∨ H.snd e = v := by
  simp only [support, mem_union, mem_image]
  constructor
  · rintro (⟨e, he, h⟩ | ⟨e, he, h⟩)
    exacts [⟨e, he, Or.inl h⟩, ⟨e, he, Or.inr h⟩]
  · rintro ⟨e, he, h | h⟩
    exacts [Or.inl ⟨e, he, h⟩, Or.inr ⟨e, he, h⟩]

lemma fst_mem_support {F : Finset E} {e : E} (he : e ∈ F) : H.fst e ∈ H.support F :=
  mem_support.2 ⟨e, he, Or.inl rfl⟩

lemma snd_mem_support {F : Finset E} {e : E} (he : e ∈ F) : H.snd e ∈ H.support F :=
  mem_support.2 ⟨e, he, Or.inr rfl⟩

lemma support_mono {F F' : Finset E} (h : F ⊆ F') : H.support F ⊆ H.support F' := by
  intro v hv
  obtain ⟨e, he, hev⟩ := mem_support.1 hv
  exact mem_support.2 ⟨e, h he, hev⟩

/-- The vertex set of `comp F x` consists of vertices reachable from `x`. -/
lemma reach_of_mem_support_comp {F : Finset E} {x v : V} (hv : v ∈ H.support (H.comp F x)) :
    H.Reach F x v := by
  obtain ⟨e, he, hev⟩ := mem_support.1 hv
  obtain ⟨heF, hr⟩ := mem_comp.1 he
  rcases hev with rfl | rfl
  · exact hr
  · exact reach_snd_of_reach_fst heF hr

/-- The edges of `F` outside the component of `x` avoid its vertex set. -/
lemma not_mem_support_comp {F : Finset E} {x : V} {e : E} (he : e ∈ F) (hne : e ∉ H.comp F x) :
    H.fst e ∉ H.support (H.comp F x) ∧ H.snd e ∉ H.support (H.comp F x) := by
  have h1 : ¬ H.Reach F x (H.fst e) := fun h => hne (mem_comp.2 ⟨he, h⟩)
  exact ⟨fun h => h1 (reach_of_mem_support_comp h),
    fun h => h1 (reach_fst_of_reach_snd he (reach_of_mem_support_comp h))⟩

variable [Fintype E]

variable (H) in
/-- The edge set of the induced subgraph `H[U]`: edges with both endpoints in `U`. -/
def inside (U : Finset V) : Finset E := univ.filter fun e => H.fst e ∈ U ∧ H.snd e ∈ U

lemma mem_inside {U : Finset V} {e : E} : e ∈ H.inside U ↔ H.fst e ∈ U ∧ H.snd e ∈ U := by
  simp [inside]

/-- `F` lies in `H[U]` iff its vertex set lies in `U`. -/
lemma subset_inside_iff {F : Finset E} {U : Finset V} : F ⊆ H.inside U ↔ H.support F ⊆ U := by
  constructor
  · intro h v hv
    obtain ⟨e, he, hev⟩ := mem_support.1 hv
    have := mem_inside.1 (h he)
    rcases hev with rfl | rfl
    exacts [this.1, this.2]
  · intro h e he
    exact mem_inside.2 ⟨h (fst_mem_support he), h (snd_mem_support he)⟩

lemma inside_univ [Fintype V] : H.inside (univ : Finset V) = univ := by
  ext e
  simp [mem_inside]

end Support

/-! ### Degrees and evenness of components -/

section Even

variable [DecidableEq V]

lemma degIn_eq_sum (F : Finset E) (v : V) :
    H.degIn F v = ∑ e ∈ F, ((if H.fst e = v then 1 else 0) + if H.snd e = v then 1 else 0) := by
  rw [degIn, card_filter, card_filter, sum_add_distrib]

lemma degIn_sdiff_add [DecidableEq E] {C F : Finset E} (h : C ⊆ F) (v : V) :
    H.degIn (F \ C) v + H.degIn C v = H.degIn F v := by
  simp only [degIn_eq_sum]
  exact sum_sdiff h

lemma isEven_sdiff [DecidableEq E] {C F : Finset E} (h : C ⊆ F) (hF : H.IsEven F) (hC : H.IsEven C) :
    H.IsEven (F \ C) := by
  intro v
  have h1 := hF v
  rw [← degIn_sdiff_add h v] at h1
  exact (Nat.even_add.1 h1).2 (hC v)

lemma isEven_union {C F : Finset E} [DecidableEq E] (hd : Disjoint C F) (hC : H.IsEven C)
    (hF : H.IsEven F) : H.IsEven (C ∪ F) := by
  intro v
  have h1 := degIn_sdiff_add (H := H) (subset_union_left : C ⊆ C ∪ F) v
  rw [union_sdiff_cancel_left hd] at h1
  rw [← h1]
  exact (hF v).add (hC v)

open scoped Classical in
/-- The degree of `v` in the component of `x` is its full degree if `v` is reachable from `x`,
and `0` otherwise. -/
lemma degIn_comp (F : Finset E) (x v : V) :
    H.degIn (H.comp F x) v = if H.Reach F x v then H.degIn F v else 0 := by
  split_ifs with hv
  · have key : ∀ e, (H.fst e = v ∨ H.snd e = v) → (e ∈ H.comp F x ↔ e ∈ F) := fun e hev =>
      ⟨fun h => comp_subset F x h, fun h => mem_comp_of_incident h hev hv⟩
    unfold degIn
    congr 1
    · congr 1
      ext e
      simp only [mem_filter]
      exact ⟨fun h => ⟨(key e (Or.inl h.2)).1 h.1, h.2⟩,
        fun h => ⟨(key e (Or.inl h.2)).2 h.1, h.2⟩⟩
    · congr 1
      ext e
      simp only [mem_filter]
      exact ⟨fun h => ⟨(key e (Or.inr h.2)).1 h.1, h.2⟩,
        fun h => ⟨(key e (Or.inr h.2)).2 h.1, h.2⟩⟩
  · have hnot : ∀ e ∈ H.comp F x, H.fst e ≠ v ∧ H.snd e ≠ v := by
      intro e he
      have hr := (mem_comp.1 he).2
      refine ⟨fun h => hv (h ▸ hr), fun h => hv (h ▸ reach_snd_of_reach_fst (mem_comp.1 he).1 hr)⟩
    unfold degIn
    rw [card_eq_zero.2 (filter_eq_empty_iff.2 fun e he => (hnot e he).1),
      card_eq_zero.2 (filter_eq_empty_iff.2 fun e he => (hnot e he).2)]

lemma isEven_comp {F : Finset E} (hF : H.IsEven F) (x : V) : H.IsEven (H.comp F x) := by
  classical
  intro v
  rw [degIn_comp]
  split_ifs
  · exact hF v
  · exact ⟨0, rfl⟩

/-- `v ∈ V(C)` iff `v` has positive degree in `C`. -/
lemma mem_support_iff_degIn_ne_zero {C : Finset E} {v : V} :
    v ∈ H.support C ↔ H.degIn C v ≠ 0 := by
  rw [mem_support, degIn, Ne, Nat.add_eq_zero_iff, not_and_or, card_eq_zero, card_eq_zero,
    ← Ne, ← Ne, ← nonempty_iff_ne_empty, ← nonempty_iff_ne_empty]
  constructor
  · rintro ⟨e, he, h | h⟩
    exacts [Or.inl ⟨e, mem_filter.2 ⟨he, h⟩⟩, Or.inr ⟨e, mem_filter.2 ⟨he, h⟩⟩]
  · rintro (⟨e, he⟩ | ⟨e, he⟩)
    exacts [⟨e, (mem_filter.1 he).1, Or.inl (mem_filter.1 he).2⟩,
      ⟨e, (mem_filter.1 he).1, Or.inr (mem_filter.1 he).2⟩]

end Even

/-! ### Connected even subgraphs through a vertex -/

section Polymers

variable [DecidableEq V]

variable (H) in
/-- `C` is connected and contains `x`: `x ∈ V(C)` and every edge of `C` is reachable from `x`
inside `C`. -/
def IsConnAt (C : Finset E) (x : V) : Prop :=
  x ∈ H.support C ∧ ∀ e ∈ C, H.Reach C x (H.fst e)

/-- The component of `x` in `F` is connected and contains `x`, provided `x ∈ V(F)`. -/
lemma isConnAt_comp {F : Finset E} {x : V} (hx : x ∈ H.support F) :
    H.IsConnAt (H.comp F x) x := by
  refine ⟨?_, fun e he => reach_comp (mem_comp.1 he).2⟩
  obtain ⟨e, he, hex⟩ := mem_support.1 hx
  exact mem_support.2 ⟨e, mem_comp_of_incident he hex Relation.ReflTransGen.refl, hex⟩

/-- If `C` is connected through `x` and the edges of `F` avoid `V(C)`, then `C` is the component
of `x` in `C ∪ F`. -/
lemma comp_union_eq [DecidableEq E] {C F : Finset E} {x : V} (hC : H.IsConnAt C x)
    (hF : ∀ e ∈ F, H.fst e ∉ H.support C ∧ H.snd e ∉ H.support C) :
    H.comp (C ∪ F) x = C := by
  have hreach : ∀ v, H.Reach (C ∪ F) x v → v ∈ H.support C := by
    intro v h
    induction h with
    | refl => exact hC.1
    | @tail b c _ hbc ih =>
      obtain ⟨e, he, hends⟩ := hbc
      rcases mem_union.1 he with heC | heF
      · rcases hends with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact h2 ▸ snd_mem_support heC
        · exact h1 ▸ fst_mem_support heC
      · exfalso
        rcases hends with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact (hF e heF).1 (h1 ▸ ih)
        · exact (hF e heF).2 (h2 ▸ ih)
  ext e
  rw [mem_comp]
  constructor
  · rintro ⟨he, hr⟩
    rcases mem_union.1 he with heC | heF
    · exact heC
    · exact absurd (hreach _ hr) (hF e heF).1
  · intro heC
    exact ⟨mem_union_left _ heC, Reach.mono subset_union_left (hC.2 e heC)⟩

/-! #### Components and their number -/

omit [DecidableEq V] in
lemma self_mem_comp {F : Finset E} {e : E} (he : e ∈ F) : e ∈ H.comp F (H.fst e) :=
  mem_comp.2 ⟨he, Relation.ReflTransGen.refl⟩

omit [DecidableEq V] in
/-- Vertices in the same component have the same component. -/
lemma comp_eq_of_reach {F : Finset E} {x y : V} (h : H.Reach F x y) :
    H.comp F y = H.comp F x := by
  ext e
  rw [mem_comp, mem_comp]
  exact and_congr_right fun _ =>
    ⟨fun hy => Relation.ReflTransGen.trans h hy, fun hx => Relation.ReflTransGen.trans h.symm hx⟩

omit [DecidableEq V] in
/-- Removing the component of `x` does not change the other components. -/
lemma comp_sdiff_comp [DecidableEq E] {F : Finset E} {x : V} {e : E} (he : e ∈ F)
    (hne : e ∉ H.comp F x) : H.comp (F \ H.comp F x) (H.fst e) = H.comp F (H.fst e) := by
  have hxy : ¬ H.Reach F x (H.fst e) := fun h => hne (mem_comp.2 ⟨he, h⟩)
  have hnotD : ∀ {f : E}, f ∈ F → H.Reach F (H.fst e) (H.fst f) → f ∉ H.comp F x :=
    fun _ hr hfD => hxy (Relation.ReflTransGen.trans (mem_comp.1 hfD).2 hr.symm)
  have key : ∀ {v : V}, H.Reach F (H.fst e) v → H.Reach (F \ H.comp F x) (H.fst e) v := by
    intro v h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | @tail b c hb hbc ih =>
      obtain ⟨f, hf, hends⟩ := hbc
      have hinc : H.fst f = b ∨ H.snd f = b := by
        rcases hends with ⟨h1, _⟩ | ⟨_, h2⟩
        exacts [Or.inl h1, Or.inr h2]
      have hfD : f ∉ H.comp F x := hnotD hf (reach_fst_of_incident hf hinc hb)
      exact ih.tail ⟨f, mem_sdiff.2 ⟨hf, hfD⟩, hends⟩
  ext f
  rw [mem_comp, mem_comp, mem_sdiff]
  constructor
  · rintro ⟨⟨hf, _⟩, hr⟩
    exact ⟨hf, Reach.mono sdiff_subset hr⟩
  · rintro ⟨hf, hr⟩
    exact ⟨⟨hf, hnotD hf hr⟩, key hr⟩

open scoped Classical in
variable (H) in
/-- The connected components (with at least one edge) of the spanning subgraph `(V, F)`, as edge
sets. -/
def comps (F : Finset E) : Finset (Finset E) := F.image fun e => H.comp F (H.fst e)

variable (H) in
/-- The number of connected components (with at least one edge) of `(V, F)`. -/
def ncomp (F : Finset E) : ℕ := (H.comps F).card

omit [DecidableEq V] in
lemma mem_comps {F C : Finset E} : C ∈ H.comps F ↔ ∃ e ∈ F, H.comp F (H.fst e) = C := by
  classical
  unfold comps
  exact mem_image

/-- Each component of an even edge set is a nonempty connected even edge set. -/
lemma isEven_isConnAt_of_mem_comps {F C : Finset E} (hF : H.IsEven F) (hC : C ∈ H.comps F) :
    ∃ y, H.IsEven C ∧ H.IsConnAt C y := by
  obtain ⟨e, he, rfl⟩ := mem_comps.1 hC
  exact ⟨H.fst e, isEven_comp hF _, isConnAt_comp (fst_mem_support he)⟩

/-- Removing the component of `x ∈ V(F)` removes exactly one component. -/
lemma ncomp_eq_succ [DecidableEq E] {F : Finset E} {x : V} (hx : x ∈ H.support F) :
    H.ncomp F = H.ncomp (F \ H.comp F x) + 1 := by
  classical
  obtain ⟨e₀, he₀, he₀x⟩ := mem_support.1 hx
  have he₀D : e₀ ∈ H.comp F x := mem_comp_of_incident he₀ he₀x Relation.ReflTransGen.refl
  have hcomps : H.comps F = insert (H.comp F x) (H.comps (F \ H.comp F x)) := by
    ext C
    rw [Finset.mem_insert (s := H.comps (F \ H.comp F x)), mem_comps, mem_comps]
    constructor
    · rintro ⟨e, he, rfl⟩
      by_cases heD : e ∈ H.comp F x
      · exact Or.inl (comp_eq_of_reach (mem_comp.1 heD).2)
      · exact Or.inr ⟨e, mem_sdiff.2 ⟨he, heD⟩, comp_sdiff_comp he heD⟩
    · rintro (rfl | ⟨e, he, rfl⟩)
      · exact ⟨e₀, he₀, comp_eq_of_reach (mem_comp.1 he₀D).2⟩
      · exact ⟨e, (mem_sdiff.1 he).1,
          (comp_sdiff_comp (mem_sdiff.1 he).1 (mem_sdiff.1 he).2).symm⟩
  have hnot : H.comp F x ∉ H.comps (F \ H.comp F x) := by
    rw [mem_comps]
    rintro ⟨e, he, hC⟩
    have h := self_mem_comp (H := H) he
    rw [hC] at h
    exact (mem_sdiff.1 he).2 h
  unfold ncomp
  rw [hcomps, card_insert_of_notMem hnot]

variable [Fintype V] [Fintype E]

variable (H) in
/-- The even-subgraph partition function of the induced subgraph `H[U]`:
`ZEven U = ∑_{F ⊆ E(H[U]) even} ∏_{e ∈ F} t_e`.  For `U = univ` this is `H.Z`
(`Z_eq_ZEven_univ`). -/
def ZEven (U : Finset V) : ℝ :=
  ∑ F ∈ (H.inside U).powerset.filter H.IsEven, ∏ e ∈ F, H.t e

open scoped Classical in
variable (H) in
/-- The polymers through `x` in `H[U]`: the nonempty connected even edge sets `C ⊆ E(H[U])`
with `x ∈ V(C)`. -/
def polymersThrough (x : V) (U : Finset V) : Finset (Finset E) :=
  (H.inside U).powerset.filter fun C => H.IsEven C ∧ H.IsConnAt C x

lemma mem_polymersThrough {x : V} {U : Finset V} {C : Finset E} :
    C ∈ H.polymersThrough x U ↔ C ⊆ H.inside U ∧ H.IsEven C ∧ H.IsConnAt C x := by
  classical
  unfold polymersThrough
  rw [mem_filter, mem_powerset]

variable (H) in
/-- The polymer partition function of `H[U]` with fugacity `z` on each nonempty connected even
subgraph: `Z_{H[U]}(z) = ∑_{F ⊆ E(H[U]) even} z ^ (number of components of F) ∏_{e ∈ F} t_e`
(an even edge set is the vertex-disjoint union of its components, which are the polymers). -/
def ZPoly (z : ℝ) (U : Finset V) : ℝ :=
  ∑ F ∈ (H.inside U).powerset.filter H.IsEven, z ^ H.ncomp F * ∏ e ∈ F, H.t e

lemma ZPoly_one (U : Finset V) : H.ZPoly 1 U = H.ZEven U := by
  simp [ZPoly, ZEven]

variable (H) in
/-- At `U = univ`, the even-subgraph partition function is the normalized Ising partition
function. -/
theorem Z_eq_ZEven_univ : H.Z = H.ZEven univ := by
  rw [Z_eq_sum_isEven, ZEven, inside_univ, powerset_univ]

variable (H) in
/-- **Deletion identity behind equation (1).** For every fugacity `z`, vertex `x` and vertex set
`U`, `Z_{H[U]}(z) = Z_{H[U] − x}(z) + z ∑_{C ∋ x} w(C) Z_{H[U] − V(C)}(z)`, the sum over the
nonempty connected even subgraphs `C` of `H[U]` containing `x`, with `w(C) = ∏_{e ∈ C} t_e`. -/
theorem ZPoly_eq_add_sum (z : ℝ) (x : V) (U : Finset V) :
    H.ZPoly z U = H.ZPoly z (U.erase x) +
      z * ∑ C ∈ H.polymersThrough x U, (∏ e ∈ C, H.t e) * H.ZPoly z (U \ H.support C) := by
  classical
  unfold ZPoly
  rw [← sum_filter_add_sum_filter_not _ (fun F => x ∉ H.support F)]
  congr 1
  · -- Even subgraphs avoiding `x` are the even subgraphs of `H[U] − x`.
    congr 1
    ext F
    simp only [mem_filter, mem_powerset, subset_inside_iff, subset_erase]
    tauto
  · -- Even subgraphs through `x` decompose as (component of `x`, the rest).
    rw [show z * ∑ C ∈ H.polymersThrough x U, (∏ e ∈ C, H.t e) *
          ∑ F ∈ (H.inside (U \ H.support C)).powerset.filter H.IsEven,
            z ^ H.ncomp F * ∏ e ∈ F, H.t e
        = ∑ p ∈ (H.polymersThrough x U).sigma
            (fun C => (H.inside (U \ H.support C)).powerset.filter H.IsEven),
            (z * ∏ e ∈ p.1, H.t e) * (z ^ H.ncomp p.2 * ∏ e ∈ p.2, H.t e) by
      rw [sum_sigma, mul_sum]
      refine sum_congr rfl fun C _ => ?_
      rw [mul_sum, mul_sum]
      refine sum_congr rfl fun F _ => ?_
      ring]
    refine sum_nbij' (fun F => ⟨H.comp F x, F \ H.comp F x⟩) (fun p => p.1 ∪ p.2)
      ?_ ?_ ?_ ?_ ?_
    · intro F hF
      simp only [mem_filter, mem_powerset, not_not] at hF
      obtain ⟨⟨hFU, hFe⟩, hx⟩ := hF
      simp only [mem_sigma, mem_polymersThrough, mem_filter, mem_powerset]
      refine ⟨⟨(comp_subset F x).trans hFU, isEven_comp hFe x, isConnAt_comp hx⟩, ?_,
        isEven_sdiff (comp_subset F x) hFe (isEven_comp hFe x)⟩
      intro e he
      rw [mem_sdiff] at he
      have hU := mem_inside.1 (hFU he.1)
      have hn := not_mem_support_comp he.1 he.2
      exact mem_inside.2 ⟨mem_sdiff.2 ⟨hU.1, hn.1⟩, mem_sdiff.2 ⟨hU.2, hn.2⟩⟩
    · rintro ⟨C, F⟩ hp
      simp only [mem_sigma, mem_polymersThrough, mem_filter, mem_powerset] at hp
      obtain ⟨⟨hCU, hCe, hCx⟩, hFU, hFe⟩ := hp
      have hd : Disjoint C F := disjoint_left.2 fun e heC heF =>
        (mem_sdiff.1 (mem_inside.1 (hFU heF)).1).2 (fst_mem_support heC)
      simp only [mem_filter, mem_powerset, not_not]
      refine ⟨⟨union_subset hCU fun e he => ?_, isEven_union hd hCe hFe⟩,
        support_mono subset_union_left hCx.1⟩
      have := mem_inside.1 (hFU he)
      exact mem_inside.2 ⟨(mem_sdiff.1 this.1).1, (mem_sdiff.1 this.2).1⟩
    · intro F _
      exact union_sdiff_of_subset (comp_subset F x)
    · rintro ⟨C, F⟩ hp
      simp only [mem_sigma, mem_polymersThrough, mem_filter, mem_powerset] at hp
      obtain ⟨⟨_, _, hCx⟩, hFU, _⟩ := hp
      have hF : ∀ e ∈ F, H.fst e ∉ H.support C ∧ H.snd e ∉ H.support C := fun e he =>
        ⟨(mem_sdiff.1 (mem_inside.1 (hFU he)).1).2, (mem_sdiff.1 (mem_inside.1 (hFU he)).2).2⟩
      have hd : Disjoint C F := disjoint_left.2 fun e heC heF => (hF e heF).1 (fst_mem_support heC)
      simp only [comp_union_eq hCx hF, union_sdiff_cancel_left hd]
    · intro F hF
      simp only [mem_filter, mem_powerset, not_not] at hF
      rw [ncomp_eq_succ hF.2, ← prod_sdiff (comp_subset F x), pow_succ]
      ring

variable (H) in
/-- **Deletion identity at `z = 1`** for the even-subgraph sums:
`Z_{H[U]} = Z_{H[U] − x} + ∑_{C ∋ x} w(C) Z_{H[U] − V(C)}`. -/
theorem ZEven_eq_add_sum (x : V) (U : Finset V) :
    H.ZEven U = H.ZEven (U.erase x) +
      ∑ C ∈ H.polymersThrough x U, (∏ e ∈ C, H.t e) * H.ZEven (U \ H.support C) := by
  have h := H.ZPoly_eq_add_sum 1 x U
  simp only [ZPoly_one, one_mul] at h
  exact h

/-- **Subcubic case: the polymers are cycles.** If every vertex of `H` has degree at most `3`,
then each polymer `C` through `x` has `C`-degree `2` at every vertex of `V(C)` and `0` elsewhere;
together with connectedness (`IsConnAt`), `C` is a cycle. -/
theorem polymersThrough_degIn (hdeg : ∀ v, H.degree v ≤ 3) {x : V} {U : Finset V}
    {C : Finset E} (hC : C ∈ H.polymersThrough x U) (v : V) :
    H.degIn C v = if v ∈ H.support C then 2 else 0 := by
  have hCe := (mem_polymersThrough.1 hC).2.1
  rcases H.degIn_eq_zero_or_two hdeg hCe v with h | h
  · rw [if_neg (fun hv => mem_support_iff_degIn_ne_zero.1 hv h), h]
  · rw [if_pos (mem_support_iff_degIn_ne_zero.2 (by omega)), h]

end Polymers

/-! ### Induced residuals: `ZEven U` is the Ising partition function of `H[U]` -/

section Induce

variable [DecidableEq V] [Fintype E]

variable (H) in
/-- The induced sub-multigraph `H[U]`: vertex type `U`, and edge type the edges of `H` with both
endpoints in `U`, with the same parameters. -/
def induce (U : Finset V) : WeightedMultigraph U (H.inside U) where
  fst e := ⟨H.fst e.1, (mem_inside.1 e.2).1⟩
  snd e := ⟨H.snd e.1, (mem_inside.1 e.2).2⟩
  t e := H.t e.1

lemma degIn_induce (U : Finset V) (F : Finset (H.inside U)) (u : U) :
    (H.induce U).degIn F u = H.degIn (F.map (Function.Embedding.subtype _)) u.1 := by
  simp only [degIn_eq_sum, sum_map]
  refine sum_congr rfl fun e _ => ?_
  simp only [induce, Subtype.ext_iff, Function.Embedding.subtype_apply]
  congr 1

lemma degIn_map_of_notMem (U : Finset V) (F : Finset (H.inside U)) {v : V} (hv : v ∉ U) :
    H.degIn (F.map (Function.Embedding.subtype _)) v = 0 := by
  rw [degIn_eq_sum, sum_map]
  refine sum_eq_zero fun e _ => ?_
  have h1 : H.fst e.1 ≠ v := fun h => hv (h ▸ (mem_inside.1 e.2).1)
  have h2 : H.snd e.1 ≠ v := fun h => hv (h ▸ (mem_inside.1 e.2).2)
  simp [h1, h2]

lemma isEven_induce_iff (U : Finset V) (F : Finset (H.inside U)) :
    (H.induce U).IsEven F ↔ H.IsEven (F.map (Function.Embedding.subtype _)) := by
  constructor
  · intro h v
    by_cases hv : v ∈ U
    · have := h ⟨v, hv⟩
      rwa [degIn_induce] at this
    · rw [degIn_map_of_notMem U F hv]
      exact ⟨0, rfl⟩
  · intro h u
    rw [degIn_induce]
    exact h u.1

variable [Fintype V]

/-- `ZEven U` is the normalized Ising partition function of the induced residual `H[U]`. -/
theorem Z_induce (U : Finset V) : (H.induce U).Z = H.ZEven U := by
  classical
  rw [Z_eq_sum_isEven, ZEven]
  refine sum_nbij' (fun F => F.map (Function.Embedding.subtype _))
    (fun F => F.subtype (· ∈ H.inside U)) ?_ ?_ ?_ ?_ ?_
  · intro F hF
    simp only [mem_filter, mem_univ, true_and] at hF
    simp only [mem_filter, mem_powerset]
    refine ⟨fun e he => ?_, (isEven_induce_iff U F).1 hF⟩
    obtain ⟨e', _, rfl⟩ := mem_map.1 he
    exact e'.2
  · intro F hF
    simp only [mem_filter, mem_powerset] at hF
    simp only [mem_filter, mem_univ, true_and]
    rw [isEven_induce_iff, subtype_map_of_mem fun e he => hF.1 he]
    exact hF.2
  · intro F _
    ext e
    simp [mem_subtype, mem_map]
  · intro F hF
    exact subtype_map_of_mem fun e he => (mem_powerset.1 (mem_filter.1 hF).1) he
  · intro F _
    rw [prod_map]
    rfl

variable (H) in
/-- **Deletion identity (1), Ising form.** For the induced residuals of `H`,
`Z_I(H[U]) = Z_I(H[U − x]) + ∑_{C ∋ x} w(C) Z_I(H[U − V(C)])`, the sum over the nonempty connected
even subgraphs `C` of `H[U]` through `x`. -/
theorem Z_induce_eq_add_sum (x : V) (U : Finset V) :
    (H.induce U).Z = (H.induce (U.erase x)).Z +
      ∑ C ∈ H.polymersThrough x U, (∏ e ∈ C, H.t e) * (H.induce (U \ H.support C)).Z := by
  simp only [Z_induce]
  exact H.ZEven_eq_add_sum x U

end Induce

end WeightedMultigraph

end CriticalCounting.Ising
