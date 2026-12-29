import CriticalCounting.Walks.Ising.RatioBound

/-!
# Walks/Ising/RatioPorts: computable port maps from the raw input, and the insertion chain

Paper: *Critical Ising and hard-core counting by compressing walks* (December 2026), §2
(`paper/critical-counting-walks.tex`, lines ~88–90):

> Insert one edge `e = uv` at a time, starting with the empty edge set. The ratio for the new
> edge is `1 + t_e E_before[σ_u σ_v] ∈ [1−1/d, 1+1/d]`. To isolate it, replace each vertex by a
> path of `Δ` ports, attaching its incident edges to distinct ports. Put `e` at an end port `x`
> of `u`.

The insertion results of `RatioFront.lean`, `RatioQ.lean`, `RatioBound.lean` take port maps
`pf ps` with distinct ports for distinct edge-ends as a hypothesis.  This file constructs such
port maps from the raw input (a rational multigraph with edges `Fin m`), computably: the port of
an edge-end is the number of **earlier** edge-ends at the same vertex ("attaching its incident
edges to distinct ports").  The ends are ordered `inl 0, …, inl (m−1), inr 0, …, inr (m−1)`.

## Definitions (all computable)

* `QMultigraph.endOwner`, `endSlot`: the vertex of an edge-end and its rank among the ends there.
* `QMultigraph.Fits G Δ`: every rank is `< Δ` (decidable; equivalent to maximum degree `≤ Δ`).
* `slotPf G ok`, `slotPs G ok : Fin m → Fin Δ` for `ok : G.Fits Δ`.
* `rawNet G ok k := insNetQ G (slotPf G ok) (slotPs G ok) k`: the rational turn network of the
  `k`-th insertion, with edge `k` moved to port `0` of its first endpoint (`RatioFront.lean`).

## Main results

* `slot_injective`: the slot ports are distinct for distinct edge-ends.
* `fits_iff_degree_le`: `G.Fits Δ ↔ ∀ v, degree v ≤ Δ` (a loop counts twice).
* **`Z_eq_prod_rawNet`** (the insertion chain from the raw input): for `3 ≤ Δ`, maximum degree
  at most `Δ` and `|t_e| ≤ 1/(Δ−1)`, `Z_I(G) = ∏_{k<m} ratio_k`, where `ratio_k` is the ratio
  (2.5) of the cast of `rawNet G ok k`, every `ratio_k` lies in `[1 − 1/d, 1 + 1/d]` and
  `|ratio_k − 1| ≤ |t_k|`, and every `rawNet G ok k` is `Valid (Δ − 1)` after the cast.

## Deviations

* The paper does not fix a port assignment; this is one computable choice.  Every insertion then
  moves its edge to port `0` of its first endpoint by one transposition (`RatioFront.lean`).
-/

set_option linter.unusedSectionVars false

open Finset

namespace CriticalCounting.Walks.Ising

open CriticalCounting.Ising CriticalCounting.Ising.Proposal WeightedMultigraph

namespace QMultigraph

variable {V : Type*} [DecidableEq V] {m : ℕ} (G : QMultigraph V (Fin m))

/-- The vertex carrying an edge-end (`inl e`: first end, `inr e`: second end). -/
def endOwner : Fin m ⊕ Fin m → V := Sum.elim G.fst G.snd

/-- The linear order of the edge-ends: `inl 0, …, inl (m−1), inr 0, …, inr (m−1)`. -/
def endCode : Fin m ⊕ Fin m → Fin (m + m) := finSumFinEquiv

lemma endCode_injective : Function.Injective (endCode (m := m)) := finSumFinEquiv.injective

/-- The rank of an edge-end among the edge-ends at the same vertex. -/
def endSlot (s : Fin m ⊕ Fin m) : ℕ :=
  #(univ.filter fun s' => G.endOwner s' = G.endOwner s ∧ endCode s' < endCode s)

/-- Every rank is below `Δ`. -/
def Fits (Δ : ℕ) : Prop := ∀ s, G.endSlot s < Δ

instance (Δ : ℕ) : Decidable (G.Fits Δ) :=
  inferInstanceAs (Decidable (∀ s, G.endSlot s < Δ))

/-- The slot port of an edge-end. -/
def slotPort {Δ : ℕ} (ok : G.Fits Δ) (s : Fin m ⊕ Fin m) : Fin Δ := ⟨G.endSlot s, ok s⟩

/-- The slot port of the first end of each edge. -/
def slotPf {Δ : ℕ} (ok : G.Fits Δ) (e : Fin m) : Fin Δ := G.slotPort ok (Sum.inl e)

/-- The slot port of the second end of each edge. -/
def slotPs {Δ : ℕ} (ok : G.Fits Δ) (e : Fin m) : Fin Δ := G.slotPort ok (Sum.inr e)

lemma endSlot_lt {s s' : Fin m ⊕ Fin m} (h : G.endOwner s = G.endOwner s')
    (hlt : endCode s < endCode s') : G.endSlot s < G.endSlot s' := by
  apply card_lt_card
  refine ⟨fun a ha => ?_, fun hsub => ?_⟩
  · obtain ⟨-, ha1, ha2⟩ := mem_filter.1 ha
    exact mem_filter.2 ⟨mem_univ _, ha1.trans h, ha2.trans hlt⟩
  · have hs : s ∈ univ.filter fun s'' => G.endOwner s'' = G.endOwner s' ∧ endCode s'' < endCode s' :=
      mem_filter.2 ⟨mem_univ _, h, hlt⟩
    exact lt_irrefl _ (mem_filter.1 (hsub hs)).2.2

lemma eq_of_endSlot_eq {s s' : Fin m ⊕ Fin m} (h : G.endOwner s = G.endOwner s')
    (hs : G.endSlot s = G.endSlot s') : s = s' := by
  rcases lt_trichotomy (endCode s) (endCode s') with hlt | he | hgt
  · exact absurd hs (G.endSlot_lt h hlt).ne
  · exact endCode_injective he
  · exact absurd hs.symm (G.endSlot_lt h.symm hgt).ne

lemma toReal_endPort_slot {Δ : ℕ} (ok : G.Fits Δ) (s : Fin m ⊕ Fin m) :
    G.toReal.endPort (G.slotPf ok) (G.slotPs ok) s = (G.endOwner s, G.slotPort ok s) := by
  cases s <;> rfl

/-- **The slot ports are distinct for distinct edge-ends.** -/
theorem slot_injective {Δ : ℕ} (ok : G.Fits Δ) :
    Function.Injective (G.toReal.endPort (G.slotPf ok) (G.slotPs ok)) := by
  intro s s' h
  rw [toReal_endPort_slot, toReal_endPort_slot, Prod.mk.injEq] at h
  exact G.eq_of_endSlot_eq h.1 (congrArg Fin.val h.2)

variable [Fintype V]

/-- The number of edge-ends at a vertex is its degree. -/
lemma card_ends_eq_degree (v : V) :
    #(univ.filter fun s : Fin m ⊕ Fin m => G.endOwner s = v) = G.toReal.degree v := by
  rw [degree_eq_sum, card_filter, Fintype.sum_sum_type, ← sum_add_distrib]
  rfl

lemma endSlot_lt_degree (s : Fin m ⊕ Fin m) : G.endSlot s < G.toReal.degree (G.endOwner s) := by
  rw [← card_ends_eq_degree]
  apply card_lt_card
  refine ⟨fun a ha => mem_filter.2 ⟨mem_univ _, (mem_filter.1 ha).2.1⟩, fun hsub => ?_⟩
  exact lt_irrefl _ (mem_filter.1 (hsub (mem_filter.2 ⟨mem_univ s, rfl⟩))).2.2

/-- **`Fits Δ` is maximum degree at most `Δ`.** -/
theorem fits_iff_degree_le {Δ : ℕ} : G.Fits Δ ↔ ∀ v, G.toReal.degree v ≤ Δ := by
  constructor
  · intro ok v
    rw [← card_ends_eq_degree]
    have hmaps : ∀ s ∈ univ.filter (fun s : Fin m ⊕ Fin m => G.endOwner s = v),
        G.endSlot s ∈ range Δ := fun s _ => mem_range.2 (ok s)
    have hinj : Set.InjOn G.endSlot
        (univ.filter (fun s : Fin m ⊕ Fin m => G.endOwner s = v) : Set (Fin m ⊕ Fin m)) := by
      intro s hs s' hs' h
      rw [coe_filter] at hs hs'
      exact G.eq_of_endSlot_eq (hs.2.trans hs'.2.symm) h
    exact (card_le_card_of_injOn _ hmaps hinj).trans (card_range Δ).le
  · intro h s
    exact (G.endSlot_lt_degree s).trans_le (h _)

end QMultigraph

/-! ### The insertion chain from the raw input -/

section Chain

variable {V : Type*} [DecidableEq V] {m Δ : ℕ}

/-- **The rational turn network of the `k`-th insertion, from the raw input**: slot ports, edge
`k` moved to port `0` of its first endpoint, parameters of the edges `> k` set to `0`. -/
def rawNet (G : QMultigraph V (Fin m)) (ok : G.Fits Δ) (k : Fin m) :
    TurnNet (V × Fin Δ) (XDart V (Fin m) Δ) ℚ :=
  insNetQ G (G.slotPf ok) (G.slotPs ok) k

variable [Fintype V] (G : QMultigraph V (Fin m)) (ok : G.Fits Δ) (hΔ : 3 ≤ Δ)
  (ht : ∀ e, |G.t e| ≤ 1 / ((Δ - 1 : ℕ) : ℚ))

include hΔ ht

/-- **The insertion chain (§2, first paragraph, with Lemma 2.1).** From the raw input with
maximum degree at most `Δ` (`ok`), `3 ≤ Δ` and `|t_e| ≤ 1/(Δ−1)`:
`Z_I(G) = ∏_{k<m} ratio_k`, each `ratio_k` (the ratio (2.5) of the cast of `rawNet G ok k` at
`x = (fst k, 0)`, `c₀ = (inr k, false)`, `b₀ = (inl (fst k, 0), true)`) lies in
`[1 − 1/d, 1 + 1/d]`, and every cast network is `Valid (Δ − 1)`. -/
theorem Z_eq_prod_rawNet :
    G.toReal.Z = ∏ k : Fin m, ((rawNet G ok k).map (fun q : ℚ => (q : ℝ))).ratio
        (insPort G (by omega) k) (insArr k) (insDep G (by omega) k) ∧
    (∀ k : Fin m,
      1 - 1 / dR Δ ≤ ((rawNet G ok k).map (fun q : ℚ => (q : ℝ))).ratio
          (insPort G (by omega) k) (insArr k) (insDep G (by omega) k) ∧
        ((rawNet G ok k).map (fun q : ℚ => (q : ℝ))).ratio
          (insPort G (by omega) k) (insArr k) (insDep G (by omega) k) ≤ 1 + 1 / dR Δ) ∧
    (∀ k : Fin m, ((rawNet G ok k).map (fun q : ℚ => (q : ℝ))).Valid (Δ - 1)) :=
  ⟨Z_eq_prod_insNetQ G _ _ hΔ (G.slot_injective ok) ht,
    fun k => (insNetQ_ratio_mem G _ _ hΔ (G.slot_injective ok) ht k).2,
    fun k => insNetQ_valid G _ _ hΔ (G.slot_injective ok) ht k⟩

/-- The `k`-th ratio of the chain is `1 + t_k E_k[σ_u σ_v]` (correlation in the graph after the
insertions `0, …, k − 1`), and `|ratio_k − 1| ≤ |t_k|`. -/
theorem rawNet_ratio_eq (k : Fin m) :
    ((rawNet G ok k).map (fun q : ℚ => (q : ℝ))).ratio (insPort G (by omega) k) (insArr k)
        (insDep G (by omega) k) =
      1 + (G.t k : ℝ) * corrBefore (prefixGraph G.toReal (k + 1)) k ∧
    |((rawNet G ok k).map (fun q : ℚ => (q : ℝ))).ratio (insPort G (by omega) k) (insArr k)
        (insDep G (by omega) k) - 1| ≤ |(G.t k : ℝ)| :=
  ⟨insNetQ_ratio_eq G _ _ hΔ (G.slot_injective ok) ht k,
    (insNetQ_ratio_mem G _ _ hΔ (G.slot_injective ok) ht k).1⟩

end Chain

end CriticalCounting.Walks.Ising
