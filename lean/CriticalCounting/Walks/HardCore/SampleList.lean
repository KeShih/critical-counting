import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.List.Dedup

/-!
# Walks/HardCore/SampleList: grouping keyed lists (generic list utilities for the sample)

Paper: *Critical Ising and hard-core counting by compressing walks* (December 2026), §3.1,
"Computing the sample":

> Process prefixes from left to right, keeping lists conditional on their current dart in the
> nominal chain. … To advance, mix lists by the corresponding reverse transition probabilities
> and append the new dart.

The sample keeps one list per current dart.  After appending a slot to every prefix, the new
items are regrouped by their new dart.  This file provides the (computable) grouping operation
`groupK` and the facts used about it:

* `sum_groupK`: summing a function over the groups is summing it over the original keyed list;
* `mem_groupK`: an item in the group of key `a` came from an original item with key `a`;
* `nodup_keys_groupK`: the keys of the groups are distinct;
* `sum_length_groupK`: the group lengths add up to the original length.

## Deviations

None (this is bookkeeping not described in the paper).
-/

namespace CriticalCounting.Walks.HardCore.Sample

open Finset

variable {α β : Type*} [DecidableEq α]

/-- Group a keyed list by key (keys in order of first occurrence, items in original order). -/
def groupK (l : List (α × β)) : List (α × List β) :=
  (l.map Prod.fst).dedup.map fun a => (a, (l.filter fun p => p.1 = a).map Prod.snd)

lemma sum_filter_keys {M : Type*} [AddCommMonoid M] (K : List α) (hK : K.Nodup) :
    ∀ (l : List (α × β)), (∀ p ∈ l, p.1 ∈ K) → ∀ (g : α × β → M),
      (K.map fun a => ((l.filter fun p => p.1 = a).map g).sum).sum = (l.map g).sum
  | [], _, g => by simp
  | q :: l, hl, g => by
    have ih := sum_filter_keys K hK l (fun p hp => hl p (List.mem_cons_of_mem _ hp)) g
    have e : ∀ a, (((q :: l).filter fun p => p.1 = a).map g).sum
        = (if q.1 = a then g q else 0) + ((l.filter fun p => p.1 = a).map g).sum := by
      intro a
      by_cases h : q.1 = a <;> simp [h]
    simp only [e, List.sum_map_add]
    rw [ih, List.map_cons, List.sum_cons]
    congr 1
    rw [← List.sum_toFinset _ hK, Finset.sum_ite_eq]
    simp [hl q (by simp)]

/-- Summing over the groups is summing over the keyed list. -/
theorem sum_groupK {M : Type*} [AddCommMonoid M] (l : List (α × β)) (f : α → β → M) :
    ((groupK l).map fun aL => (aL.2.map (f aL.1)).sum).sum = (l.map fun p => f p.1 p.2).sum := by
  unfold groupK
  rw [List.map_map]
  rw [← sum_filter_keys (l.map Prod.fst).dedup (List.nodup_dedup _) l
    (fun p hp => List.mem_dedup.mpr (List.mem_map_of_mem hp)) (fun p => f p.1 p.2)]
  congr 1
  refine List.map_congr_left fun a _ => ?_
  simp only [Function.comp, List.map_map]
  congr 1
  refine List.map_congr_left fun p hp => ?_
  simp only [List.mem_filter, decide_eq_true_eq] at hp
  simp [hp.2]

lemma mem_groupK {l : List (α × β)} {aL : α × List β} (h : aL ∈ groupK l) :
    ∀ y ∈ aL.2, (aL.1, y) ∈ l := by
  unfold groupK at h
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp h
  intro y hy
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy
  simp only [List.mem_filter, decide_eq_true_eq] at hp
  rw [← hp.2]
  exact hp.1

lemma keys_groupK (l : List (α × β)) : (groupK l).map Prod.fst = (l.map Prod.fst).dedup := by
  simp [groupK, List.map_map, Function.comp_def]

lemma nodup_keys_groupK (l : List (α × β)) : ((groupK l).map Prod.fst).Nodup := by
  rw [keys_groupK]; exact List.nodup_dedup _

lemma sum_length_groupK (l : List (α × β)) :
    ((groupK l).map fun aL => aL.2.length).sum = l.length := by
  have := sum_groupK (M := ℕ) l (fun _ _ => 1)
  simpa using this

lemma length_mem_groupK_le {l : List (α × β)} {aL : α × List β} (h : aL ∈ groupK l) :
    aL.2.length ≤ l.length := by
  unfold groupK at h
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp h
  simpa using List.length_filter_le _ l

lemma length_groupK_le_of_keys {l : List (α × β)} (K : Finset α) (hK : ∀ p ∈ l, p.1 ∈ K) :
    (groupK l).length ≤ K.card := by
  have h1 : (groupK l).length = (l.map Prod.fst).dedup.length := by simp [groupK]
  rw [h1, ← List.toFinset_card_of_nodup (List.nodup_dedup _)]
  apply Finset.card_le_card
  intro a ha
  simp only [List.mem_toFinset, List.mem_dedup, List.mem_map] at ha
  obtain ⟨p, hp, rfl⟩ := ha
  exact hK p hp

end CriticalCounting.Walks.HardCore.Sample
