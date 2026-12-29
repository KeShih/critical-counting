import CriticalCounting.Ising.Tail.Stack
import Mathlib.Dynamics.PeriodicPts.Defs

/-!
# Oriented traversal of the cycles of a subcubic residual

Section 1.2 of *Critical Ising and Hard-Core Counting: compact self-contained proof* states:

> For residual `H` of the expanded graph, place a fugacity `z` on each nonempty connected even
> subgraph. These are simple cycles, since the residual is subcubic. ... A child omits its
> parent's predecessor, so it must use the other two local edges. Orient it to depart first along
> the parent successor ...

The tree expansion is indexed by polymers (nonempty connected even edge sets); the splice encoding
needs each of them as an oriented closed walk of darts starting with a prescribed dart.  This file
constructs that walk for every loopless multigraph of maximum degree `≤ 3` and proves the
properties used by the encoding.

## Construction

* `nextD C f`: from the dart `f` entering `u`, leave `u` along the *other* edge of `C` at `u`.
* `cycD C d = [d, nextD C d, …, (nextD C)^[|C| − 1] d]`.
* `orientT d C = cycD C d` when the edge of `d` lies in `C` (otherwise the traversal from some dart
  of `C` leaving `tail d`), and `rootT x C` the traversal from some dart of `C` leaving `x`.

## Main results (for `C` even and connected, all degrees `≤ 3`, no loops, `d.1 ∈ C`)

* `cycD_props`: `cycD C d = d :: ds` where
  - `DChain d ds`: consecutive darts are head-to-tail and use different edges;
  - `EndsAt d ds (tail d)`: the last dart of `cycD C d` enters `tail d`;
  - the edges of `cycD C d` are pairwise distinct and are exactly `C`;
  - the slots `dslots ds` (tails of `ds`) are pairwise distinct and are exactly `V(C) ∖ {tail d}`.
* `isDOrient_orientT`, `isRootOrient_rootT`: these orientations are admissible for the tree
  expansion of `CriticalCounting.Ising.Tail.Stack`.

The proof uses that `nextD C` is injective on the darts of `C` and that
`nextD C (rev (nextD C f)) = rev f`; hence the forward orbit of `d` never contains the reverse of
one of its darts, it closes up after `p ≤ |C|` steps, its edge set is closed at every visited
vertex and therefore (by connectivity) is all of `C`, so `p = |C|`; the handshake identity
`|V(C)| = |C|` then shows that the visited vertices are distinct.

## Deviations from the paper

"Simple cycle" is used through the polymer definition (connected, even, subcubic, loopless); the
orientation and its properties are constructed here rather than assumed.  No assumption excludes
parallel edges (two-edge cycles are allowed).
-/

noncomputable section

open Finset

namespace CriticalCounting.Ising

namespace WeightedMultigraph

open Proposal (dartTail dartHead rev)

variable {V E : Type*} (H : WeightedMultigraph V E)

/-! ### Darts -/

lemma dartTail_eq (f : E × Bool) : dartTail H f = if f.2 then H.fst f.1 else H.snd f.1 := by
  obtain ⟨e, _ | _⟩ := f <;> rfl

lemma dartHead_eq (f : E × Bool) : dartHead H f = if f.2 then H.snd f.1 else H.fst f.1 := by
  obtain ⟨e, _ | _⟩ := f <;> rfl

@[simp] lemma dartTail_rev (f : E × Bool) : dartTail H (rev f) = dartHead H f := by
  obtain ⟨e, _ | _⟩ := f <;> rfl

@[simp] lemma dartHead_rev (f : E × Bool) : dartHead H (rev f) = dartTail H f := by
  obtain ⟨e, _ | _⟩ := f <;> rfl

omit H in
@[simp] lemma rev_fst (f : E × Bool) : (rev f).1 = f.1 := rfl

omit H in
lemma rev_ne_self (f : E × Bool) : rev f ≠ f := by
  obtain ⟨e, _ | _⟩ := f <;> simp [rev]

omit H in
@[simp] lemma rev_rev (f : E × Bool) : rev (rev f) = f := by
  obtain ⟨e, _ | _⟩ := f <;> simp [rev]

omit H in
/-- Two darts along the same edge are equal or reverse. -/
lemma eq_or_eq_rev_of_fst_eq {f g : E × Bool} (h : f.1 = g.1) : g = f ∨ g = rev f := by
  obtain ⟨e, a⟩ := f
  obtain ⟨e', b⟩ := g
  simp only at h
  subst h
  cases a <;> cases b <;> simp [rev]

/-- The ends of the edge of a dart are its tail and its head. -/
lemma fst_snd_of_dart (f : E × Bool) :
    (H.fst f.1 = dartTail H f ∧ H.snd f.1 = dartHead H f) ∨
      (H.fst f.1 = dartHead H f ∧ H.snd f.1 = dartTail H f) := by
  obtain ⟨e, _ | _⟩ := f
  · exact Or.inr ⟨rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩

lemma tail_ne_head (hloop : H.IsLoopless) (f : E × Bool) : dartTail H f ≠ dartHead H f := by
  obtain ⟨e, _ | _⟩ := f
  · exact (hloop e).symm
  · exact hloop e

/-- Darts along the same edge with the same tail are equal (no loops). -/
lemma eq_of_fst_eq_of_tail_eq (hloop : H.IsLoopless) {f g : E × Bool} (h1 : f.1 = g.1)
    (h2 : dartTail H f = dartTail H g) : f = g := by
  rcases eq_or_eq_rev_of_fst_eq h1 with h | h
  · exact h.symm
  · rw [h, dartTail_rev] at h2
    exact absurd h2 (H.tail_ne_head hloop f)

/-- Darts along the same edge with the same head are equal (no loops). -/
lemma eq_of_fst_eq_of_head_eq (hloop : H.IsLoopless) {f g : E × Bool} (h1 : f.1 = g.1)
    (h2 : dartHead H f = dartHead H g) : f = g := by
  rcases eq_or_eq_rev_of_fst_eq h1 with h | h
  · exact h.symm
  · rw [h, dartHead_rev] at h2
    exact absurd h2.symm (H.tail_ne_head hloop f)

/-- `e` is incident to `v`. -/
def Inc (v : V) (e : E) : Prop := H.fst e = v ∨ H.snd e = v

lemma inc_tail (f : E × Bool) : H.Inc (dartTail H f) f.1 := by
  obtain ⟨e, _ | _⟩ := f
  · exact Or.inr rfl
  · exact Or.inl rfl

lemma inc_head (f : E × Bool) : H.Inc (dartHead H f) f.1 := by
  obtain ⟨e, _ | _⟩ := f
  · exact Or.inl rfl
  · exact Or.inr rfl

variable [DecidableEq V]

instance (v : V) : DecidablePred (H.Inc v) := fun _ => instDecidableOr

/-- The dart along `e` leaving `v`. -/
def outDart (v : V) (e : E) : E × Bool := (e, decide (H.fst e = v))

@[simp] lemma outDart_fst (v : V) (e : E) : (H.outDart v e).1 = e := rfl

lemma tail_outDart {v : V} {e : E} (h : H.Inc v e) : dartTail H (H.outDart v e) = v := by
  unfold outDart
  by_cases hv : H.fst e = v
  · simp [hv, dartTail]
  · simp only [hv, decide_false]
    exact h.resolve_left hv

/-! ### The other edge at a vertex of a cycle -/

section Cycle

variable [Fintype E] [DecidableEq E] {H}

omit [Fintype E] [DecidableEq E] in
lemma mem_support_of_inc {C : Finset E} {v : V} {e : E} (he : e ∈ C) (hv : H.Inc v e) :
    v ∈ H.support C :=
  mem_support.2 ⟨e, he, hv⟩

/-- In a loopless multigraph with degrees `≤ 3`, an even edge set has exactly two edges at each of
its vertices. -/
lemma card_filter_inc (hdeg : ∀ v, H.degree v ≤ 3) (hloop : H.IsLoopless) {C : Finset E}
    (hC : H.IsEven C) {v : V} (hv : v ∈ H.support C) : #(C.filter (H.Inc v)) = 2 := by
  have h2 : H.degIn C v = 2 := by
    rcases H.degIn_eq_zero_or_two hdeg hC v with h | h
    · exact absurd h (mem_support_iff_degIn_ne_zero.1 hv)
    · exact h
  rw [← h2, degIn, ← card_union_of_disjoint]
  · congr 1
    ext e
    rw [mem_filter, mem_union, mem_filter, mem_filter]
    exact and_or_left
  · refine disjoint_left.2 fun e h1 h2 => ?_
    rw [mem_filter] at h1 h2
    exact hloop e (h1.2.trans h2.2.symm)

/-- The other edge of an even edge set at a vertex of one of its edges. -/
lemma exists_other (hdeg : ∀ v, H.degree v ≤ 3) (hloop : H.IsLoopless) {C : Finset E}
    (hC : H.IsEven C) {v : V} {e : E} (he : e ∈ C) (hv : H.Inc v e) :
    ∃ e' ∈ C, e' ≠ e ∧ H.Inc v e' ∧ ∀ e'' ∈ C, H.Inc v e'' → e'' = e ∨ e'' = e' := by
  obtain ⟨a, b, hab, hS⟩ := card_eq_two.1 (card_filter_inc hdeg hloop hC (mem_support_of_inc he hv))
  have hmem : ∀ e'' ∈ C, H.Inc v e'' → e'' = a ∨ e'' = b := fun e'' h1 h2 => by
    have : e'' ∈ C.filter (H.Inc v) := mem_filter.2 ⟨h1, h2⟩
    rw [hS] at this
    simpa using this
  have ha : a ∈ C ∧ H.Inc v a := mem_filter.1 (hS ▸ mem_insert_self a {b})
  have hb : b ∈ C ∧ H.Inc v b := mem_filter.1 (hS ▸ mem_insert_of_mem (mem_singleton_self b))
  rcases hmem e he hv with rfl | rfl
  · exact ⟨b, hb.1, hab.symm, hb.2, hmem⟩
  · exact ⟨a, ha.1, hab, ha.2, fun e'' h1 h2 => (hmem e'' h1 h2).symm⟩

variable (H)

open Classical in
/-- From the dart `f` entering `u`, leave `u` along the other edge of `C` at `u`. -/
def nextD (C : Finset E) (f : E × Bool) : E × Bool :=
  if h : ∃ e ∈ C, e ≠ f.1 ∧ H.Inc (dartHead H f) e then H.outDart (dartHead H f) h.choose else f

variable {H}

/-- Specification of `nextD`. -/
lemma nextD_spec (hdeg : ∀ v, H.degree v ≤ 3) (hloop : H.IsLoopless) {C : Finset E}
    (hC : H.IsEven C) {f : E × Bool} (hf : f.1 ∈ C) :
    (H.nextD C f).1 ∈ C ∧ (H.nextD C f).1 ≠ f.1 ∧ dartTail H (H.nextD C f) = dartHead H f ∧
      ∀ e'' ∈ C, H.Inc (dartHead H f) e'' → e'' = f.1 ∨ e'' = (H.nextD C f).1 := by
  obtain ⟨e', he', hne, hinc, huniq⟩ := exists_other hdeg hloop hC hf (H.inc_head f)
  have hex : ∃ e ∈ C, e ≠ f.1 ∧ H.Inc (dartHead H f) e := ⟨e', he', hne, hinc⟩
  have hdef : H.nextD C f = H.outDart (dartHead H f) hex.choose := by
    unfold nextD
    rw [dif_pos hex]
  obtain ⟨hc1, hc2, hc3⟩ := hex.choose_spec
  have hce : hex.choose = e' := (huniq _ hc1 hc3).resolve_left hc2
  rw [hdef, outDart_fst, hce]
  refine ⟨he', hne, ?_, huniq⟩
  rw [← hce]
  exact H.tail_outDart hc3

lemma nextD_injective (hdeg : ∀ v, H.degree v ≤ 3) (hloop : H.IsLoopless) {C : Finset E}
    (hC : H.IsEven C) {f g : E × Bool} (hf : f.1 ∈ C) (hg : g.1 ∈ C)
    (h : H.nextD C f = H.nextD C g) : f = g := by
  obtain ⟨_, _, hft, hfu⟩ := nextD_spec hdeg hloop hC hf
  obtain ⟨_, hgn, hgt, _⟩ := nextD_spec hdeg hloop hC hg
  have hhead : dartHead H f = dartHead H g := by rw [← hft, ← hgt, h]
  have hfg : g.1 = f.1 := by
    rcases hfu g.1 hg (hhead ▸ H.inc_head g) with h' | h'
    · exact h'
    · rw [h] at h'; exact absurd h' hgn.symm
  exact H.eq_of_fst_eq_of_head_eq hloop hfg.symm hhead

/-- Reversal conjugates `nextD` to its inverse: `nextD (rev (nextD f)) = rev f`. -/
lemma nextD_rev_nextD (hdeg : ∀ v, H.degree v ≤ 3) (hloop : H.IsLoopless) {C : Finset E}
    (hC : H.IsEven C) {f : E × Bool} (hf : f.1 ∈ C) :
    H.nextD C (rev (H.nextD C f)) = rev f := by
  obtain ⟨hn1, _, hnt, hfu⟩ := nextD_spec hdeg hloop hC hf
  have hr1 : (rev (H.nextD C f)).1 ∈ C := hn1
  obtain ⟨hm1, hmn, hmt, _⟩ := nextD_spec hdeg hloop hC hr1
  rw [dartHead_rev, hnt] at hmt
  have hm : (H.nextD C (rev (H.nextD C f))).1 = f.1 := by
    rcases hfu _ hm1 (hmt ▸ H.inc_tail _) with h | h
    · exact h
    · exact absurd h hmn
  refine H.eq_of_fst_eq_of_tail_eq hloop hm ?_
  rw [hmt, dartTail_rev]

/-! ### The forward orbit of a dart -/

section Orbit

variable (hdeg : ∀ v, H.degree v ≤ 3) (hloop : H.IsLoopless) {C : Finset E} (hC : H.IsEven C)
  {d : E × Bool} (hd : d.1 ∈ C)
include hdeg hloop hC hd

lemma iter_mem (i : ℕ) : ((H.nextD C)^[i] d).1 ∈ C := by
  induction i with
  | zero => exact hd
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact (nextD_spec hdeg hloop hC ih).1

lemma iter_tail (i : ℕ) :
    dartTail H ((H.nextD C)^[i + 1] d) = dartHead H ((H.nextD C)^[i] d) := by
  rw [Function.iterate_succ_apply']
  exact (nextD_spec hdeg hloop hC (iter_mem hdeg hloop hC hd i)).2.2.1

lemma iter_fst_ne (i : ℕ) : ((H.nextD C)^[i + 1] d).1 ≠ ((H.nextD C)^[i] d).1 := by
  rw [Function.iterate_succ_apply']
  exact (nextD_spec hdeg hloop hC (iter_mem hdeg hloop hC hd i)).2.1

/-- **No reversal in the forward orbit.** -/
lemma iter_ne_rev : ∀ i j, (H.nextD C)^[j] d ≠ rev ((H.nextD C)^[i] d) := by
  have key : ∀ n i j, j = i + n → (H.nextD C)^[j] d ≠ rev ((H.nextD C)^[i] d) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro i j hj h
      rcases n with _ | _ | n
      · subst hj
        exact rev_ne_self _ h.symm
      · subst hj
        have := iter_fst_ne hdeg hloop hC hd i
        rw [h, rev_fst] at this
        exact this rfl
      · -- step inwards: `(nextD)^[j - 1] d = rev ((nextD)^[i + 1] d)`
        have h1 : (H.nextD C)^[i + 1 + n] d = rev ((H.nextD C)^[i + 1] d) := by
          have hmem1 := iter_mem hdeg hloop hC hd (i + 1 + n)
          have hmem2 : (rev ((H.nextD C)^[i + 1] d)).1 ∈ C := iter_mem hdeg hloop hC hd (i + 1)
          refine nextD_injective hdeg hloop hC hmem1 hmem2 ?_
          rw [← Function.iterate_succ_apply' (H.nextD C), Function.iterate_succ_apply' (H.nextD C) i,
            nextD_rev_nextD hdeg hloop hC (iter_mem hdeg hloop hC hd i), ← h, hj]
          congr 1
          omega
        exact ih n (by omega) (i + 1) (i + 1 + n) rfl h1
  intro i j h
  rcases le_total i j with hij | hij
  · exact key (j - i) i j (by omega) h
  · have h' : (H.nextD C)^[i] d = rev ((H.nextD C)^[j] d) := by rw [h, rev_rev]
    exact key (i - j) j i (by omega) h'

lemma iter_eq_of_fst_eq {i j : ℕ} (h : ((H.nextD C)^[i] d).1 = ((H.nextD C)^[j] d).1) :
    (H.nextD C)^[i] d = (H.nextD C)^[j] d := by
  rcases eq_or_eq_rev_of_fst_eq h with h' | h'
  · exact h'.symm
  · exact absurd h' (iter_ne_rev hdeg hloop hC hd i j)

lemma iter_cancel : ∀ i m, (H.nextD C)^[i + m] d = (H.nextD C)^[i] d → (H.nextD C)^[m] d = d := by
  intro i
  induction i with
  | zero => intro m h; simpa using h
  | succ i ih =>
    intro m h
    refine ih m (nextD_injective hdeg hloop hC (iter_mem hdeg hloop hC hd (i + m))
      (iter_mem hdeg hloop hC hd i) ?_)
    rw [← Function.iterate_succ_apply' (H.nextD C), ← Function.iterate_succ_apply' (H.nextD C)]
    rw [show i + 1 + m = (i + m).succ by omega] at h
    exact h

/-- **Closedness.** If the orbit of `d` closes after `p > 0` steps, its edges are all of `C`, so
`|C| ≤ p`. -/
lemma card_le_period (hconn : H.IsConnAt C (dartTail H d)) {p : ℕ} (hp : 0 < p)
    (hper : (H.nextD C)^[p] d = d) : #C ≤ p := by
  have hpp : Function.IsPeriodicPt (H.nextD C) p d := hper
  -- every endpoint of an orbit edge is the head of an orbit dart
  have htail : ∀ i, ∃ i', dartTail H ((H.nextD C)^[i] d) = dartHead H ((H.nextD C)^[i'] d) := by
    intro i
    rcases i with _ | i
    · refine ⟨p - 1, ?_⟩
      have := iter_tail hdeg hloop hC hd (p - 1)
      rw [show p - 1 + 1 = p by omega, hper] at this
      simpa using this
    · exact ⟨i, iter_tail hdeg hloop hC hd i⟩
  have hedges : ∀ i, ∀ e ∈ C, H.Inc (dartHead H ((H.nextD C)^[i] d)) e →
      e = ((H.nextD C)^[i] d).1 ∨ e = ((H.nextD C)^[i + 1] d).1 := by
    intro i e he hinc
    have := (nextD_spec hdeg hloop hC (iter_mem hdeg hloop hC hd i)).2.2.2 e he hinc
    rwa [← Function.iterate_succ_apply' (H.nextD C)] at this
  let HS : Set V := {v | ∃ i, v = dartHead H ((H.nextD C)^[i] d)}
  have hends : ∀ i v, (H.fst ((H.nextD C)^[i] d).1 = v ∨ H.snd ((H.nextD C)^[i] d).1 = v) →
      v ∈ HS := by
    intro i v hv
    have hv' : v = dartTail H ((H.nextD C)^[i] d) ∨ v = dartHead H ((H.nextD C)^[i] d) := by
      rcases H.fst_snd_of_dart ((H.nextD C)^[i] d) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        rcases hv with hv | hv
      · exact Or.inl (hv.symm.trans h1)
      · exact Or.inr (hv.symm.trans h2)
      · exact Or.inr (hv.symm.trans h1)
      · exact Or.inl (hv.symm.trans h2)
    rcases hv' with rfl | rfl
    · obtain ⟨i', hi'⟩ := htail i
      exact ⟨i', hi'⟩
    · exact ⟨i, rfl⟩
  have hreach : ∀ v, H.Reach C (dartTail H d) v → v ∈ HS := by
    intro v hv
    induction hv with
    | refl =>
      obtain ⟨i', hi'⟩ := htail 0
      exact ⟨i', by simpa using hi'⟩
    | tail _ hadj ih =>
      obtain ⟨i, rfl⟩ := ih
      obtain ⟨e, he, hends'⟩ := hadj
      have hinc : H.Inc (dartHead H ((H.nextD C)^[i] d)) e := by
        rcases hends' with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact Or.inl h1
        · exact Or.inr h2
      rcases hedges i e he hinc with rfl | rfl
      · rcases hends' with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact hends i _ (Or.inr h2)
        · exact hends i _ (Or.inl h1)
      · rcases hends' with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact hends (i + 1) _ (Or.inr h2)
        · exact hends (i + 1) _ (Or.inl h1)
  have hsub : C ⊆ (range p).image fun i => ((H.nextD C)^[i] d).1 := by
    intro e he
    obtain ⟨i, hi⟩ := hreach _ (hconn.2 e he)
    have hinc : H.Inc (dartHead H ((H.nextD C)^[i] d)) e := Or.inl hi
    rw [mem_image]
    rcases hedges i e he hinc with rfl | rfl
    · exact ⟨i % p, mem_range.2 (Nat.mod_lt _ hp), by rw [hpp.iterate_mod_apply]⟩
    · exact ⟨(i + 1) % p, mem_range.2 (Nat.mod_lt _ hp), by rw [hpp.iterate_mod_apply]⟩
  exact (card_le_card hsub).trans (card_image_le.trans (by simp))

/-- **The orbit closes after exactly `|C|` steps.** -/
lemma iter_card (hconn : H.IsConnAt C (dartTail H d)) : (H.nextD C)^[#C] d = d := by
  -- pigeonhole on the first `|C| + 1` darts
  obtain ⟨i, hi, j, hj, hij, heq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (s := range (#C + 1)) (t := C) (f := fun i => ((H.nextD C)^[i] d).1) (by simp)
    (fun i _ => iter_mem hdeg hloop hC hd i)
  have heq' := iter_eq_of_fst_eq hdeg hloop hC hd heq
  rw [mem_range] at hi hj
  -- a period `p ≤ |C|`
  obtain ⟨p, hp0, hpC, hper⟩ : ∃ p, 0 < p ∧ p ≤ #C ∧ (H.nextD C)^[p] d = d := by
    rcases lt_or_gt_of_ne hij with h | h
    · refine ⟨j - i, by omega, by omega, iter_cancel hdeg hloop hC hd i (j - i) ?_⟩
      rw [show i + (j - i) = j by omega]; exact heq'.symm
    · refine ⟨i - j, by omega, by omega, iter_cancel hdeg hloop hC hd j (i - j) ?_⟩
      rw [show j + (i - j) = i by omega]; exact heq'
  have := card_le_period hdeg hloop hC hd hconn hp0 hper
  rwa [show p = #C by omega] at hper

/-- The darts `(nextD)^[i] d`, `i < |C|`, use pairwise distinct edges. -/
lemma iter_fst_inj (hconn : H.IsConnAt C (dartTail H d)) {i j : ℕ} (hi : i < #C) (hj : j < #C)
    (h : ((H.nextD C)^[i] d).1 = ((H.nextD C)^[j] d).1) : i = j := by
  have heq := iter_eq_of_fst_eq hdeg hloop hC hd h
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have hper := iter_cancel hdeg hloop hC hd i (j - i) (by rw [show i + (j - i) = j by omega]; exact heq.symm)
    have := card_le_period hdeg hloop hC hd hconn (by omega) hper
    omega
  · have hper := iter_cancel hdeg hloop hC hd j (i - j) (by rw [show j + (i - j) = i by omega]; exact heq)
    have := card_le_period hdeg hloop hC hd hconn (by omega) hper
    omega

end Orbit

omit [DecidableEq E] in
/-- **Handshake for cycles.** An even edge set of a loopless multigraph with degrees `≤ 3` has as
many vertices as edges. -/
lemma card_support_eq (hdeg : ∀ v, H.degree v ≤ 3) {C : Finset E} (hC : H.IsEven C) :
    #(H.support C) = #C := by
  have hsum : ∑ v ∈ H.support C, H.degIn C v = 2 * #C := by
    simp only [degIn, sum_add_distrib]
    rw [← card_eq_sum_card_fiberwise (fun e he => fst_mem_support he),
      ← card_eq_sum_card_fiberwise (fun e he => snd_mem_support he)]
    ring
  have h2 : ∀ v ∈ H.support C, H.degIn C v = 2 := fun v hv => by
    rcases H.degIn_eq_zero_or_two hdeg hC v with h | h
    · exact absurd h (mem_support_iff_degIn_ne_zero.1 hv)
    · exact h
  rw [sum_congr rfl h2, sum_const, smul_eq_mul] at hsum
  omega

variable (H)

/-- The traversal of `C` starting with the dart `d`: `[d, nextD d, …, nextD^[|C|−1] d]`. -/
def cycD (C : Finset E) (d : E × Bool) : List (E × Bool) :=
  (List.range #C).map fun i => (H.nextD C)^[i] d

/-- Consecutive darts of a list are head-to-tail and use different edges, starting after the dart
`a`. -/
def DChain : E × Bool → List (E × Bool) → Prop
  | _, [] => True
  | a, f :: fs => dartTail H f = dartHead H a ∧ f.1 ≠ a.1 ∧ DChain f fs

/-- `EndsAt a ds z`: the last dart of `a :: ds` enters `z`. -/
def EndsAt : E × Bool → List (E × Bool) → V → Prop
  | a, [], z => dartHead H a = z
  | _, f :: fs, z => EndsAt f fs z

variable {H}

omit [Fintype E] in
lemma endsAt_iter (C : Finset E) (d : E × Bool) :
    ∀ m i, H.EndsAt ((H.nextD C)^[i] d)
      ((List.range m).map fun j => (H.nextD C)^[i + 1 + j] d)
      (dartHead H ((H.nextD C)^[i + m] d)) := by
  intro m
  induction m with
  | zero => intro i; rfl
  | succ m ih =>
    intro i
    have h1 : (List.range (m + 1)).map (fun j => (H.nextD C)^[i + 1 + j] d) =
        (H.nextD C)^[i + 1] d ::
          (List.range m).map (fun j => (H.nextD C)^[(i + 1) + 1 + j] d) := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      congr 1
      refine List.map_congr_left fun j _ => ?_
      simp only [Function.comp_apply]
      congr 1
      omega
    rw [h1, EndsAt, show i + (m + 1) = (i + 1) + m by omega]
    exact ih (i + 1)

lemma dchain_iter (hdeg : ∀ v, H.degree v ≤ 3) (hloop : H.IsLoopless) {C : Finset E}
    (hC : H.IsEven C) {d : E × Bool} (hd : d.1 ∈ C) :
    ∀ m i, H.DChain ((H.nextD C)^[i] d)
      ((List.range m).map fun j => (H.nextD C)^[i + 1 + j] d) := by
  intro m
  induction m with
  | zero => intro i; trivial
  | succ m ih =>
    intro i
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    refine ⟨?_, ?_, ?_⟩
    · simpa using iter_tail hdeg hloop hC hd i
    · simpa using iter_fst_ne hdeg hloop hC hd i
    · have := ih (i + 1)
      convert this using 2
      funext j
      simp only [Function.comp_apply]
      congr 1
      omega

/-- **Properties of the traversal.** For `C` even and connected at `tail d` with `d.1 ∈ C` (all
degrees `≤ 3`, no loops), `cycD C d = d :: ds` where `ds` is a nonempty head-to-tail chain after
`d` whose last dart enters `tail d`, the edges of `cycD C d` are distinct and exactly `C`, and the
slots of `ds` are distinct and exactly `V(C) ∖ {tail d}`. -/
theorem cycD_props (hdeg : ∀ v, H.degree v ≤ 3) (hloop : H.IsLoopless) {C : Finset E}
    (hC : H.IsEven C) {d : E × Bool} (hd : d.1 ∈ C) (hconn : H.IsConnAt C (dartTail H d)) :
    ∃ ds, H.cycD C d = d :: ds ∧ ds ≠ [] ∧ H.DChain d ds ∧ H.EndsAt d ds (dartTail H d) ∧
      ((H.cycD C d).map Prod.fst).Nodup ∧ ((H.cycD C d).map Prod.fst).toFinset = C ∧
      (H.dslots ds).Nodup ∧ (H.dslots ds).toFinset = (H.support C).erase (dartTail H d) := by
  -- `|C| ≥ 2`
  have hn2 : 2 ≤ #C := by
    have h := card_filter_inc hdeg hloop hC (mem_support_of_inc hd (H.inc_tail d))
    have := card_le_card (filter_subset (H.Inc (dartTail H d)) C)
    omega
  obtain ⟨m, hm⟩ : ∃ m, #C = m + 1 := ⟨#C - 1, by omega⟩
  set it : ℕ → E × Bool := fun i => (H.nextD C)^[i] d with hit
  set ds := (List.range m).map fun j => (H.nextD C)^[0 + 1 + j] d with hds
  have hcyc : H.cycD C d = d :: ds := by
    rw [cycD, hm, List.range_succ_eq_map, List.map_cons, List.map_map, hds]
    simp only [Function.iterate_zero, id_eq]
    congr 1
    refine List.map_congr_left fun j _ => ?_
    simp only [Function.comp_apply, Nat.succ_eq_add_one]
    congr 1
    omega
  have hper := iter_card hdeg hloop hC hd hconn
  rw [hm] at hper
  -- the edges are distinct and exactly `C`
  have hnodupE : ((H.cycD C d).map Prod.fst).Nodup := by
    rw [cycD, List.map_map, List.nodup_map_iff_inj_on (List.nodup_range)]
    intro i hi j hj h
    rw [List.mem_range] at hi hj
    exact iter_fst_inj hdeg hloop hC hd hconn hi hj h
  have hlenE : ((H.cycD C d).map Prod.fst).length = m + 1 := by simp [cycD, hm]
  have hsubE : ((H.cycD C d).map Prod.fst).toFinset ⊆ C := by
    intro e he
    simp only [List.mem_toFinset, cycD, List.map_map, List.mem_map, List.mem_range,
      Function.comp_apply] at he
    obtain ⟨i, _, rfl⟩ := he
    exact iter_mem hdeg hloop hC hd i
  have hE : ((H.cycD C d).map Prod.fst).toFinset = C := by
    refine eq_of_subset_of_card_le hsubE ?_
    rw [List.toFinset_card_of_nodup hnodupE, hlenE, hm]
  -- the heads
  let hl := (List.range (m + 1)).map fun i => dartHead H (it i)
  have hl_eq : hl = H.dslots ds ++ [dartTail H d] := by
    simp only [hl, hds, dslots, List.map_map, List.range_succ, List.map_append, List.map_cons,
      List.map_nil]
    congr 1
    · refine List.map_congr_left fun j _ => ?_
      simp only [Function.comp_apply, hit]
      rw [show 0 + 1 + j = j + 1 by omega, iter_tail hdeg hloop hC hd j]
    · have := iter_tail hdeg hloop hC hd m
      rw [hper] at this
      simp only [hit]
      rw [← this]
  have hsupp : H.support C ⊆ hl.toFinset := by
    intro v hv
    obtain ⟨e, he, hinc⟩ := mem_support.1 hv
    rw [← hE] at he
    simp only [List.mem_toFinset, cycD, List.map_map, List.mem_map, List.mem_range,
      Function.comp_apply] at he
    obtain ⟨i, hi, rfl⟩ := he
    simp only [hl, List.mem_toFinset, List.mem_map, List.mem_range]
    rcases H.fst_snd_of_dart (it i) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hinc with hv' | hv'
    · -- tail of `it i`
      rcases i with _ | i
      · refine ⟨m, by omega, ?_⟩
        have := iter_tail hdeg hloop hC hd m
        rw [hper] at this
        simp only [hit] at h1 ⊢
        rw [← this, ← hv', h1]; rfl
      · refine ⟨i, by omega, ?_⟩
        have := iter_tail hdeg hloop hC hd i
        simp only [hit] at h1 ⊢
        rw [← this, ← hv', h1]
    · exact ⟨i, hm ▸ hi, by rw [← hv', h2]⟩
    · exact ⟨i, hm ▸ hi, by rw [← hv', h1]⟩
    · rcases i with _ | i
      · refine ⟨m, by omega, ?_⟩
        have := iter_tail hdeg hloop hC hd m
        rw [hper] at this
        simp only [hit] at h2 ⊢
        rw [← this, ← hv', h2]; rfl
      · refine ⟨i, by omega, ?_⟩
        have := iter_tail hdeg hloop hC hd i
        simp only [hit] at h2 ⊢
        rw [← this, ← hv', h2]
  have hlsub : hl.toFinset ⊆ H.support C := by
    intro v hv
    simp only [hl, List.mem_toFinset, List.mem_map, List.mem_range] at hv
    obtain ⟨i, _, rfl⟩ := hv
    exact mem_support_of_inc (iter_mem hdeg hloop hC hd i) (H.inc_head _)
  have hlfin : hl.toFinset = H.support C := Subset.antisymm hlsub hsupp
  have hlnodup : hl.Nodup := by
    have hcard : hl.toFinset.card = hl.length := by
      rw [hlfin, card_support_eq hdeg hC, hm]; simp [hl]
    rw [List.card_toFinset] at hcard
    exact List.dedup_eq_self.1 ((List.dedup_sublist hl).eq_of_length hcard)
  rw [hl_eq] at hlnodup hlfin
  have hnd := List.nodup_append.1 hlnodup
  refine ⟨ds, hcyc, ?_, ?_, ?_, hnodupE, hE, hnd.1, ?_⟩
  · simp only [hds, ne_eq, List.map_eq_nil_iff, List.range_eq_nil]; omega
  · have := dchain_iter hdeg hloop hC hd m 0
    simpa [hds] using this
  · have := endsAt_iter (H := H) C d m 0
    have h2 := iter_tail hdeg hloop hC hd m
    rw [hper] at h2
    have e1 : (H.nextD C)^[0 + m] d = (H.nextD C)^[m] d := by rw [zero_add]
    rw [e1, ← h2] at this
    exact this
  · ext v
    simp only [mem_erase, ← hlfin, List.mem_toFinset, List.mem_append, List.mem_singleton]
    constructor
    · intro h
      refine ⟨fun hv => ?_, Or.inl h⟩
      subst hv
      exact hnd.2.2 _ h _ (List.mem_singleton_self _) rfl
    · rintro ⟨hne, h | h⟩
      · exact h
      · exact absurd h hne

/-! ### The orientations used for (2) -/

variable (H)

open Classical in
/-- The start dart of the traversal of `C` for the departure dart `d`: `d` itself if its edge lies
in `C`, otherwise some dart of `C` leaving `tail d` (if any). -/
def startDart (C : Finset E) (d : E × Bool) : E × Bool :=
  if d.1 ∈ C then d else
    if h : ∃ e ∈ C, H.Inc (dartTail H d) e then H.outDart (dartTail H d) h.choose else d

/-- The orientation of a child cycle `C` launched along the departure dart `d`: the traversal of
`C` starting with `d` (when `d.1 ∈ C`, which is always the case in the encoding). -/
def orientT (d : E × Bool) (C : Finset E) : List (E × Bool) := H.cycD C (H.startDart C d)

open Classical in
/-- The orientation of a root cycle `C` through `x`: the traversal of `C` starting with some dart
of `C` leaving `x`. -/
def rootT (x : V) (C : Finset E) : List (E × Bool) :=
  if h : ∃ e ∈ C, H.Inc x e then H.cycD C (H.outDart x h.choose) else []

variable {H}

omit [Fintype E] in
lemma startDart_spec {C : Finset E} {d : E × Bool} (hd : dartTail H d ∈ H.support C) :
    (H.startDart C d).1 ∈ C ∧ dartTail H (H.startDart C d) = dartTail H d := by
  unfold startDart
  split_ifs with h1 h2
  · exact ⟨h1, rfl⟩
  · exact ⟨h2.choose_spec.1, H.tail_outDart h2.choose_spec.2⟩
  · exact absurd (mem_support.1 hd) h2

omit [Fintype E] in
lemma orientT_of_mem {C : Finset E} {d : E × Bool} (hd : d.1 ∈ C) :
    H.orientT d C = H.cycD C d := by
  rw [orientT, startDart, if_pos hd]

omit [Fintype E] in
lemma rootT_spec {x : V} {C : Finset E} (hx : x ∈ H.support C) :
    ∃ d₀, d₀.1 ∈ C ∧ dartTail H d₀ = x ∧ H.rootT x C = H.cycD C d₀ := by
  have hex : ∃ e ∈ C, H.Inc x e := mem_support.1 hx
  exact ⟨H.outDart x hex.choose, hex.choose_spec.1, H.tail_outDart hex.choose_spec.2,
    by rw [rootT, dif_pos hex]⟩

/-- The child orientation `orientT` is admissible for the tree expansion. -/
theorem isDOrient_orientT (hdeg : ∀ v, H.degree v ≤ 3) (hloop : H.IsLoopless) :
    H.IsDOrient H.orientT := by
  intro d C hC hconn
  obtain ⟨h1, h2⟩ := startDart_spec (C := C) (d := d) hconn.1
  obtain ⟨ds, hcyc, -, -, -, -, -, -, hslots⟩ :=
    cycD_props hdeg hloop hC h1 (by rw [h2]; exact hconn)
  rw [orientT, hcyc, List.tail_cons, hslots, h2]

/-- The root orientation `rootT` is admissible for the tree expansion. -/
theorem isRootOrient_rootT (hdeg : ∀ v, H.degree v ≤ 3) (hloop : H.IsLoopless) :
    H.IsRootOrient H.rootT := by
  intro x C hC hconn
  obtain ⟨d₀, h1, h2, hr⟩ := rootT_spec (H := H) hconn.1
  obtain ⟨ds, hcyc, -, -, -, -, -, -, hslots⟩ :=
    cycD_props hdeg hloop hC h1 (by rw [h2]; exact hconn)
  rw [hr, hcyc, List.tail_cons, hslots, h2]

end Cycle

end WeightedMultigraph

end CriticalCounting.Ising
