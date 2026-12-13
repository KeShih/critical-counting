import CriticalCounting.Ising.SpineBatch

/-!
# Occurrence-local preorder masks for the retained Ising device

One record per cycle root and one per non-return head. A head carries its local
launch counter before the batch and the batch size. A fixed shape supplies the
number of preorder vertices consumed by those children *including their subtrees*.
The close record excludes later children only; it never excludes a child at the
current occurrence. Equal labels and repeated births at one site are permitted.

The program below is the canonical readout of an accepted candidate. Its use as
a tape here gives a pointwise identity; no law on accepted candidates is assumed.

Integration notes (review). Scope (review 2026-12-13). This module (now Ising/SpineStation.lean) partly discharges the 'local record emission' obligation in AncestorMask's docstring. It gives a closed-form record-to-row map `stamp`: lo = base + offset(shape, first+count), hi = base + shape.nodes, where `offset` adds whole child-subtree sizes. This agrees exactly with the entry and Live-head rows of IsingSpine section 3. `reconstruct` and `read_program` prove that the canonical per-occurrence program reproduces `AncestorMask.treeRows` exactly. This supplies the `he` hypothesis of `prod_eq_tree_indicator` for one concrete tape, and `screen_obs` rewrites `Device.obs` with the sign and `ratioW` left outside the binary screen. All theorems assume only `Unmasked`, so they apply to every candidate, accepted or not. Masked-out candidates get screen 0. Not proved here:
- that the Site fields (owner, base, first, count, shape) are computed by a chain slot from its own register and a table depending only on the fixed plane shape; `program`, `sites` and `below` build them by global recursion from the finished tree T;
- any fixed-length, padded or finite-alphabet tape (the tape length and the alphabet `Site V` depend on T and are unbounded);
- the list-valued child-representative reader of route section 3;
- a decoder from configurations to candidates;
- any proposal law;
- a lemma tying `starts` to the entry labels emitted by `below`, so `launches` is a standalone check of the counter windows and identifies labels, not occurrences;
- any link to SpineWindow's preorder cut.
No cost or complexity statement is made.

Contributed through the Dot helper handoff resumed-forecast-20261213/ising-station (Station.lean, sha256 d06a7806..., installed as SpineStation.lean; #print lines removed); rechecked here.
-/

noncomputable section
open Finset
open CriticalCounting.Integration.Tapes
set_option linter.unusedSectionVars false

namespace CriticalCounting.Ising.Spine.Station

open AncestorMask Retain

variable {V E : Type*}

/-- Preorder displacement of the next unconsumed direct child, clipped at arity. -/
def offset : PlaneShape → ℕ → ℕ
  | _, 0 => 0
  | .nil, _+1 => 0
  | .branch a t, i+1 => 1 + a.nodes + offset t i

theorem offset_size (s : PlaneShape) (i : ℕ) :
    offset s i + (leave s i).nodes = s.nodes := by
  induction i generalizing s with
  | zero => simp [offset, leave]
  | succ i ih =>
    cases s with
    | nil => simp [leave, offset, PlaneShape.nodes]
    | branch a t =>
      rw [offset, leave, PlaneShape.nodes]
      have := ih t
      omega

/-- Owner, base and shape are fixed for a component. Only the vertex, counter and
batch vary by position. Entry uses the zero/zero record at the root label. -/
structure Site (V : Type*) where
  owner : ℕ
  base : ℕ
  shape : PlaneShape
  label : V
  first : ℕ
  count : ℕ

def stamp (a : Site V) : Row V :=
  ⟨a.label, a.owner, a.base + offset a.shape (a.first + a.count), a.base + a.shape.nodes⟩

def entry (v : V) (p : ℕ) (s : PlaneShape) : Site V := ⟨p, p+1, s, v, 0, 0⟩

theorem stamp_entry (v : V) (p : ℕ) (s : PlaneShape) :
    stamp (entry v p s) = ⟨v, p, p+1, p+1+s.nodes⟩ := by
  simp [entry, stamp, offset]

/-- Exact allocation by occurrence. The half-open test handles count=0 as well. -/
def Offers (zs : List (Site V)) (j : ℕ) (w : V) : Prop :=
  ∃ a ∈ zs, a.label = w ∧ a.first ≤ j ∧ j < a.first + a.count

def sites (p c : ℕ) (s : PlaneShape) : ℕ → List V → List ℕ → List (Site V)
  | i, v :: vs, r :: rs => ⟨p, c, s, v, i, r⟩ :: sites p c s (i+r) vs rs
  | _, _, _ => []

theorem offers_cons (a : Site V) (zs : List (Site V)) (j : ℕ) (w : V) :
    Offers (a :: zs) j w ↔
      (a.label = w ∧ a.first ≤ j ∧ j < a.first + a.count) ∨ Offers zs j w := by
  simp [Offers]

theorem no_early (p c : ℕ) (s : PlaneShape) (vs : List V) (rs : List ℕ)
    (i j : ℕ) (w : V) (hj : j < i) : ¬ Offers (sites p c s i vs rs) j w := by
  induction vs generalizing i rs with
  | nil => simp [sites, Offers]
  | cons v vs ih =>
    cases rs with
    | nil => simp [sites, Offers]
    | cons r rs =>
      rw [sites, offers_cons]
      exact not_or.mpr ⟨fun h => (not_le.mpr hj) h.2.1, ih rs (i+r) (by omega)⟩

theorem offers_bump (p c : ℕ) (s : PlaneShape) (v : V) (vs : List V) (rs : List ℕ)
    (i j : ℕ) (w : V) (hne : rs ≠ []) :
    Offers (sites p c s i (v :: vs) (bump rs)) j w ↔
      (v = w ∧ j = i) ∨ Offers (sites p c s (i+1) (v :: vs) rs) j w := by
  obtain ⟨r, t, rfl⟩ := List.exists_cons_of_ne_nil hne
  rw [bump, sites, sites, offers_cons, offers_cons, show i+(r+1) = i+1+r by omega]
  dsimp only
  have h : (v = w ∧ i ≤ j ∧ j < i+1+r) ↔
      (v = w ∧ j = i) ∨ (v = w ∧ i+1 ≤ j ∧ j < i+1+r) := by
    by_cases hv : v = w
    · simp only [hv, true_and]; omega
    · simp [hv]
  rw [h, or_assoc]

/-- Labels of the direct children, in order; a sibling at the same occurrence does
not advance the site list and no first-occurrence convention is used. -/
def starts : List V → CycleForest E → List V
  | _ :: vs, .skip F => starts vs F
  | v :: vs, .cons _ _ F => v :: starts (v :: vs) F
  | _, _ => []

variable [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {H : WeightedMultigraph V E} {ord : V → Finset E → List V} {W : Finset V}
  {l : List V} {F : CycleForest E}

theorem launches (hu : Unmasked ord H W l F) (p c : ℕ) (s : PlaneShape)
    (i j : ℕ) (w : V) :
    Offers (sites p c s i l (batches F)) (i+j) w ↔ (starts l F)[j]? = some w := by
  induction F generalizing l i j with
  | nil => cases l <;> simp [batches, sites, Offers, starts]
  | skip F ih =>
    cases l with
    | nil => simp [Unmasked] at hu
    | cons v vs =>
      rw [Unmasked] at hu
      rw [batches, sites, offers_cons, starts, Nat.add_zero, ih hu]
      simp
  | cons C K F _ ih =>
    cases l with
    | nil => simp [Unmasked] at hu
    | cons v vs =>
      rw [Unmasked] at hu
      have hne : batches F ≠ [] := fun he => by
        have hs := batches_length hu.2.2
        simp [he] at hs
      rw [batches, starts, offers_bump p c s v vs (batches F) i (i+j) w hne]
      cases j with
      | zero =>
        rw [Nat.add_zero, or_iff_left (no_early p c s _ _ _ _ _ (Nat.lt_succ_self i))]
        simp
      | succ n =>
        rw [show i + (n+1) = i+1+n by omega, ih hu.2.2]
        simp [show i+1+n ≠ i by omega]

/-- Read each local state and discard multiplicity only after the preorder tags
have been computed. -/
def tags (zs : List (Site V)) := (zs.map stamp).toFinset

theorem tags_cons (a : Site V) (zs : List (Site V)) :
    tags (a :: zs) = insert (stamp a) (tags zs) := by
  simp [tags]

theorem tags_append (as bs : List (Site V)) : tags (as ++ bs) = tags as ∪ tags bs := by
  simp [tags]

private theorem next_stamp (p c : ℕ) (a t : PlaneShape) (v : V) (i r k u : ℕ)
    (h : i+r = k+u+1) :
    stamp ⟨p,c,.branch a t,v,i,r⟩ = stamp ⟨p,c+1+a.nodes,t,v,k,u⟩ := by
  simp only [stamp, h, offset, PlaneShape.nodes]
  congr 1 <;> omega

theorem tags_shift (p c : ℕ) (a t : PlaneShape) (vs : List V) (rs : List ℕ) (i : ℕ) :
    tags (sites p c (.branch a t) (i+1) vs rs) =
      tags (sites p (c+1+a.nodes) t i vs rs) := by
  induction vs generalizing i rs with
  | nil => rfl
  | cons v vs ih =>
    cases rs with
    | nil => rfl
    | cons r rs =>
      rw [sites, sites, tags_cons, tags_cons,
        next_stamp p c a t v (i+1) r i r (by omega),
        show i+1+r = i+r+1 by omega, ih]

theorem tags_bump (p c : ℕ) (a t : PlaneShape) (v : V) (vs : List V) (rs : List ℕ)
    (hne : rs ≠ []) :
    tags (sites p c (.branch a t) 0 (v :: vs) (bump rs)) =
      tags (sites p (c+1+a.nodes) t 0 (v :: vs) rs) := by
  obtain ⟨r, u, rfl⟩ := List.exists_cons_of_ne_nil hne
  rw [bump, sites, sites, tags_cons, tags_cons,
    next_stamp p c a t v 0 (r+1) 0 r (by omega),
    show 0+(r+1) = (0+r)+1 by omega, tags_shift]

/-- The tape segment for the proper descendants, appended after the current
component's slots. Children start in preorder, including repeated launches. -/
def below (order : V → Finset E → List V) : ℕ → List V → CycleForest E → List (Site V)
  | c, _ :: vs, .skip F => below order c vs F
  | c, v :: vs, .cons C K F =>
      (entry v c (PlaneShape.erase K) ::
        (sites c (c+1) (PlaneShape.erase K) 0 (order v C) (batches K) ++
          below order (c+1) (order v C) K)) ++
        below order (c+1+K.size) (v :: vs) F
  | _, _, _ => []

/-- Component-first local emission is exactly the original recursive mask. -/
theorem reconstruct (hu : Unmasked ord H W l F) (p c : ℕ) :
    rows ord p c l F =
      tags (sites p c (PlaneShape.erase F) 0 l (batches F)) ∪ tags (below ord c l F) := by
  induction F generalizing p c l with
  | nil => cases l <;> simp [rows, sites, batches, tags, below]
  | skip F ih =>
    cases l with
    | nil => simp [Unmasked] at hu
    | cons v vs =>
      rw [Unmasked] at hu
      rw [rows, PlaneShape.erase, batches, sites, tags_cons, below, Finset.insert_union,
        ih hu, Nat.add_zero]
      simp only [stamp, offset, PlaneShape.nodes_erase, Nat.add_zero]
  | cons C K F ihK ihF =>
    cases l with
    | nil => simp [Unmasked] at hu
    | cons v vs =>
      rw [Unmasked] at hu
      have hne : batches F ≠ [] := fun he => by
        have hs := batches_length hu.2.2
        simp [he] at hs
      rw [rows, PlaneShape.erase, batches, tags_bump p c _ _ v vs (batches F) hne,
        PlaneShape.nodes_erase, below, tags_append, tags_cons, tags_append,
        stamp_entry, PlaneShape.nodes_erase, ← ihK hu.2.1, ihF hu.2.2]
      exact Finset.union_left_comm _ _ _

def program (order : V → Finset E → List V) (x : V) (T : Retain.Tree E) : List (Site V) :=
  entry x 0 (PlaneShape.erase T.2) ::
    (sites 0 1 (PlaneShape.erase T.2) 0 (order x T.1) (batches T.2) ++
      below order 1 (order x T.1) T.2)

def reader {N : ℕ} (_ : Fin N) (a : Site V) : Option (Row V) := some (stamp a)

theorem read_tags (zs : List (Site V)) :
    emitted reader zs.get = tags zs := by
  ext a
  rw [mem_emitted, tags, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨_, List.get_mem zs i, Option.some.inj hi⟩
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hb
    exact ⟨i, rfl⟩

theorem read_program {x : V} {T : Retain.Tree E} (hu : Unmasked ord H W (ord x T.1) T.2) :
    emitted reader (program ord x T).get = treeRows ord x T := by
  rw [read_tags, program, tags_cons, stamp_entry, tags_append, treeRows,
    PlaneShape.nodes_erase, ← reconstruct hu]

def screen (zs : List (Site V)) : ℝ :=
  prodFactors (fun ij => (AncestorMask.factors (reader (V := V) (N := zs.length)) ij).toFactor)
    zs.get

open Classical in
theorem screen_eq {x : V} {T : Retain.Tree E} (hu : Unmasked ord H W (ord x T.1) T.2) :
    screen (program ord x T) = if Safe (treeRows ord x T) then 1 else 0 := by
  classical
  rw [screen, prod_eq_indicator, read_program hu]

theorem screen_obs {x : V} {T : Retain.Tree E} (hu : Unmasked ord H W (ord x T.1) T.2)
    (w : E → ℝ) (k : ℕ) :
    Device.obs H ord w x k T =
      (-1 : ℝ)^k * screen (program ord x T) * Device.ratioW H w T := by
  classical
  rw [Device.obs, screen_eq hu]

end CriticalCounting.Ising.Spine.Station

