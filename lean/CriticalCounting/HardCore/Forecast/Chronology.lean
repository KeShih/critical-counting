import CriticalCounting.HardCore.Forecast.ScreenedCells
import CriticalCounting.Fourier.SelectorCNFCore

/-!
# Chronological replay is a selector on independent dyadic words

A turn emits its departure vertex and the earlier nonreverse neighbours
*before* its arrival is checked. The initial set and conflicts within one
word are unary. An earlier emission hitting an arrival in a different word
is tested on those two words, never by conditioning the product on success.
The predicates below use the actual decoder for every assembled seed. No
survival, geometric or positive-probability hypothesis is needed for replay.

Moving-boundary predecessors are common to a tag. They are added only in
the final reconstructed union, not at the beginning of the chronological
scan. Extra unary screens may still reject live words and must be charged
separately.

Integration notes (review). Status: exact predicate identities on actual decoded seed draws at a fixed coarse tag. There is no measure, no estimate and no cost model. `replay` characterizes the actual history replay (PortInj, nominal steps) by ordered legality. Each arrival must lie in the initial set and in none of the emissions up to its own step, where an emission is the departure vertex plus the earlier nonreverse slot neighbours. The surviving set is S minus the union of emissions. Each step i < t is owned by the unique cell containing [i, i+1]. `wordRow_agrees` shows that both endpoint darts of an owned step are read from that cell's block and the tag. `selector_iff` (hypotheses PortInj and 1 ≤ d only) then shows that, on every assembled draw (cemetery and replay-rejected draws included), the per-cell unary tests plus the binary earlier-emission/later-arrival tests hold iff all `extra` tests pass and the draw is physically live. `compiled_iff` is the width-two selector form of the same statement. On a Good root, `ownStart_of_live` and `selector_with_start` show that excluding each word's own tag-fixed start predecessor rejects no live draw. Only later arrivals in that word are tested, so no earlier visit to a later anchor is rejected. `reconstructed` gives, on live draws only, S_t = S \ (anchors ∪ ⋃_j wordErase_j) and the tag-fixed terminal dart. For origins ≥ 1 the anchors coincide with departure vertices already in the erasures, and Good excludes the root anchor, so their role is tag-measurability rather than extra deletion. This closes the chronology-encoding item of UnaryPass and the 'chronological test encoding' clause of dependency-table step 13. `extra` is arbitrary, and the paper's single-word geometric and score screens are not instantiated. Still open:
- the endpoint-kernel, low-pass and low-joint-event discards and their costs, and the raw loss of failed geometric screens;
- pass-mass lower bounds and the screened density, including the effect of ownStart on p_j;
- profile and union-score bounds and field tails;
- the instantiation of screened_domination/screened_recovery/branch_energy with rawBlocks and hpush (`screens_of_holds` supplies only the hscreen implication);
- agreement of the virtual readout with the target, prospective-child last-step erasures, and union factorization off validity, as needed by ReadoutBudget;
- step 14, the order induction (I)/(II), level assembly, and the projection/forecast theorem.

For t ≤ 1 there is no level r, and these statements are vacuous.

Contributed through the Dot helper handoff resumed-forecast-20261213/hc-chronology (sha256 4e266590...; the four lint fixes applied here match the packet hc-virtual Chronology, sha256 36910241...); rechecked here.
-/

noncomputable section

namespace CriticalCounting.ForecastLayers.Dyadic.Chronology

open Finset Fourier

section Scan

variable {V : Type*} [DecidableEq V]

structure Turn (V : Type*) where
  arrives : Option V
  emits : Finset V

def spent (l : ℕ → Turn V) (n : ℕ) : Finset V :=
  (range n).biUnion fun i => (l i).emits

def Legal (S : Finset V) (l : ℕ → Turn V) (n : ℕ) : Prop :=
  ∀ i < n, ∃ u, (l i).arrives = some u ∧ u ∈ S ∧ ∀ a ≤ i, u ∉ (l a).emits

theorem spent_succ (l : ℕ → Turn V) (n : ℕ) :
    spent l (n+1) = spent l n ∪ (l n).emits := by
  unfold spent
  rw [range_add_one, biUnion_insert, union_comm]

theorem spent_mem (l : ℕ → Turn V) (n : ℕ) (u : V) :
    u ∈ spent l n ↔ ∃ i < n, u ∈ (l i).emits := by
  simp only [spent, mem_biUnion, mem_range]

theorem legal_succ (S : Finset V) (l : ℕ → Turn V) (n : ℕ) :
    Legal S l (n+1) ↔ Legal S l n ∧
      ∃ u, (l n).arrives = some u ∧ u ∈ S \ spent l (n+1) := by
  constructor
  · intro h
    obtain ⟨u, hu, hs, ha⟩ := h n (Nat.lt_succ_self _)
    refine ⟨fun i hi => h i (Nat.lt_succ_of_lt hi), u, hu, mem_sdiff.mpr ⟨hs, ?_⟩⟩
    intro hm
    obtain ⟨k,hk,hku⟩ := (spent_mem l _ _).mp hm
    exact ha k (Nat.le_of_lt_succ hk) hku
  · rintro ⟨h,u,hu,hs⟩ i hi
    rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl | hil
    · refine ⟨u, hu, (mem_sdiff.mp hs).1, fun k hk hku => ?_⟩
      exact (mem_sdiff.mp hs).2 ((spent_mem l _ _).mpr ⟨k,Nat.lt_succ_of_le hk,hku⟩)
    · exact h i hil

end Scan

section Physical

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {d : ℕ} (P : PortNumbering G d)

/-- This set is computed without consulting the alive set. Missing steps
can emit nothing since their arrival already fails the unary screen. -/
def emission : NState V d → NState V d → Finset V
  | some (v,b), some (u,_) =>
    let a : HState V d := ⟨∅,v,b⟩
    match P.slotOf a u with
    | none => ∅
    | some k => insert v (((P.slots a).take k).filterMap id).toFinset
  | _, _ => ∅

def turns (p : ℕ → NState V d) (i : ℕ) : Turn V :=
  ⟨(p (i+1)).map Prod.fst, emission P (p i) (p (i+1))⟩

theorem child_set (hinj : P.PortInj) (st : HState V d) {k : Fin d} {u : V}
    (hu : P.slotNbr st k = some u) :
    P.childSet st k = st.S \ emission P (some (st.x,st.inc)) (some (u,P.backPort u st.x)) := by
  have he : P.slotOf ⟨∅,st.x,st.inc⟩ u = some k :=
    P.slotOf_eq hinj (st := ⟨∅,st.x,st.inc⟩) (k := k) (u := u) hu
  simp only [emission, he]
  change P.childSet st k = st.S \ insert st.x (((P.slots st).take k).filterMap id).toFinset
  ext v
  simp only [PortNumbering.childSet, mem_sdiff, mem_erase, mem_insert, not_or]
  exact ⟨fun h => ⟨h.1.2, h.1.1, h.2⟩, fun h => ⟨⟨h.2.1, h.1⟩, h.2.2⟩⟩

theorem turn_step (hinj : P.PortInj) (st : HState V d) {q : NState V d}
    (h : ∃ k, P.nomMove (some (st.x, st.inc)) k = q) :
    ((P.histStep st q).isSome = true ↔
      ∃ u, q.map Prod.fst = some u ∧ u ∈ st.S \ emission P (some (st.x,st.inc)) q) ∧
    ∀ st', P.histStep st q = some st' →
      st'.S = st.S \ emission P (some (st.x,st.inc)) q := by
  obtain ⟨k, rfl⟩ := h
  rw [P.histStep_nomMove hinj]
  have hw : P.nomMove (some (st.x,st.inc)) k =
      (P.slotNbr st k).map fun u => (u, P.backPort u st.x) := rfl
  rw [hw]
  unfold PortNumbering.child
  cases hu : P.slotNbr st k with
  | none => simp
  | some u =>
    rw [Option.bind_some, Option.map_some, ← child_set P hinj st hu]
    by_cases hm : u ∈ P.childSet st k <;> simp [hm]

/-- Full ordered replay, including the exact surviving set. A nominal step
determines the correct incoming port as well as the arrival vertex. -/
theorem replay (hinj : P.PortInj) (s : HState V d) (p : ℕ → NState V d)
    (h0 : p 0 = rootDart s) (n : ℕ)
    (hm : ∀ i < n, ∃ k, P.nomMove (p i) k = p (i+1)) :
    ((P.histOf s p n).isSome = true ↔ Legal s.S (turns P p) n) ∧
    ∀ st, P.histOf s p n = some st → st.S = s.S \ spent (turns P p) n := by
  induction n with
  | zero => simp [PortNumbering.histOf, Legal, spent]
  | succ n ih =>
    have hpre : ∀ i < n, ∃ k, P.nomMove (p i) k = p (i+1) :=
      fun i hi => hm i (Nat.lt_succ_of_lt hi)
    obtain ⟨hl, hs⟩ := ih hpre
    rw [PortNumbering.histOf, legal_succ]
    cases h : P.histOf s p n with
    | none =>
      have hbad : ¬ Legal s.S (turns P p) n := by
        intro hh
        have hc := hl.mpr hh
        rw [h] at hc
        cases hc
      simp [hbad]
    | some st =>
      have hok := hl.mp (by simp only [h, Option.isSome_some])
      have hd := P.histOf_dart s h0 n hpre h
      have hstep := hm n (Nat.lt_succ_self _)
      rw [hd] at hstep
      have he : s.S \ spent (turns P p) (n+1) =
          st.S \ emission P (some (st.x,st.inc)) (p (n+1)) := by
        rw [spent_succ, hs st h]
        ext v
        simp only [mem_sdiff, mem_union, not_or, and_assoc, turns, hd]
      rw [Option.bind_some, he, and_iff_right hok]
      exact turn_step P hinj st hstep

def predecessors : NState V d → Finset V
  | none => ∅
  | some (v,b) => univ.filter fun u => P.nbr v b = some u

/-- On a live replay the predecessor at each visited dart is already absent
from the final alive set, including the predecessor at time zero. -/
theorem predecessor_absent (hinj : P.PortInj) {s : HState V d} (hs : P.Good s)
    (p : ℕ → NState V d) (h0 : p 0 = rootDart s) (n : ℕ)
    (hm : ∀ i < n, ∃ k, P.nomMove (p i) k = p (i+1))
    {st : HState V d} (h : P.histOf s p n = some st) {a : ℕ} (ha : a ≤ n)
    {u : V} (hu : u ∈ predecessors P (p a)) : u ∉ st.S := by
  have hr := replay P hinj s p h0 n hm
  have hc := hr.1.mp (by simp only [h, Option.isSome_some])
  have hpre : ∀ i < a, ∃ k, P.nomMove (p i) k = p (i+1) :=
    fun i hi => hm i (hi.trans_le ha)
  have hsub := replay P hinj s p h0 a hpre
  have hh : (P.histOf s p a).isSome = true :=
    hsub.1.mpr fun i hi => hc i (hi.trans_le ha)
  obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp hh
  rw [P.histOf_dart s h0 a hpre hv] at hu
  have hx : P.nbr v.x v.inc = some u := (mem_filter.mp hu).2
  intro hmem
  apply (P.histOf_card hs p a hv).1.2 u hx
  rw [hsub.2 v hv]
  rw [hr.2 st h] at hmem
  refine mem_sdiff.mpr ⟨(mem_sdiff.mp hmem).1, fun hspent => ?_⟩
  obtain ⟨i,hi,hiu⟩ := (spent_mem _ _ _).mp hspent
  exact (mem_sdiff.mp hmem).2 ((spent_mem _ _ _).mpr ⟨i,hi.trans_le ha,hiu⟩)

end Physical

section Words

variable {V : Type*} {t m : ℕ} {Ω : Fin m → Type*}
  (S : Finset V) (own : Fin t → Fin m) (row : ∀ j, Ω j → ℕ → Turn V)
  (extra : ∀ j, Ω j → Prop)

/-- The screen of word j uses just its own draw. Includes the emission made
immediately before each arrival. Any extra geometric screen is also unary. -/
def unaryPass (j : Fin m) (z : Ω j) : Prop :=
  extra j z ∧ ∀ i : Fin t, own i = j →
    ∃ u, (row j z i.val).arrives = some u ∧ u ∈ S ∧
      ∀ a : Fin t, a.val ≤ i.val → own a = j → u ∉ (row j z a.val).emits

/-- Chronological tests between words, prior emission first. Diagonal tests
can be included: on one draw their content is already in unaryPass. -/
def compatible (j k : Fin m) (z : Ω j) (w : Ω k) : Prop :=
  ∀ a i : Fin t, own a = j → own i = k → a.val ≤ i.val →
    ∀ u, (row k w i.val).arrives = some u → u ∉ (row j z a.val).emits

def constraints : List (SelectorCNF.Test Ω) :=
  (List.ofFn fun j => SelectorCNF.unary (Ω := Ω) j (unaryPass S own row extra j)) ++
    (List.ofFn fun j => List.ofFn fun k =>
      (⟨j,k,compatible own row j k⟩ : SelectorCNF.Test Ω)).flatten

theorem unary_mem (j : Fin m) :
    SelectorCNF.unary (Ω := Ω) j (unaryPass S own row extra j) ∈
      constraints S own row extra := by
  unfold constraints
  exact List.mem_append.mpr (.inl (List.mem_ofFn.mpr ⟨j,rfl⟩))

theorem holds_parts (x : ∀ j, Ω j) :
    SelectorCNF.Holds (constraints S own row extra) x ↔
    (∀ j, unaryPass S own row extra j (x j)) ∧
    ∀ j k, compatible own row j k (x j) (x k) := by
  constructor
  · intro h
    refine ⟨screened_of_unary _ _ (unary_mem S own row extra) x h, ?_⟩
    intro j k
    apply h (⟨j,k,compatible own row j k⟩ : SelectorCNF.Test Ω)
    unfold constraints
    refine List.mem_append.mpr (.inr (List.mem_flatten.mpr ?_))
    exact ⟨_, List.mem_ofFn.mpr ⟨j,rfl⟩, List.mem_ofFn.mpr ⟨k,rfl⟩⟩
  · rintro ⟨hu,hc⟩ a ha
    unfold constraints at ha
    rcases List.mem_append.mp ha with h | h
    · obtain ⟨j,rfl⟩ := List.mem_ofFn.mp h
      exact hu j
    · obtain ⟨l,hl,ha'⟩ := List.mem_flatten.mp h
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hl
      obtain ⟨k,rfl⟩ := List.mem_ofFn.mp ha'
      exact hc j k

/-- Transfer after both darts of each transition have been read locally. -/
theorem holds_iff (x : ∀ j, Ω j) (l : ℕ → Turn V)
    (hr : ∀ i : Fin t, row (own i) (x (own i)) i.val = l i.val) :
    SelectorCNF.Holds (constraints S own row extra) x ↔
      (∀ j, extra j (x j)) ∧ Legal S l t := by
  rw [holds_parts]
  constructor
  · rintro ⟨hu,hc⟩
    refine ⟨fun j => (hu j).1, ?_⟩
    intro i hi
    let b : Fin t := ⟨i,hi⟩
    obtain ⟨u,hv,hs,_⟩ := (hu (own b)).2 b rfl
    refine ⟨u, (congrArg Turn.arrives (hr b)).symm.trans hv, hs, ?_⟩
    intro a ha
    let c : Fin t := ⟨a,ha.trans_lt hi⟩
    have hm := hc (own c) (own b) c b rfl rfl ha u hv
    rw [hr c] at hm
    exact hm
  · rintro ⟨he,h⟩
    have hw (j : Fin m) (i : Fin t) (hi : own i = j) :
        row j (x j) i.val = l i.val := by
      subst j
      exact hr i
    constructor
    · intro j
      refine ⟨he j, ?_⟩
      intro i hi
      obtain ⟨u,hv,hs,ht⟩ := h i.val i.isLt
      refine ⟨u, (congrArg Turn.arrives (hw j i hi)).trans hv, hs, ?_⟩
      intro a ha hja
      rw [hw j a hja]
      exact ht a.val ha
    · intro j k a i ha hi hai u hu
      rw [hw k i hi] at hu
      rw [hw j a ha]
      obtain ⟨v,hv,_,ht⟩ := h i.val i.isLt
      have heu := Option.some.inj (hu.symm.trans hv)
      rw [heu]
      exact ht a.val hai

variable [DecidableEq V]

/-- The total contribution of one word, also defined on rejected draws. -/
def wordErase (j : Fin m) (z : Ω j) : Finset V :=
  (univ.filter fun a : Fin t => own a = j).biUnion fun a => (row j z a.val).emits

theorem erased_union (x : ∀ j, Ω j) (l : ℕ → Turn V)
    (hr : ∀ i : Fin t, row (own i) (x (own i)) i.val = l i.val) :
    (univ.biUnion fun j => wordErase own row j (x j)) = spent l t := by
  ext u
  rw [spent_mem]
  constructor
  · intro h
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp h
    obtain ⟨i,hi,hu⟩ := mem_biUnion.mp hj
    have ho : own i = j := (mem_filter.mp hi).2
    subst j
    change u ∈ (row (own i) (x (own i)) i.val).emits at hu
    rw [hr i] at hu
    exact ⟨i.val,i.isLt,hu⟩
  · rintro ⟨i,hi,hu⟩
    let b : Fin t := ⟨i,hi⟩
    refine mem_biUnion.mpr ⟨own b,mem_univ _,mem_biUnion.mpr ⟨b, ?_, ?_⟩⟩
    · exact mem_filter.mpr ⟨mem_univ _,rfl⟩
    · rw [hr b]
      exact hu

end Words

section Cells

variable (t : ℕ) (r : Fin (PortNumbering.padExp t))

/-- A transition belongs to the cell starting at its departure boundary,
not the cell ending there. Only actual, non-padding transitions occur. -/
theorem turn_cover (i : Fin t) :
    ∃ j : Fin (cells r), origin r j ≤ i.val ∧ i.val+1 ≤ origin r j + 2 ^ (r.val+1) := by
  have ht := i.isLt.trans_le (PortNumbering.le_two_pow_padExp t)
  obtain ⟨slot, hs⟩ := (positions r).surjective ⟨i.val, ht⟩
  rcases slot with j | ⟨j, k⟩
  · have he := coarse_pos r j
    rw [hs, Nat.mul_succ] at he
    change i.val + 1 = origin r j + 2 ^ (r.val+1) at he
    refine ⟨j, Nat.le_of_lt_succ ?_, he.le⟩
    change origin r j < i.val + 1
    rw [he]
    exact Nat.lt_add_of_pos_right (by positivity)
  · have he := block_pos r j k
    rw [hs] at he
    change i.val + 1 = origin r j + (k.val + 1) at he
    have hw := width r
    exact ⟨j, by omega, by omega⟩

def wordAt (i : Fin t) : Fin (cells r) := Classical.choose (turn_cover t r i)

theorem wordAt_spec (i : Fin t) :
    origin r (wordAt t r i) ≤ i.val ∧
      i.val+1 ≤ origin r (wordAt t r i) + 2 ^ (r.val+1) :=
  Classical.choose_spec (turn_cover t r i)

end Cells

section Branch

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {d : ℕ} (P : PortNumbering G d) (s : HState V d) (t : ℕ)
  (r : Fin (PortNumbering.padExp t)) (σ : P.Sd s t)

abbrev draw (x : ∀ j, NomBlocks P s t r j) : P.Sd s t :=
  assemble (positions r) (tag (positions r) σ) x

def wordRow (j : Fin (cells r)) (z : NomBlocks P s t r j) : ℕ → Turn V :=
  turns P (P.Xs s t (replaceBlock (positions r) σ j z))

omit [DecidableRel G.Adj] in
/-- Adjacent nominal darts, including the incoming port, agree with their
local word even when every other block changes. -/
theorem wordRow_agrees (x : ∀ j, NomBlocks P s t r j) (i : Fin t) :
    wordRow P s t r σ (wordAt t r i) (x (wordAt t r i)) i.val =
      turns P (P.Xs s t (draw P s t r σ x)) i.val := by
  let j := wordAt t r i
  have hm : origin r j ≤ i.val ∧ i.val+1 ≤ origin r j + 2 ^ (r.val+1) :=
    wordAt_spec t r i
  have hval (a : ℕ) (hl : origin r j ≤ a) (hr : a ≤ origin r j + 2 ^ (r.val+1)) :
      P.Xs s t (replaceBlock (positions r) σ j (x j)) a = P.Xs s t (draw P s t r σ x) a := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hl
    exact (assembled_cell r σ x j k (Nat.le_of_add_le_add_left hr)).symm
  change turns P (P.Xs s t (replaceBlock (positions r) σ j (x j))) i.val = _
  unfold turns
  rw [hval i.val hm.1 (Nat.le_trans (Nat.le_succ _) hm.2),
      hval (i.val+1) (Nat.le_trans hm.1 (Nat.le_succ _)) hm.2]

variable (extra : ∀ j, NomBlocks P s t r j → Prop)

abbrev screens :=
  unaryPass s.S (wordAt t r) (wordRow P s t r σ) extra

abbrev tests :=
  constraints s.S (wordAt t r) (wordRow P s t r σ) extra

omit [DecidableRel G.Adj] in
/-- Supplies the screen implication in screened_domination and screened_recovery. -/
theorem screens_of_holds (x : ∀ j, NomBlocks P s t r j)
    (h : SelectorCNF.Holds (tests P s t r σ extra) x) :
    ∀ j, screens P s t r σ extra j (x j) :=
  (holds_parts s.S (wordAt t r) (wordRow P s t r σ) extra x).mp h |>.1

/-- No decoding assumptions are left: physical replay on the original
padded seed assembly is accepted exactly on live, extra-passing draws. -/
theorem selector_iff (hinj : P.PortInj) (hd : 1 ≤ d)
    (x : ∀ j, NomBlocks P s t r j) :
    SelectorCNF.Holds (tests P s t r σ extra) x ↔
      (∀ j, extra j (x j)) ∧ P.liveS s t (draw P s t r σ x) = true := by
  have h := holds_iff s.S (wordAt t r) (wordRow P s t r σ) extra x
    (turns P (P.Xs s t (draw P s t r σ x))) (wordRow_agrees P s t r σ x)
  have hr := replay P hinj s (P.Xs s t (draw P s t r σ x))
    (P.Xs_zero s t (draw P s t r σ x)) t
    (P.decoded_step s hd t (draw P s t r σ x))
  exact h.trans (and_congr_right' hr.1.symm)

/-- The exact two-coordinate selector after a Boolean choice between
independent block draws. Diagonal indices take the same choice. -/
theorem compiled_iff (hinj : P.PortInj) (hd : 1 ≤ d) (x y : ∀ j, NomBlocks P s t r j)
    (b : Fin (cells r) → Bool) :
    ((SelectorCNF.compile (tests P s t r σ extra) x y).all
      (fun c => c.any fun l => b l.1 == l.2) = true) ↔
      (∀ j, extra j (if b j then y j else x j)) ∧
      P.liveS s t (draw P s t r σ (fun j => if b j then y j else x j)) = true :=
  (SelectorCNF.compile_iff _ x y b).trans (selector_iff P s t r σ extra hinj hd _)

/-- A word is tried with *its own* incoming predecessor absent, not the
union of all incoming predecessors. This test is on one raw block. -/
def ownStart (j : Fin (cells r)) (z : NomBlocks P s t r j) : Prop :=
  ∀ i : Fin t, wordAt t r i = j → ∀ u,
    (wordRow P s t r σ j z i.val).arrives = some u →
      u ∉ predecessors P (P.Xs s t σ (origin r j))

/-- Own-predecessor screening has zero additional cost on a live path.
The exclusion is justified at the prefix ending at the tested arrival,
not by the final surviving set alone. -/
theorem ownStart_of_live (hinj : P.PortInj) (hd : 1 ≤ d) (hs : P.Good s)
    (x : ∀ j, NomBlocks P s t r j) (hl : P.liveS s t (draw P s t r σ x) = true) :
    ∀ j, ownStart P s t r σ j (x j) := by
  intro j i hi u hu
  subst j
  let τ := draw P s t r σ x
  let p := P.Xs s t τ
  have h0 : p 0 = rootDart s := P.Xs_zero s t τ
  have hstep : ∀ k < t, ∃ a, P.nomMove (p k) a = p (k+1) := P.decoded_step s hd t τ
  have hc := (replay P hinj s p h0 t hstep).1.mp hl
  have hm : ∀ k < i.val+1, ∃ a, P.nomMove (p k) a = p (k+1) :=
    fun k hk => hstep k (hk.trans_le i.isLt)
  have hh : (P.histOf s p (i.val+1)).isSome = true :=
    (replay P hinj s p h0 (i.val+1) hm).1.mpr fun k hk => hc k (hk.trans_le i.isLt)
  obtain ⟨st,hst⟩ := Option.isSome_iff_exists.mp hh
  rw [wordRow_agrees P s t r σ x i] at hu
  change (p (i.val+1)).map Prod.fst = some u at hu
  rw [P.histOf_dart s h0 _ hm hst, Option.map_some] at hu
  have he : st.x = u := Option.some.inj hu
  have hv : u ∈ st.S := he ▸ (P.histOf_card hs p _ hst).1.1
  have ht : tag (positions r) τ = tag (positions r) σ := assemble_tag _ _ _
  have hg : p (origin r (wordAt t r i)) = P.Xs s t σ (origin r (wordAt t r i)) :=
    decode_grid r ht (origin_dvd r _) (Nat.le_trans (Nat.le_add_right _ _) (origin_le r _))
  rw [← hg]
  intro hp
  exact predecessor_absent P hinj hs p h0 _ hm hst
    ((wordAt_spec t r i).1.trans (Nat.le_succ _)) hp hv

/-- Adding the necessary local predecessor test leaves only the prescribed
extra unary tests as a potential loss on live draws. -/
theorem selector_with_start (hinj : P.PortInj) (hd : 1 ≤ d) (hs : P.Good s)
    (x : ∀ j, NomBlocks P s t r j) :
    SelectorCNF.Holds (tests P s t r σ (fun j z => extra j z ∧ ownStart P s t r σ j z)) x ↔
      (∀ j, extra j (x j)) ∧ P.liveS s t (draw P s t r σ x) = true := by
  rw [selector_iff P s t r σ _ hinj hd x]
  exact ⟨fun h => ⟨fun j => (h.1 j).1,h.2⟩, fun h =>
    ⟨fun j => ⟨h.1 j,ownStart_of_live P s t r σ hinj hd hs x h.2 j⟩,h.2⟩⟩

/-- Fixed on the tag. No anchor is charged to the initial chronological scan. -/
def anchors : Finset V :=
  (univ.filter fun j : Fin (cells r) => origin r j < t).biUnion
    fun j => predecessors P (P.Xs s t σ (origin r j))

omit [DecidableRel G.Adj] in
theorem anchors_congr {σ τ : P.Sd s t}
    (h : tag (positions r) σ = tag (positions r) τ) :
    anchors P s t r σ = anchors P s t r τ := by
  unfold anchors
  apply congrArg (fun f : Fin (cells r) → Finset V =>
    (univ.filter fun j => origin r j < t).biUnion f)
  funext j
  have he : P.Xs s t σ (origin r j) = P.Xs s t τ (origin r j) :=
    decode_grid r h (origin_dvd r j) (Nat.le_trans (Nat.le_add_right _ _) (origin_le r j))
  exact congrArg (predecessors P) he

abbrev erasures := wordErase (wordAt t r) (wordRow P s t r σ)

/-- The virtual erasure union is total, whether or not the test passes. -/
def prior (x : ∀ j, NomBlocks P s t r j) : Finset V :=
  anchors P s t r σ ∪ univ.biUnion fun j => erasures P s t r σ j (x j)

/-- Only after *live* replay may the moving-boundary predecessors be
installed as fixed deletions without changing the surviving set. -/
theorem reconstructed (hinj : P.PortInj) (hd : 1 ≤ d) (hs : P.Good s)
    (x : ∀ j, NomBlocks P s t r j) {st : HState V d}
    (h : P.histOf s (P.Xs s t (draw P s t r σ x)) t = some st) :
    st.S = s.S \ prior P s t r σ x ∧ P.Xs s t σ t = some (st.x,st.inc) := by
  let τ := draw P s t r σ x
  have ht : tag (positions r) τ = tag (positions r) σ := assemble_tag _ _ _
  have hstep := P.decoded_step s hd t τ
  have h0 := P.Xs_zero s t τ
  have hr := replay P hinj s (P.Xs s t τ) h0 t hstep
  have he := erased_union (wordAt t r) (wordRow P s t r σ) x
    (turns P (P.Xs s t τ)) (wordRow_agrees P s t r σ x)
  have ha : ∀ u ∈ anchors P s t r σ, u ∉ st.S := by
    rw [← anchors_congr P s t r ht]
    intro u hu
    obtain ⟨j,hj,hp⟩ := mem_biUnion.mp hu
    have hlo : origin r j < t := (mem_filter.mp hj).2
    exact predecessor_absent P hinj hs (P.Xs s t τ) h0 t hstep h hlo.le hp
  refine ⟨?_, (tag_terminal P s t r hd ht).symm.trans (P.histOf_Xs_dart s hd t τ h)⟩
  unfold prior erasures
  rw [he]
  have hs' := hr.2 st h
  ext u
  constructor
  · intro hu
    have hu' := hu
    rw [hs'] at hu'
    have hm := mem_sdiff.mp hu'
    exact mem_sdiff.mpr ⟨hm.1, fun hw => (mem_union.mp hw).elim (fun hv => ha u hv hu) hm.2⟩
  · intro hu
    rw [hs']
    have hm := mem_sdiff.mp hu
    exact mem_sdiff.mpr ⟨hm.1, fun hv => hm.2 (mem_union.mpr (.inr hv))⟩

end Branch

end CriticalCounting.ForecastLayers.Dyadic.Chronology
