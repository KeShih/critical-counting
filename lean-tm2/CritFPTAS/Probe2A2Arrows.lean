import Mathlib.Basic.Logic.Basic
import Mathlib.Data.Bool.Basic

/-!
# Probe 2, track A2, part (b0): the arrow conventions and Lemma E (zero diagonal, combinatorial)

Probe round 2, track A2.  Report: `reports/simplify/probe2/A2-lean.md`.  Outside the root.

This is the combinatorial layer under part (b) (`Probe2A2Classify`).  It is a port, with changes,
of the two independent scratch cores of the derivations
(`scratch/probe2/A2-A/A2ZeroDiag.lean`, derivation A, "Lemma E";
`scratch/probe2/A2-B/ZeroDiag.lean`, derivation B, "Lemma ZD").
The change: **each convention is a separate named predicate** on raw arrow data, and "one set per
word" (C1) is a predicate rather than a feature of the type, so that every convention can be
ablated separately (`ablate_C1` … `ablate_C4`).

## Encoding (each field / predicate is a reading of one cited source line)

* A row has a word (`word`), an own declared set (`ownSet`), a copy (`copy`) and one outgoing
  arrow choice `out` (`cover.md:10–13`): none (forecast, stopped scalar), a scalar demand landing in
  a declared word set or in a preceding stretch at a row, a demand into a wall (a decoration's own
  set, or a stretch ending on a wall, `cover.md:22`), or a matrix arrow (`cover.md:13`).
* `OwnSet` — a row's own tags lie in its word's declared set (`cover.md:21, 23`).
* `C1` — **one** declared set per word: `setWord` is injective (`cover.md:23` "Form **one** set
  for each `O,P` word by taking the union of its rows and multiplier"; a `D` row uses its own set).
* `C2` — a scalar demand draws its arrow to a **different** declared set (`cover.md:32`).
* `Land` — inside the chosen union the arrow goes to "the first constituent … containing the tag"
  (`cover.md:32`): a row of that word.
* `C3` — "Assign a hit on the stretch to the first carrier row of the terminal word"
  (`cover.md:32`; `geometry.md:93` "the stretch always has the same carrier"; `cover.md:62`):
  the receiving row is `carrier w`, a function of the terminal word only.
* `CarrierWord` — the first carrier of `w` is a row of `w`.
* `C4` — no direct same-word matrix match (`cover.md:28` "omit … direct same-word matrix matches";
  for one-row words, `cover.md:13` "permutation cycles of length at least two").
* `CopyEdge` — "There are no arrows between copies" (`combination.md:103`; `ties.md:56`).

## Proved (sorry-free)

* `edge_same_word` (**Lemma E**, derivation A §3.1; derivation B Lemma ZD step 1): an arrow
  between two rows of one word lands on that word's first carrier.
* `no_two_cycle` (Corollary E2): two distinct rows of one word never form a two-cycle.
* `carrier_no_arrow_to_partner` (Corollary E1).
* `conn_same_copy`: weak connectivity preserves the copy, under `CopyEdge` (derivation B
  `connected_same_copy`).
* Necessity witnesses (derivations A §3.4/§8.1, B §4/§12, now in Lean): for each of `C1`, `C2`,
  `C3`, `C4`, an arrow datum satisfying **all the other conventions** in which two distinct rows of
  one word form a two-cycle (`ablate_C1`, `ablate_C2`, `ablate_C3`, `ablate_C4`).  In `ablate_C2`
  the word set's first constituent is the non-carrier, as derivation B found necessary.
-/

namespace CritFPTAS.Probe2A2

/-- Receiving sets of a scalar demand (`cover.md:21–24`). -/
inductive Tgt (Word SetId : Type*)
  /-- a declared set of a word (its rows and multiplier stars) -/
  | set (s : SetId)
  /-- the separate set of the nonempty preceding stretch whose terminal word is `w` -/
  | stretch (w : Word)
  deriving DecidableEq

/-- The outgoing arrow choice of a row (`cover.md:10–13`). -/
inductive Out (Row Word SetId : Type*)
  /-- forecast or stopped scalar: no outgoing arrow (`cover.md:10–11`) -/
  | none
  /-- scalar demand into a declared set or a stretch, landing at row `r` -/
  | demand (t : Tgt Word SetId) (r : Row)
  /-- scalar demand into a wall decoration (or a stretch ending on a wall), `cover.md:22` -/
  | wall
  /-- matrix row: its obligatory arrow to the matrix row `r` whose output is its input -/
  | matrix (r : Row)
  deriving DecidableEq

/-- Raw arrow data of one term (both copies); the conventions are separate predicates. -/
structure ArrowData (Row Word SetId : Type*) where
  word : Row → Word
  setWord : SetId → Word
  ownSet : Row → SetId
  carrier : Word → Row
  out : Row → Out Row Word SetId
  copy : Row → Bool

namespace ArrowData

variable {Row Word SetId : Type*} (A : ArrowData Row Word SetId)

/-- An arrow from row `a` to row `b`. -/
def edge (a b : Row) : Prop := (∃ t, A.out a = .demand t b) ∨ A.out a = .matrix b

/-- A row's own tags lie in its word's declared set (`cover.md:21, 23`). -/
def OwnSet : Prop := ∀ r, A.setWord (A.ownSet r) = A.word r

/-- **C1** (`cover.md:23`): one declared set per word. -/
def C1 : Prop := ∀ s s', A.setWord s = A.setWord s' → s = s'

/-- **C2** (`cover.md:32`): a scalar demand targets a declared set different from its own. -/
def C2 : Prop := ∀ r s r', A.out r = .demand (.set s) r' → s ≠ A.ownSet r

/-- Landing inside a union (`cover.md:32`): the receiving row belongs to the set's word. -/
def Land : Prop := ∀ r s r', A.out r = .demand (.set s) r' → A.word r' = A.setWord s

/-- **C3** (`cover.md:32`, `geometry.md:93`): a stretch hit goes to the first carrier of the
terminal word, whatever the hitting row, tag or offset. -/
def C3 : Prop := ∀ r w r', A.out r = .demand (.stretch w) r' → r' = A.carrier w

/-- The first carrier of a word is a row of that word. -/
def CarrierWord : Prop := ∀ w, A.word (A.carrier w) = w

/-- **C4** (`cover.md:28`; `cover.md:13`): no matrix match inside one word. -/
def C4 : Prop := ∀ r r', A.out r = .matrix r' → A.word r' ≠ A.word r

/-- **A2.5** (`combination.md:103`): no arrow crosses copies. -/
def CopyEdge : Prop := ∀ a b, A.edge a b → A.copy a = A.copy b

/-- The seven conventions behind the zero diagonal, bundled. -/
structure Conv : Prop where
  own : A.OwnSet
  c1 : A.C1
  c2 : A.C2
  land : A.Land
  c3 : A.C3
  carrierWord : A.CarrierWord
  c4 : A.C4

/-- **Lemma E** (derivation A §3.1; derivation B, Lemma ZD step 1): an arrow between two rows of
one word lands on the word's first carrier.  Each convention is used once. -/
theorem edge_same_word (hown : A.OwnSet) (hc1 : A.C1) (hc2 : A.C2) (hland : A.Land)
    (hc3 : A.C3) (hcw : A.CarrierWord) (hc4 : A.C4) {a b : Row} (hw : A.word a = A.word b)
    (he : A.edge a b) : b = A.carrier (A.word b) := by
  rcases he with ⟨t, ht⟩ | ht
  · cases t with
    | set s =>
        have h1 : A.word b = A.setWord s := hland a s b ht
        have h2 : s ≠ A.ownSet a := hc2 a s b ht
        exact absurd (hc1 s (A.ownSet a) (by rw [← h1, hown a, hw])) h2
    | stretch w =>
        have h1 := hc3 a w b ht
        have h2 : A.word b = w := by rw [h1]; exact hcw w
        rw [h2]; exact h1
  · exact absurd hw (fun h => hc4 a b ht h.symm)

/-- Lemma E from the bundled conventions. -/
theorem Conv.edge_same_word {A : ArrowData Row Word SetId} (h : A.Conv) {a b : Row}
    (hw : A.word a = A.word b) (he : A.edge a b) : b = A.carrier (A.word b) :=
  A.edge_same_word h.own h.c1 h.c2 h.land h.c3 h.carrierWord h.c4 hw he

/-- **Corollary E2**: two distinct rows of one word never form a two-cycle. -/
theorem Conv.no_two_cycle {A : ArrowData Row Word SetId} (h : A.Conv) {a b : Row}
    (hw : A.word a = A.word b) (hne : a ≠ b) : ¬ (A.edge a b ∧ A.edge b a) := by
  rintro ⟨hab, hba⟩
  have hb := h.edge_same_word hw hab
  have ha := h.edge_same_word hw.symm hba
  exact hne (by rw [ha, hb, hw])

/-- **Corollary E1**: the first carrier never sends an arrow to another row of its word. -/
theorem Conv.carrier_no_arrow_to_partner {A : ArrowData Row Word SetId} (h : A.Conv)
    {a b : Row} (hw : A.word a = A.word b) (hne : a ≠ b) (hc : a = A.carrier (A.word a)) :
    ¬ A.edge a b := by
  intro hab
  have hb := h.edge_same_word hw hab
  exact hne (by rw [hc, hb, hw])

/-- Weak connectivity under arrows (the component relation of `ties.md:3`). -/
inductive Conn : Row → Row → Prop
  | refl (x : Row) : Conn x x
  | fwd {x y z : Row} : Conn x y → A.edge y z → Conn x z
  | bwd {x y z : Row} : Conn x y → A.edge z y → Conn x z

/-- Under `CopyEdge`, weakly connected rows lie in one copy. -/
theorem conn_same_copy (h : A.CopyEdge) {x y : Row} (hc : A.Conn x y) : A.copy x = A.copy y := by
  induction hc with
  | refl => rfl
  | fwd _ he ih => exact ih.trans (h _ _ he)
  | bwd _ he ih => exact ih.trans (h _ _ he).symm

end ArrowData

/-! ## Necessity witnesses: each convention, ablated alone, reopens the diagonal

Rows `false` (role A, the first carrier) and `true` (role B) of a single word `()`. -/

/-- Per-row sets: each role demands into the other role's own set. -/
def wC1 : ArrowData Bool Unit Bool :=
  ⟨fun _ => (), fun _ => (), fun r => r, fun _ => false, fun r => .demand (.set (!r)) (!r),
    fun _ => false⟩

/-- Own set allowed: A demands into its own word set (first constituent B); B hits the stretch,
assigned to the first carrier A. -/
def wC2 : ArrowData Bool Unit Unit :=
  ⟨fun _ => (), fun _ => (), fun _ => (), fun _ => false,
    fun r => if r then .demand (.stretch ()) false else .demand (.set ()) true, fun _ => false⟩

/-- Per-hitter stretch rule: each role's stretch hit is assigned to its partner. -/
def wC3 : ArrowData Bool Unit Unit :=
  ⟨fun _ => (), fun _ => (), fun _ => (), fun _ => false, fun r => .demand (.stretch ()) (!r),
    fun _ => false⟩

/-- Same-word matrix match in both directions. -/
def wC4 : ArrowData Bool Unit Unit :=
  ⟨fun _ => (), fun _ => (), fun _ => (), fun _ => false, fun r => .matrix (!r), fun _ => false⟩

/-- **C1 ablated** (per-row declared sets).  All of `OwnSet, C2, Land, C3, CarrierWord, C4` hold,
and A ⇄ B is a two-cycle. -/
theorem ablate_C1 : ∃ A : ArrowData Bool Unit Bool,
    A.OwnSet ∧ A.C2 ∧ A.Land ∧ A.C3 ∧ A.CarrierWord ∧ A.C4 ∧ ¬ A.C1 ∧
    ∃ a b, a ≠ b ∧ A.word a = A.word b ∧ A.edge a b ∧ A.edge b a := by
  refine ⟨wC1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, false, true, by decide, rfl, ?_, ?_⟩
  · intro r; rfl
  · intro r s r' h
    have h' : (Out.demand (Tgt.set (!r)) (!r) : Out Bool Unit Bool) = .demand (.set s) r' := h
    simp only [Out.demand.injEq, Tgt.set.injEq] at h'
    change s ≠ r
    rw [← h'.1]; cases r <;> decide
  · intro r s r' _; rfl
  · intro r w r' h
    have h' : (Out.demand (Tgt.set (!r)) (!r) : Out Bool Unit Bool) = .demand (.stretch w) r' := h
    simp at h'
  · intro w; rfl
  · intro r r' h
    have h' : (Out.demand (Tgt.set (!r)) (!r) : Out Bool Unit Bool) = .matrix r' := h
    simp at h'
  · intro h; exact absurd (h false true rfl) (by decide)
  · exact Or.inl ⟨.set true, rfl⟩
  · exact Or.inl ⟨.set false, rfl⟩

/-- **C2 ablated** (a demand may target its own word's set).  The word set's first constituent is
B while the stretch's first carrier is A.  All of `OwnSet, C1, Land, C3, CarrierWord, C4` hold. -/
theorem ablate_C2 : ∃ A : ArrowData Bool Unit Unit,
    A.OwnSet ∧ A.C1 ∧ A.Land ∧ A.C3 ∧ A.CarrierWord ∧ A.C4 ∧ ¬ A.C2 ∧
    ∃ a b, a ≠ b ∧ A.word a = A.word b ∧ A.edge a b ∧ A.edge b a := by
  refine ⟨wC2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, false, true, by decide, rfl, ?_, ?_⟩
  · intro r; rfl
  · intro s s' _; rfl
  · intro r s r' _; rfl
  · intro r w r' h
    cases r
    · have h' : (Out.demand (Tgt.set ()) true : Out Bool Unit Unit) = .demand (.stretch w) r' := h
      simp at h'
    · have h' : (Out.demand (Tgt.stretch ()) false : Out Bool Unit Unit) =
          .demand (.stretch w) r' := h
      simp only [Out.demand.injEq] at h'
      exact h'.2.symm
  · intro w; rfl
  · intro r r' h
    cases r
    · have h' : (Out.demand (Tgt.set ()) true : Out Bool Unit Unit) = .matrix r' := h
      simp at h'
    · have h' : (Out.demand (Tgt.stretch ()) false : Out Bool Unit Unit) = .matrix r' := h
      simp at h'
  · intro h; exact h false () true rfl rfl
  · exact Or.inl ⟨.set (), rfl⟩
  · exact Or.inl ⟨.stretch (), rfl⟩

/-- **C3 ablated** (a stretch hit assigned to the hitter's partner, a per-hitter rule).  All of
`OwnSet, C1, C2, Land, CarrierWord, C4` hold. -/
theorem ablate_C3 : ∃ A : ArrowData Bool Unit Unit,
    A.OwnSet ∧ A.C1 ∧ A.C2 ∧ A.Land ∧ A.CarrierWord ∧ A.C4 ∧ ¬ A.C3 ∧
    ∃ a b, a ≠ b ∧ A.word a = A.word b ∧ A.edge a b ∧ A.edge b a := by
  refine ⟨wC3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, false, true, by decide, rfl, ?_, ?_⟩
  · intro r; rfl
  · intro s s' _; rfl
  · intro r s r' h
    have h' : (Out.demand (Tgt.stretch ()) (!r) : Out Bool Unit Unit) = .demand (.set s) r' := h
    simp at h'
  · intro r s r' h
    have h' : (Out.demand (Tgt.stretch ()) (!r) : Out Bool Unit Unit) = .demand (.set s) r' := h
    simp at h'
  · intro w; rfl
  · intro r r' h
    have h' : (Out.demand (Tgt.stretch ()) (!r) : Out Bool Unit Unit) = .matrix r' := h
    simp at h'
  · intro h; exact absurd (h false () true rfl) (by decide)
  · exact Or.inl ⟨.stretch (), rfl⟩
  · exact Or.inl ⟨.stretch (), rfl⟩

/-- **C4 ablated** (a same-word matrix match).  All of `OwnSet, C1, C2, Land, C3, CarrierWord`
hold; A ⇄ B is a determinant two-cycle. -/
theorem ablate_C4 : ∃ A : ArrowData Bool Unit Unit,
    A.OwnSet ∧ A.C1 ∧ A.C2 ∧ A.Land ∧ A.C3 ∧ A.CarrierWord ∧ ¬ A.C4 ∧
    ∃ a b, a ≠ b ∧ A.word a = A.word b ∧ A.edge a b ∧ A.edge b a := by
  refine ⟨wC4, ?_, ?_, ?_, ?_, ?_, ?_, ?_, false, true, by decide, rfl, ?_, ?_⟩
  · intro r; rfl
  · intro s s' _; rfl
  · intro r s r' h
    have h' : (Out.matrix (!r) : Out Bool Unit Unit) = .demand (.set s) r' := h
    simp at h'
  · intro r s r' h
    have h' : (Out.matrix (!r) : Out Bool Unit Unit) = .demand (.set s) r' := h
    simp at h'
  · intro r w r' h
    have h' : (Out.matrix (!r) : Out Bool Unit Unit) = .demand (.stretch w) r' := h
    simp at h'
  · intro w; rfl
  · intro h; exact h false true rfl rfl
  · exact Or.inr rfl
  · exact Or.inr rfl

end CritFPTAS.Probe2A2
