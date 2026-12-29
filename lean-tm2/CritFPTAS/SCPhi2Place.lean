import CritFPTAS.SCPhi2Filter
import CritFPTAS.SCPhiRead
import CritFPTAS.Probe2A2Classify

/-!
# D6 round 2: names, the arrow conventions, records v2, the universe, the formal optional list and
Φ v2 (`SCPhi2Place`)

Obligation `d6phi2`.  Design log: `reports/SCPHI2-design.md` §§3–4.  Versioned definitions
alongside v1 `SCPhiPlace` (never edited); every v1 component that survives is reused through the
record projection `IRec2.base : IRec d` (padded spans, marks, supports, forbidden windows, the
implicit shape, the cost κ1–κ10, provenance `FromFinal`, the v1 validity clauses (V1), (V3), (V4),
(L3), forbiddance).

## Changes applied

* **D2-1** (A2 P-5): **tie names** `TieName = (description, translate, role, copy)`, choice-free by
  their type (expansion, arm, target, tag and offset choices are not part of a name; they are summed
  at the row); `J` swaps the two roles of an O name and flips the copy of a P name (`JCopy`); INV-0:
  each row carries `nm : Option TieName`, and rows are identified by a global incidence id `rid`
  (one row per incidence, also for `u = v`).  `TieName` is a different type from the readout name
  of D7 (PROBE2-SYNTHESIS §2.9).  `tieNameData` instantiates the probe's `NameData`.
* **D2-2** (A2 P-6, P-7): the **arrow conventions** as a proved property of an `ArrowData` view of the
  rows (`arrowView`): `OwnSet`, `C1`, `CarrierWord` hold **by construction** (proved), and `C2`,
  `Land`, `C3`, `C4`, `CopyEdge` are the clause `ConvRows` of validity.  Guard (A-R2): the receiving
  row of a stretch hit is `carrier w`, a function of the terminal word only (`C3`).  Design rule P-7
  (never admit a same-word dependence as an arrow) is recorded in `ConvRows`' docstring.  Lemma E
  (zero diagonal) is then reused from `Probe2A2.ArrowData.Conv.edge_same_word` (`lemmaE2`).
* **D2-8** (A6/A4): the `IRec2` invariant `f ≥ ℓ₀`; (Z12) reads only at changes, so an implicit
  interval requests no read (`implicit_noRead2`, proved from `WF2`); `|D_I| ≤ 2` and `D_I = ∅` for D
  (`WF2`); a path-independent read universe (read ids are codes with no time index, the trials are
  indexed by a fixed finite code set in D6-HID); the guard "never `IRec.nk` on walls"
  (`IRec2.nk2 : Option`, names are never walls).
* **D6-UNIV** (v1 §6.3, R7, R11, P2): `univ2` is assembled from the original placements of the (V8)
  coefficient (D6a finals of each) and the decorations of each final (`UnivGen`), filtered by
  provenance from the generator and by `WF2` (alignment of the row data, `f ≥ ℓ₀`,
  κ6 = edges of the union of the legs, `aux ≤ C_aux·cost`, reads only at changes, the implicit
  emission bound, supports within `[0, t]`).
* **D-6** (PRED C1, C2) with **D2-7** (FIX-6′): the **formal optional list** `optForm2`: every
  optional item of `placement.md:49` ("either a whole component of directional rows with a cycle or
  one unhit directional forecast") at every numerical position, with supports avoiding the end
  sentinels, using **no** test of validity, cleanliness, gaps, the permanent set, required items or
  the actual cap; one entry per atomic alternative (each record carries one coefficient term and one
  (B22) alternative per row, so different alternatives are different records, hence different
  entries).
* Φ v2 (`phi2`, `phiCoef2`): v1's formula over the v2 records with validity `ValidR2`.

## Statement review (2026-12-23) changes applied here (design log §13)

* **HIGH-1 (D2-2 coupling).** The `RowX` arrow annotations are now **coupled** to the v1 arrow data
  that Φ uses: `WF2` requires, row by row (`RowCouple`), `out = none ↔ tgt = none`,
  `out = mat ↔ ch = mat`, demand outs `↔ ch ∈ {phys, aux}`, a set demand carries its declared
  set (`decl.isSome`), `out = dstr w → tgt = some w`, a receiving row for every non-wall arrow, and `wd` = the code of the
  row's own word (`IRec.rowWord`: words are coded by their marks); all rows of a record lie in one
  copy.  `ValidR2` requires that a receiving row lies in the record whose mark is the row's target,
  that a demand is a wall demand exactly when its receiving owner is a wall, and distinct marks.
  The bridge `arr2 ↔ view edge` is the frozen node `arr2_view`; non-vacuity (a same-word stretch
  hit landing on the carrier inside a valid placement) is the frozen node `selfhit_instance`.
* **(V4) self-arrows.** v1 `ValidR` demands a receiving owner `j ≠ i`, which excludes the loops
  through the own preceding stretch that the source allows (`cover.md:50`: "A loop can occur
  through the preceding stretch"; `cover.md:62`: "Both members of an ordinary pair can hit their
  own stretch"; A2-VERDICT §3 "own stretch | B → A and A → A").  `ValidR2` restates the v1 clauses
  with (V4) "the receiving owner is present" (possibly the record itself); the other v1 clauses are
  verbatim.
* **HIGH-2 ((Z12) codes).** `UnivGen.posRd/posLb` and `CodeLocal` are **removed** (they time-indexed
  the (Z12) universe, against R-A6-2).  `RowX.rd`/`RowX.em` are now **relative, path-free
  descriptors**; the physical codes are path-dependent (`Vals2.Vals.rdCode/emCode`, `SCPhi2Vals`),
  and their locality is the named input `Vals2.Z12CodeAt`.

Reused: `SC.Phi.IRec` and all its v1 operations, `ValidR`, `ForbidsR`, `PermForbR`, `ell0`,
`PhiIn.monoU`, `PhiIn.sgnC`, `PhiIn.evalAt`, `PhiIn.expUZ`, `PhiIn.setE1`, `SCAn.A20.a20Wt/a20X/a20Y/a20C`,
`finals`, `IRec.FromFinal`; `Probe2A2.ArrowData`, `ArrowData.Conv`, `Conv.edge_same_word`,
`Conv.no_two_cycle`, `Probe2A2.NameData` (probe round 2).
-/

namespace CritFPTAS.SC.Phi

open Finset

variable {d : ℕ}

/-! ## 1. Tie names (D2-1) -/

/-- The role of a designated ordinary row (`ties.md:7`: "Name a designated ordinary row by its word
description, translate and role, including the copy in a doubled sum"): the two roles of an O word,
or a P word. -/
inductive Role
  | oA
  | oB
  | p
  deriving DecidableEq, Repr

/-- **A tie name** (D2-1; A2 P-5: "Names are choice-free: (description in the sense of (W3) and of the
list L, translate, role, copy)"): the (W3) description is the D6a history `Ev` list (translation
invariant, `SCPhiWords.Ev`). -/
structure TieName (d : ℕ) where
  desc : List (Ev d)
  tr : ℕ
  role : Role
  cp : Bool
  deriving DecidableEq

namespace TieName

/-- **The tie `J`** (`ties.md:7`: "A permutation `J` is an involution without fixed points on names,
pairing the two roles in an `O` word. The `P` names are paired with the identical name in the second
copy"). -/
def J (i : TieName d) : TieName d :=
  match i.role with
  | .oA => { i with role := .oB }
  | .oB => { i with role := .oA }
  | .p => { i with cp := !i.cp }

/-- A `P` name. -/
def isP (i : TieName d) : Prop := i.role = .p

/-- The word of a name (description and translate). -/
def word (i : TieName d) : List (Ev d) × ℕ := (i.desc, i.tr)

theorem J_invol (i : TieName d) : i.J.J = i := by
  cases i with
  | mk de tr ro cp => cases ro <;> simp [J]

theorem J_ne (i : TieName d) : i.J ≠ i := by
  cases i with
  | mk de tr ro cp =>
    cases ro <;> simp [J]

/-- **`JCopy`** (A2 P-5, L-3; `Probe2A2.JCopy`'s two clauses for this `J`): an `O` name is tied in its
own copy, a `P` name to the identical name of the other copy. -/
theorem jcopy (i : TieName d) : (¬ i.isP → i.J.cp = i.cp) ∧ (i.isP → i.J.cp ≠ i.cp ∧ i.J.isP) := by
  cases i with
  | mk de tr ro cp =>
    cases ro <;> cases cp <;> simp [J, isP]

/-- The probe's `NameData` for tie names (**proved** instance: `J` involutive and fixed-point free,
`O` ties inside a word and a copy, `P` ties across copies). -/
def tieNameData : Probe2A2.NameData (TieName d) (List (Ev d) × ℕ) where
  J := J
  J_invol := J_invol
  J_ne := J_ne
  isP := isP
  nWord := word
  nCopy := cp
  J_O := by
    intro i hi
    cases i with
    | mk de tr ro cp => cases ro <;> simp_all [J, isP, word]
  J_P := fun i hi => (jcopy i).2 hi

end TieName

/-! ## 2. Row data v2: the arrow view, the name and the (Z12) reads (D2-1, D2-2, D2-8) -/

/-- **The outgoing arrow of a row** (`cover.md:10–13`, 21–24; `Probe2A2.Out`): none (forecast or
stopped scalar), a scalar demand into the declared set `s` of a word, a scalar demand into the
preceding stretch of the terminal word `w`, a demand into a wall, or a matrix arrow. -/
inductive OutK
  | none
  | dset (s : ℕ)
  | dstr (w : ℕ)
  | wall
  | mat
  deriving DecidableEq, Repr

/-- **The v2 data of one row** (D2-1, D2-2, D2-8): its global incidence id `rid` (INV-0: one row per
incidence, also for `u = v`, `projection.md:134`), its word `wd` (the code of its own word, coupled
in `WF2`: `wd = IRec.rowWord`, words coded by their marks), its copy `cp` (`combination.md:103`), its
outgoing arrow `out` with the receiving row `rcv` (coupled to the v1 `RowD.ch/tgt/decl` in `WF2` and
`ValidR2`), its tie name `nm` (INV-0: at most one name per row), the (Z12) read `rd` it requests and
its (Z12) emitting labels `em`.  **`rd` and `em` are relative, path-free descriptors** (role, offset,
ordered prescription, cap, descriptor letters; statement review HIGH-2): the **physical** codes, with
their issuing vertex and no time index (A6/A4 R-A6-2), are path-dependent and are given by
`Vals2.Vals.rdCode/emCode`. -/
structure RowX (d : ℕ) where
  rid : ℕ
  wd : ℕ
  cp : Bool
  out : OutK
  rcv : Option ℕ
  nm : Option (TieName d)
  rd : Option ℕ
  em : List ℕ
  deriving DecidableEq

/-- The row with incidence id `r` in a row list. -/
def lookupR (rs : List (RowX d)) (r : ℕ) : Option (RowX d) := rs.find? fun x => decide (x.rid = r)

/-- The first row of word `w` in a row list (the "first carrier row of the terminal word",
`cover.md:32`). -/
def firstOfWord (rs : List (RowX d)) (w : ℕ) : Option (RowX d) :=
  rs.find? fun x => decide (x.wd = w)

/-- The arrow of one row as a `Probe2A2.Out` (receiving rows are real rows `Sum.inl`). -/
def outOf (x : RowX d) : Probe2A2.Out (ℕ ⊕ ℕ) ℕ ℕ :=
  match x.out, x.rcv with
  | .dset s, some r' => .demand (.set s) (.inl r')
  | .dstr w, some r' => .demand (.stretch w) (.inl r')
  | .wall, _ => .wall
  | .mat, some r' => .matrix (.inl r')
  | _, _ => .none

/-- The word of a view row. -/
def viewWord (rs : List (RowX d)) : ℕ ⊕ ℕ → ℕ
  | .inl r => ((lookupR rs r).map (·.wd)).getD 0
  | .inr w => w

/-- **The `ArrowData` view of a row list** (D2-2; A2 P-6: "as a proved property of a derived
`ArrowData` view of `SCPhiPlace.RowD`"): rows are the real rows `inl rid` and one virtual carrier
`inr w` per word without rows; a word's declared set is the word itself (`cover.md:23`: "Form
**one** set for each `O,P` word"; a `D` word has one row, whose own set is its word's), so `OwnSet`
and `C1` hold by construction; the carrier of `w` is its first row (`cover.md:32`). -/
def arrowView (rs : List (RowX d)) : Probe2A2.ArrowData (ℕ ⊕ ℕ) ℕ ℕ where
  word := viewWord rs
  setWord := id
  ownSet := viewWord rs
  carrier := fun w =>
    match firstOfWord rs w with
    | some x => .inl x.rid
    | none => .inr w
  out := fun
    | .inl r => ((lookupR rs r).map outOf).getD .none
    | .inr _ => .none
  copy := fun
    | .inl r => ((lookupR rs r).map (·.cp)).getD false
    | .inr _ => false

/-- **The conventions that are not automatic** (D2-2; A2 P-6: C2 "a demand targets a different set
(`cover.md:32`)"; Land "union landing at the first constituent (`cover.md:32`)"; C3 "a stretch hit
goes to carrier(W), a function of the terminal word only (`cover.md:32`; `geometry.md:93`)"; C4 "no
same-word matrix match, including `u = v` (`cover.md:28`)"; CopyEdge (`combination.md:103`)).
Design rule **P-7** (A2-VERDICT §6, B ZD-8): a genuine same-word dependence found by K-ID is absorbed
into the word's own multiplier as a fixed-description local factor, never admitted as an arrow. -/
def ConvRows (rs : List (RowX d)) : Prop :=
  (arrowView rs).C2 ∧ (arrowView rs).Land ∧ (arrowView rs).C3 ∧ (arrowView rs).C4 ∧
    (arrowView rs).CopyEdge

/-- `OwnSet` holds by construction (**proved**). -/
theorem arrowView_own (rs : List (RowX d)) : (arrowView rs).OwnSet := fun _ => rfl

/-- `C1` holds by construction (**proved**). -/
theorem arrowView_c1 (rs : List (RowX d)) : (arrowView rs).C1 := fun _ _ h => h

/-- With distinct incidence ids, the row found at an id is the row itself (**proved**). -/
theorem lookupR_of_mem {rs : List (RowX d)} (hnd : (rs.map (·.rid)).Nodup) {x : RowX d}
    (hx : x ∈ rs) : lookupR rs x.rid = some x := by
  induction rs with
  | nil => simp at hx
  | cons y ys ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    unfold lookupR
    rcases List.mem_cons.mp hx with rfl | hx'
    · simp
    · have hne : y.rid ≠ x.rid := fun h => hnd.1 ⟨x, hx', h.symm⟩
      rw [List.find?_cons_of_neg (by simpa using hne)]
      exact ih hnd.2 hx'

/-- `CarrierWord` holds by construction once incidence ids are distinct (**proved**). -/
theorem arrowView_carrierWord {rs : List (RowX d)} (hnd : (rs.map (·.rid)).Nodup) :
    (arrowView rs).CarrierWord := by
  intro w
  show viewWord rs ((arrowView rs).carrier w) = w
  simp only [arrowView]
  cases hf : firstOfWord rs w with
  | none => rfl
  | some x =>
    have hx : x ∈ rs := List.mem_of_find?_eq_some hf
    have hw : x.wd = w := by simpa using List.find?_some hf
    simp [viewWord, lookupR_of_mem hnd hx, hw]

/-- **The seven conventions of the view** (**proved** from `ConvRows` and distinct ids). -/
theorem arrowView_conv {rs : List (RowX d)} (hnd : (rs.map (·.rid)).Nodup) (h : ConvRows rs) :
    (arrowView rs).Conv :=
  ⟨arrowView_own rs, arrowView_c1 rs, h.1, h.2.1, h.2.2.1, arrowView_carrierWord hnd, h.2.2.2.1⟩

/-- **Lemma E for the rows of a term** (**proved**; reuse of `Probe2A2.ArrowData.Conv.edge_same_word`;
`cover.md:62`, `geometry.md:93`): an arrow between two rows of one word lands on that word's first
carrier. -/
theorem lemmaE2 {rs : List (RowX d)} (hnd : (rs.map (·.rid)).Nodup) (h : ConvRows rs)
    {a b : ℕ ⊕ ℕ} (hw : (arrowView rs).word a = (arrowView rs).word b)
    (he : (arrowView rs).edge a b) : b = (arrowView rs).carrier ((arrowView rs).word b) :=
  (arrowView_conv hnd h).edge_same_word hw he

/-- **Corollary E2 for the rows of a term** (**proved**): two distinct rows of one word never form a
two-cycle (the zero diagonal `K_{i,Ji} = 0` for O names, A2.1). -/
theorem no_two_cycle2 {rs : List (RowX d)} (hnd : (rs.map (·.rid)).Nodup) (h : ConvRows rs)
    {a b : ℕ ⊕ ℕ} (hw : (arrowView rs).word a = (arrowView rs).word b) (hne : a ≠ b) :
    ¬ ((arrowView rs).edge a b ∧ (arrowView rs).edge b a) :=
  (arrowView_conv hnd h).no_two_cycle hw hne

/-- **Weakly connected rows lie in one copy** (**proved**; reuse of `ArrowData.conn_same_copy`;
A2.5: "There are no arrows between copies"). -/
theorem conn_same_copy2 {rs : List (RowX d)} (h : ConvRows rs) {x y : ℕ ⊕ ℕ}
    (hc : (arrowView rs).Conn x y) : (arrowView rs).copy x = (arrowView rs).copy y :=
  (arrowView rs).conn_same_copy h.2.2.2.2 hc

/-- **INV-0, the name map of the view** (A2 P-5: "`nm : Row → Option Name`"). -/
def nmView (rs : List (RowX d)) : ℕ ⊕ ℕ → Option (TieName d)
  | .inl r => (lookupR rs r).bind (·.nm)
  | .inr _ => none

/-! ## 3. Interval records v2 -/

/-- **An interval record, version 2**: the v1 record (all its v1 operations are reused) with one
v2 row datum per row (aligned, `WF2`). -/
structure IRec2 (d : ℕ) where
  base : IRec d
  rx : List (RowX d)
  deriving DecidableEq

namespace IRec2

variable (I : IRec2 d)

/-- The (Z12) reads requested by the record (FIX-1: "RD4/records: `Σ_{a∈R(rec)} ℓ_a`"). -/
def reads : Finset ℕ := (I.rx.filterMap (·.rd)).toFinset

/-- The (Z12) emitting labels of the record (`shortening.md:153`: "`D` is the set of actual emitting
labels"). -/
def emits : Finset ℕ := (I.rx.flatMap (·.em)).toFinset

/-- The words of the record's rows. -/
def words : Finset ℕ := (I.rx.map (·.wd)).toFinset

/-- The incidence ids of the record's rows. -/
def rids : List ℕ := I.rx.map (·.rid)

/-- **The name kind, guarded** (D2-8 nit: "`SCPhiRead.IRec.nk` maps `.wall` to `.O`. It must not be
used on wall records"): `none` on walls. -/
def nk2 : Option (NK d) := if I.base.tkind = .wall then none else some I.base.nk

end IRec2

/-- The edges of a vertex list (consecutive pairs, unordered). -/
def legEdges (A : List ℕ) : List (Sym2 ℕ) := (A.zip A.tail).map fun p => Sym2.mk p.1 p.2

/-- **κ6 of a row from its legs** (P2 (i) obligation: "`traj` = the number of edges of the union of
`legs`"; W-L §4.4 κ6: "edges of the union of the trajectories supplied to the row"). -/
def legsEdgeCount (r : RowD) : ℕ := (r.legs.flatMap legEdges).toFinset.card

/-- **The word code of a row of a record** (statement review HIGH-1 (a): "`x.wd` is the code of the
row's own stretch member or terminal"): words are coded by their marks (`cover.md` §1: "A mark of a
D word is its issuing pivot … an O or P word's mark is its first path site, possibly the predecessor
pin"); a row belongs to the stretch member whose specified span contains its issuing position (R04
(D3): a row is issued inside its owner's span), and otherwise to the terminal. -/
def IRec.rowWord (I : IRec d) (r : RowD) : ℕ :=
  match (I.str.zip I.strPiv).find? (fun q => decide (q.1.s ≤ r.pos ∧ r.pos ≤ q.1.e)) with
  | some q => q.2
  | none => I.tmark

/-- **The coupling of a row's v2 arrow annotation to its v1 arrow data** (statement review HIGH-1
(a); `cover.md:10–13`: "Each row is a forecast, a stopped scalar, a physical output, an auxiliary
output or a matrix row … a scalar demand draws one arrow … a matrix row its obligatory arrow"):
* no arrow exactly when the v1 row has no target;
* a matrix arrow exactly for a matrix row;
* a demand (into a set, a stretch or a wall) exactly for a physical or auxiliary output;
* a demand into a declared set carries its declared set (`RowD.decl`, the code of the receiving
  star or ball, v1 P2 (i)).  The review's literal "`decl` is the set code of word `s`" is **not**
  imposed: `decl` codes the receiving constituent (a star `N[v_k]` or a trajectory ball), and forcing
  it to the word code would merge terms that differ only in that constituent (v1 P2 (i): "terms
  differing only in these data are distinct records"); the word `s` of the set is pinned instead by
  `Land` (`ConvRows`) and the receiving-record clause of `ValidR2`;
* a stretch demand into the stretch of the terminal word `w` targets the owner with mark `w`;
* every non-wall arrow has a receiving row (walls are sinks, `cover.md:22`);
* the row's word code is the code of its own stretch member or terminal (`IRec.rowWord`). -/
def RowCouple (I : IRec d) (r : RowD) (x : RowX d) : Prop :=
  (x.out = OutK.none ↔ r.tgt = none) ∧
  (x.out = OutK.mat ↔ r.ch = RowCh.mat) ∧
  (((∃ s, x.out = OutK.dset s) ∨ (∃ w, x.out = OutK.dstr w) ∨ x.out = OutK.wall) ↔
    (r.ch = RowCh.phys ∨ r.ch = RowCh.aux)) ∧
  (∀ s, x.out = OutK.dset s → r.decl.isSome) ∧
  (∀ w, x.out = OutK.dstr w → r.tgt = some w) ∧
  (x.out ≠ OutK.none → x.out ≠ OutK.wall → x.rcv.isSome) ∧
  x.wd = I.rowWord r

/-- **Well-formedness of a v2 record at horizon `t`** (D6-UNIV; each clause is a definitional freeze
with its source):
* the row data are aligned with the rows;
* **`f ≥ ℓ₀`** (A6/A4 nit: "Free words lie at least `g` from the end sentinels … so `f ≥ ℓ₀`. D6
  should record `f ≥ ℓ₀` as an `IRec` invariant"), and a nonempty specified span `f ≤ l`;
* **κ6 = edges of the union of the legs** (P2 (i), above);
* **`aux ≤ C_aux · cost`** (v1 R7; `packets.md:27`: auxiliary lengths `O(q)` at cost `q`);
* **reads only at changes** (FIX-1: "an implicit interval requests no read (`packets.md:85, 98`)";
  a (Z12) read is requested by a (Z4) change `D_O`);
* **the implicit emission bound** (FIX-1: "Its (Z12) factor is `emitProd(D_I)` over its `≤ 2`
  ordinary labels"; `implicit_noRead`: "`Dset I ⊆` the ordinary roles of the terminal (card `≤ 2`,
  and `0` for D)"); these bounds are on the **relative descriptors**; the physical codes are their
  images (`Vals2.Vals.rdCode/emCode`), so the bounds transfer (`Vals2.implicit_noRead_code`).  That
  the emitting labels of an implicit interval are the `≤ 2` ordinary roles of its terminal is a
  **generator obligation** (owner D6-UNIV / SC-SHORTENING §4; statement review LOW-6 (a));
* the support lies in the path positions `[0, t]` (v1 P4 (a));
* **the arrow coupling** `RowCouple` for every aligned pair (row, v2 datum) (statement review
  HIGH-1 (a));
* **one copy per record** (`combination.md:103`; statement review HIGH-1 (a): "`x.cp` is the
  record's copy"). -/
def WF2 (K : PhiConst2) (t : ℕ) (I : IRec2 d) : Prop :=
  I.rx.length = I.base.rows.length ∧ ell0 ≤ I.base.first ∧ I.base.first ≤ I.base.last ∧
    (∀ r ∈ I.base.rows, r.traj = legsEdgeCount r) ∧
    I.base.aux ≤ K.Caux * I.base.cost K.toV1 ∧
    (∀ p ∈ I.base.rows.zip I.rx, p.2.rd.isSome → p.1.term = .z4) ∧
    (I.base.implicitShape = true → I.emits.card ≤ 2 ∧ (I.base.tkind = .D → I.emits = ∅)) ∧
    I.base.supp K.toV1 ⊆ range (t + 1) ∧
    (∀ q ∈ I.base.rows.zip I.rx, RowCouple I.base q.1 q.2) ∧
    (∀ x ∈ I.rx, ∀ y ∈ I.rx, x.cp = y.cp)

/-- **`implicit_noRead`** (**proved**; A6/A4 §5.1: "`implicitShape I` implies `Rset I = ∅` (no `.z4`,
hence no read), and `Dset I ⊆` the ordinary roles of the terminal (card `≤ 2`, and `0` for D)"): a
well-formed implicit-shaped record requests no (Z12) read and has at most two emitting labels, none
for class D. -/
theorem implicit_noRead2 {K : PhiConst2} {t : ℕ} {I : IRec2 d} (hI : WF2 K t I)
    (hshape : I.base.implicitShape = true) :
    I.reads = ∅ ∧ I.emits.card ≤ 2 ∧ (I.base.tkind = .D → I.emits = ∅) := by
  obtain ⟨hlen, -, -, -, -, hrd, hem, -⟩ := hI
  refine ⟨?_, hem hshape⟩
  have hst : ∀ r ∈ I.base.rows, r.term = .static := by
    intro r hr
    have hall : I.base.rows.all RowD.isStatic = true := by
      unfold IRec.implicitShape at hshape
      simp only [Bool.and_eq_true] at hshape
      exact hshape.1.1.2
    have := List.all_eq_true.mp hall r hr
    unfold RowD.isStatic at this
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    exact this.1.1.1
  unfold IRec2.reads
  rw [List.toFinset_eq_empty_iff, List.filterMap_eq_nil_iff]
  intro x hx
  cases hxr : x.rd with
  | none => rfl
  | some a =>
    exfalso
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    have hi' : i < I.base.rows.length := hlen ▸ hi
    have hmem : (I.base.rows[i], I.rx[i]) ∈ I.base.rows.zip I.rx := by
      have := List.getElem_mem (l := I.base.rows.zip I.rx) (n := i) (by simp [hi, hi'])
      simpa [List.getElem_zip] using this
    have hz := hrd _ hmem (by simp [hxr])
    have := hst _ (List.getElem_mem hi')
    simp_all

/-! ## 4. The record universe (D6-UNIV) -/

/-- **The generators of the universe** (D6-UNIV; v1 §6.3: "the finite universe of interval records:
D6a finals over the original intervals of the (V8) coefficient (pivots §4 grouping), decorated by
row choices, D6c terms, (B22) alternatives and arrows over the projection-tree geometry"): the
original placements of the (V8) coefficient (owner SC-WORDS / pivots §4), and for each final
placement the finite set of its decorated records (owner SC-PROJECTION / SC-COVER: rows, legs,
arrows, declared sets, the codes of the row data). -/
structure UnivGen (d : ℕ) where
  orig : Finset (List (Item d))
  decor : List (Item d) → Finset (IRec2 d)

/-- **Provenance from the generator** (v1 R11: "The true universe must restrict them to the original
intervals of the (V8) coefficient"; W-L §4.3 item 1): the record comes from a final of the D6a
execution of one of the original placements. -/
def ProvGen (K : PhiConst2) (Gn : UnivGen d) (I : IRec2 d) : Prop :=
  ∃ src ∈ Gn.orig, ∃ f : List (Item d), some f ∈ finals K.g src ∧ I.base.FromFinal f

open Classical in
/-- **The record universe at horizon `t`** (D6-UNIV): the decorated records of all D6a finals of the
(V8) original placements, with provenance from the generator and well-formed at horizon `t`.  (The
v0 filter `CodeLocal`, which time-indexed the (Z12) codes, is removed: statement review HIGH-2.) -/
noncomputable def univ2 (K : PhiConst2) (Gn : UnivGen d) (t : ℕ) : Finset (IRec2 d) :=
  (Gn.orig.biUnion fun src => ((finals K.g src).filterMap id).toFinset.biUnion Gn.decor).filter
    fun I => ProvGen K Gn I ∧ WF2 K t I

theorem mem_univ2 {K : PhiConst2} {Gn : UnivGen d} {t : ℕ} {I : IRec2 d} (h : I ∈ univ2 K Gn t) :
    ProvGen K Gn I ∧ WF2 K t I := by
  classical
  unfold univ2 at h
  exact (Finset.mem_filter.mp h).2

/-- Generator provenance is v1 provenance once the originals are valid initial configurations
(**proved**; `orig_init` is the SC-WORDS generator fact). -/
theorem provGen_provOK {K : PhiConst2} {Gn : UnivGen d}
    (horig : ∀ src ∈ Gn.orig, InitOK K.g K.c1WL src) {I : IRec2 d} (h : ProvGen K Gn I) :
    I.base.ProvOK K.toV1 := by
  obtain ⟨src, hsrc, f, hf, hff⟩ := h
  exact ⟨src, f, horig src hsrc, hf, hff⟩

/-! ## 5. The formal optional list (D-6: PRED C1, C2; D2-7: FIX-6′) -/

/-- An arrow from record `I` to record `J` (J6: an arrow is the receiving owner's mark). -/
def arr2 (I J : IRec2 d) : Prop := J.base.tmark ∈ I.base.tgts

/-- **The shape of an optional item** (`placement.md:49`: "An optional item is either a whole component
of directional rows with a cycle or one unhit directional forecast"): all records directional
(terminal kind `D`), and either one record with a forecast row that receives no arrow, or an
arrow-connected family containing a directed cycle.  ("Unhit" is read as "no arrow from the item to
itself"; statement review NIT (4): confirming this against `placement.md:49` / W-L §4.3, or moving the
unhit test to the term level, is owed by PRED-X / K-ID.) -/
def OptShape (C : Finset (IRec2 d)) : Prop :=
  (∀ I ∈ C, I.base.tkind = .D) ∧
    ((∃ I, C = {I} ∧ (∃ r ∈ I.base.rows, r.ch = .fore) ∧ ¬ arr2 I I) ∨
      (C.Nonempty ∧
        (∀ I ∈ C, ∀ J ∈ C,
          Relation.ReflTransGen (fun a b => a ∈ C ∧ b ∈ C ∧ (arr2 a b ∨ arr2 b a)) I J) ∧
        ∃ I ∈ C, Relation.TransGen (fun a b => a ∈ C ∧ b ∈ C ∧ arr2 a b) I I))

open Classical in
/-- **The formal optional list `𝒪^form`** (D-6; PRED-VERDICT §3: "It contains every optional item of
`placement.md:49` at every numerical position … whose support avoids the end sentinels (C2) … with
**no** test of cleanliness, gaps, permanent set, required items or actual cap; with all (B22)
alternatives"; FIX-6′: "one entry per atomic alternative"): all optional-item shapes of formal
records of the universe whose supports avoid the end sentinels `0` and `t`.  No validity test is
applied. -/
noncomputable def optForm2 (K : PhiConst2) (Gn : UnivGen d) (t : ℕ) : Finset (Finset (IRec2 d)) :=
  (univ2 K Gn t).powerset.filter fun C => OptShape C ∧ ∀ I ∈ C, I.base.supp K.toV1 ⊆ Ioo 0 t

/-! ## 5′. Readout names refined by `k` (D2-10; used by D6-VALS and D7 v2) -/

/-- **A readout name, version 2** (D2-10): the terminal site (the terminal mark), the numerical shape
(padded start, padded length, offset, stretch marks), the type, and the refinement `(k, l, G)`. -/
structure NameKey (d : ℕ) where
  site : ℕ
  st : ℕ
  len : ℕ
  off : ℕ
  marks : List ℕ
  kind : NK d
  k : ℕ
  l : ℕ
  G : ℕ
  deriving DecidableEq

/-- The key of a record. -/
def IRec2.key (K : PhiConst2) (I : IRec2 d) : NameKey d :=
  ⟨I.base.tmark, I.base.padStart, I.base.padLen K.toV1, I.base.offS K.toV1, I.base.strPiv,
    I.base.nk, I.base.kDeg, I.base.lCont, I.base.Gst⟩

namespace NameKey

variable (n : NameKey d)

/-- The shape `(k, l, G)` of (R18) (M2's `nShape`). -/
def shape : ℕ × ℕ × ℕ := (n.k, n.l, n.G)

/-- The padded positions `[st, st + len − 1]`. -/
def padPos : Finset ℕ := Ico n.st (n.st + n.len)

/-- The marks: the stretch pivots and the terminal site. -/
def markSet : Finset ℕ := insert n.site n.marks.toFinset

/-- **The scheduled interval of a name** (v1 `IRec.schedIv` formula on the key; `readout.md` §1). -/
def schedIv (t H : ℕ) : Option (AH.SchedInterval (t + 1) H) :=
  if h : n.st < t + 1 ∧ 1 ≤ n.len ∧ n.len ≤ H ∧ n.off < n.len ∧ n.st + n.len ≤ t + 1 then
    some ⟨(⟨n.st, h.1⟩,
      ⟨(⟨n.len, Nat.lt_succ_of_le h.2.2.1⟩,
        ⟨n.off, Nat.lt_succ_of_le (le_trans (Nat.le_of_lt h.2.2.2.1) h.2.2.1)⟩,
        decide (∃ x, n.kind = NK.D x)), ⟨h.2.1, h.2.2.2.1⟩⟩), h.2.2.2.2⟩
  else none

end NameKey

/-! ## 6. Validity v2 and Φ v2 -/

/-- The rows of a recorded family (in any enumeration order; under word locality the carrier of a
word does not depend on it). -/
noncomputable def rowsOf {ι : Type*} (π : ι → IRec2 d) (R : Finset ι) : List (RowX d) :=
  R.toList.flatMap fun i => (π i).rx

/-- **Validity of a recorded configuration, version 2** (W-D §2.1; the v1 `ValidR` clauses restated
on the base records, with (V4) allowing self-arrows; statement review of `d6phi2`, design log §13):
1. (V1) "the padded spans are pairwise disjoint" (v1, verbatim);
2. (V3) "every chosen (B22) alternative satisfies its absence test" (v1, verbatim);
3. (V4) every physical, auxiliary or matrix row carries its arrow target (v1, verbatim);
4. (V4) "the receiving owner is present": **possibly the record itself** (v1 required `j ≠ i`, which
   excludes the loops through the own preceding stretch, `cover.md:50, 62`);
5. (L3) a recorded implicit-shaped interval has an incoming arrow (v1, verbatim);
6. (V5) the filters, pairwise along arrows (v1 P2 (iii)), on the v2 records;
7. INV-0: distinct incidence ids within each record;
8. INV-0: distinct incidence ids across records;
9. word locality: the rows of one word lie in one record;
10. distinct records have distinct marks (cover §1: a mark identifies its owner; with ConvP.2,
    marks lie in padded spans, so this follows from (V1) for records with provenance);
11. **a receiving row lies in the record whose mark is the row's arrow target** (statement review
    HIGH-1 (b));
12. **a demand is a wall demand exactly when its receiving owner is a wall** (`cover.md:22`: walls
    are sinks; statement review HIGH-1 (b));
13. the arrow conventions `ConvRows` (D2-2). -/
def ValidR2 {ι : Type*} (K : PhiConst2) (π : ι → IRec2 d) (filt : IRec2 d → IRec2 d → Prop)
    (R : Finset ι) : Prop :=
  (∀ i ∈ R, ∀ j ∈ R, i ≠ j → Disjoint ((π i).base.pad K.toV1) ((π j).base.pad K.toV1)) ∧
    (∀ i ∈ R, ∀ j ∈ R, Disjoint (π j).base.marks (π i).base.forb) ∧
    (∀ i ∈ R, ∀ r ∈ (π i).base.rows, r.ch = .phys ∨ r.ch = .aux ∨ r.ch = .mat → r.tgt.isSome) ∧
    (∀ i ∈ R, ∀ a ∈ (π i).base.tgts, ∃ j ∈ R, (π j).base.tmark = a) ∧
    (∀ i ∈ R, (π i).base.implicitShape = true → ∃ j ∈ R, (π i).base.tmark ∈ (π j).base.tgts) ∧
    (∀ i ∈ R, ∀ j ∈ R, (i = j ∨ (π j).base.tmark ∈ (π i).base.tgts) → filt (π i) (π j)) ∧
    (∀ i ∈ R, (π i).rids.Nodup) ∧
    (∀ i ∈ R, ∀ j ∈ R, i ≠ j → Disjoint (π i).rids.toFinset (π j).rids.toFinset) ∧
    (∀ i ∈ R, ∀ j ∈ R, i ≠ j → Disjoint (π i).words (π j).words) ∧
    (∀ i ∈ R, ∀ j ∈ R, (π i).base.tmark = (π j).base.tmark → i = j) ∧
    (∀ i ∈ R, ∀ q ∈ (π i).base.rows.zip (π i).rx, ∀ r' : ℕ, q.2.rcv = some r' →
      ∃ j ∈ R, r' ∈ (π j).rids ∧ q.1.tgt = some (π j).base.tmark) ∧
    (∀ i ∈ R, ∀ q ∈ (π i).base.rows.zip (π i).rx, ∀ j ∈ R, q.1.tgt = some (π j).base.tmark →
      (q.2.out = OutK.wall ↔ (π j).base.tkind = OKind.wall)) ∧
    ConvRows (rowsOf π R)

/-- With distinct incidence ids within and across records, the rows of a family have distinct ids
(**proved**). -/
theorem rowsOf_nodup {ι : Type*} {π : ι → IRec2 d} {R : Finset ι}
    (h1 : ∀ i ∈ R, (π i).rids.Nodup)
    (h2 : ∀ i ∈ R, ∀ j ∈ R, i ≠ j → Disjoint (π i).rids.toFinset (π j).rids.toFinset) :
    ((rowsOf π R).map (·.rid)).Nodup := by
  classical
  unfold rowsOf
  rw [List.map_flatMap, List.nodup_flatMap]
  refine ⟨fun i hi => h1 i (Finset.mem_toList.mp hi), ?_⟩
  refine List.Pairwise.imp_of_mem ?_ (Finset.nodup_toList R)
  intro i j hi hj hij
  exact List.disjoint_toFinset_iff_disjoint.mp
    (h2 i (Finset.mem_toList.mp hi) j (Finset.mem_toList.mp hj) hij)

/-- **Lemma E for the rows of a valid placement** (**proved** from `lemmaE2` and `rowsOf_nodup`): in the
arrow view of a valid placement, an arrow between two rows of one word lands on that word's first
carrier.  With the bridge `arr2_view` (frozen node) and the coupling of `WF2`/`ValidR2`, the view's
arrows are Φ's arrows. -/
theorem lemmaE_valid {ι : Type*} {K : PhiConst2} {π : ι → IRec2 d}
    {filt : IRec2 d → IRec2 d → Prop} {R : Finset ι} (hv : ValidR2 K π filt R) {a b : ℕ ⊕ ℕ}
    (hw : (arrowView (rowsOf π R)).word a = (arrowView (rowsOf π R)).word b)
    (he : (arrowView (rowsOf π R)).edge a b) :
    b = (arrowView (rowsOf π R)).carrier ((arrowView (rowsOf π R)).word b) :=
  lemmaE2 (rowsOf_nodup hv.2.2.2.2.2.2.1 hv.2.2.2.2.2.2.2.1) hv.2.2.2.2.2.2.2.2.2.2.2.2 hw he

/-- **Validity of a placement `(R, D)`, version 2** (W-D (L2), with `ValidR2`; v1 forbiddance reused). -/
def PValidR2 {ι κ : Type*} (K : PhiConst2) (π : ι → IRec2 d) (ρ : κ → IRec2 d)
    (filt : IRec2 d → IRec2 d → Prop) (obs : Finset ℕ) (R : Finset ι) (D : Finset κ) : Prop :=
  ValidR2 K π filt R ∧
    ((D : Set κ).Pairwise fun a b => Disjoint ((ρ a).base.pad K.toV1) ((ρ b).base.pad K.toV1)) ∧
    ∀ a ∈ D, ¬ (PermForbR K.toV1 obs (ρ a).base ∨ ∃ i ∈ R, ForbidsR K.toV1 (π i).base (ρ a).base)

/-- **The input bundle of Φ v2** (data only, no `Prop` field): as v1 `PhiIn`, over v2 records.  The
consumer fills it from the definitional nodes: `U` from D6-UNIV (`univ2`), `Hid`/`μH` from D6-HID,
`dem`/`oth`/`filt`/`val` from D6-VALS (`SCPhi2Vals`). -/
structure PhiIn2 (d : ℕ) (Pth : Type) where
  Hid : Type
  [msH : MeasurableSpace Hid]
  μH : MeasureTheory.Measure Hid
  U : Finset (IRec2 d)
  obs : Pth → Finset ℕ
  Tag : Type
  [fTag : Fintype Tag]
  [dTag : DecidableEq Tag]
  dem : Pth → Hid → IRec2 d → Tag → ℕ
  oth : Pth → Hid → IRec2 d → Tag → ℕ
  filt : Pth → Hid → IRec2 d → IRec2 d → Prop
  val : Pth → IRec2 d → Hid → ℂ → ℂ

attribute [instance] PhiIn2.msH PhiIn2.fTag PhiIn2.dTag

namespace PhiIn2

variable {Pth : Type} (K : PhiConst2) (In : PhiIn2 d Pth)

/-- The (A20)-fin hidden data (as v1). -/
abbrev A20H := In.Tag → Fin (2 * K.M20 + 1) × Fin (2 * K.M20 + 1)

/-- The (A20)-fin law (as v1). -/
noncomputable def a20Law (a : In.A20H K) : ℝ :=
  ∏ τ, SCAn.A20.a20Wt K.ε0 (SCAn.A20.a20C K.ε0) K.M20 (a τ)

/-- The (A20) factor of a record (as v1). -/
noncomputable def a20Fac (p : Pth) (I : IRec2 d) (η : In.Hid) (a : In.A20H K) : ℂ :=
  ∏ τ, SCAn.A20.a20X (SCAn.A20.a20C K.ε0) K.M20 (a τ) ^ In.dem p η I τ *
    SCAn.A20.a20Y K.ε0 K.M20 (a τ) ^ In.oth p η I τ

/-- The weight of a record (as v1, W-L §4.5). -/
noncomputable def wFun (p : Pth) (I : IRec2 d) (η : In.Hid) (a : In.A20H K) (v : ℂ) :
    MvPolynomial (Fin 6) ℂ :=
  MvPolynomial.C (PhiIn.sgnC I.base.sgn * In.val p I η v * In.a20Fac K p I η a) *
    PhiIn.monoU I.base.udeg * MvPolynomial.X 3 ^ I.base.cost K.toV1 * MvPolynomial.X 5 ^ I.base.aux

/-- The recorded universe at horizon `t` (as v1 P4 (a)). -/
noncomputable def pieceSet (t : ℕ) : Finset (IRec2 d) := by
  classical exact In.U.filter fun I => I.base.supp K.toV1 ⊆ range (t + 1)

/-- The names at horizon `t`: implicit-shaped records. -/
noncomputable def nameSet (t : ℕ) : Finset (IRec2 d) := by
  classical exact (In.pieceSet K t).filter fun I => I.base.implicitShape = true

open Classical in
/-- **The placement sum, version 2** (v1 `phiPoly` with `PValidR2`). -/
noncomputable def phiPoly (t : ℕ) (p : Pth) (η : In.Hid) (a : In.A20H K) (v : ℂ) :
    MvPolynomial (Fin 6) ℂ :=
  ∑ R ∈ (In.pieceSet K t).powerset, ∑ D ∈ (In.nameSet K t).powerset,
    if PValidR2 K id id (In.filt p η) (In.obs p) R D then
      (∏ I ∈ R, In.wFun K p I η a v) * ∏ J ∈ D, In.wFun K p J η a v
    else 0

/-- **Φ, version 2** (W-L §4.5 in placement form; v1 `phi` over v2 records). -/
noncomputable def phi (t : ℕ) (ext : ℝ) (p : Pth) (u : Fin 3 → ℂ) (z v : ℂ) : ℂ :=
  (ext : ℂ) * ∫ η, ∑ a : In.A20H K, (In.a20Law K a : ℂ) *
    MvPolynomial.aeval (PhiIn.evalAt u z v) (In.phiPoly K t p η a v) ∂In.μH

/-- **`[u^α z^k] Φ` v2 as a function of `v`** (M2's `Φv`). -/
noncomputable def phiCoef (t : ℕ) (ext : ℝ) (p : Pth) (α : ℕ × ℕ × ℕ) (k : ℕ) (v : ℂ) : ℂ :=
  (ext : ℂ) * ∫ η, ∑ a : In.A20H K, (In.a20Law K a : ℂ) *
    AddMonoidAlgebra.coeff (PhiIn.setE1 (In.phiPoly K t p η a v)) (PhiIn.expUZ α k) ∂In.μH

/-- Names are never walls (**proved**; the guard of D2-8: `nk` is applied to names only). -/
theorem nameSet_not_wall {t : ℕ} {I : IRec2 d} (h : I ∈ In.nameSet K t) :
    I.base.tkind ≠ .wall := by
  classical
  unfold nameSet at h
  have hs := (Finset.mem_filter.mp h).2
  intro hw
  unfold IRec.implicitShape at hs
  simp [hw] at hs

end PhiIn2

end CritFPTAS.SC.Phi
