import CritFPTAS.SCShortFinal
import CritFPTAS.SCB25Final
import CritFPTAS.SCHrelFinal
import CritFPTAS.SCPhi3Valid
import CritFPTAS.d6phi2Final

/-!
# ConcreteC GEOM-INST: definitions (`ConcreteCDefs`, sorry-free)

Line `concretec` (rows C01–C18 of `reports/COMP-OWNERS.md` §2.3, brief §4.3). Design log:
`reports/CONCRETEC-design.md`. This module holds only fixed definitions and `Prop`s (P16).

## The one concrete construction (row C01)

`fgeom P w R : FGeom V` is the cover §4 filter record of the term `R` (a finite family of D6 v2/v3
interval records, `SCPhi2Place.IRec2`) on the bare path of `w`:
* graph `P.GS`, horizon `N = t`, backbone `SCB25.bareVtx P w` (the off-by-one-free bare path,
  `SCB25Defs.lean:56`; `Vals2.pathVtx` is not used, `not_pathSimple`);
* owners = the constituents of the records (stretch members `k < str.length`, terminal
  `k = str.length`), with the spans, kinds and marks of the records (`cover.md:7`);
* obstacles `Obs` = the permanent set `SCB25.permBare P w` (= `SCB25.piBare`, the `Π` of the readout
  model) together with the wall cores of the term's wall records (R04 (D1): "Every wall span lies in
  Obs");
* rows = the rows of the records (`RowD`), owner = the constituent whose span contains the issuing
  position (else the terminal), legs = the decoded supplied trajectories `RowD.legs`, main leg = the
  first trajectory of an output or matrix row, designated successor slot = legs of a `D` row whose
  root is `v_{i+1}` (R04 §5.1 (I3): "The designated successor slot is the slot whose root is
  `v_{i+1}`");
* the stop of a row = the **actual** (K4) stop: the least of the D4* positions (R04 §1.2 "the first
  position belonging to another selected core or to an obstacle, including their earlier adjacent
  path arguments"). A (B22) piece's own stop `h` (`RowD.alt`) is **not** used (R04 §6 item 6: "An
  implementation that evaluates a test with a piece's own stop h, instead of the actual positions, is
  not covered"; statement review v1 P3), so `fgeom` reads no `alt` field.

Vertices are coded in `ℕ` by the canonical code `vEnc` (`Fintype.equivFin`); `vDec` decodes.

## Named hypotheses (instance level; each listed with its owner)

`GenTerm K Gn P w filt R` (the term is a genuine term of the readout model, R04 §1.3):
* `bare` — the path is a bare run (`P.bareRun w` is `some`); owner: the caller (live paths);
* `univ` — every record lies in the universe `univ2 K Gn t` (root D6-UNIV; `pieceSet ⊆ univ2`);
* `valid` — `ValidR3 K id filt (SCB25.permBare P w) R` (root D6 v3 validity at `Π = piBare`);
* `decor` — `DecorX K (fgeom P w R)`: the construction invariants of the genuine trajectories at
  the actual stops (R04 §2.1 (I1)–(I3), with (I2) in the (K4)-layout form of R04 §5.2) and the row
  placement (R04 (D3)); owner: **ConcreteA** (the generator `Gn.decor`, source owners SC-PROJECTION /
  SC-COVER). `DecorX` passes 7 of the 32 `FFacts` fields through verbatim and 3 more in reformulated
  form (design log §2). It is **not** expected to hold on every term of Φ's support: a single (B22)
  piece (e.g. its `K_Γ(∞)` part) may carry a successor leg longer than the actual stop allows. Those
  pieces cancel only after the (B22) re-summation (`placement.md:52–55`, KID `B22ExpandStmt`); that
  cancellation is the named obligation R-C8 (design log §9), not a clause here.
Further named inputs of the targets: `K.Ok` (constants), `∀ src ∈ Gn.orig, InitOK K.g K.c1WL src`
(row A03, ConcreteA). Non-vacuity: `N.genTerm_empty` (proved) and `N.genTerm_witness` (open node:
a nonempty stretch, a successor-slot leg with `λ ≥ 1`, a physical row with a main leg).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.ConcreteC

open Finset
open CritFPTAS.SC.Phi
open CritFPTAS.SC.Phi.Filter (FGeom IsWalk)

/-! ## 1. Vertex codes -/

section codes

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}

/-- The canonical code of a vertex (records code the vertices of `G` in `ℕ`, `SCPhiPlace.lean:150`). -/
def vEnc (x : V) : ℕ := (Fintype.equivFin V x : ℕ)

/-- Decoding of vertex codes (out-of-range codes decode to the root). -/
def vDec (P : DirectedProblem V d) (n : ℕ) : V :=
  if h : n < Fintype.card V then (Fintype.equivFin V).symm ⟨n, h⟩ else P.root

theorem vDec_vEnc (P : DirectedProblem V d) (x : V) : vDec P (vEnc x) = x := by
  unfold vDec vEnc
  rw [dif_pos (Fintype.equivFin V x).2]
  simp

end codes

/-! ## 2. Constituents and rows of a record -/

section records

variable {d : ℕ}

/-- The constituent `k` of a record: stretch member `k < str.length`, else the terminal. -/
def ownRec (I : IRec2 d) (k : ℕ) : Rec d := I.base.str.getD k I.base.term

/-- The owner kind of constituent `k` (stretch members are `D` words, `cover.md:11`). -/
def ownKind (I : IRec2 d) (k : ℕ) : OKind :=
  if k < I.base.str.length then OKind.D else I.base.tkind

/-- The mark of constituent `k` (`cover.md:7`: a `D` mark is its pivot; the terminal mark `tmark`). -/
def ownMark (I : IRec2 d) (k : ℕ) : ℕ :=
  if k < I.base.str.length then I.base.strPiv.getD k 0 else I.base.tmark

/-- The constituent owning the issuing position `i`: the first stretch member whose span contains
`i`, else the terminal (`SCPhi2Place.IRec.rowWord`; R04 (D3)). -/
def ownIdx (I : IRec2 d) (i : ℕ) : ℕ := I.base.str.findIdx fun r => decide (r.s ≤ i ∧ i ≤ r.e)

theorem ownIdx_le (I : IRec2 d) (i : ℕ) : ownIdx I i ≤ I.base.str.length :=
  List.findIdx_le_length

/-- The first stretch issuer `i₁` of the interval with terminal constituent `k` (`> μ` for an empty
stretch and for stretch members, which are no terminal). -/
def i1Of (I : IRec2 d) (k : ℕ) : ℕ :=
  if k = I.base.str.length then I.base.strPiv.headD (I.base.tmark + 1) else ownMark I k + 1

/-- The owners of a term: (record, constituent index). -/
def OwnT (R : Finset (IRec2 d)) : Type := {p : IRec2 d × ℕ // p.1 ∈ R ∧ p.2 ≤ p.1.base.str.length}

/-- The rows of a term: (record, row index). -/
def RowT (R : Finset (IRec2 d)) : Type := {p : IRec2 d × ℕ // p.1 ∈ R ∧ p.2 < p.1.base.rows.length}

/-- The row datum of a row of a term. -/
def rowOf {R : Finset (IRec2 d)} (r : RowT R) : RowD := r.1.1.base.rows[r.1.2]'r.2.2

/-- The owner of a row. -/
def ownerOf {R : Finset (IRec2 d)} (r : RowT R) : OwnT R :=
  ⟨(r.1.1, ownIdx r.1.1 (rowOf r).pos), r.2.1, ownIdx_le _ _⟩

/-- A row choice with a main leg (physical, auxiliary output or matrix row; R04 §1.3). -/
def hasMain (x : RowD) : Prop := x.ch = RowCh.phys ∨ x.ch = RowCh.aux ∨ x.ch = RowCh.mat

end records

/-! ## 3. The concrete filter record of a term (row C01) -/

section geom

variable {V : Type} [Fintype V] [DecidableEq V] {d t : ℕ}

/-- The filter record of the term `R` before stops are attached. -/
def fgeom0 (P : DirectedProblem V d) (w : Word d t) (R : Finset (IRec2 d)) : FGeom V where
  G := P.GS
  N := t
  v := SCB25.bareVtx P w
  Own := OwnT R
  kind o := ownKind o.1.1 o.1.2
  α o := (ownRec o.1.1 o.1.2).s
  ω o := (ownRec o.1.1 o.1.2).e
  μ o := ownMark o.1.1 o.1.2
  Obs := ((SCB25.permBare P w : Finset ℕ) : Set ℕ) ∪
    {k | ∃ I ∈ R, I.base.tkind = OKind.wall ∧ I.base.term.s ≤ k ∧ k ≤ I.base.term.e}
  Row := RowT R
  owner r := ownerOf r
  pos r := (rowOf r).pos
  isD r := ownKind r.1.1 (ownIdx r.1.1 (rowOf r).pos) = OKind.D
  stop _ := 0
  legs r := {A | A ∈ (rowOf r).legs.map (List.map (vDec P))}
  main r := {A | hasMain (rowOf r) ∧ (rowOf r).legs.head?.map (List.map (vDec P)) = some A}
  succSlot r := {A | A ∈ (rowOf r).legs.map (List.map (vDec P)) ∧
    ownKind r.1.1 (ownIdx r.1.1 (rowOf r).pos) = OKind.D ∧
    A[1]? = some (SCB25.bareVtx P w ((rowOf r).pos + 1))}
  isFore r := (rowOf r).ch = RowCh.fore
  strMem o := {o' | o'.1.1 = o.1.1 ∧ o'.1.2 < o.1.1.base.str.length ∧ o.1.2 = o.1.1.base.str.length}
  i₁ o := i1Of o.1.1 o.1.2

/-- The D4* stop candidates of a row (R04 F1: every later issuing/forecast position of another
owner, `α_Ω − 1` for a later O/P word or wall, the first issuer of a later stretch, every later
obstacle). -/
def stopCand (X : FGeom V) (r : X.Row) : Set ℕ :=
  {j | (∃ r', X.owner r' ≠ X.owner r ∧ X.pos r < X.pos r' ∧ j = X.pos r') ∨
    (∃ Ω, X.kind Ω ≠ OKind.D ∧ X.pos r < X.α Ω ∧ j + 1 = X.α Ω) ∨
    (∃ Ω, X.pos r < X.i₁ Ω ∧ X.i₁ Ω ≤ X.μ Ω ∧ j = X.i₁ Ω) ∨
    (j ∈ X.Obs ∧ X.pos r < j)}

/-- The next-mark stop: the least D4* candidate. -/
def nextStop (X : FGeom V) (r : X.Row) : ℕ := sInf (stopCand X r)

/-- The actual (K4) stop of a row: the next-mark stop (R04 §1.2; no (B22) piece stop, R04 §6 item 6;
statement review v1 P3). -/
def stopOf (P : DirectedProblem V d) (w : Word d t) (R : Finset (IRec2 d)) (r : RowT R) : ℕ :=
  nextStop (fgeom0 P w R) r

/-- **The concrete filter record of a term** (row C01; `cover.md` §§1–4, R04 §1). -/
def fgeom (P : DirectedProblem V d) (w : Word d t) (R : Finset (IRec2 d)) : FGeom V :=
  { fgeom0 P w R with stop := stopOf P w R }

instance fgeom_decAdj (P : DirectedProblem V d) (w : Word d t) (R : Finset (IRec2 d)) :
    DecidableRel (fgeom P w R).G.Adj :=
  inferInstanceAs (DecidableRel P.GS.Adj)

end geom

/-! ## 4. Constants of the filter facts -/

/-- `G₀ = g − 1` (R04 (D2) at the D6 gap `g`: padded spans are disjoint iff `l + g < f`,
`SCPhiPlace.padIv_disjoint_iff`). -/
def G0c (K : PhiConst2) : ℕ := K.g - 1

/-- `β = 4B_buf + 3 − B` (R04 §5.2; `PhiConst.beta`). -/
def βc (K : PhiConst2) : ℕ := K.toV1.beta

/-! ## 5. The placement facts of one record (D6a provenance) -/

/-- **D6a placement of one interval record** (`words.md` §1 gap rule; `cover.md:7` marks): the
stretch members are consecutive completed `D` words with their pivots in their spans, at gap `> g`
from each other and from the terminal; the terminal mark is its pivot (`D`) or its first site or
the predecessor pin (O, P, wall). -/
def RecPlace {d : ℕ} (K : PhiConst2) (I : IRec2 d) : Prop :=
  I.base.strPiv.length = I.base.str.length ∧
  (∀ k, k < I.base.str.length →
    (ownRec I k).s ≤ (ownRec I k).e ∧ (ownRec I k).e + K.g < (ownRec I (k + 1)).s ∧
      (ownRec I k).s ≤ ownMark I k ∧ ownMark I k ≤ (ownRec I k).e) ∧
  I.base.term.s ≤ I.base.term.e ∧
  (I.base.tkind = OKind.D → I.base.term.s ≤ I.base.tmark ∧ I.base.tmark ≤ I.base.term.e) ∧
  (I.base.tkind ≠ OKind.D → I.base.tmark ≤ I.base.term.s ∧ I.base.term.s ≤ I.base.tmark + 1)

/-! ## 6. The construction invariants of genuine trajectories (owner ConcreteA) -/

section decor

variable {V : Type} [DecidableEq V]

/-- **The construction invariants of a genuine term's trajectories and rows** on a filter record
(R04 §2.1, §5.1 table; owner ConcreteA / generator `Gn.decor`):
* `row_span`, `row_free`, `row_D`, `str_noleg`: R04 (D3) "Every row of `W` issues at a position in
  `[α_W, ω_W]`. A D word has one row, issued at its pivot. Stretch members have no demand and no
  legs"; walls carry no rows (rows belong to free words, R04 §1.2);
* `leg_head`: a leg issued at `i` starts at `v_i` (R04 §1.1);
* `leg_off_pred`: (I1a) "`a_1 ≠ v_{i−1}`";
* `main_end`: (I1b) "its heat-bath endpoint satisfies `a_m ≠ v_i`";
* `leg_simple`: (I1c) "`A` is a simple walk";
* `side_off`: (I3) on side rows ("A side leaf is `≠ v_{i+1}`", R04 §5.1);
* `succ_k4`: (I2) in its (K4)-layout form (R04 §5.2: a successor leg exists only if a positive
  block depth fits, `λ ≥ 1`, and "In all cases `n(A) ≤ λ + B + 1`", `λ = (1−ω)g − 4B_buf − 4` with
  `g = s_i − i`). -/
structure DecorX (K : PhiConst2) (X : FGeom V) : Prop where
  row_span : ∀ r, X.α (X.owner r) ≤ X.pos r ∧ X.pos r ≤ X.ω (X.owner r)
  row_free : ∀ r, X.isFree (X.owner r)
  row_D : ∀ r, X.isD r → X.pos r = X.μ (X.owner r)
  str_noleg : ∀ Ω W r, W ∈ X.strMem Ω → X.owner r = W → X.legs r = ∅
  leg_head : ∀ r A, A ∈ X.legs r → A.head? = some (X.v (X.pos r))
  leg_off_pred : ∀ r A, A ∈ X.legs r → 1 ≤ X.pos r → A[1]? ≠ some (X.v (X.pos r - 1))
  main_end : ∀ r A, A ∈ X.main r → A.getLast? ≠ some (X.v (X.pos r))
  leg_simple : ∀ r A, A ∈ X.legs r → A.Nodup ∧ IsWalk X.G A
  side_off : ∀ r A, A ∈ X.legs r → ¬ X.isD r → A[1]? ≠ some (X.v (X.pos r + 1))
  succ_k4 : ∀ r A, A ∈ X.succSlot r →
    1 ≤ Probe2Layout.lamK K.omegaK4 (X.stop r - X.pos r) K.Bbuf ∧
      X.nrun r A ≤ ⌊Probe2Layout.lamK K.omegaK4 (X.stop r - X.pos r) K.Bbuf⌋₊ + K.Blast + 1

end decor

/-! ## 7. Genuine terms -/

section gen

variable {V : Type} [Fintype V] [DecidableEq V] {d t : ℕ}

/-- **A genuine term on the bare path of `w`** (R04 §1.3: "an index of the (K10) expansion followed
by the (A20) arrow expansion, taken at the actual stops and caps"): a bare run, records of the
universe, D6 v3 validity at `Π = permBare`, and the construction invariants of its trajectories. -/
structure GenTerm (K : PhiConst2) (Gn : UnivGen d) (P : DirectedProblem V d) (w : Word d t)
    (filt : IRec2 d → IRec2 d → Prop) (R : Finset (IRec2 d)) : Prop where
  bare : (P.bareRun w).isSome = true
  univ : ∀ I ∈ R, I ∈ univ2 K Gn t
  valid : ValidR3 K id filt (SCB25.permBare P w) R
  decor : DecorX K (fgeom P w R)

end gen

/-! ## 8. Named prefixes on finite carriers (row C12; statement review v1 P1) -/

section named

variable {V : Type} [DecidableEq V]

/-- The finite carrier of the named prefixes of a family: its distinct prefixes (the `P` of
`SCGeom.g5_near`, which needs `[Fintype P]`; `geometry.md:81` "per distinct prefix"). -/
abbrev PrefC {X : FGeom V} {Λ : Type} [Fintype Λ] (Nf : SC.Hrel.NamedPrefix X Λ) : Type :=
  {a : List V // a ∈ (univ : Finset Λ).image Nf.pref}

/-- The named prefix of a label, in the finite carrier. -/
def prefC {X : FGeom V} {Λ : Type} [Fintype Λ] (Nf : SC.Hrel.NamedPrefix X Λ) (ℓ : Λ) : PrefC Nf :=
  ⟨Nf.pref ℓ, mem_image_of_mem _ (mem_univ ℓ)⟩

/-- The pivot read off a prefix (`SC.Hrel.pivOf`), in `Fin (N + 1)` (root `SC.Hrel.pivOf_le`). -/
def pivC (X : FGeom V) {Λ : Type} [Fintype Λ] {Nf : SC.Hrel.NamedPrefix X Λ} (p : PrefC Nf) :
    Fin (X.N + 1) :=
  ⟨SC.Hrel.pivOf X p.1, Nat.lt_succ_of_le (SC.Hrel.pivOf_le X p.1)⟩

/-- The issuing position of a label, in `Fin (N + 1)` (clamped at `N`; the clamp is the identity
under `FFacts`, `iposC_val`). -/
def iposC {X : FGeom V} {Λ : Type} (Nf : SC.Hrel.NamedPrefix X Λ) (ℓ : Λ) : Fin (X.N + 1) :=
  ⟨min (Nf.ipos ℓ) X.N, Nat.lt_succ_of_le (min_le_right _ _)⟩

end named

end CritFPTAS.ConcreteC
