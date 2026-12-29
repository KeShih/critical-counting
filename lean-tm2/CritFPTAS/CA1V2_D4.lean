import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_D3
import CritFPTAS.ConcreteCDefs
import CritFPTAS.SCCoverDefs
import CritFPTAS.SCCutsPreDefs
import CritFPTAS.SCPhi3Geom
import CritFPTAS.SCStopsDefs

/-!
# CA-1 v2, D4. From signed finals to interval occurrences

The four fields are `split L p x`, `parts L p x`, `compatible L p x` and
`classKey L p x`. See CA1V2-design.md:73–81 and CA1V2A-design.md:56–74.

The outer list counts entire D3 histories. Within one occurrence we first
choose which completed directions stop. This fixes the intervals and the
places where a previously idle obstacle must be represented. The local
replay keeps the absolute inputs of the frontier tests. Its tape is internal
to the expansion. Physical addressing is a separate projection in D9.

Row menus are formed before the grids and before sampling statuses. They
include dormant alternatives. The cap, cut, promotion, shortening and level
indicators in the values must use the same potential labels on both faces.
-/

namespace CritFPTAS.CA1V2J
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words
variable {d m t : ℕ}

namespace D4

abbrev Span := D2.Span

/-! ## Active slices and stopped directions -/

/-- D2's sentinels and sorted permanent set (CA1V2_D2.lean:293). -/
def blockers (a : Replay d t) : Finset ℕ :=
  ((a.boundary.drop 3).take (a.boundary[2]?.getD 0)).toFinset

structure Block (d : ℕ) where
  stretch : List (WWord d)
  terminal : Item d

def Block.work (b : Block d) : List (Item d) :=
  b.stretch.map Item.wd ++ [b.terminal]

def Block.span (b : Block d) : Span :=
  ((b.stretch.head?.map fun w => w.s).getD b.terminal.lo, b.terminal.hi)

def inside (z : Span) (i : ℕ) : Bool := decide (z.1 ≤ i ∧ i ≤ z.2)

def enclosed (z u : Span) : Bool := decide (z.1 ≤ u.1 ∧ u.2 ≤ z.2)

/-- Include the left boundary exactly when it receives a stretch. Coalesce
the paid sites again after inserting that stop (CA1V2B-design.md:48). -/
def wallSpans (g : ℕ) (a : Replay d t) (lo hi : ℕ) (stop : Bool) : List Span :=
  let paid := (a.walls.filter (enclosed (lo, hi))).toFinset.biUnion fun z => Icc z.1 z.2
  D2.spans g t (if stop then insert lo paid else paid)

/-- The attachments have absolute endpoints including their joined gaps
(SCPhiWords.lean:254). Each is retained by its own slice. -/
def sliceItem (att : List (Rec d)) (z : Span) : Item d :=
  .ob z.1 z.2 (att.filter fun r => enclosed z (r.s, r.e))

def wallBlocks (g : ℕ) (a : Replay d t) (lo hi : ℕ) (att : List (Rec d))
    (ws : List (WWord d)) : List (Block d) :=
  match wallSpans g a lo hi (!ws.isEmpty) with
  | [] => []
  | z :: zs => ⟨ws, sliceItem att z⟩ :: zs.map fun u => ⟨[], sliceItem att u⟩

/-- Left-to-right grouping of consecutive stopped scalars (cover.md:11).
An open stretch cannot be discarded at the end of the input. -/
def group (g : ℕ) (a : Replay d t) :
    List (Item d) → List (WWord d) → List (List (Block d))
  | [], ws => if ws.isEmpty then [[]] else []
  | .ob lo hi att :: rest, ws =>
    let bs := wallBlocks g a lo hi att ws
    (group g a rest []).map (bs ++ ·)
  | .wd w :: rest, ws =>
    if w.st.unfinished then [] else
      let close := (group g a rest []).map (⟨ws, .wd w⟩ :: ·)
      if w.st.cdPiv.isSome then close ++ group g a rest (ws ++ [w]) else close

/-! ## Restricting a replay (CA1V2A-design.md:60) -/

/-- Rebuild the local source by the same encoder as D2. The two end
complements, local sign and bit union are recomputed before valuation. -/
def restrictSource (s : Source d t) (z : Span) : Source d t :=
  D2.source (s.initial && inside z 0)
    (fun k => if inside z k.val then s.transition k else none)
    (fun k => if inside z k.val then
        (decide ((s.branch k)[0]? = some 1), decide ((s.branch k)[1]? = some 1))
      else (false, false))
    (fun k => if inside z k.val then D2.row s k else fun _ => (false, none))
    (s.centered.filter fun k => inside z k.val)

/-- Absolute span, sentinel flags, internal blockers and deterministic W9
witnesses. The nearest external blockers are in each step's frontier. -/
def boundary (g : ℕ) (P : Finset ℕ) (z : Span) (fixed : List Span) (t : ℕ) : Tape :=
  let localP := P.filter fun i => inside z i
  [z.1, z.2, localP.card] ++ localP.sort ++
    [(inside z 0).toNat, (inside z t).toNat] ++ fixed.filterMap (witOf g P)

/-- An irreversible join keeps the old start in the new hull. Thus
filtering the chronological steps by origin preserves both run orders
and the two signed extreme records (CA1V2_D3.lean:176–217). -/
def restrictTo (g R : ℕ) (a : Replay d t) (b : Block d) : Replay d t :=
  let z := b.span
  let s := restrictSource a.src z
  let U := D2.support R s
  let fs := a.fixed.filter fun u => enclosed z u && !decide (Disjoint U (Icc u.1 u.2))
  { src := s
    work := b.work
    steps := a.steps.filter fun e => inside z e.origin
    walls := match b.terminal with
      | .ob l r _ => [(l,r)]
      | .wd _ => []
    fixed := fs
    boundary := boundary g (blockers a) z fs t }

/-- The event block is independent of the index in the full list of
moves. The frontier starts immediately after it (CA1V2_D3.lean:187). -/
def events (s : Step) : Tape := (s.choices.drop 2).take (s.choices[1]?.getD 0)
def frontier (s : Step) : Tape := s.choices.drop (2 + s.choices[1]?.getD 0)

/-- An external neighbour supplies only a frontier. Reinstall its two
bounds for the gap tests. An internal free neighbour keeps its state. -/
def neighbour (f : Tape) (i : ℕ) (b : Item d) : Item d :=
  match b with
  | .ob _ _ att => .ob (f[i]?.getD b.lo) (f[i+1]?.getD b.hi) att
  | .wd _ => b

/-- Decode the selected step on the restricted layer by event contents,
including the answers at both ends of each run. -/
def localMove (g : ℕ) (work : List (Item d)) (s : Step) : Option (D3.Move d) := do
  let (pre, left, w, right, post) ← focus work
  let f := frontier s
  let l := neighbour f 0 left
  let r := neighbour f 3 right
  let b ← (D3.moves g [l, .wd w, r]).find? fun b =>
    decide (b.word.s = s.origin ∧ b.events.flatMap D3.eventTape = events s ∧
      b.gapL = f[8]?.getD 0 ∧ b.gapR = f[9]?.getD 0 ∧ b.extreme g = s.extreme ∧
      b.runs.map D3.Run.entry = s.runs ∧ b.runs.flatMap (b.query g) = f.drop 22)
  return { b with pre := pre, post := post }

/-- Replay on the D3 tables, installing only local fixed factors. The
end sentinels in the initial work list supply the two outside slots. -/
noncomputable def localLayer (Q : Quadrature d m) (g R : ℕ) (e : D3.Draw d m t)
    (h : Replay d t) : Option (D3.Layer d) :=
  let initial := D2.beginReplay g R (blockers h) h.src
  let layer := D3.initial Q e { initial with fixed := h.fixed }
  h.steps.foldlM (fun l s => (localMove g l.work s).map l.applyMove) layer

/-! ## Projection onto a terminal and its actual preceding stretch -/

def terminal (h : Replay d t) : Item d := h.work.getLast?.getD (.ob 0 0 [])
def stretch (h : Replay d t) : List (WWord d) := SC.Phi.words h.work.dropLast

def mark : Item d → ℕ
  | .wd w => w.st.cdPiv.getD w.s
  | .ob a _ _ => a

/-- Adapt ConcreteCA1L_DEC.lean:84 to a local wall. Its degree counts
the union on the whole terminal, including fixed inputs and attachments. -/
def wallRec (lo hi k : ℕ) (att : List (Rec d)) : Rec d where
  s := lo
  e := hi
  N := (att.map (·.N)).sum
  osp := (att.map (·.osp)).sum
  deg := k
  l := (att.map (·.l)).sum
  jn := (att.map (·.jn)).sum
  sc := (att.map (·.sc)).sum
  stg := (att.map (·.stg)).sum
  rn := (att.map (·.rn)).sum
  hist := att.flatMap (·.hist)
  wint := att.map fun r => (r.s, r.e)

def termRec (R : ℕ) (s : Source d t) : Item d → Rec d
  | .wd w => w.toRec
  | .ob lo hi att =>
    let u := D2.degreeAt R s (lo, hi)
    wallRec lo hi (u.1 + u.2.1 + u.2.2) att

def kind : Item d → OKind
  | .wd w => kindOf w.st
  | .ob .. => .wall

/-- Only the length added to the permanent sites is a decoration.
The filled stretch has its separate charge in IRec.cost. -/
def added (h : Replay d t) : ℕ :=
  match terminal h with
  | .wd _ => 0
  | .ob lo hi _ => (Icc lo hi \ blockers h).card

def skeleton (R : ℕ) (h : Replay d t) (slot : Fin d) : IRec d where
  str := (stretch h).map WWord.toRec
  strPiv := (stretch h).map fun w => w.st.cdPiv.getD 0
  term := termRec R h.src (terminal h)
  tkind := kind (terminal h)
  tmark := mark (terminal h)
  tslot := slot
  rows := []
  dec := added h
  udeg := h.src.degree R
  aux := 0
  sgn := h.src.sign

noncomputable section

open ConcreteC (vEnc vDec)
open AH.N.RD8S (slotL)

/-! ## Potential labels and rows (projection.md:134–169) -/

abbrev Inc (d : ℕ) := RowD × RowX d
abbrev Dart (V : Type) := V × V

/-- Ordered, including the parent for a repeated terminal. -/
def dart {V : Type} [Fintype V] (q : Dart V) : ℕ := Nat.pair (vEnc q.1) (vEnc q.2)

def undart (x : Instc d) (n : ℕ) : Dart x.V :=
  (vDec x.P n.unpair.1, vDec x.P n.unpair.2)

def slotRoot (x : Instc d) (w : Word d x.t) (i : ℕ) (s : Fin d) : Option x.V := do
  let v := SCB25.bareVtx x.P w
  let y ← x.P.slots (v i) (if i = 0 then none else some (v (i-1))) s
  if y ∈ x.P.S then some y else none

/-- The common unshortened bound, before the individual N2 marks. -/
def depth (x : Instc d) (w : Word d x.t) (i : ℕ) (s : Fin d) : ℕ :=
  match slotRoot x w i s with
  | none => 0
  | some u => SCTransport.rIdx d (SCCutsPre.V0c x.P.GS d u)

/-- The heat-bath endpoint is interior. The optional test endpoint
may be a repeated pin, so allow a last edge to an earlier vertex.
Both lists begin at the issuing pivot. -/
def routes (x : Instc d) (pin : Bool) :
    ℕ → List x.V → x.V → List (List x.V)
  | 0, pre, z => [pre ++ [z]]
  | n+1, pre, z =>
    let path := pre ++ [z]
    path :: ((x.P.GS.neighborFinset z).toList.flatMap fun y =>
      if y ∈ path then (if pin then [path ++ [y]] else [])
      else routes x pin n path y)

def arms (x : Instc d) (w : Word d x.t) (i : ℕ) (s : Fin d) (pin : Bool) :
    List (List x.V) :=
  match slotRoot x w i s with
  | none => []
  | some y => routes x pin (Fintype.card x.V) [SCB25.bareVtx x.P w i] y

/-- Empty list of rows has one assignment. This operation preserves
multiplicity of all its factors. -/
def product {α : Type} : List (List α) → List (List α)
  | [] => [[]]
  | a :: rest => a.flatMap fun u => (product rest).map (u :: ·)

def vacant (i : ℕ) (s : Fin d) (ch : RowCh) : RowD :=
  { pos := i, ch := ch, term := .static, alt := none, traj := 0, rho := 0,
    qry := 0, tgt := none, slot := some s.val }

def short (r : RowD) : Bool :=
  match r.ch with
  | .phys | .aux | .mat => true
  | _ => false

def demand (r : RowD) : Bool := decide (r.ch = .phys ∨ r.ch = .aux)

/-- A matrix derivative is local at the heat-bath site or tests the
whole status change of the named remote pin (projection.md:109–130).
The last edge of the test leg records the ordered pair (pin,parent). -/
def inputs (x : Instc d) (w : Word d x.t) (i : ℕ) (s : Fin d) (z : x.V) :
    List (Dart x.V × List (List ℕ)) :=
  let near := SC.Cover.incTags x.P.GS z
  (near.toList.map (·, [])) ++ ((arms x w i s true).filterMap fun path =>
    match path.reverse with
    | v :: a :: _ =>
      if (v,a) ∈ near then none else some ((v,a), [path.map vEnc])
    | _ => none)

def outputs (x : Instc d) (w : Word d x.t) (i : ℕ) (s : Fin d) : List RowD :=
  (arms x w i s false).flatMap fun path =>
    let z := path.getLast?.getD x.P.root
    let leg := path.map vEnc
    let phys := { vacant i s .phys with
      site := some (vEnc z), legs := [leg], tag := some (Nat.pair 0 (vEnc z)) }
    phys :: ((SC.Cover.incTags x.P.GS z).toList.flatMap fun q =>
      let aux := { phys with
        ch := .aux, phase := some (dart q), tag := some (Nat.pair 1 (dart q)) }
      aux :: ((inputs x w i s z).filterMap fun ⟨e, test⟩ =>
        if q = e then none else some
          { aux with ch := .mat, matIO := some (dart q, dart e), tag := none, legs := leg :: test }))

/-- B22 applies to a short directional coefficient. Keep both signs
and the full window through h even for the positive face. -/
def alternatives (N : ℕ) (dir : Bool) (r : RowD) : List RowD :=
  r :: (if dir && short r then
      (List.range' 1 (N - r.pos)).flatMap fun h =>
        [{r with alt := some (h,true)}, {r with alt := some (h,false)}]
    else [])

/-- Nst of D0.stops, computed with the selected plan's padding. -/
def firstLevel (L : Plan d) : ℕ :=
  (if hd : 2 ≤ d then D0.firstTest hd else 0) + (L.site + L.block.Bbuf + 4)

def lowRange (L : Plan d) (r : RowD) : ℕ :=
  let n := r.traj + (r.alt.map Prod.fst).getD 0
  SCStops.Ng L.M (firstLevel L) (SCStops.gOf 3 n)

/-- The static, correction and change terms are mutually exclusive
summands. An ordinary depth may be further reduced by N2. Enumerate
the possible resulting change labels once, indexed by actual cap.
The directional cap has no counterpart reduction. -/
def terms (L : Plan d) (x : Instc d) (w : Word d x.t) (s : Fin d)
    (dir : Bool) (gap : ℕ) (raw : RowD) : List RowD :=
  let r := {raw with traj := legsEdgeCount raw}
  let R := depth x w r.pos s
  let cap := Geo3.rhoN4 x.P.GS (SCB25.bareVtx x.P w) R L.Cm L.Cp x.t r.pos
  let changes := (if dir then [cap] else List.range (cap+1)).map fun k =>
    {r with term := .z4, rho := k}
  let corrections := match r.ch with
    | .fore =>
      (if dir then [] else [{r with term := .shortJ}]) ++
      ((List.range R).flatMap fun j => [{r with term := .n16A j}, {r with term := .n16E j}])
    | .stop => (List.range R).map fun j => {r with term := .u4E gap j}
    | _ =>
      let n := lowRange L r
      {r with term := .u2lo, qry := n} ::
        ((List.range' n (R - n)).map fun j => {r with term := .u2hi j})
  r :: (corrections ++ changes)

/-- A role names an incidence, independently of a coincident pivot
or site. O's two roles remain paired by TieName.J. -/
def roleNo : Role → ℕ
  | .oA => 1
  | .oB => 2
  | .p => 3

def annotate (wd : ℕ) (name : Option (TieName d)) (r : RowD) : Inc d :=
  let j := (name.map fun n => roleNo n.role).getD 0
  let label := Nat.pair j (Nat.pair (r.pos - wd) (r.slot.getD 0))
  (r, { rid := r.pos * (d+5) + j, wd := wd, cp := false, out := .none,
        rcv := none, nm := name, rd := if r.term = .z4 then some label else none,
        em := if name.isSome then [label] else [] })

/-- The U4 gap is internal. A stop does not pass through alternatives. -/
def stopped (L : Plan d) (x : Instc d) (w : Word d x.t) (ij : Span) : List (Inc d) :=
  let i := ij.1
  if hi : i < x.t then
    let s := slotL (letterAt w ⟨i,hi⟩)
    (terms L x w s true (ij.2-i) (vacant i s .stop)).map (annotate i none)
  else []

def stopMenus (L : Plan d) (x : Instc d) (w : Word d x.t) (I : IRec d) :
    List (List (Inc d)) :=
  (I.strPiv.zip (I.strPiv.tail ++ [I.tmark])).map (stopped L x w)

/-- Use all d directional slots, including dummy forecasts, before any
choice of statuses. The W1 coefficient is applied in the valuation. -/
def atSlot (L : Plan d) (x : Instc d) (w : Word d x.t) (wd i : ℕ)
    (name : Option (TieName d)) (s : Fin d) : List (Inc d) :=
  let labels := vacant i s .fore :: outputs x w i s
  let dir := name.isNone
  ((labels.flatMap (alternatives x.t dir)).flatMap (terms L x w s dir 0)).map (annotate wd name)

/-- At an uncentered pivot, projecting the permutation in D3.average
onto a surviving side gives all unchosen slots. Keep the actual chosen
slot for the centered case, using the original side's index. -/
def sideMenu (L : Plan d) (x : Instc d) (w : Word d x.t) (h : Replay d x.t)
    (u : WWord d) (role : Role) (a : Side d) : List (Inc d) :=
  if hi : a.piv < x.t then
    let i : Fin x.t := ⟨a.piv, hi⟩
    let J := slotL (letterAt w i)
    let labs := if i ∈ h.src.centered then [a.lab] else List.finRange (d-1)
    let nm : TieName d := ⟨u.hist, u.s, role, false⟩
    labs.flatMap fun l => atSlot L x w u.s a.piv (some nm) (D2.sideSlot J l)
  else []

/-- Same-pivot leaves come from one permutation. Same-word scalar
demands and coincident or adjacent active centres are excluded by N2
(cover.md:28). Repeated labels must have equal images. -/
def pairOK (x : Instc d) (a b : Side d) (r s : RowD) : Prop :=
  (a.piv = b.piv → (a.lab = b.lab ↔ r.slot = s.slot)) ∧
  (demand r → demand s → r.tag ≠ s.tag) ∧
  ∀ i ∈ r.site, ∀ j ∈ s.site, i ≠ j ∧ ¬ x.P.GS.Adj (vDec x.P i) (vDec x.P j)

def terminalRows (L : Plan d) (x : Instc d) (w : Word d x.t) (h : Replay d x.t)
    (s : Fin d) : List (List (Inc d)) := by
  classical
  exact match terminal h with
  | .ob .. => [[]]
  | .wd u =>
    match u.st with
    | .CD i => (atSlot L x w i i none s).map fun r => [r]
    | .CP a => (sideMenu L x w h u .p a).map fun r => [r]
    | .CO a b =>
      (sideMenu L x w h u .oA a).flatMap fun r =>
        (sideMenu L x w h u .oB b).filterMap fun q =>
          if pairOK x a b r.1 q.1 then some [r,q] else none
    | _ => []

def slots (h : Replay d t) : List (Fin d) :=
  if kind (terminal h) = .D then List.finRange d else (List.finRange d).take 1

/-- A change requests its actual cap. Static rows require no auxiliary
length and an internal stretch needs no second column for its gap. -/
def auxGrade (r : RowD) : ℕ := if r.term = .z4 then 1 + r.rho else 0

def project (I : IRec d) (rows : List (Inc d)) : IRec2 d :=
  let rs := rows.map Prod.fst
  { base := { I with rows := rs, aux := (rs.map auxGrade).sum }
    rx := rows.map Prod.snd }

structure Frame (d t : ℕ) where
  hist : Replay d t
  recd : IRec2 d

def frames (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)
    (h : Replay d x.t) : List (Frame d x.t) :=
  (slots h).flatMap fun s =>
    let I := skeleton p.R h s
    (product (stopMenus L x w I)).flatMap fun front =>
      (terminalRows L x w h s).map fun back => ⟨h, project I (front ++ back)⟩

/-! ## Declared sets and first contacts (cover.md:19–32)

A declaration is a list of constituent prefixes, searched *within*
one set. The set and its demands are used by the D5 grid. Slots,
heat-bath sites, incidence addresses and trajectories come from the
potential labels. None of the tests below consult the numerical table.
-/

def rows (I : IRec2 d) : List (Inc d) := I.base.rows.zip I.rx

def physical {V : Type} (z : V) : Key V := (z, [])

def phase {V : Type} [Fintype V] (e : Dart V) : Key V := (e.1, [vEnc e.2])

def physicalSet {V : Type} [DecidableEq V] (S : Finset V) : Finset (Key V) :=
  S.image physical

def tagOf (x : Instc d) (r : RowD) : Option (Key x.V) :=
  match r.ch with
  | .phys => r.site.map fun i => physical (vDec x.P i)
  | .aux => r.phase.map fun q => phase (undart x q)
  | _ => none

/-- A shift belongs to a star or a stretch. For a star the final base
may move one step on contact with either backbone neighbour. -/
structure Face (V : Type) where
  tags : Finset (Key V)
  base : ℕ
  shifted : Bool
  star : Bool
  carrier : Option ℕ
  path : List ℕ

structure Declaration (V : Type) where
  owner : ℕ
  id : ℕ
  wall : Bool
  str : Bool
  spec : Tape
  faces : List (Face V)
  demands : Finset (Key V)

def Declaration.whole {V : Type} [DecidableEq V] (a : Declaration V) : Finset (Key V) :=
  (a.faces.map (·.tags)).toFinset.biUnion (fun S => S)

def Declaration.tags {V : Type} [DecidableEq V] (a : Declaration V) :
    Finset (Key V) × Finset (Key V) := (a.demands, a.whole \ a.demands)

def rowFaces (L : Plan d) (x : Instc d) (w : Word d x.t) (q : Inc d) :
    List (Face x.V) :=
  let r := q.1
  let y := SCB25.bareVtx x.P w r.pos
  let face := fun path S =>
    (⟨S, r.pos, false, false, some q.2.rid, path⟩ : Face x.V)
  let ball := fun (path : List ℕ) radius =>
    let z := (path.getLast?.map (vDec x.P)).getD y
    face path (physicalSet (SC.Cover.declBalls x.P.GS radius [z]))
  match r.ch with
  | .fore => [ball [vEnc y] 1]
  | .stop => []
  | _ =>
    let prefixes := r.legs.flatMap fun path =>
      (List.range' 1 path.length).map fun k => ball (path.take k) (L.block.Dc-1)
    let main := r.legs.head?.getD [vEnc y]
    let output := match r.ch with
      | .mat => r.matIO.map fun (io : ℕ × ℕ) => phase (undart x io.1)
      | _ => tagOf x r
    prefixes ++ (output.map fun a => face main {a}).toList

def stars (x : Instc d) (w : Word d x.t) (rcv : Option ℕ) (z : Span) :
    List (Face x.V) :=
  (List.range' z.1 (z.2+1-z.1)).map fun k =>
    let S := SC.Cover.declBalls x.P.GS 1 [SCB25.bareVtx x.P w k]
    ⟨physicalSet S, k, true, true, rcv, []⟩

/-- First scan the backbone, then the side routes in base order. A
one-step strSet includes its next backbone vertex, which is already
in the first scan. There is no side route at the terminal. -/
def stretchFaces (L : Plan d) (x : Instc d) (w : Word d x.t) (rcv : Option ℕ)
    (i j : ℕ) : List (Face x.V) :=
  let v := SCB25.bareVtx x.P w
  let face := fun k S => (⟨physicalSet S, k, true, false, rcv, []⟩ : Face x.V)
  ((List.range' i (j+1-i)).map fun k => face k {v k}) ++
    ((List.range' i (j-i)).map fun k =>
      face k (SC.Cover.strSet x.P.GS (L.block.Dc-1) v k (k+1)))

/-- The free terminal union can be recovered entirely from its
projection, in the same order for declaration and geometric testing. -/
def terminalFaces (L : Plan d) (x : Instc d) (w : Word d x.t) (I : IRec2 d) :
    List (Face x.V) :=
  let rcv := (firstOfWord I.rx I.base.tmark).map (·.rid)
  let extra := match I.base.tkind with
    | .O | .P => stars x w rcv (I.base.term.s, I.base.term.e)
    | _ => []
  (rows I).flatMap (rowFaces L x w) ++ extra

/-- The indices of the terminal sets start at 1. Index 0 is reserved
for an incoming stretch even on a wall. Fixed stars do not depend on
the number of extra sites charged as decoration. -/
def declarations (L : Plan d) (x : Instc d) (w : Word d x.t) (h : Replay d x.t)
    (I : IRec2 d) : List (Declaration x.V) :=
  let j := I.base.tmark
  let wall := decide (I.base.tkind = .wall)
  let rcv := (firstOfWord I.rx j).map (·.rid)
  let mk := fun n str spec faces demands =>
    (⟨j, Nat.pair j n, wall, str, spec, faces, demands⟩ : Declaration x.V)
  let front := match I.base.strPiv with
    | [] => []
    | i :: _ => [mk 0 true [0,i,j] (stretchFaces L x w rcv i j) ∅]
  let back := match terminal h with
    | .ob _ _ att =>
      let spans := (h.fixed.map (2, ·)) ++ (att.map fun a => (3, a.s, a.e))
      spans.zipIdx.map fun ⟨(k,z),n⟩ =>
        mk (n+1) false [k,z.1,z.2] (stars x w none z) ∅
    | .wd u =>
      let ds := (I.base.rows.filterMap (tagOf x)).toFinset
      [mk 1 false [1,u.s,u.e] (terminalFaces L x w I) ds]
  front ++ back

/-- The D5 input. In particular each projected pair is disjoint, also
on a path inconsistent with the potential placement. -/
def tagSets (L : Plan d) (x : Instc d) (w : Word d x.t) (I : Part d x.t) :
    List (Finset (Key x.V) × Finset (Key x.V)) :=
  (declarations L x w I.hist I.recd).map Declaration.tags

def baseAt (x : Instc d) (w : Word d x.t) (a : Key x.V) (f : Face x.V) : ℕ :=
  let k := f.base
  let v := SCB25.bareVtx x.P w
  if !f.star then k
  else if k < x.t ∧ a.1 = v (k+1) then k+1
  else if 0 < k ∧ a.1 = v (k-1) then k-1
  else k

/-- The first component of the witness is the actual base (including
the ±1 star convention). The second is the attaining constituent index
in the declaration, which also identifies the prefix and carrier. -/
def land (x : Instc d) (w : Word d x.t) (q : Inc d) (a : Key x.V)
    (D : Declaration x.V) : Option (Inc d) := do
  guard (q.2.wd ≠ D.owner ∨ D.str)
  let (f,n) ← D.faces.zipIdx.find? fun z => decide (a ∈ z.1.tags)
  let k := baseAt x w a f
  let out := if D.wall then OutK.wall else if D.str then .dstr D.owner else .dset D.owner
  let r := { q.1 with tgt := some D.owner, decl := some D.id, wit := some (Nat.pair k n) }
  return (r, {q.2 with out := out, rcv := f.carrier})

/-- A matrix input resolves to an *incidence*, even if another cycle
also uses its output dart. Matrix destinations are never scalar choices. -/
def matchInput (q y : Inc d) : Option (Inc d) := do
  let (_,e) ← q.1.matIO
  let (a,_) ← y.1.matIO
  guard (q.2.wd ≠ y.2.wd ∧ e = a)
  return ({q.1 with tgt := some y.2.wd}, {q.2 with out := .mat, rcv := some y.2.rid})

def arrows (x : Instc d) (w : Word d x.t) (ds : List (Declaration x.V))
    (rs : List (Inc d)) (q : Inc d) : List (Inc d) :=
  if q.1.ch = .mat then rs.filterMap (matchInput q)
  else if demand q.1 then
    match tagOf x q.1 with
    | some a => ds.filterMap (land x w q a)
    | none => []
  else [q]

def wire (x : Instc d) (w : Word d x.t) (ds : List (Declaration x.V))
    (rs : List (Inc d)) (F : Frame d x.t) : List (Frame d x.t) :=
  (product ((rows F.recd).map (arrows x w ds rs))).map fun qs =>
    { F with recd := project F.recd.base qs }

/-! ## Matrix cycles (cover.md:50) -/

def matrix (fs : List (Frame d t)) : List (Inc d) :=
  (fs.flatMap fun F => rows F.recd).filter fun q => q.1.ch == .mat

/-- Follow a nonempty cycle up to its first return, with the number of
matrix rows as fuel. Broken and nonreturning walks have no value. -/
def tour (rs : List (Inc d)) (start : ℕ) : ℕ → ℕ → Option (List (Inc d))
  | 0, _ => none
  | fuel+1, i => do
    let q ← rs.find? fun u => u.2.rid == i
    let j ← q.2.rcv
    if j = start then return [q]
    return q :: (← tour rs start fuel j)

def cyclesOK (rs : List (Inc d)) : Prop :=
  (rs.map fun q => q.2.rid).Nodup ∧
  (rs.map fun q => q.2.rcv).Nodup ∧
  ∀ q ∈ rs, ∃ cycle, tour rs q.2.rid rs.length q.2.rid = some cycle ∧
    2 ≤ cycle.length ∧ (cycle.map fun u => u.1.matIO.map Prod.fst).Nodup

/-- The output dart of a matrix incidence as a number, `0` without one.
It is physical: it does not depend on the time at which a path visits
the incidence (the identifier `rid` does). -/
def cycleKey (q : Inc d) : ℕ := (q.1.matIO.map fun io => io.1 + 1).getD 0

/-- The first incidence of a cycle precedes all of them: least output
dart, ties broken by identifier. The output darts of a cycle that
passes `cyclesOK` are distinct, so there only the output dart decides. -/
def leastFirst : List (Inc d) → Bool
  | [] => false
  | c :: cs => (c :: cs).all fun y =>
      decide (cycleKey c < cycleKey y ∨ (cycleKey c = cycleKey y ∧ c.2.rid ≤ y.2.rid))

/-- An even cycle contributes one minus, on its incidence of least output
dart. The choice is physical, so the bit that `roles` stores at an owner
does not depend on the order in which the path visits the cycle.
There is no global distinctness test across cycles (the W moment). -/
def parity (rs : List (Inc d)) (q : Inc d) : Bool :=
  if q.1.ch = .mat then
    match tour rs q.2.rid rs.length q.2.rid with
    | some cycle => decide (cycle.length % 2 = 0) && leastFirst cycle
    | none => false
  else false

/-! ## Exporting an occurrence -/

/-- Decode in row order. A separate triple is kept for a wall arrival
even though that arrow has no receiving row. -/
def receipts (I : IRec2 d) : List (ℕ × ℕ × ℕ) :=
  (rows I).filterMap fun q => do
    let setID ← q.1.decl
    let code ← q.1.wit
    return (q.2.rid, setID, code)

/-- Addresses of the positive level tests, before valuation. The
level index on a telescoping face refers to the upper of its two
depths. Evaluating a requested test is the responsibility of the
common environment. -/
def testAt (r : RowD) : Option Span :=
  match r.term with
  | .n16A j | .n16E j | .u2hi j | .u4E _ j => some (r.pos, j+1)
  | .z4 => some (r.pos, r.rho+1)
  | .u2lo => some (r.pos, r.qry)
  | _ => none

def window (r : RowD) : Option (ℕ × ℕ × Bool) := r.alt.map (r.pos, ·)

/-- Permanent-site tests have radius zero. Keep the W9 locations of
the participating fixed spans. A wall consisting only of attachments
or an empty stop still has a permanent witness in the paid slice. -/
def wallTests (g : ℕ) (h : Replay d t) : List Span :=
  match terminal h with
  | .wd _ => []
  | .ob a b _ =>
    let P := blockers h
    let sites := match h.fixed.filterMap (witOf g P) with
      | [] => (P.sort.find? (inside (a,b))).toList
      | os => os
    sites.map (·, 0)

/-- Finite time support, including both signed windows, arrow marks,
actual shifted bases, and the charged forward tests. Overhanging
permanent pads contribute only their on-path sites. -/
def depends (K : PhiConst2) (t : ℕ) (I : IRec2 d) : Finset ℕ :=
  let tests := (I.base.rows.filterMap testAt).toFinset.biUnion fun z =>
    Ico (z.1+1) (z.1+1+z.2)
  let shifts := ((receipts I).map fun r => r.2.2.unpair.1).toFinset
  (I.base.supp K.toV1 ∪ shifts ∪ tests) ∩ range (t+1)

def sideCode (s : ℕ) (a : Side d) : Tape := [a.piv-s, a.lab.val]

/-- The first fields locate the terminal and its mark relative to the
first specified site. A completed O has two *separate* leaf offsets.
The trailing bits (one per incidence) identify the determinant signs. -/
def roles (h : Replay d t) (I : IRec2 d) (rs : List (Inc d)) : Tape :=
  let f := I.base.first
  let role := match terminal h with
    | .wd u =>
      match u.st with
      | .CO a b => [1] ++ sideCode f a ++ sideCode f b
      | .CP a => [2] ++ sideCode f a
      | .CD i => [3, i-f]
      | _ => []
    | .ob .. => [0]
  [I.base.term.s-f, I.base.tmark-f, I.base.term.e-f] ++ role ++
    (rows I).map fun q => (parity rs q).toNat

/-- The intrinsic sign and the B22 faces are stored independently
of the determinant. The latter is included here in the projected
sign. Valuation can recover each component without a global lookup. -/
def signed (rs : List (Inc d)) (I : IRec2 d) : IRec2 d :=
  let neg := (rows I).foldl (fun b q => b ^^ parity rs q) I.base.sgn
  {I with base := {I.base with sgn := neg}}

def emit (L : Plan d) (x : Instc d) (w : Word d x.t) (rs : List (Inc d))
    (F : Frame d x.t) : Part d x.t :=
  let I := signed rs F.recd
  { hist := F.hist
    recd := I
    intrinsic := I.base.udeg
    receive := receipts I
    roles := roles F.hist I rs
    decl := (declarations L x w F.hist I).map (·.spec)
    depends := depends L.block x.t I
    positive := wallTests L.block.g F.hist ++ I.base.rows.filterMap testAt
    signedStops := I.base.rows.filterMap window
    cost := I.base.cost L.block.toV1
    aux := I.base.aux }

/-- Construct all potential row assignments on w. The per-cycle test
is made after matching all matrix inputs, before placing any signs.
There is one product on the empty list. -/
def decorate (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)
    (hs : List (Replay d x.t)) : List (List (Part d x.t)) := by
  classical
  exact (product (hs.map (frames L p x w))).flatMap fun fs =>
    let ds := fs.flatMap fun F => declarations L x w F.hist F.recd
    let rs := fs.flatMap fun F => rows F.recd
    (product (fs.map (wire x w ds rs))).filterMap fun wired =>
      let ms := matrix wired
      if cyclesOK ms then some (wired.map (emit L x w ms)) else none

/-! ## Contacts and placement (cover.md:54–66)

Reconstruct the tested label from the stored set and prefix. A shifted
contact on a wall keeps its actual base even when the terminal is remote
from the witness. For a matrix derivative the last edge of the remote
leg supplies the test, and the other end uses the output trajectory.
-/

def mainLeg (r : RowD) : List ℕ := r.legs.head?.getD []

def testLeg (r : RowD) : List ℕ := r.legs[1]?.getD (mainLeg r)

def natural (x : Instc d) (w : Word d x.t) (i : ℕ) (A : List ℕ) : ℕ :=
  SC.Phi.Filter.natRun (SCB25.bareVtx x.P w) x.t i (A.map (vDec x.P))

def earlier (K : PhiConst2) (x : Instc d) (w : Word d x.t)
    (i j : ℕ) (A B : List ℕ) : Prop :=
  (B.length ≤ 1 ∨ B[1]? ≠ some (vEnc (SCB25.bareVtx x.P w (j-1)))) ∧
    natural x w i A + K.Dc + 2 ≤ j-i

def unshifted (K : PhiConst2) (x : Instc d) (w : Word d x.t)
    (i j : ℕ) (A B : List ℕ) : Prop :=
  (i < j ∧ earlier K x w i j A B) ∨ (j < i ∧ earlier K x w j i B A)

def shifted (x : Instc d) (w : Word d x.t) (i : ℕ) (A : List ℕ) (k : ℕ) : Prop :=
  k < i ∨ i + natural x w i A < k

/-- Menu membership already checks the receiver ID and the first
attainment. Both kinds of wall hit, like a stretch hit, use the base
in the witness. Only a free terminal may need an unshifted test. -/
def scalarTest (L : Plan d) (x : Instc d) (w : Word d x.t)
    (I J : IRec2 d) (q : Inc d) : Prop :=
  let r := q.1
  let A := mainLeg r
  ∃ k n, r.wit = some (Nat.pair k n) ∧
    match q.2.out with
    | .wall | .dstr _ => shifted x w r.pos A k
    | .dset _ =>
      ∃ f, (terminalFaces L x w J)[n]? = some f ∧
        if f.shifted then shifted x w r.pos A k
        else unshifted L.block x w r.pos f.base A f.path ∧
          (I.base.tkind ≠ .D →
            SC.Phi.Filter.FGeom.FG9s L.block.S9 L.block.K9 (A.length-1) (f.path.length-1))
    | _ => False

def filterPair (L : Plan d) (x : Instc d) (w : Word d x.t)
    (I J : IRec2 d) : Prop :=
  ∀ q ∈ rows I, q.1.tgt = some J.base.tmark →
    if q.1.ch = .mat then
      ∃ y ∈ rows J, q.2.rcv = some y.2.rid ∧
        unshifted L.block x w q.1.pos y.1.pos (testLeg q.1) (mainLeg y.1)
    else scalarTest L x w I J q

/-- Use indices into the actual list. Different histories that project
to the same record never have to be identified in this index type. -/
def placed (c : List (Part d t)) (i : Fin c.length) : IRec2 d := (c.get i).recd

def obstacles (K : PhiConst2) (Pi : Finset ℕ) (I : IRec2 d) : Prop :=
  Disjoint I.base.forb (wallMk Pi) ∧
  if I.base.tkind = .wall then Adv.WallSlice4 K Pi I
  else Disjoint (I.base.pad K.toV1) (obsOf K.g Pi)

/-- Include isolated implicit intervals. The incoming-arrow rule for
retaining them in the recorded list is a later operation. -/
def valid (L : Plan d) (x : Instc d) (w : Word d x.t) (c : List (Part d x.t)) : Prop :=
  (∀ P ∈ c, WF4 L.block x.t P.recd ∧ obstacles L.block (permanents x.P w) P.recd) ∧
    SelfNarrow (placed c) univ ∧
    SC.KID.ValidR2NoL3 L.block (placed c) (filterPair L x w) univ

/-! ## The scalar-arrow fibre (CA1V2A-design.md:72) -/

def eraseRow (r : RowD) : RowD :=
  if demand r then {r with tgt := none, decl := none, wit := none} else r

def eraseOut (u : RowX d) : RowX d :=
  match u.out with
  | .dset _ | .dstr _ | .wall => {u with out := .none, rcv := none}
  | _ => u

/-- Retain matrix incidence matches and their signs, local sources,
all individual B22 faces, and the sets offered. Recompute the derived
support without the scalar destinations (ConcreteCA1L_STR.lean:79–93). -/
def strip (L : Plan d) (P : Part d t) : Part d t :=
  let I := P.recd
  let J : IRec2 d := ⟨{I.base with rows := I.base.rows.map eraseRow}, I.rx.map eraseOut⟩
  {P with recd := J, receive := receipts J, depends := depends L.block t J}

/-- A split has no path argument. A path witnesses availability of
potential labels for a fixed grouping of a *single* D3 occurrence.
Take the union only over these witnesses. There is no union over
signed histories, grouped stretches or projected interval records. -/
def menus (L : Plan d) (p : Par) (x : Instc d) (hs : List (Replay d x.t)) :
    Finset (List (Part d x.t)) := by
  classical
  exact (univ : Finset (Word d x.t)).biUnion fun w => (decorate L p x w hs).toFinset

end
end D4

noncomputable section

/-- The unique neutral source contributes the empty product. Idle
permanent sites of other sources cannot create another empty product. -/
def split (L : Plan d) (p : Par) (x : Instc d) :
    Replay d x.t → List (List (Part d x.t)) :=
  fun a =>
    if unfinishedAny a.work then []
    else if a.src.occurrence = [0] then [[]]
    else (D4.group L.block.g a a.work []).flatMap fun bs =>
      let hs := bs.map (D4.restrictTo L.block.g p.R a)
      (D4.menus L p x hs).toList.filter fun c => !c.isEmpty

/-- The entire pre-compatibility universe, including placements on
unsuccessful paths, without modifying multiplicities in split. -/
def parts (L : Plan d) (p : Par) (x : Instc d) : Finset (Part d x.t) := by
  classical
  exact (univ : Finset (Word d x.t)).biUnion fun w =>
    ((finals L p x (permanents x.P w)).flatMap (split L p x)).flatten.toFinset

/-- Replay the menu on the actual path, including receiver sets and
carriers. Use the original permanent set even outside active slices. -/
def compatible (L : Plan d) (p : Par) (x : Instc d) :
    Word d x.t → List (Part d x.t) → Prop :=
  fun w c => c = [] ∨
    (c ∈ D4.decorate L p x w (c.map Part.hist) ∧ D4.valid L x w c)

/-- Code the complete pre-arrow list by indices in one finite alphabet.
All generated stripped parts occur in this alphabet. Looking up an
index never replaces a summand by an element of its projection fibre.
This is an internal class index, unrelated to physical addresses. -/
def classKey (L : Plan d) (p : Par) (x : Instc d) : List (Part d x.t) → Tape := by
  classical
  let alphabet := (parts L p x).toList.map (D4.strip L)
  exact fun c => c.map fun I => alphabet.idxOf (D4.strip L I)

end
end CritFPTAS.CA1V2J
