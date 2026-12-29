import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_D2
import CritFPTAS.d6phiN_lemmaB_inj
import CritFPTAS.d6phiN_lemmaT_pot
import CritFPTAS.SCWordsRun

/-!
# CA-1 v2, D3. Reduction and evaluation of signed histories

The fields are `reduce L x`, `rounds L p x`, `finals L p x` and `value Q L p x`.
Use the event-indexed form of the root stage, including its order and multiplicity
(`d6phiN_lemmaB_inj.lean:298–389,447,1013`). The two W7 tests select the
endpoints of one translation interval. Their justification is a sum over the
whole interval, as in CA1V2A-design.md:50 and words.md:72–76.

The work list contains every exclusion. The wall list tracks the paid hulls.
An evaluation carries a multiplier for each free word and one factor for each
fixed span or attachment. The state supplies the incidences omitted from the
multiplier. A new W5 projection therefore sees the results of earlier runs.
The proofs of the grouped identity and the inverse belong to P3 and P7.
-/

namespace CritFPTAS.CA1V2J
open Finset AH ReadoutAsm SC.Phi SC.Words CA2
open SC.Phi.N.lemmaB_inj_aux
variable {d m t : ℕ}

namespace D3

abbrev Site := ℕ × ℕ
abbrev Span := D2.Span

/-! ## Rightmost branches and the two frontiers -/

structure Move (d : ℕ) where
  pre : List (Item d)
  left : Item d
  word : WWord d
  right : Item d
  post : List (Item d)
  events : List (Ev d)
  result : Item d

def Move.work (b : Move d) : List (Item d) :=
  b.pre ++ wrap b.left b.right (jLE b.events) (jRE b.events) b.result ++ b.post

/-- The event decoder checks the two run budgets and the W7 gap equalities
(d6phiN_lemmaB_inj.lean:65,269,920). -/
def moves (g : ℕ) (work : List (Item d)) : List (Move d) :=
  match focus work with
  | none => []
  | some (pre, l, w, r, post) =>
    (coreEvs g l w r).filterMap fun es =>
      (nw g l w r es).map fun y => ⟨pre, l, w, r, post, es, y⟩

def Move.gapL (b : Move d) : ℕ := gapB b.left (.wd b.word)
def Move.gapR (b : Move d) : ℕ := gapB (.wd b.word) b.right

/-- Absolute range of starts at fixed offset, old span and exterior (words.md:72). -/
def Move.orbit (b : Move d) (g : ℕ) : Span :=
  (b.left.hi + 1 + g, b.right.lo - (g + b.word.span))

/-- True for the positive (rightmost) term. The rank is zero-based.
Both signs have rank zero on a singleton (CA1V2A-design.md:50). -/
def Move.extreme (b : Move d) (g : ℕ) : Option (Bool × ℕ) :=
  let rank := b.word.s - (b.orbit g).1
  match b.events with
  | _ :: .sTp :: _ => some (true, rank)
  | _ :: .sTm :: _ => some (false, rank)
  | _ => none

/-- Last working pivot in forms 2 and 3, or the specified parent in form 1. -/
def pivot (w : WWord d) : ℕ :=
  match w.st with
  | .U1 x => x.piv
  | .U2 i _ | .U3 _ i => i
  | _ => w.e

def width (w : WWord d) : ℕ :=
  match w.st with
  | .U2 i _ => i + 1 - w.s
  | _ => w.span

/-- Pinned formal system of W5 (ConcreteCA1L_W4.lean:159–163). -/
def pins (w : WWord d) : Finset Site :=
  match w.st with
  | .U1 x => {(x.piv - w.s, 0), (x.piv - w.s, x.lab.val + 1)}
  | .U2 _ _ =>
    let i := width w - 1
    insert (i, 0) (insert (i, d + 1) ((Ico 1 d).image fun j => (i, j)))
  | _ => ∅

/-- The second W5 incidence in caterpillar coordinates (SCWordsCat.lean:61). -/
def leaf (w : WWord d) : Ev d → Option Site
  | .rowB1 off j | .rowC1 _ off j | .rowC3 off j => some (off, j.val + 1)
  | .rowB2 | .rowC2 _ | .rowC4 => some (0, d)
  | .rowB3 => some (width w - 1, d + 1)
  | _ => none

def sideSite (x : Side d) : Site := (x.piv, x.lab.val + 1)

def keptSides : WSt d → List (Side d)
  | .U1 x | .U3 x _ | .CP x => [x]
  | .CO x y => [x, y]
  | _ => []

def keptForward : WSt d → List (ℕ × FM)
  | .U2 i f => [(i, f)]
  | .U3 _ i | .CD i => [(i, .M)]
  | _ => []

/-- Absolute protected arguments of a state. The outgoing path spin uses
leaf number d+1, with sides numbered from 1 to d-1 (words.md:110–116). -/
def protectedSites (st : WSt d) : Finset Site :=
  ((keptSides st).map sideSite).toFinset ∪
    (keptForward st).toFinset.biUnion fun z => (Ico 1 d ∪ {d + 1}).image fun j => (z.1, j)

structure Run (d : ℕ) where
  dir : Dir
  start : ℕ
  room : ℕ
  len : ℕ
  label : Option (Fin (d - 1))

def Run.pos (r : Run d) (j : ℕ) : ℕ :=
  match r.dir with
  | .L => r.start - j
  | .R => r.start + j

def Run.retained (r : Run d) : List (Side d) :=
  r.label.toList.map fun j => ⟨r.pos (r.len + 1), j⟩

def runEvent (ls rs : Option Span) : Ev d → Option (Run d)
  | .succ dir a j =>
    (if dir = .L then ls else rs).map fun z => ⟨dir, z.1, z.2, a, some j⟩
  | .exh dir a =>
    (if dir = .L then ls else rs).map fun z => ⟨dir, z.1, z.2, a, none⟩
  | _ => none

/-- Decode both starts before joining (ConcreteCA1L_W8.lean:484). -/
def Move.runs (b : Move d) : List (Run d) :=
  match brOf b.word b.events with
  | some (.pair _ _ _ ls rs es) => es.filterMap (runEvent ls rs)
  | _ => []

def Run.entry (r : Run d) : ℕ × Bool × ℕ × Bool :=
  (r.start, decide (r.dir = .R), r.len, r.label.isSome)

/-- Room inside the old span, exact gap, first blocked success pivot,
queried pivot, and success and exhaustion answers (words.md:106). -/
def Move.query (b : Move d) (g : ℕ) (r : Run d) : Tape :=
  let n := if r.dir = .L then b.gapL else b.gapR
  let cap := r.room + n - g
  [r.room, n, r.pos (cap + 1), r.pos (r.len + 1),
    (decide (r.len + g < r.room + n)).toNat, (decide (r.len + g = r.room + n)).toNat]

/-! The first entry of the tape is the branch index for full replay. The
event block is independent of that index so that a restriction can change
the number of alternatives at the opposite frontier. It uses the root tags
and explicit label, offset and direction fields (d6phiN_lemmaB_inj.lean:3321).
The absolute replay tape is internal, separate from the physical key. -/

def eventTape (e : Ev d) : Tape :=
  evTag e :: match e with
    | .rowB1 a j | .rowC3 a j => [a, j.val]
    | .rowC1 j a k => [j.val, a, k.val]
    | .rowC2 j | .rowD1 j | .rowE1 j => [j.val]
    | .sD js bk fw => [bk.toNat, fw.toNat, js.length] ++ js.map Fin.val
    | .succ dir a j => [(decide (dir = .R)).toNat, a, j.val]
    | .exh dir a | .absorb dir a => [(decide (dir = .R)).toNat, a]
    | .attach dir => [(decide (dir = .R)).toNat]
    | _ => []

/-- Nearest item and permanent blockers on each side, old pivot offset,
both endpoint tests, joined flags and new frontiers (CA1V2A-design.md:60). -/
def Move.frontiers (b : Move d) (g : ℕ) (P : Finset ℕ) : Tape :=
  let w := b.word
  let os := b.orbit g
  let l := (P.filter fun o => o < w.s).max
  let r := (P.filter fun o => w.e < o).min
  [b.left.lo, b.left.hi, (isOb b.left).toNat, b.right.lo, b.right.hi, (isOb b.right).toNat,
    (WithBot.unbotD 0 l), (WithTop.untopD 0 r), b.gapL, b.gapR,
    w.s, w.e, pivot w - w.s, os.1, os.2, (decide (b.gapL = g)).toNat,
    (decide (b.gapR = g)).toNat, (jLE b.events).toNat, (jRE b.events).toNat,
    b.result.lo, b.result.hi, (isOb b.result).toNat]

def Move.record (b : Move d) (g : ℕ) (P : Finset ℕ) (i : ℕ) : Step :=
  let w := b.word
  let y := (b.events.head?.bind (leaf w)).map fun z => (w.s + z.1, z.2)
  let es := b.events.flatMap eventTape
  { rule := tagOf b.events
    origin := w.s
    leaf := y.getD (pivot w, 0)
    omitted := protectedSites w.st ∪ y.toFinset
    runs := b.runs.map Run.entry
    extreme := b.extreme g
    choices := [i, es.length] ++ es ++ b.frontiers g P ++ b.runs.flatMap (b.query g) }

/-- A wall attachment pays through the touched boundary of each obstacle.
The remote end of an idle obstacle stays outside this hull (packets.md:94). -/
def Move.hull (b : Move d) : Span :=
  (if jLE b.events && isOb b.left then b.left.hi else b.result.lo,
   if jRE b.events && isOb b.right then b.right.lo else b.result.hi)

def Move.walls (b : Move d) (g t : ℕ) (old : List Span) : List Span :=
  if isOb b.result then
    D2.spans g t ((b.hull :: old).toFinset.biUnion fun z => Icc z.1 z.2)
  else old

def advance (g : ℕ) (Pi : Finset ℕ) (a : Replay d t) (b : Move d) (i : ℕ) : Replay d t :=
  { a with
    work := b.work
    steps := a.steps ++ [b.record g (insert 0 (insert t Pi)) i]
    walls := b.walls g t a.walls }

end D3

/-- The full permanent set is installed in the work list by D2. A finished
history has one absorbing continuation (CA1V2-design.md:75). -/
def reduce (L : Plan d) (x : Instc d) : Finset ℕ → Replay d x.t → List (Replay d x.t) :=
  fun Pi a =>
    if unfinishedAny a.work then
      (D3.moves L.block.g a.work).zipIdx.map fun z => D3.advance L.block.g Pi a z.1 z.2
    else [a]

/-- A common fuel from the initial potentials (SCPhiWords.lean:218–221). -/
def rounds (L : Plan d) (p : Par) (x : Instc d) : Finset ℕ → ℕ :=
  fun Pi => ((original x).map fun s => pot (start L p x Pi s).work).foldr max 0

/-- Iterate the multiset expansion as a list, preserving source order
and every occurrence (CA1V2JSelected.lean:63–66). -/
def finals (L : Plan d) (p : Par) (x : Instc d) : Finset ℕ → List (Replay d x.t) :=
  fun Pi => (fun l : List (Replay d x.t) => l.flatMap (reduce L x Pi))^[rounds L p x Pi]
    ((original x).map (start L p x Pi))

noncomputable section
namespace D3
open AH.N.RD8S

/-! ## Spin arguments, explicit incidences and the initial multiplier

Tables use absolute chronological positions with formal side labels. Only
their physical interpretation uses a bijection of the side labels. The
centered owners use the actual slot order (words.md:61,134). A dummy
occupies its place in the array even though its spin is zero.
-/

structure Spins (d : ℕ) where
  a : ℕ → ℝ
  z : ℕ → Fin (d - 1) → ℝ

abbrev Table (d : ℕ) := Spins d → ℝ
abbrev Beta (d t : ℕ) := Fin t → Equiv.Perm (Fin (d - 1))
abbrev Draw (d m t : ℕ) := Fin t → Letter d × Fin m

def draw (w : Word d t) (ρ : Fin t → Fin m) : Draw d m t :=
  fun k => (letterAt w k, ρ (Fin.rev k))

def physical (x : Instc d) (w : Word d x.t) (s : Source d x.t) (β : Beta d x.t)
    (σ : Finset x.V) : Spins d where
  a i := if h : i < x.t then spinV σ (pivAt x.P w ⟨i, h⟩) else 0
  z i j :=
    if h : i < x.t then
      let k : Fin x.t := ⟨i, h⟩
      let l := if k ∈ s.centered then j else β k j
      spinO σ (slotAt x.P w k (D2.sideSlot (slotL (letterAt w k)) l))
    else 0

def Spins.side (σ : Spins d) (x : Side d) : ℝ :=
  yInc d (σ.a x.piv) (σ.z x.piv x.lab)

def Spins.path (σ : Spins d) (i : ℕ) (dir : Dir) : ℝ :=
  yInc d (σ.a i) (σ.a (if dir = .L then i - 1 else i + 1))

/-- The formal direction uses every side, with the actual chosen path incidence
as the outgoing F (words.md:9–13). -/
def Spins.forward (σ : Spins d) (z : ℕ × FM) : ℝ :=
  let f := fPiv d (σ.a z.1) (σ.a (z.1 + 1))
  match z.2 with
  | .F => f
  | .M => (∑ j, σ.side ⟨z.1, j⟩) - ((d : ℝ) - 1) * f

/-- A product with specified factors still exposed. In particular a bare M
can be opened again after a join without dividing by its value. -/
structure Factor (d : ℕ) where
  mul : Table d
  sides : List (Side d) := []
  forward : List (ℕ × FM) := []

def Factor.eval (f : Factor d) (σ : Spins d) : ℝ :=
  f.mul σ * (f.sides.map σ.side).prod * (f.forward.map σ.forward).prod

def Factor.times (f h : Factor d) : Factor d :=
  ⟨fun σ => f.mul σ * h.mul σ, f.sides ++ h.sides, f.forward ++ h.forward⟩

def expose (st : WSt d) (u : Table d) : Factor d :=
  ⟨u, keptSides st, keptForward st⟩

/-- Absorb every incidence except those named by the new state. Erase one
occurrence per retained name (SCPhiWords.lean:312–361). -/
def Factor.multiplier (f : Factor d) (st : WSt d) : Table d :=
  let xs := (keptSides st).foldl List.erase f.sides
  let ys := (keptForward st).foldl List.erase f.forward
  Factor.eval ⟨f.mul, xs, ys⟩

/-- Scalar left when an initial side is exposed (CA1V2_D2.lean, sideVal). -/
def sideScalar (d : ℕ) (c : D2.SideChoice) : ℝ :=
  (if c.1 then p0 d else 1) * (if c.2.isSome then (1 - p0 d)⁻¹ else 1) / qd d

def rowWeight (Q : Quadrature d m) (s : Source d t) (e : Draw d m t)
    (keep : List (Side d)) (σ : Spins d) (k : Fin t) : ℝ :=
  let v := D2.row s k
  let μ := D2.priorityMean Q v (slotL (e k).1)
  let c := if k ∈ s.centered then D2.priority Q v (e k) - μ
           else if (D2.labels v).Nonempty then μ else 1
  c * ∏ j, if (⟨k.val, j⟩ : Side d) ∈ keep then sideScalar d (v j)
      else D2.sideVal d (σ.a k.val) (σ.z k.val j) (v j)

def armWeight (s : Source d t) (keep : List (ℕ × FM)) (σ : Spins d) (k : Fin t) : ℝ :=
  if (k.val, FM.F) ∈ keep then
    match s.transition k with
    | some j => if k.val + 1 < t then D2.armVal d σ.a k.val j / qd d else 0
    | none => 0
  else D2.transitionVal d σ.a k (s.transition k)

/-- The initial pin, the signed long-arm powers and all rows in one span.
The overall complement sign stays in Source.sign (pivots.md:127–137). -/
def initialTable (Q : Quadrature d m) (s : Source d t) (e : Draw d m t) (z : Span)
    (xs : List (Side d)) (ys : List (ℕ × FM)) : Table d :=
  fun σ =>
    let ks := univ.filter fun k : Fin t => k.val ∈ Icc z.1 z.2
    (if z.1 = 0 then D2.initialVal d (σ.a 0) s.initial else 1) *
      (∏ k ∈ ks, armWeight s ys σ k) * ∏ k ∈ ks, rowWeight Q s e xs σ k

/-! ## Pinned projections W4 and W5

The only extra path spins in the caterpillar are the incoming and outgoing
end leaves. Both maps below use those same two addresses. An absent formal
argument is vacant, including every site in the pin set.
-/

def formal (d s n : ℕ) (I : Finset Site) : Spins d where
  a i :=
    let v := if i < s then (0, d)
             else if i < s + n then (i - s, 0) else (n - 1, d + 1)
    if s ≤ i + 1 ∧ i ≤ s + n ∧ v ∈ I then 1 else 0
  z i j := if s ≤ i ∧ i < s + n ∧ (i - s, j.val + 1) ∈ I then 1 else 0

def Spins.read (σ : Spins d) (s : ℕ) (v : Site) : ℝ :=
  if v.2 = 0 then σ.a (s + v.1)
  else if h : v.2 < d then
    if h' : 0 < v.2 then σ.z (s + v.1) ⟨v.2 - 1, by omega⟩ else 0
  else if v.2 = d then σ.a (s - 1) else σ.a (s + v.1 + 1)

def Spins.embed (σ : Spins d) (w : WWord d) : Finset Site :=
  (Cat.catFree d (width w) (pins w)).filter fun v => σ.read w.s v = 1

abbrev Config (w : WWord d) := Cat.CatΩ d (width w) (pins w)

def restriction (w : WWord d) (u : Table d) (I : Config w) : ℝ :=
  u (formal d w.s (width w) I.val)

/-- The conditional mean of the current multiplier (ConcreteCA1L_W5.lean:40). -/
def mean (w : WWord d) (u : Table d) : ℝ :=
  let wt := Cat.catWt d (width w) (pins w)
  (∑ I, wt I * restriction w u I) / ∑ I, wt I

/-- The centered block solution at the selected leaf (CA1V2JB.lean:1298). -/
def solve (w : WWord d) (u : Table d) (y : Site) : Config w → ℝ :=
  CA1B.solve4 d (width w) (pins w) (fun I => restriction w u I - mean w u) y

/-- Difference at the two leaf fillings, extended by zero with occupied
parent (ConcreteCA1L_W4.lean:408–413, words.md:47–59). -/
def projected (w : WWord d) (u : Table d) (y : Site) : Table d :=
  fun σ =>
    let I := σ.embed w
    let h := SCAn.Poisson.gExt (Cat.catGraph d (width w)) (solve w u y)
    if (y.1, 0) ∈ I then 0 else h (I.erase y) - h (insert y I)

/-! ## Integrated W8 runs

Each successful label gets its share of every nonempty subset containing
it. Its Y is left outside the multiplier. The earlier integrated pivots
use the side blocking pattern with vacant ends (words.md:99–106).
-/

def Spins.blocked (σ : Spins d) (i : ℕ) : Bool :=
  decide (∃ j, σ.z i j = 1)

/-- Nonempty coefficient in the success polynomial (ConcreteCA1L_W8.lean:63). -/
def successCoeff (d : ℕ) (B : Finset (Fin (d - 1))) (Vy : ℝ) : ℝ :=
  qd d ^ (d - 1 - B.card) *
    (thetaW d * (rhoW d - 1) * (pd d - (1 - Vy)) - qd d * lamc d * Vy)

def successTail (σ : Spins d) (q y : ℕ) (j : Fin (d - 1)) : ℝ :=
  ∑ B ∈ (univ : Finset (Fin (d - 1))).powerset.filter (fun B => j ∈ B),
    (1 / (B.card : ℝ)) * successCoeff d B (1 - σ.a y) *
      ∏ k ∈ B.erase j, σ.side ⟨q, k⟩

def Run.integrated (r : Run d) : ℕ :=
  if r.label.isSome then r.len else r.len - 1

def Run.pattern (r : Run d) (σ : Spins d) : List Bool :=
  (List.range r.integrated).map fun j => σ.blocked (r.pos (j + 1))

/-- Integrate a pivots on success and a−1 on positive exhaustion. At
zero exhaustion the original incidence is still present (words.md:104). -/
def Run.multiplier (r : Run d) : Table d :=
  fun σ =>
    let front := (-1 : ℝ) ^ r.len * (1 - σ.a r.start) * runRatio d (r.pattern σ)
    match r.label with
    | some j => front * successTail σ (r.pos (r.len + 1)) (r.pos (r.len + 2)) j
    | none =>
      if r.len = 0 then σ.path r.start r.dir
      else front * aFac d (σ.blocked (r.pos r.len)) * σ.path (r.pos r.len) r.dir

def runProduct (rs : List (Run d)) : Factor d :=
  ⟨fun σ => (rs.map fun r => r.multiplier σ).prod, rs.flatMap Run.retained, []⟩

/-! ## Scalar chain and rightmost row

The singleton uses the sides-first choice of SCPhiWords.lean:416–469.
On feasible fillings its degree-at-least-two basis product times pivot
vacancy equals the product of all its Y's. Only the chosen outward
arguments are replaced by runs. For instance with one side and both
path leaves the back incidence runs and the forward one stays in place.
-/

def singletonCoeff (d n : ℕ) : ℝ :=
  if 2 ≤ n then -((d : ℝ) - 1) * lamc d * qd d ^ (d + 1 - n) else 0

def singletonFactor (c : ℝ) (p : ℕ) (js : List (Fin (d - 1))) (bk fw : Bool) :
    Factor d :=
  let k := js.length + bk.toNat + fw.toNat
  let back := bk && decide (2 ≤ js.length)
  let next := fw && (decide (2 ≤ js.length) || (decide (js.length = 1) && bk))
  { mul := fun σ => c * singletonCoeff d k *
      (if back then σ.path p .L else 1) * (if next then σ.path p .R else 1)
    sides := js.map fun j => ⟨p, j⟩ }

/-- Substitute W6 in e E + f F. The two contributions to the same bare
direction are combined as in SCPhiWords.lean:446–451. -/
def chain (p : ℕ) (e f : ℝ) (es : List (Ev d)) : Factor d :=
  let a := f + ((d : ℝ) - 1) * e
  let c := a / (2 * d)
  match es with
  | .sM :: _ => ⟨fun _ => e - c, [], [(p, .M)]⟩
  | .sD js bk fw :: _ => singletonFactor c p js bk fw
  | .sTp :: _ => ⟨fun _ => a / 2, [], [(p, .F)]⟩
  | .sTm :: _ => ⟨fun _ => -(a / 2), [], [(p - 1, .F)]⟩
  | _ => ⟨0, [], []⟩

def outgoing (d : ℕ) (f : FM) : ℝ :=
  match f with
  | .F => 1
  | .M => -((d : ℝ) - 1)

/-- W5 non-scalar branch. Each outward leaf is supplied by its run.
The remaining sides stay explicit until classification (words.md:55–61). -/
def pairFactor (w : WWord d) (u : Table d) (ev : Ev d) (c : ℝ)
    (xs : List (Side d)) : Factor d :=
  let h := projected w u ((leaf w ev).getD (0, 0))
  ⟨fun σ => c * h σ, xs, []⟩

/-- One primary row before its runs and joins (SCPhiWords.lean:482–534).
Only rows B and C project. A keeps the full incoming product. -/
def primary (w : WWord d) (u : Table d) (es : List (Ev d)) : Factor d :=
  match w.st, es with
  | _, .rowA :: _ => expose w.st u
  | .U1 x, .rowB0 :: tail => chain x.piv (mean w u / ((d : ℝ) - 1)) 0 tail
  | .U1 x, (ev@(.rowB1 off j)) :: _ =>
    pairFactor w u ev 1 [x, ⟨w.s + off, j⟩]
  | .U1 x, .rowB2 :: _ => pairFactor w u .rowB2 1 [x]
  | .U1 x, .rowB3 :: _ => pairFactor w u .rowB3 1 [x]
  | .U2 i .F, .rowC0 :: tail => chain i 0 (mean w u) tail
  | .U2 i .M, .rowC0 :: _ => ⟨fun _ => mean w u, [], [(i, .M)]⟩
  | .U2 i .M, (ev@(.rowC1 l off j)) :: _ =>
    pairFactor w u ev 1 [⟨i, l⟩, ⟨w.s + off, j⟩]
  | .U2 i .M, (ev@(.rowC2 l)) :: _ => pairFactor w u ev 1 [⟨i, l⟩]
  | .U2 _ f, (ev@(.rowC3 off j)) :: _ =>
    pairFactor w u ev (outgoing d f) [⟨w.s + off, j⟩]
  | .U2 _ f, .rowC4 :: _ => pairFactor w u .rowC4 (outgoing d f) []
  | .U2 i .M, .rowD1 j :: _ => ⟨u, [⟨i, j⟩], []⟩
  | .U2 _ f, .rowD2 :: _ => ⟨fun σ => outgoing d f * u σ, [], []⟩
  | .U3 x i, .rowE1 j :: _ => ⟨u, [x, ⟨i, j⟩], []⟩
  | .U3 x _, .rowE2 :: _ => ⟨fun σ => outgoing d .M * u σ, [x], []⟩
  | _, _ => ⟨0, [], []⟩

/-! ## Replay of the current tables

Free multipliers are indexed by the words in the current work list. Only
the new entry changes. A joined free neighbour contributes its entire
factor. Existing wall factors stay on the frozen list, even when both
obstacles are joined. This keeps the active parts of a long wall separate.
-/

structure Layer (d : ℕ) where
  work : List (Item d)
  free : WWord d → Table d
  frozen : List (Span × Table d)

def initial (Q : Quadrature d m) (e : Draw d m t) (a : Replay d t) : Layer d where
  work := a.work
  free w := initialTable Q a.src e (w.s, w.e) (keptSides w.st) (keptForward w.st)
  frozen := a.fixed.map fun z => (z, initialTable Q a.src e z [] [])

def Layer.neighbor (l : Layer d) (joined : Bool) (x : Item d) : Factor d :=
  match joined, x with
  | true, .wd w => expose w.st (l.free w)
  | _, _ => ⟨1, [], []⟩

/-- Only the runs in this event block enter the new product
(CA1V2A-design.md:55). -/
def Layer.product (l : Layer d) (b : Move d) : Factor d :=
  let f := primary b.word (l.free b.word) b.events
  let right := l.neighbor (jRE b.events) b.right
  let left := l.neighbor (jLE b.events) b.left
  ((f.times (runProduct b.runs)).times right).times left

def Layer.applyMove (l : Layer d) (b : Move d) : Layer d :=
  let f := l.product b
  match b.result with
  | .wd w => ⟨b.work, Function.update l.free w (f.multiplier w.st), l.frozen⟩
  | .ob .. => ⟨b.work, l.free, (b.hull, f.eval) :: l.frozen⟩

/-- Replay a branch against the work list that issued it. The branch
index is internal to the full execution (CA1V2A-design.md:52). -/
def Layer.step (g : ℕ) (l : Layer d) (s : Step) : Option (Layer d) := do
  let i ← s.choices.head?
  let b ← (moves g l.work)[i]?
  return l.applyMove b

def replay (Q : Quadrature d m) (g R : ℕ) (Pi : Finset ℕ) (e : Draw d m t)
    (a : Replay d t) : Option (Layer d) :=
  let first := D2.beginReplay g R Pi a.src
  a.steps.foldlM (Layer.step g) (initial Q e first)

def Layer.eval (l : Layer d) (σ : Spins d) : ℝ :=
  ((words l.work).map fun w => (expose w.st (l.free w)).eval σ).prod *
    (l.frozen.map fun z => z.2 σ).prod

/-- Average the remaining formal side names jointly at each pivot
(words.md:61,134). The same name is used on every read. -/
def average (x : Instc d) (w : Word d x.t) (s : Source d x.t) (l : Layer d)
    (σ : Finset x.V) : ℝ :=
  (∑ β : Beta d x.t, l.eval (physical x w s β σ)) / (Fintype.card (Beta d x.t) : ℝ)

end D3

/-- Signed final weight at one spin set. The Gibbs weight and the three
source powers are supplied in CA1V2JA.lean:507–516. -/
def value (Q : Quadrature d m) (L : Plan d) (p : Par) (x : Instc d) :
    Word d x.t → (Fin x.t → Fin m) → Replay d x.t → Finset x.V → ℂ :=
  fun w ρ a σ =>
    match D3.replay Q L.block.g p.R (permanents x.P w) (D3.draw w ρ) a with
    | none => 0
    | some l =>
      let v := D3.average x w a.src l σ
      ((if a.src.sign then -v else v : ℝ) : ℂ)

namespace D3

/-! ## Execution and replay invariants -/

variable (Q : Quadrature d m) (L : Plan d) (p : Par) (x : Instc d)
variable {g R : ℕ} {Pi : Finset ℕ} {e : Draw d m t} {a : Replay d t} {l : Layer d}

/-- One replay lookup recovers the selected move, including on repeated branches. -/
theorem step_ok (b : Move d) (i : ℕ) (P : Finset ℕ)
    (hi : (moves g l.work)[i]? = some b) :
    Layer.step g l (b.record g P i) = some (l.applyMove b) := by
  change ((moves g l.work)[i]?.bind fun b => some (l.applyMove b)) = _
  rw [hi]
  rfl

/-- Appending a recorded branch updates the previous layer once. -/
theorem advance_ok (b : Move d) (i : ℕ)
    (hl : replay Q g R Pi e a = some l) (hw : l.work = a.work)
    (hi : (moves g a.work)[i]? = some b) :
    replay Q g R Pi e (advance g Pi a b i) = some (l.applyMove b) := by
  unfold replay at *
  simp only [advance, List.foldlM_append, hl, List.foldlM_cons, List.foldlM_nil]
  simpa using step_ok b i (insert 0 (insert t Pi)) (l := l) (by rw [hw, hi])

/-- On every emitted history the evaluation reaches exactly the recorded work list.
This holds for arbitrary letter and priority draws. -/
theorem replay_all (P : Finset ℕ) (e : Draw d m x.t) (a : Replay d x.t)
    (h : a ∈ finals L p x P) :
    ∃ l, replay Q L.block.g p.R P e a = some l ∧ l.work = a.work := by
  unfold finals at h
  generalize rounds L p x P = n at h
  induction n generalizing a with
  | zero =>
    rw [Function.iterate_zero_apply] at h
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp h
    exact ⟨initial Q e (start L p x P s), rfl, rfl⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply'] at h
    obtain ⟨old, ho, hs⟩ := List.mem_flatMap.mp h
    obtain ⟨l, hl, hw⟩ := ih old ho
    unfold reduce at hs
    split at hs
    · obtain ⟨⟨b, i⟩, hi, rfl⟩ := List.mem_map.mp hs
      have hbi := List.mem_zipIdx_iff_getElem?.mp hi
      refine ⟨l.applyMove b, advance_ok Q b i hl hw hbi, ?_⟩
      change (l.applyMove b).work = b.work
      unfold Layer.applyMove
      cases b.result <;> rfl
    · rw [List.mem_singleton] at hs
      exact hs.symm ▸ ⟨l, hl, hw⟩

/-- Erasing the extra data gives the successful branches of the rightmost
step as a list. This is independent of the gap and initialization hypotheses
needed to rule out unlisted cases. -/
theorem exact_stages (c : List (Item d)) (hc : unfinishedAny c = true) :
    (moves g c).map Move.work = (SC.Phi.step g c).filterMap id := by
  unfold moves SC.Phi.step
  rw [if_pos hc]
  cases he : focus c with
  | none => rfl
  | some v =>
    obtain ⟨pre, L, w, R, post⟩ := v
    simp only [fus_stage, List.map_filterMap, List.filterMap_map]
    apply List.filterMap_congr rfl
    intro es _
    simp only [Function.comp_apply, id_eq, out_eq_nw]
    cases nw g L w R es <;> rfl

/-- Adapt the max-fold bound of CITNSem.lean:270 with empty value zero. -/
theorem initial_bound (Pi : Finset ℕ) {s : Source d x.t} (hs : s ∈ original x) :
    pot (start L p x Pi s).work ≤ rounds L p x Pi := by
  unfold rounds
  generalize original x = ll at *
  induction ll with
  | nil => contradiction
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    rcases List.mem_cons.mp hs with h | h
    · subst a
      exact le_max_left _ _
    · exact le_trans (ih h) (le_max_right _ _)

/-- The common number of layers suffices for every surviving branch. -/
theorem finished (P : Finset ℕ) (a : Replay d x.t) (h : a ∈ finals L p x P) :
    unfinishedAny a.work = false := by
  have bound (n : ℕ) (a : Replay d x.t)
      (ha : a ∈ (fun l : List (Replay d x.t) => l.flatMap (reduce L x P))^[n]
        ((original x).map (start L p x P))) (hu : unfinishedAny a.work = true) :
      pot a.work + n ≤ rounds L p x P := by
    induction n generalizing a with
    | zero =>
      rw [Function.iterate_zero_apply] at ha
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ha
      exact initial_bound L p x P hs
    | succ n ih =>
      rw [Function.iterate_succ_apply'] at ha
      obtain ⟨old, ho, hs⟩ := List.mem_flatMap.mp ha
      unfold reduce at hs
      split at hs
      · rename_i hu'
        obtain ⟨⟨b, i⟩, hi, rfl⟩ := List.mem_map.mp hs
        have hm : b.work ∈ (moves L.block.g old.work).map Move.work :=
          List.mem_map.mpr ⟨b, List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hi), rfl⟩
        rw [exact_stages _ hu'] at hm
        obtain ⟨v, hv, hev⟩ := List.mem_filterMap.mp hm
        change v = some b.work at hev
        subst v
        have hp := SC.Phi.N.lemmaT_pot_step hv
        have hi' := ih old ho hu'
        change pot b.work + (n + 1) ≤ _
        omega
      · rename_i hu'
        rw [List.mem_singleton] at hs
        exact (hu' (hs ▸ hu)).elim
  by_contra! hf
  have hu : unfinishedAny a.work = true := by simpa using hf
  have hp := pot_pos_of_unf hu
  have hb := bound (rounds L p x P) a h hu
  omega

end D3

end
end CritFPTAS.CA1V2J
