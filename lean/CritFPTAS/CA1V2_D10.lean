import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_D6
import CritFPTAS.CA1V2_D9

/-!
# CA-1 v2, D10. Issued contours and their recipients

CA1V2-design.md:89–93, CA1V2A-design.md:107–121, packets.md:7,37–46,83–104.

The four instance fields take `L p x`, with `m` inferred from the priority
argument where present. At assembly use `count Z D id` on the assembled
producer. The projection in this last definition abstracts the carrier
of the common law until the other fields of the engine are available.

Success is the positive upper test. A visible certificate must work with
the same physical names on every bare path consistent with the positive
reports. Its numerical event is recovered on the actual path for charging.
The register computation can reject a spelling, check a guessed absence or
cancel a correction without removing that success from the count.
-/

noncomputable section
namespace CritFPTAS.CA1V2J

open Finset AH ReadoutAsm CA2 SC.Phi

variable {d m : ℕ} (L : Plan d) (p : Par) (x : Instc d)

namespace D10

abbrev Trial := Fin (4+4)
abbrev Code (d : ℕ) := List (Fin (d+2))
abbrev Token := ℕ × ℕ

def limit := L.stepRadius * cutL p.CQ x.n x.s

/-! ## The three event channels

Keep the geometric list in the coordinates of RD14. The *statistical*
list uses SlotD7Diag.plusD. Its even serials are exactly D6.rowEvent's
serials. Several reasons for the same deterministic event cost one token.
-/

def token (e : Event) : Token := (e.serial, e.radius)

def geometric (z : Token) : Event := ⟨2,z.1,z.2,0,z.1⟩
def deterministic (z : Token) : Event := ⟨1,z.1,z.2,0,2*z.1+1⟩

def geo : Word d x.t → Finset Token :=
  ConcreteD.EGD x.P L.stepRadius (cutL p.CQ x.n x.s)

def near (a b r : ℕ) : Prop := a ≤ b + r ∧ b ≤ a + r

/-- A present slot uses D6's original depth. Missing slots and slots
outside S already enter SCB25.missBare (SCB25Defs.lean:118–127). -/
def shortAt (w : Word d x.t) (j h : ℕ) (k : Fin d) : Prop :=
  (D4.slotRoot x w j k).isSome ∧
    D4.depth x w j k ≤ D6.shortScale L * (1 + h)

open Classical in
def supplement (w : Word d x.t) : Finset Token :=
  SlotD7Diag.ends w ∪
    ((range (x.t+1) ×ˢ Icc 1 (limit L p x)).filter fun z =>
      (∃ o ∈ permanents x.P w, near z.1 o z.2) ∨ ∃ k, shortAt L x w z.1 z.2 k)

def rowTokens (w : Word d x.t) (σ : Finset x.V) (τ : D6.Env L p x) : Finset Token :=
  D6.events x w L ⟨∅,σ,D6.readStatus x L p τ⟩


def spin (η : Ω L p x) : Finset x.V := η.1.2.1
def environment (η : Ω L p x) : D6.Env L p x := D6.environment x L p η.1
def prob (_ : D6.Env L p x) : Finset x.V → ℝ := Hid2.spinLaw x.P

open Classical in
/-- Keep the row index alongside its level until the physical projection.
Use the actual row, including the selected slot and its own window. -/
def levels (w : Word d x.t) (a : D6.Draw x) : Finset (D6.Index d x.t × ℕ) :=
  let rp := D6.actual x w L a.status
  (univ ×ˢ range (limit L p x + 1)).filter fun z =>
    D6.eligible x rp a.redraw z.1 z.2 (limit L p x) ∧ z.1.st + z.1.off ≤ x.t

/-- The shifted first-level test of `D8.retained` at descendant bound `g`
and level `r`, read from the draw (stops.md:19 and :53, all designated
descendants through the gap; levels.md §4.3 at a regular slab). -/
def shiftedHit (w : Word d x.t) (a : D6.Draw x) (i : D6.Index d x.t) (g r : ℕ) : Prop :=
  if hd : 2 ≤ d then
    -- rev5: the levels where `D8.first` tests (`N_g ≥ 4(1+reach) + N₁`, stops.md:42); below them
    -- the record bound of (N13) is not available.
    4 * (1 + g) + D0.firstTest hd ≤ r ∧
    let σ := ConcreteD4.restrictS4 x.P.S (ConcreteD.bv a.redraw)
    let G := D0.geometry hd
    let threshold := Real.exp (-(D0.markLoss hd) * r)
    let F := (D6.actual x w L a.status).F
    match D6.physical x w i with
    | none => False
    | some b0 =>
      let b := D6.site x w b0
      if D6.slab x b < G.Cstar * r then
        ∃ y ∈ D8.descendants x (F.T i) g, ∃ k : Fin 3,
          threshold < |SCLevels.rowS x.P.GS (D6.vertex x w) { F with y := fun _ => y } r (i,k) σ|
      else
        let M := D8.shiftedLabels x a.status G g r
        ∃ (y : SCLevels.Wd d) (k : Fin 3) (h : (b,y,k) ∈ D8.potential x G g r),
          SCLevelsN1518.isRetained (M.prox x.P.GS G.K0 r) (M.mR G.c0 r) threshold
            (M.S x.P.GS) ⟨(b,y,k),h⟩ σ
  else False

open Classical in
/-- Shifted level certificates: a static correction at level r of a stopped
link or a high U1 term uses the hidden test `ℓ ≤ r < R_i` of `D8.first`,
with (N18) at the prescribed shift length (packets.md:100). -/
def shifted (w : Word d x.t) (a : D6.Draw x) : Finset (D6.Index d x.t × ℕ × ℕ) :=
  let rp := D6.actual x w L a.status
  (univ ×ˢ (range (limit L p x + 1) ×ˢ range (limit L p x + 1))).filter fun z =>
    rp.short z.1 = false ∧ shiftedHit L x w a z.1 z.2.1 z.2.2 ∧ z.2.2 < rp.F.R z.1 ∧
      z.2.2 + (z.1.len + z.2.1) ≤ limit L p x ∧ z.1.st + z.1.off ≤ x.t

/-- Even serials, as for `D6.rowEvent`; the shift bound is part of the name.
The window includes the shift, so the issuing contour pays for it
(stops.md:42, the query length of `N_g`). -/
def shiftedSerial (i : D6.Index d x.t) (g r : ℕ) : ℕ :=
  Nat.pair (Encodable.encode i) (Nat.pair r (g+1))

def shiftedEvent (i : D6.Index d x.t) (g r : ℕ) : Event :=
  ⟨0,i.st+i.off,r,i.len + g,2 * shiftedSerial x i g r⟩

def shiftedDrawTokens (w : Word d x.t) (a : D6.Draw x) : Finset Token :=
  (shifted L p x w a).image fun z =>
    (shiftedSerial x z.1 z.2.1 z.2.2, (shiftedEvent x z.1 z.2.1 z.2.2).radius)

def shiftedTokens (w : Word d x.t) (σ : Finset x.V) (τ : D6.Env L p x) : Finset Token :=
  shiftedDrawTokens L p x w ⟨∅,σ,D6.readStatus x L p τ⟩

def stat : Word d x.t → Finset x.V → D6.Env L p x → Finset Token :=
  SlotD7Diag.plusD (fun w σ τ => rowTokens L p x w σ τ ∪ shiftedTokens L p x w σ τ)
    (supplement L p x)

open Classical in
def pool (w : Word d x.t) (a : D6.Draw x) : Finset Event :=
  ((levels L p x w a).image fun z => D6.rowEvent z.1 z.2) ∪
    (supplement L p x w).image deterministic ∪ (geo L p x w).image geometric ∪
    (shifted L p x w a).image fun z => shiftedEvent x z.1 z.2.1 z.2.2

/-! ## Contour syntax

Every nonempty separator-free walk is tested. The typed form starts with
a frame at the issuer. The first two ports carry the bits, so even a leaf
can send both symbols. A missing port stays at the base, an existing port
is followed by its reverse. After the frame comes the actual traversal.
AH.decode sees both the excursions and the traversal.
-/

open D5 (Bits)

def bitPort (b : Bool) : Fin (d+2) := ⟨b.toNat, by cases b <;> simp⟩

def bounce (u : x.V) (b : Bool) : Code d :=
  let k := bitPort (d := d) b
  match AH.portNbr x.P u k.val with
  | none => [k]
  | some y =>
    [k,⟨D5.port x y u % (d+1), Nat.lt_succ_of_lt (Nat.mod_lt _ (Nat.succ_pos d))⟩]

/-- A unary length and then exactly that many data bits. Three initial
ones reserve all one- and two-step walks for unframed tests. -/
def contour (u : x.V) (data : Bits) (walk : Code d) : Code d :=
  ([true,true,true] ++ D5.tally data.length ++ data).flatMap (bounce x u) ++ walk

def takeBit (u : x.V) (s : Code d) : Option (Bool × Code d) := do
  let k ← s.head?
  let b := k.val == 1
  let part := bounce x u b
  guard (s.take part.length = part)
  return (b, s.drop part.length)

def takeLength (u : x.V) : ℕ → Code d → Option (ℕ × Code d)
  | 0, _ => none
  | n+1, s => do
    let (b,t) ← takeBit x u s
    if b then
      let (k,r) ← takeLength u n t
      return (k+1,r)
    else return (0,t)

def takeBits (u : x.V) : ℕ → Code d → Option (Bits × Code d)
  | 0, s => some ([],s)
  | n+1, s => do
    let (b,t) ← takeBit x u s
    let (bs,r) ← takeBits u n t
    return (b::bs,r)

def unframe (u : x.V) (s : Code d) : Option (Bits × Code d) := do
  let (n,t) ← takeLength x u s.length s
  guard (3 ≤ n)
  takeBits x u (n-3) t

/-! Each vertex section has a required bit, a collision bit, then a
sequence of typed strings. A leading zero terminates the section. The
remaining bits after the last visit are available for register choices.
The check of the actual format and the no-repeat test belong to selection.
-/

inductive Kind
  | correction | read | descriptor
  deriving DecidableEq

structure Section where
  needed : Bool
  collision : Bool
  names : List (Kind × Bits)

def entryBits (e : Kind × Bits) : Bits :=
  let tag := match e.1 with
    | .correction => [false]
    | .read => [true,false]
    | .descriptor => [true,true]
  true :: (tag ++ D5.tally e.2.length ++ e.2)

def sectionBits (a : Section) : Bits :=
  a.needed :: a.collision :: (a.names.flatMap entryBits ++ [false])

def takeEntry (bs : Bits) : Option ((Kind × Bits) × Bits) := do
  let (k,t) ← (match bs with
    | false :: t => some (Kind.correction,t)
    | true :: false :: t => some (Kind.read,t)
    | true :: true :: t => some (Kind.descriptor,t)
    | _ => none)
  let n := (t.takeWhile id).length
  let r := t.drop (n+1)
  guard (n < t.length ∧ n ≤ r.length)
  return ((k,r.take n),r.drop n)

def takeEntries : ℕ → Bits → Option (List (Kind × Bits) × Bits)
  | _, false :: t => some ([],t)
  | n+1, true :: t => do
    let (a,r) ← takeEntry t
    let (as',s) ← takeEntries n r
    return (a::as',s)
  | _, _ => none

def sections : List x.V → Bits → Option (List (x.V × Section) × Bits)
  | [], t => some ([],t)
  | u :: us, a :: b :: t => do
    let (ns,r) ← takeEntries t.length t
    let (ss,q) ← sections us r
    return ((u,⟨a,b,ns⟩)::ss,q)
  | _, _ => none

def header (u : x.V) (s : Code d) : Option (List (x.V × Section) × Bits) := do
  let (bs,w) ← unframe x u s
  sections x (AH.decode x.P u w).dedup bs

/-- In the unframed upper test allow every available positive answer.
Framed records may trace through other vertices without claiming them. -/
def asks (u : x.V) (s : Code d) : Finset x.V :=
  let all := (AH.decode x.P u s).toFinset
  match header x u s with
  | none => all
  | some (ss,_) => all ∩ insert u ((ss.filter fun e => e.2.needed).map Prod.fst).toFinset

/-! ## Physical reports

An incoming tail and the designated slot suffice for the upper test. The
last real departure is in the past of the dummy trial. In that block its
label can be supplied directly from the current letter (packets.md:3).
No past label includes a time. A negative answer adds no fact.
-/

abbrev Fact (V : Type) (d : ℕ) := V × Option V × Option (Fin d)

def fact (w : Word d x.t) (j : ℕ) : Fact x.V d :=
  (D6.vertex x w j, D6.previous x w j, slotChron w j)

def facts (w : Word d x.t) (n : ℕ) : Finset (Fact x.V d) :=
  (range (n+1)).image (fact x w)

structure View (V : Type) (d : ℕ) where
  clock : ℕ
  site : V
  trial : Trial
  code : Code d
  seen : Finset (Fact V d)

def time {t : ℕ} (j : Fin t) (b : Trial) : ℕ :=
  if b.val < 4 then (Fin.rev j).val else t

def view (w : Word d x.t) (j : Fin x.t) (b : Trial) (s : Code d) : View x.V d :=
  let n := time j b
  let u := D6.vertex x w n
  ⟨n,u,b,s,(facts x w n).filter fun a => a.1 ∈ asks x u s⟩

/-- The local version takes the current arrival and the positive answers
at the addresses of this piece alone. At a dummy the current slot is none. -/
def fromReport (n : ℕ) (u : x.V) (pre : Option x.V) (slot : Option (Fin d))
    (b : Trial) (s : Code d) (past : TrialReport x.V d) : View x.V d :=
  let labels := past.filterMap fun (v,mv) =>
    mv.map fun a => (v,a.1,some (a.2.1 a.2.2))
  ⟨n,u,b,s,insert (u,pre,slot) (labels.toFinset.filter fun z => z.1 ∈ asks x u s)⟩

def supports (v : View x.V d) := (AH.decode x.P v.site v.code).toFinset
def required (v : View x.V d) := v.seen.image Prod.fst

def extendsView (v : View x.V d) (w : Word d x.t) : Prop :=
  (x.P.bareRun w).isSome ∧ D6.vertex x w v.clock = v.site ∧
    v.seen ⊆ facts x w v.clock

/-! ## Certificates

Use the same finite search for label tests at every issuer. A witness
identifies its pivot and, for a pair, its other endpoint. The comparisons
of lags below are on candidate paths. The public test retains the witness
only if the returned positive labels force the comparison. In particular
it cannot consult the order of two unrelated past reports.
-/

inductive Reason
  | endpoint
  | missing
  | identification
  | short (slot : ℕ)
  | cycle
  | excess
  | row (offset role : ℕ)
  | shifted (offset role shift : ℕ)
  deriving DecidableEq

structure Ticket (V : Type) where
  event : Event
  pivot : V
  partner : Option V
  why : Reason

def rowRole (i : D6.Index d x.t) : ℕ :=
  match i with
  | .inl z => z.2.2.2.val
  | .inr z => z.2.val

def rowTickets (w : Word d x.t) (a : D6.Draw x) : List (Ticket x.V) :=
  (levels L p x w a).toList.map fun z =>
    let e := D6.rowEvent z.1 z.2
    ⟨e,D6.vertex x w e.center,none,.row z.1.off (rowRole x z.1)⟩

def shiftedTickets (w : Word d x.t) (a : D6.Draw x) : List (Ticket x.V) :=
  (shifted L p x w a).toList.map fun z =>
    let e := shiftedEvent x z.1 z.2.1 z.2.2
    ⟨e,D6.vertex x w e.center,none,.shifted z.1.off (rowRole x z.1) z.2.1⟩

def attach (w : Word d x.t) (e : Event) (rs : List (Option x.V × Reason)) :
    List (Ticket x.V) :=
  rs.map fun r => ⟨e,D6.vertex x w e.center,r.1,r.2⟩

open Classical in
/-- The two-sided identification test includes triangles and excludes
only the natural middle at lag two (SCPhi3Valid.lean:76–79). -/
def fixedTickets (w : Word d x.t) (z : Token) : List (Ticket x.V) :=
  let i := z.1
  let h := z.2
  let v := D6.vertex x w
  let ends := if h = 1 ∧ (i = 0 ∨ i = x.t) then [(none,Reason.endpoint)] else []
  let misses := if h = 1 ∧ i ∈ SCB25.missBare x.P w then [(none,Reason.missing)] else []
  let pairs := if h = 2 then
      (List.range (x.t+1)).filterMap fun j =>
        if identP x.P.GS v i j then some (some (v j),Reason.identification) else none
    else []
  let short := (List.finRange d).filterMap fun k =>
    if shortAt L x w i h k then some (none,Reason.short k.val) else none
  attach x w (deterministic z) (ends ++ misses ++ pairs ++ short)

open Classical in
/-- N5. A cycle needs only its centre. A lag test carries a specific
positive partner in the closed ball before any exclusion of smaller names. -/
def geoTickets (w : Word d x.t) (z : Token) : List (Ticket x.V) :=
  let u := D6.vertex x w z.1
  let ball := Geo3.ballLv x.P.GS u z.2
  let cycles := if ¬ (x.P.GS.induce ball).IsAcyclic then [(none,Reason.cycle)] else []
  let pairs := (List.range (x.t+1)).filterMap fun j =>
    let v := D6.vertex x w j
    if v ∈ ball ∧ ¬ near z.1 j z.2 then some (some v,Reason.excess) else none
  attach x w (geometric z) (if 1 ≤ z.2 then cycles ++ pairs else [])

def tickets (w : Word d x.t) (a : D6.Draw x) : List (Ticket x.V) :=
  (supplement L p x w).toList.flatMap (fixedTickets L x w) ++
  (geo L p x w).toList.flatMap (geoTickets x w) ++ rowTickets L p x w a ++
  shiftedTickets L p x w a

def reasonCode : Reason → Tape
  | .endpoint => [0]
  | .missing => [1]
  | .identification => [2]
  | .short k => [3,k]
  | .cycle => [4]
  | .excess => [5]
  | .row off role => [6,off,role]
  | .shifted off role g => [7,off,role,g]

/-- Physical test names use visit indices in the public contour. Only
the charging map recovers absolute positions and the numerical serial. -/
def stamp (site : x.V) (s : Code d) (a : Ticket x.V) : Tape :=
  let vs := AH.decode x.P site s
  [vs.idxOf a.pivot, (a.partner.map (fun v => vs.idxOf v + 1)).getD 0,
    a.event.level, a.event.window] ++ reasonCode a.why

def serves (b : Trial) (a : Ticket x.V) (site : x.V) : Prop :=
  match trialKind b with
  | .rcd => True
  | .f13 | .o13 | .r14 =>
    a.why = .excess ∧ (a.pivot = site ∨ a.partner = some site)

def payable (site : x.V) (b : Trial) (s : Code d) (U : Finset x.V) (a : Ticket x.V) : Prop :=
  serves x b a site ∧ a.pivot ∈ U ∧ (∀ z ∈ a.partner, z ∈ U) ∧
    a.event.radius ≤ L.stepRadius * s.length

open Classical in
def offers (w : Word d x.t) (a : D6.Draw x) (site : x.V) (b : Trial)
    (s : Code d) (U : Finset x.V) : List (Tape × Event) :=
  ((tickets L p x w a).filter fun c => decide (payable L x site b s U c)).map
    fun c => (stamp x site s c,c.event)

def reports (v : View x.V d) (a : D6.Draw x) (w : Word d x.t) : Finset Tape :=
  ((offers L p x w a v.site v.trial v.code (required x v)).map Prod.fst).toFinset

open Classical in
/-- Intersection of the physical tests of the compatible words. The
union supplies a finite domain and prevents success on an empty fibre.
No raw time or first-violation rank has to be encoded in the label. -/
def tests (v : View x.V d) (a : D6.Draw x) : Finset Tape :=
  let ws := univ.filter (extendsView x v)
  (ws.biUnion (reports L p x v a)).filter fun r => ∀ w ∈ ws, r ∈ reports L p x v a w

/-! ## Typed identifiers and issuance

The D7 spelling lists signed offsets from the processing vertex. Transmit
successive differences in each run, so that walking the ordered stretch
marks or the ordered endpoints costs only the span and the number of marks.
Decode against the sign alphabet, before filtering by the forbidden set.
-/

def displacement (n : ℕ) : ℤ :=
  if n % 2 = 0 then Int.ofNat (n/2) else Int.negSucc (n/2)

def differences : ℤ → Tape → Tape
  | _, [] => []
  | i, b :: bs => D7.signed (displacement b - i) :: differences (displacement b) bs

def signBits (s : Tape) : Bits :=
  let k := s[7]?.getD 0
  let offsets := s.drop 8
  D5.fields (s.take 8 ++ differences 0 (offsets.take k) ++ differences 0 (offsets.drop k))

def entries (ss : List (x.V × Section)) (k : Kind) : List (x.V × Bits) :=
  ss.flatMap fun z => z.2.names.filterMap fun a => if a.1 = k then some (z.1,a.2) else none

def guesses (ss : List (x.V × Section)) : Finset (Key x.V) :=
  (D7.signKeys L p x).filter fun a => (a.1,signBits a.2) ∈ entries x ss .correction

def typed (k : ℕ) (a : Key x.V) : Key x.V := (a.1,k :: a.2)

def bitKeys (ss : List (x.V × Section)) (kind : Kind) (k : ℕ) : Finset (Key x.V) :=
  ((entries x ss kind).map fun a => typed x k (a.1,a.2.map Bool.toNat)).toFinset

/-- One collision per *declared* physical site. Additional visits used
for tests need no collision mark. The other three tags are disjoint from
the empty tape of a site (D7.Identifier, packets.md:46,98,108). -/
def identifiers (ss : List (x.V × Section)) (F : Finset (Key x.V)) : Finset (Key x.V) :=
  D4.physicalSet ((ss.filter fun e => e.2.collision).map Prod.fst).toFinset ∪
    F.image (typed x 1) ∪ bitKeys x ss .read 2 ∪ bitKeys x ss .descriptor 3

def piece (v : View x.V d) (r : Tape) : Request x.V d :=
  let ss := ((header x v.site v.code).map Prod.fst).getD []
  let F := if trialKind v.trial = .rcd then guesses L p x ss else ∅
  ⟨supports x v, required x v, identifiers x ss F, v.code, v.site, v.trial, r,
    F.toList, v.code.length⟩

/-- Use the fixed order of the set of *physical* tests. Its first
element is independent of the numerical event used for payment. -/
def attempt (v : View x.V d) (a : D6.Draw x) : Option (Request x.V d) :=
  if v.code ≠ [] ∧ Fin.last (d+1) ∉ v.code ∧
      v.site ∈ required x v ∧ required x v ⊆ supports x v then
    (tests L p x v a).toList.head?.map (piece L p x v)
  else none

def observe (η : Ω L p x) : D6.Draw x := D6.observed x L p η.1

def issue (w : Word d x.t) (a : D6.Draw x) (y : Idx p x) : Option (Request x.V d) :=
  let j := y.1
  let b := y.2.1
  let v := view x w j b (List.ofFn y.2.2.2)
  if (b.val < 4 ∨ j.val = 0) ∧ trace x w (time j b) = some v.site then
    attempt L p x v a
  else none

/-- Select the numerical copy of the successful physical test. The
default is only for totality outside issued requests on bare words. -/
def payment (w : Word d x.t) (a : D6.Draw x) (i : Request x.V d) : Event :=
  ((offers L p x w a i.site i.trial i.code i.required).lookup i.test).getD
    (deterministic (0,1))

end D10

/-- The raw index is the one used in RD14, with all separator-free
positive guesses retained independently of subsequent cancellations. -/
def requests : Word d x.t → (Fin x.t → Fin m) → Ω L p x → List (Request x.V d) :=
  fun w _ η => univ.toList.filterMap (D10.issue L p x w (D10.observe L p x η))

def recipients : Word d x.t → Ω L p x → Finset Event :=
  fun w η => D10.pool L p x w (D10.observe L p x η)

def route : Word d x.t → (Fin x.t → Fin m) → Ω L p x → Request x.V d → Event :=
  fun w _ η => D10.payment L p x w (D10.observe L p x η)

/-- Individual piece success. Engine.trial handles the nonempty first
piece and simultaneous pieces, including on the four terminal trials. -/
def succ : Word d x.t → (Fin x.t → Fin m) → Ω L p x →
    Fin x.t → Fin (4+4) → List (Fin (d+2)) → Prop :=
  fun w ρ η j b s => ∃ i ∈ requests L p x w ρ η,
    (if i.trial.val < 4 then trace x w (Fin.rev j).val = some i.site
     else j.val = 0 ∧ trace x w x.t = some i.site) ∧ i.trial = b ∧ i.code = s

/-- Project precisely the redraw and environment of the D6 sample. The
path price is the same family as in Prices.rate. -/
def count {Q : Quadrature d m} {L : Plan d} {p : Par} {x : Instc d}
    (Zfam : SCTransport.PathFam) (D : Producers Q L p x) (sample : D.kit.Ω → Ω L p x) :
    Counting D where
  Z := Probe2A5.zWord x.P Zfam
  Sp := Finset x.V
  fin := inferInstance
  St := D6.Env L p x
  spin := D10.spin L p x ∘ sample
  env := D10.environment L p x ∘ sample
  prob := D10.prob L p x
  geo := D10.geo L p x
  stat := D10.stat L p x

namespace D10

/-! ## Structural properties of the projections

These facts let the counting proofs discard the typed payload. In
particular the choice of a successful test precedes both lookup on
the path being charged and the application of any absence products.
-/

theorem pool_token (w : Word d x.t) (η : Ω L p x) (e : Event)
    (he : e ∈ recipients L p x w η) :
    token e ∈ geo L p x w ∨
      token e ∈ stat L p x w (spin L p x η) (environment L p x η) := by
  classical
  unfold recipients pool at he
  rcases mem_union.mp he with h | h
  · rcases mem_union.mp h with h | h
    · right
      unfold stat SlotD7Diag.plusD
      rcases mem_union.mp h with hs | hs
      · obtain ⟨⟨i,r⟩,hz,rfl⟩ := mem_image.mp hs
        have hm := (D6.eligible_event x w L (observe L p x η) i r (limit L p x)
          (mem_filter.mp hz).2.1).1
        exact mem_union_left _ (mem_image.mpr ⟨_,mem_union_left _ hm,rfl⟩)
      · obtain ⟨z,hz,rfl⟩ := mem_image.mp hs
        exact mem_union_right _ (mem_image.mpr ⟨z,hz,rfl⟩)
    · obtain ⟨z,hz,rfl⟩ := mem_image.mp h
      exact Or.inl hz
  · right
    unfold stat SlotD7Diag.plusD
    obtain ⟨z,hz,rfl⟩ := mem_image.mp h
    refine mem_union_left _ (mem_image.mpr ⟨_,mem_union_right _ (mem_image.mpr ⟨z,hz,rfl⟩),rfl⟩)

theorem ticket_event (w : Word d x.t) (a : D6.Draw x) (c : Ticket x.V)
    (hc : c ∈ tickets L p x w a) :
    c.event ∈ pool L p x w a ∧ c.pivot = D6.vertex x w c.event.center := by
  classical
  unfold tickets at hc
  unfold pool
  rcases List.mem_append.mp hc with h | h
  · rcases List.mem_append.mp h with h | h
    · rcases List.mem_append.mp h with h | h
      · obtain ⟨z,hz,hm⟩ := List.mem_flatMap.mp h
        unfold fixedTickets attach at hm
        obtain ⟨_,_,rfl⟩ := List.mem_map.mp hm
        exact ⟨mem_union_left _ (mem_union_left _ (mem_union_right _
          (mem_image_of_mem deterministic (mem_toList.mp hz)))),rfl⟩
      · obtain ⟨z,hz,hm⟩ := List.mem_flatMap.mp h
        unfold geoTickets attach at hm
        obtain ⟨_,_,rfl⟩ := List.mem_map.mp hm
        exact ⟨mem_union_left _ (mem_union_right _
          (mem_image_of_mem geometric (mem_toList.mp hz))),rfl⟩
    · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
      exact ⟨mem_union_left _ (mem_union_left _ (mem_union_left _
        (mem_image.mpr ⟨z,mem_toList.mp hz,rfl⟩))),rfl⟩
  · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
    exact ⟨mem_union_right _ (mem_image.mpr ⟨z,mem_toList.mp hz,rfl⟩),rfl⟩

theorem extends_view (w : Word d x.t) (hw : (x.P.bareRun w).isSome)
    (j : Fin x.t) (b : Trial) (s : Code d) :
    extendsView x (view x w j b s) w :=
  ⟨hw,rfl,filter_subset _ _⟩

theorem test_payment (w : Word d x.t) (a : D6.Draw x) (v : View x.V d)
    (hv : extendsView x v w) (r : Tape) (hr : r ∈ tests L p x v a) :
    (r,payment L p x w a (piece L p x v r)) ∈
      offers L p x w a v.site v.trial v.code (required x v) := by
  classical
  let os := offers L p x w a v.site v.trial v.code (required x v)
  have hm : r ∈ (os.map Prod.fst).toFinset :=
    (mem_filter.mp hr).2 w (mem_filter.mpr ⟨mem_univ _,hv⟩)
  obtain ⟨z,hz,hzr⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
  have hit : (os.lookup r).isSome :=
    List.lookup_isSome_iff.mpr ⟨z,hz,beq_iff_eq.mpr hzr.symm⟩
  change (r,(os.lookup r).getD (deterministic (0,1))) ∈ os
  obtain ⟨e,he⟩ := Option.isSome_iff_exists.mp hit
  rw [he,Option.getD_some]
  obtain ⟨xs,ys,hxy,_⟩ := List.lookup_eq_some_iff.mp he
  rw [hxy]
  exact List.mem_append_right _ List.mem_cons_self

/-- Both the radius bound and a decoded pivot for the issuer-ball
estimate hold on the full list, even if all selected weights vanish. -/
theorem route_spec (w : Word d x.t) (hw : (x.P.bareRun w).isSome)
    (ρ : Fin x.t → Fin m) (η : Ω L p x) (i : Request x.V d)
    (hi : i ∈ requests L p x w ρ η) :
    let e := route L p x w ρ η i
    e ∈ recipients L p x w η ∧ e.radius ≤ L.stepRadius * i.charge ∧
      D6.vertex x w e.center ∈ i.required ∧
      D6.vertex x w e.center ∈ x.P.gsBall i.charge i.site := by
  classical
  obtain ⟨y,_,hy⟩ := List.mem_filterMap.mp hi
  simp only [issue,attempt,Option.ite_none_right_eq_some,Option.map_eq_some_iff] at hy
  obtain ⟨_,⟨_,_,_,hsub⟩,r,hr,rfl⟩ := hy
  have hpay := test_payment L p x w (observe L p x η) _
    (extends_view x w hw y.1 y.2.1 (List.ofFn y.2.2.2)) r (mem_toList.mp (List.mem_of_head? hr))
  obtain ⟨c,hc,he⟩ := List.mem_map.mp hpay
  obtain ⟨ht,hb⟩ := List.mem_filter.mp hc
  obtain ⟨_,hp,_,hbound⟩ := of_decide_eq_true hb
  obtain ⟨hc',hpiv⟩ := ticket_event L p x w (observe L p x η) c ht
  have he' := congrArg Prod.snd he
  dsimp only at he'
  rw [hpiv] at hp
  rw [he'] at hc' hp hbound
  exact ⟨hc',hbound,hp,AH.decode_mem_gsBall x.P _ _ (List.mem_toFinset.mp (hsub hp))⟩

end D10
end CritFPTAS.CA1V2J
end
