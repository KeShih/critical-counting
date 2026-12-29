import CritFPTAS.CoefficientRules
import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_D8
import CritFPTAS.CA1V2_D9
import CritFPTAS.CA1V2_D10
import CritFPTAS.AHPacket
import CritFPTAS.ahm2bN_rd11_combine

/-!
# CA-1 v2, D11. Sparse register transitions

CA1V2-design.md:89–97, CA1V2A-design.md:109–133, packets.md §§2–5.

Use `registers L p x`, `depth L p x`, `updates Q L p x` and `delta Q L p x`.
The finite local tables are private. They use the D7 sample, D8 jets,
D9 recorded occurrences and physical corrections, and D10 positive tests.
A contour is addressed by the reports, without a timestamp on any past move.
Its value sums the entire occurrence list at the specified physical data.

The register state preceding the terminal projection is also the state for
the matrix realization. Only the list interface serializes it to a tape.
There is no hit counter here. Restoration uses the total spelling length,
including the separators of every selected simultaneous request.
-/

noncomputable section
namespace CritFPTAS.CA1V2J

open Finset AH ReadoutAsm CA2 SC.Phi
open D10 (Trial Code)
open D5 (Bits)
open ConcreteC (vEnc vDec)
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {d m : ℕ} (Q : Quadrature d m) (L : Plan d) (p : Par) (x : Instc d)

namespace D11

/-! ## Absence tests

The same physical predicate can be demanded by several tests of one
component. A product of Boolean indicators is idempotent. The alternative
for a *failed* earlier absence will be one minus this product.
-/

structure Probe (V : Type) where
  center : V
  radius : ℕ
  full : Bool
  bad : Finset V
  deriving DecidableEq

def Probe.width {V : Type} (a : Probe V) : ℕ := 2 * a.radius + 3

def Probe.u {V : Type} [DecidableEq V] (a : Probe V) (v : V) : ℂ :=
  if v ∈ a.bad then 0 else 1

def Probe.b {V : Type} [DecidableEq V] (a : Probe V) (v : V) : ℂ := a.u v - 1

/-- A positive witness contributes a required address. All smaller
candidates must be absent (packets.md:78). -/
structure Claim (V : Type) where
  anchor : ℕ
  test : Probe V
  positive : Finset V

variable (w : Word d x.t)

def band (t i r : ℕ) : Finset ℕ := Icc (i-r) (min t (i+r))
def sites (A : Finset ℕ) : Finset x.V := A.image (D6.vertex x w)
def path := sites x w (range (x.t+1))

def absent (a : Claim x.V) : Bool :=
  let U := if a.test.full then path x w else sites x w (range a.anchor)
  decide (Disjoint a.test.bad U)

/-- Guess the entire membership pattern only at the fixed radius two.
The lag-one and lag-two natural incidences are visible in the band. -/
def starClaim (i : ℕ) : Claim x.V :=
  let u := D6.vertex x w i
  let U := x.P.gsBall 2 u
  ⟨i,⟨u,2,true,U \ path x w⟩,U ∩ path x w⟩

def firstPresent (U : Finset x.V) : Finset x.V :=
  ((U ∩ path x w).toList.mergeSort (fun u v => decide (vEnc u ≤ vEnc v))).head?.toFinset

def firstClaim (i r : ℕ) (U : Finset x.V) : Claim x.V :=
  let K := firstPresent x w U
  let bad := U.filter fun u => ∀ v ∈ K, vEnc u < vEnc v
  ⟨i,⟨D6.vertex x w i,r,true,bad⟩,K⟩

/-- Through radius h, all lags at most h are checked on the actual
contiguous window. Outside it, only the first distance of a violation
matters. For the two-sided test keep a positive site before excluding
smaller choices. For the one-sided test use consecutive survival tests,
so that no ordering of two remote reports is ever queried. -/
def capClaims (i h : ℕ) : List (Claim x.V) :=
  let u := D6.vertex x w i
  let near := sites x w (band x.t i h)
  let remote := fun r => x.P.gsBall r u \ near
  let radii := List.range' 1 h
  let threshold := fun F => radii.find? fun r => !decide (Disjoint (remote r) F)
  let full := match threshold (path x w) with
    | none => [firstClaim x w i h (remote h)]
    | some r => [firstClaim x w i h (remote (r-1)), firstClaim x w i h (remote r)]
  let early := fun r => (⟨i,⟨u,h,false,remote r⟩,∅⟩ : Claim x.V)
  let past := match threshold (sites x w (range i)) with
    | none => [early h]
    | some r => [early (r-1),early r]
  full ++ past

/-- Include the full low comparison range of a short trajectory
even on its static face (KIDDefs.lean:484–499). A short static row
evaluates its actual cap `D6.cap` (`D8.before`), which is at most the
short-window depth `D6.shortScale L * (1 + span)` (`D6.short`), so that
depth is also checked (packets.md:100, the short-window test). -/
def reach (I : IRec2 d) (r : RowD) : ℕ :=
  let lo := if D4.short r then D4.lowRange L r else 0
  let span := I.base.term.span
  let sh := if D4.short r && r.term = .static then D6.shortScale L * (1 + span) else 0
  let h := match r.term with
    | .shortJ => D6.shortScale L * (1 + span)
    | .z4 => 2 * (r.rho+1) + L.block.Bbuf + 2
    | _ => ((D4.testAt r).map Prod.snd).getD 0
  max h (max lo sh)

open Classical in
/-- Z1 uses a genuine route witness from the capped, original tree.
The Taylor and Fourier choices remain private to the local jet. -/
def changeClaims (I : IRec2 d) (q : D4.Inc d) : List (Claim x.V) :=
  if q.1.term = .z4 then
    (D6.index x I q).toList.map fun j =>
      let a : D8.Request x := ⟨w,I,q,j⟩
      let h := reach L I q.1
      let U := (x.P.gsBall h (D6.vertex x w q.1.pos)).filter fun v =>
        ∃ z ∈ SCShort.allPos (D8.T0D (D8.tree x a)), D8.witness L x a z v
      firstClaim x w q.1.pos h U
  else []

def rowClaims (I : IRec2 d) (q : D4.Inc d) : List (Claim x.V) :=
  let r := reach L I q.1
  (if r = 0 then [] else capClaims x w q.1.pos r) ++ changeClaims L x w I q

/-! ## Physical components

The independent sets in the correction sum refer to distinct physical
keys. Recover the pad by the signed displacement from its processing
vertex. This also works for a key naming several distinct numerical
fibres. The temporal sets are used only in generating the tables.
-/

abbrev Signs := Finset (D7.SignAddr L p x)
abbrev Parts (x : Instc d) := List (Part d x.t)

def atSite (v : x.V) : ℕ :=
  ((List.range (x.t+1)).find? fun i => D6.vertex x w i == v).getD (x.t+1)

def padLen (a : Key x.V) : ℕ := a.2[1]?.getD 0

def pad (a : Key x.V) : Finset ℕ :=
  let i := atSite x w a.1 - a.2[2]?.getD 0
  Ico i (i + padLen x a)

def signs (c : Parts x) : Signs L p x :=
  univ.filter fun a => a.val ∈ corrections L p x w c

def signCost (F : Signs L p x) : ℕ := ∑ a ∈ F, padLen x a.val

open Classical in
def subsets (c : Parts x) : Finset (Signs L p x) :=
  (signs L p x w c).powerset.filter fun F =>
    signCost L p x F ≤ H p x ∧
      (F : Set (D7.SignAddr L p x)).Pairwise fun a b => Disjoint (pad x w a.val) (pad x w b.val)

def raw (I : Part d x.t) : Finset ℕ :=
  I.depends ∪ ((I.recd.base.supp L.block.toV1 ∪ I.recd.base.marks) ∩ range (x.t+1))

def support (I : Part d x.t) : Finset x.V :=
  let legs := I.recd.base.rows.flatMap fun r => r.legs.flatten
  sites x w (raw L x I) ∪ (legs.map (vDec x.P)).toFinset

/-- No nontrivial split into disjoint families. The mere traversal
of a vertex by an addressing contour does not mark that vertex. -/
def connected {V : Type} [DecidableEq V] (fs : List (Finset V)) : Prop :=
  let A := fs.toFinset
  A.Nonempty ∧ ∀ B ∈ A.powerset, B.Nonempty → B ≠ A →
    ¬ Disjoint (B.biUnion id) ((A \ B).biUnion id)

def core (c : Parts x) (F : Signs L p x) : Finset ℕ :=
  (c.flatMap fun I => (raw L x I).toList).toFinset ∪ F.biUnion fun a => pad x w a.val

def margin (c : Parts x) (F : Signs L p x) : Finset ℕ :=
  (core L p x w c F).biUnion fun i => band x.t i (L.block.g + 2)

def claims (c : Parts x) (F : Signs L p x) : List (Claim x.V) :=
  (margin L p x w c F).toList.map (starClaim x w) ++
    c.flatMap fun I => (D4.rows I.recd).flatMap (rowClaims L x w I.recd)

def rowBand (I : IRec2 d) (r : RowD) : Finset ℕ :=
  let h := reach L I r
  band x.t r.pos (max (2*h + 3) (r.traj + L.block.Dc + 2))

def required (c : Parts x) (F : Signs L p x) : Finset x.V := by
  classical
  let cs := claims L p x w c F
  let windows := cs.flatMap fun a => (band x.t a.anchor a.test.width).toList
  let extra := c.flatMap fun I => I.recd.base.rows.flatMap fun r =>
    (rowBand L x I.recd r).toList
  exact sites x w (margin L p x w c F ∪ windows.toFinset ∪ extra.toFinset) ∪
    (cs.flatMap fun a => a.positive.toList).toFinset

def footprints (c : Parts x) (F : Signs L p x) : List (Finset x.V) :=
  let participating := fun (I : Part d x.t) =>
    let tags := (D4.declarations L x w I.hist I.recd).flatMap fun z => z.whole.toList
    required L p x w [I] ∅ ∪ support L x w I ∪ (tags.map Prod.fst).toFinset
  c.map participating ++ F.toList.map fun a => required L p x w [] {a}

structure Record (L : Plan d) (p : Par) (x : Instc d) where
  parts : Parts x
  neg : Signs L p x

open Classical in
/-- Keep *list* multiplicities, including on coincident projections.
A correction-only component comes from the empty recorded list. -/
def records : List (Record L p x) :=
  (recorded L p x w).flatMap fun c =>
    (subsets L p x w c).toList.filterMap fun F =>
      if connected (footprints L p x w c F) then some ⟨c,F⟩ else none

def liveWords : List (Word d x.t) := by
  classical
  exact (univ.filter fun v : Word d x.t => x.P.live v).toList

/-- A private finite dictionary of absence tests, independent of
the sampled path. Eliminate vacuous empty sets before allocating cells. -/
def probes : Finset (Probe x.V) :=
  ((liveWords x).flatMap fun u => (records L p x u).flatMap fun r =>
    (claims L p x u r.parts r.neg).map Claim.test).toFinset.filter fun a => a.bad.Nonempty

/-- The local price of each claim of a record: its radius, plus the
terminal span for a claim of a named (side) row. The change test of a
named row reads the N2 marks of the whole terminal span (D6.cut,
D6.counterparts), so its test is local only at that scale. -/
def testPrices (r : Record L p x) : List (Probe x.V × ℕ) :=
  (margin L p x w r.parts r.neg).toList.map (fun i => ((starClaim x w i).test, 2)) ++
    r.parts.flatMap fun I => (D4.rows I.recd).flatMap fun q =>
      (rowClaims L x w I.recd q).map fun c =>
        (c.test, c.test.radius + if q.2.nm.isSome then I.recd.base.term.span else 0)

/-- The least price at which the dictionary realizes a test. -/
def testLevel (a : Probe x.V) : ℕ :=
  (((liveWords x).flatMap fun u => (records L p x u).flatMap fun r =>
      (testPrices L p x u r).filterMap fun z => if z.1 = a then some z.2 else none).min?).getD 0

/-- Tests of the same physical center, radius and role. -/
def testGroup (a : Probe x.V) : Finset (Probe x.V) :=
  (probes L p x).filter fun b => b.center = a.center ∧ b.radius = a.radius ∧ b.full = a.full

/-- Position in `G` when the tests are listed cheapest level first. -/
def testRank (G : Finset (Probe x.V)) (a : Probe x.V) : ℕ :=
  (G.filter fun b => testLevel L p x b < testLevel L p x a).card +
    (G.filter fun b => testLevel L p x b = testLevel L p x a).toList.idxOf a

/-- Rank only among tests of the same physical center, radius and
role, cheaper tests first. A radius-h test uses a bounded-alphabet window,
a radius-h partner or a fixed-radius membership mask, never a global
vertex ID. The rank is below the number of tests of no larger level
(`testRank_lt`), so a test realized at price l has O(l) letters as soon as
there are 2^O(l) tests of level l at a centre (packets.md:51). A rank in
the whole group would not be: the change test of a named row depends on
the N2 marks of its terminal span, not only on its radius. -/
def spelling (a : Probe x.V) : Bits :=
  a.full :: (D5.tally a.radius ++
    (Nat.digits 2 (testRank L p x (testGroup L p x a) a)).map fun k => k == 1)

theorem testRank_lt {G : Finset (Probe x.V)} {a : Probe x.V} (ha : a ∈ G) :
    testRank L p x G a < (G.filter fun b => testLevel L p x b ≤ testLevel L p x a).card := by
  classical
  have hm : a ∈ (G.filter fun b => testLevel L p x b = testLevel L p x a).toList :=
    mem_toList.mpr (mem_filter.mpr ⟨ha, rfl⟩)
  have hi := List.idxOf_lt_length_iff.mpr hm
  rw [length_toList] at hi
  have hs : (G.filter fun b => testLevel L p x b ≤ testLevel L p x a) =
      (G.filter fun b => testLevel L p x b < testLevel L p x a) ∪
        (G.filter fun b => testLevel L p x b = testLevel L p x a) := by
    ext b
    simp only [mem_filter, mem_union]
    constructor
    · rintro ⟨hb, hl⟩
      rcases Nat.lt_or_eq_of_le hl with h | h
      · exact Or.inl ⟨hb, h⟩
      · exact Or.inr ⟨hb, h⟩
    · rintro (⟨hb, h⟩ | ⟨hb, h⟩)
      · exact ⟨hb, h.le⟩
      · exact ⟨hb, h.le⟩
  have hd : Disjoint (G.filter fun b => testLevel L p x b < testLevel L p x a)
      (G.filter fun b => testLevel L p x b = testLevel L p x a) := by
    rw [disjoint_filter]
    intro b _ h h'
    omega
  rw [hs, card_union_of_disjoint hd]
  unfold testRank
  omega

theorem testRank_le_card (G : Finset (Probe x.V)) (a : Probe x.V) :
    testRank L p x G a ≤ G.card := by
  classical
  have hi := List.idxOf_le_length (a := a)
    (l := (G.filter fun b => testLevel L p x b = testLevel L p x a).toList)
  rw [length_toList] at hi
  have hd : Disjoint (G.filter fun b => testLevel L p x b < testLevel L p x a)
      (G.filter fun b => testLevel L p x b = testLevel L p x a) := by
    rw [disjoint_filter]
    intro b _ h h'
    omega
  have hu := card_le_card (union_subset (filter_subset
    (fun b => testLevel L p x b < testLevel L p x a) G)
    (filter_subset (fun b => testLevel L p x b = testLevel L p x a) G))
  rw [card_union_of_disjoint hd] at hu
  unfold testRank
  omega

theorem testRank_inj {G : Finset (Probe x.V)} {a b : Probe x.V} (ha : a ∈ G) (hb : b ∈ G)
    (h : testRank L p x G a = testRank L p x G b) : a = b := by
  classical
  have key : ∀ {a b : Probe x.V}, a ∈ G → b ∈ G →
      testLevel L p x a < testLevel L p x b → testRank L p x G a < testRank L p x G b := by
    intro a b ha _ hl
    have h₁ := testRank_lt L p x ha
    have h₂ : (G.filter fun c => testLevel L p x c ≤ testLevel L p x a).card ≤
        (G.filter fun c => testLevel L p x c < testLevel L p x b).card :=
      card_le_card fun c hc => by
        obtain ⟨hc, hl'⟩ := mem_filter.mp hc
        exact mem_filter.mpr ⟨hc, lt_of_le_of_lt hl' hl⟩
    unfold testRank at h₁ ⊢
    omega
  rcases lt_trichotomy (testLevel L p x a) (testLevel L p x b) with hl | hl | hl
  · exact absurd h (key ha hb hl).ne
  · have hi : (G.filter fun c => testLevel L p x c = testLevel L p x a).toList.idxOf a =
        (G.filter fun c => testLevel L p x c = testLevel L p x a).toList.idxOf b := by
      unfold testRank at h
      rw [hl] at h ⊢
      omega
    have hm : a ∈ (G.filter fun c => testLevel L p x c = testLevel L p x a).toList :=
      mem_toList.mpr (mem_filter.mpr ⟨ha, rfl⟩)
    exact (List.idxOf_inj hm).mp hi
  · exact absurd h.symm (key hb ha hl).ne

def label (s : Bits) : Option (ReqLab (max (horizon L p x) (cutL p.CQ x.n x.s)) d) :=
  if h : s.length ≤ max (horizon L p x) (cutL p.CQ x.n x.s) then
    some ⟨⟨s.length, Nat.lt_succ_of_le h⟩, fun j => D10.bitPort (s.get j)⟩
  else none

def desc (a : Probe x.V) : Option (D7.Descriptor L p x) :=
  (label L p x (spelling L p x a)).map (a.center, ·)

def regKey (b : D7.Descriptor L p x) (late : Bool) : Key x.V :=
  (b.1, late.toNat :: (List.ofFn b.2.2).map Fin.val)

end D11

/-- One R13 cell for each test and a separate R14 cell for each full
test (packets.md:62–72). -/
def registers : Finset (Key x.V) :=
  (D11.probes L p x).biUnion fun a =>
    ((D11.desc L p x a).toFinset).biUnion fun b =>
      (if a.full then {D11.regKey L p x b false, D11.regKey L p x b true}
       else {D11.regKey L p x b false})

/-- Total spelling cap. This is independent of excess public capacity. -/
def depth : ℕ := L.charge * H p x

namespace D11


variable (w : Word d x.t)

/-! ## Physical contour and read names -/

abbrev Names (x : Instc d) := List (x.V × D10.Kind × Bits)

def planWalk (u : x.V) (S : Finset x.V) : Option (Code d) :=
  let ports := (univ : Finset (ReqLab (cutL p.CQ x.n x.s) d)).toList.map
    fun z => List.ofFn z.2
  let good := ports.filter fun s =>
    let vs := AH.decode x.P u s
    decide (Fin.last (d+1) ∉ s ∧ S ⊆ vs.toFinset ∧ vs.getLast? = some u)
  good.argmin List.length

def frame (u : x.V) (need clash : Finset x.V) (names : Names x) (tail : Bits)
    (data : x.V → Bits) :
    Option (Code d) := do
  let S := need ∪ clash ∪ (names.map Prod.fst).toFinset
  let walk ← planWalk p x u S
  let sections := (AH.decode x.P u walk).dedup.flatMap fun v =>
    let ns := (names.filter fun a => a.1 == v).map Prod.snd
    D10.sectionBits ⟨decide (v ∈ need),decide (v ∈ clash),ns⟩
  let extra := (AH.decode x.P u walk).dedup.flatMap data
  return D10.contour x u (sections ++ tail ++ extra) walk

def issuer (U : Finset x.V) : ℕ := U.sup (atSite x w)

/-- The hidden read is expanded inside the jet. Name its whole
incidence here, before the ordered Taylor prescriptions. -/
def baseReads (c : Parts x) : List (ℕ × Tape) :=
  c.flatMap fun I => (D4.rows I.recd).filterMap fun q =>
    if q.1.term = .z4 then
      some (D5.address x I.recd q (D5.window L x w I.recd.base q.1) [])
    else none

def readAddr (r : ℕ × Tape) : Option (D7.ReadAddr L p x) :=
  let i := D5.rdEnc x w r
  if h : i ∈ (D6.hidden x L p).toV2.Ard then some ⟨i,h⟩ else none

abbrev Des := D7.Descriptor L p x

/-- Deal with repeated claims at one physical centre before enumerating
branches of the register contraction. Positive names are already included
in the union of required vertices. -/
def demands (r : Record L p x) : List (Probe x.V × Bool) :=
  let cs := claims L p x w r.parts r.neg
  let ps := ((cs.map Claim.test).toFinset.filter fun a => a.bad.Nonempty).toList
  ps.map fun a => (a,absent x w ⟨atSite x w a.center,a,∅⟩)

def marks (r : Record L p x) : Finset x.V :=
  ((footprints L p x w r.parts r.neg).flatMap Finset.toList).toFinset

def termBits : CTerm → Bits
  | .static => D5.tally 0
  | .n16A k => D5.fields [1,k]
  | .n16E k => D5.fields [2,k]
  | .shortJ => D5.tally 3
  | .u2lo => D5.tally 4
  | .u2hi k => D5.fields [5,k]
  | .u4E g k => D5.fields [6,g,k]
  | .z4 => D5.tally 7

/-- Address shape fields by physical vertex in traversal order. At
a terminal put the relative marks and expenditure. At an issuing
pivot record its channel, side, arms, term and B22 faces. A verified
shift is marked at the shifted vertex itself. The receiving choices
are summed within these data, as in the R12 count. -/
def details (c : Parts x) (v : x.V) : Bits :=
  let owners := c.filter fun I => D6.vertex x w I.recd.base.tmark == v
  let parts := owners.flatMap fun I =>
    let k := I.recd.base
    D5.fields [I.cost,k.tmark-k.first,k.last-k.tmark] ++ D5.vector I.roles
  let rows := c.flatMap fun I =>
    (D4.rows I.recd).filterMap fun q =>
      if D6.vertex x w q.1.pos = v then
        some (D5.header x I.recd q ++ termBits q.1.term)
      else none
  let shifts := (c.flatMap Part.receive).filter fun r =>
    D6.vertex x w r.2.2.unpair.1 == v
  D5.fields [owners.length,rows.length,shifts.length] ++ parts ++
    rows.flatMap fun s => D5.tally s.length ++ s

def recordCode (r : Record L p x) : Option (Code d) :=
  let need := required L p x w r.parts r.neg
  let u := D6.vertex x w (issuer x w need)
  let keys := r.neg.toList.map fun a =>
    (a.val.1,D10.Kind.correction,D10.signBits a.val.2)
  let reads := (baseReads L x w r.parts).map fun a =>
    (D6.vertex x w a.1,D10.Kind.read,a.2.map (· == 1))
  let ds := demands L p x w r
  let ps := ds.map fun a => (a.1.center,D10.Kind.descriptor,spelling L p x a.1)
  let tail := D5.fields [D8.zGrade r.parts,signCost L p x r.neg] ++ ds.map Prod.snd
  frame p x u need (marks L p x w r) (keys ++ reads ++ ps) tail (details x w r.parts)

/-! ## Register instructions

Every selected write is an individual matrix unit on one of the
two factors of a cell. A sum of units is represented by a list.
The default at the centre is applied *before* a flag write.
-/

inductive Early
  | empty | opened | frozen | flag
  deriving DecidableEq

instance : Fintype Early :=
  ⟨{.empty, .opened, .frozen, .flag}, by intro i; cases i <;> simp⟩

abbrev Cell := Early × Bool
abbrev Bank := Des L p x → Cell
abbrev State := Fin (depth L p x + 1) × Bank L p x

def blank : Bank L p x := fun _ => (.empty,false)

def start : State L p x := (0,blank L p x)

def freeze : Early → Early
  | .opened => .frozen
  | .frozen => .opened
  | e => e

@[simp] theorem freeze_freeze (e : Early) : freeze (freeze e) = e := by cases e <;> rfl

inductive Write (A : Type)
  | early (a : A) (src dst : Early)
  | late (a : A) (src dst : Bool)

def Write.addr {A : Type} : Write A → A
  | .early a .. | .late a .. => a

def Write.apply {A : Type} [DecidableEq A] (B : A → Cell) :
    Write A → Option (A → Cell)
  | .early a e f => if (B a).1 = e then some (Function.update B a (f,(B a).2)) else none
  | .late a e f => if (B a).2 = e then some (Function.update B a ((B a).1,f)) else none

structure Action (A : Type) where
  writes : List (Write A)
  weight : RPol

abbrev Act := Action (Des L p x)

def Action.combine {A : Type} (as : List (Action A)) : Action A :=
  ⟨as.flatMap Action.writes, (as.map Action.weight).prod⟩

/-- The two default multipliers have access only to the present vertex.
A nonexistent address acts trivially. -/
def factor (a : Des L p x) (v : x.V) : ℂ :=
  let lookup := (probes L p x).toList.find? fun z => desc L p x z == some a
  ((lookup.map fun z => z.u v).getD 1)

def default13 (v : x.V) (B : Bank L p x) : Bank L p x × ℂ :=
  let next := fun a : Des L p x =>
    if a.1 = v then (freeze (B a).1,(B a).2) else B a
  let val : ℂ := ∏ a : Des L p x,
    if a.1 ≠ v ∧ (B a).1 = .opened then factor L p x a v else 1
  (next,val)

/-- In particular a close at x does not incur u(x) on the open state.
This exclusion is needed even for a zero-one absence predicate. -/
def default14 (v : x.V) (B : Bank L p x) (selected : List (Des L p x)) : ℂ :=
  ∏ a : Des L p x, if a ∉ selected ∧ (B a).2 then factor L p x a v else 1

def applyAction (kind : ReqKind) (v : x.V) (a : Act L p x) (B : Bank L p x) :
    Option (Bank L p x × RPol) := do
  let ids := a.writes.map Write.addr
  guard ids.Nodup
  let before := match kind with
    | .f13 => default13 L p x v B
    | .r14 => (B,default14 L p x v B ids)
    | _ => (B,1)
  let B' ← a.writes.foldlM Write.apply before.1
  return (B',MvPolynomial.C before.2 * a.weight)

/-! ## The designated contraction -/

def windowValues (a : Probe x.V) (i n : ℕ) : List ℂ :=
  (List.range' i n).map fun j => a.u (D6.vertex x w j)

def preceding (a : Probe x.V) : List ℂ :=
  let i := atSite x w a.center
  windowValues x w a (i-a.width) (min i a.width)

def following (a : Probe x.V) : List ℂ :=
  let i := atSite x w a.center
  windowValues x w a i (min (x.t+1-i) (a.width+1))

def near13 (a : Probe x.V) : ℂ := 1 + CA1B.earlier a.width (preceding x w a)
def near14 (a : Probe x.V) : ℂ := 1 + CA1B.later (following x w a)

theorem near13_eq (a : Probe x.V) : near13 x w a = (preceding x w a).prod :=
  CA1B.r13 _ _

theorem near14_eq (a : Probe x.V) : near14 x w a = (following x w a).prod :=
  CA1B.r14 _

variable (η : Ω L p x)

/-- Demand the earlier product or its complement. On a remote branch
only the product term can contribute. R14 leaves its bit untouched
regardless of the relative order of this demand and a late request. -/
def consume (a : Probe x.V) (want : Bool) : List (Act L p x) :=
  (desc L p x a).toList.flatMap fun j =>
    let collision := D7.W L p x η (.inr (.inr (.inr j)))
    let after := if a.full then
        near14 x w a * (1 + star (D7.phase L p x η j))
      else 1
    let scale := fun (z : ℂ) => MvPolynomial.C (collision * z)
    let val := near13 x w a * after
    let rem := if want then after else -after
    [⟨[.early j .empty .empty],scale (if want then val else 1-val)⟩,
     ⟨[.early j .frozen .empty],scale rem⟩,
     ⟨[.early j .flag .empty],scale rem⟩]

def collisionFactor (r : Record L p x) : ℂ :=
  let physical := ∏ v ∈ marks L p x w r, D7.W L p x η (.inl v)
  let signs := ∏ a ∈ r.neg,
    -star (D7.sign L p x η a) * D7.W L p x η (.inr (.inl a))
  let reads := ((baseReads L x w r.parts).map fun a =>
    match readAddr L p x w a with
    | some i => D7.W L p x η (.inr (.inr (.inl i)))
    | none => 0).prod
  physical * signs * reads

abbrev Priorities (x : Instc d) (m : ℕ) := x.V × MoveType x.V d → Fin m

/-- Keep the jet product intact until the end of the local step.
The priority table is restricted to checked sites. -/
def value (h : Priorities x m) (r : Record L p x) : RPol :=
  let U := required L p x w r.parts r.neg
  let ρ : Fin x.t → Fin m := fun j =>
    let k := AH.depKey x.P w j
    if k.1 ∈ U then h k else ⟨0,Nat.zero_lt_of_lt (h k).isLt⟩
  MvPolynomial.C (collisionFactor L p x w η r) *
    (r.parts.map (jet Q L p x w ρ η)).prod

def designate (h : Priorities x m) (r : Record L p x) : List (Act L p x) :=
  let choices := (demands L p x w r).map fun z => consume L p x w η z.1 z.2
  (D4.product choices).map fun bs =>
    let a := Action.combine bs
    ⟨a.writes, value Q L p x w η h r * a.weight⟩


/-! ## Local access

Use one interface for an actual readTable report and a replayed label.
Only the current move and positively reported past moves are exposed.
In particular, no future membership test uses a negative report.
-/

abbrev Letters (p : Par) (x : Instc d) :=
  Trial → ReqLab (cutL p.CQ x.n x.s) d

abbrev Reports (x : Instc d) := Trial → TrialReport x.V d

structure Context (x : Instc d) where
  clock : ℕ
  site : x.V
  pre : Option x.V
  current : Option (Letter d)
  past : TrialReport x.V d

def context (n : ℕ) (pre : Option x.V) (u : x.V) (ℓ : Letter d)
    (o : Reports x) (b : Trial) : Option (Context x) :=
  if b.val < 4 then some ⟨n,u,pre,some ℓ,o b⟩
  else if n+1 = x.t then
    (AH.dummyTarget x.P pre u ℓ).map fun v =>
      ⟨x.t,v,some u,none,AH.patchReport pre u ℓ (o b)⟩
  else none

def tableReports (o : Fin (readTable x.P (H p x) p.κ p.c p.B
    (cutL p.CQ x.n x.s) p.r₁).k → TrialReport x.V d) : Reports x :=
  fun b =>
    let i : Fin 4 := ⟨b.val % 4, by omega⟩
    if b.val < 4 then
      o (rdReqIdx x.P (H p x) p.κ p.c p.B (cutL p.CQ x.n x.s) p.r₁ i)
    else o (rdDumReqIdx x.P (H p x) p.κ p.c p.B (cutL p.CQ x.n x.s) p.r₁ i)

def view (g : Context x) (b : Trial) (s : Code d) : D10.View x.V d :=
  D10.fromReport x g.clock g.site g.pre (g.current.map fun ℓ => ℓ.1 ℓ.2) b s g.past

def success (g : Context x) (b : Trial) (s : Code d) : Bool :=
  (D10.attempt L p x (view x g b s) (D10.observe L p x η)).isSome

def pieces (s : Code d) := s.splitOn (Fin.last (d+1))

/-- U4, including its rule for an empty *interior* piece. The
canonicality and consistency tests restrict selection only. -/
def hit (g : Context x) (b : Trial) (s : Code d) : Bool :=
  !((firstPiece s).isEmpty) && success L p x η g b (firstPiece s) &&
    (pieces s).all fun t => t.isEmpty || success L p x η g b t

def localHit (n : ℕ) (pre : Option x.V) (u : x.V) (ℓ : Letter d)
    (X : Letters p x) (o : Reports x) : Bool :=
  (List.finRange (4+4)).any fun b =>
    match context x n pre u ℓ o b with
    | none => false
    | some g => hit L p x η g b (List.ofFn (X b).2)

/-- For a requested previous move, read all of the raw letter. The
designated slot by itself would be insufficient for replay priorities. -/
abbrev Raw (x : Instc d) := x.V × Option x.V × Option (Letter d)

def seen (g : Context x) (s : Code d) : Finset (Raw x) :=
  let past := g.past.filterMap fun (v,mv) => mv.map fun a => (v,a.1,some a.2)
  insert (g.site,g.pre,g.current) (past.toFinset.filter fun z =>
    z.1 ∈ D10.asks x g.site s)

def known (n : ℕ) : Finset (Raw x) :=
  (range (n+1)).image fun i =>
    (D6.vertex x w i,D6.previous x w i,if h : i < x.t then some (w (Fin.rev ⟨i,h⟩)) else none)

def matchesReport (g : Context x) (s : Code d) (r : Record L p x) : Prop :=
  let U := required L p x w r.parts r.neg
  let A := seen x g s
  issuer x w U = g.clock ∧ D6.vertex x w g.clock = g.site ∧
    A.image Prod.fst = U ∧ A ⊆ known x w g.clock ∧ recordCode L p x w r = some s

open Classical in
def matching (g : Context x) (s : Code d) : List (Record L p x) :=
  (records L p x w).filter fun r => decide (matchesReport L p x w g s r)

/-- Use the first realizing row of the private table. All occurrences
in the row are summed. Enumerating all realizing paths as different
branches would spuriously count completions of the same observation. -/
def lookupRecords (h : Priorities x m) (g : Context x) (s : Code d) : List (Act L p x) :=
  let rows := (liveWords x).map fun v => (v,matching L p x v g s)
  match rows.find? (fun z => !z.2.isEmpty) with
  | none => []
  | some (v,rs) => rs.flatMap (designate Q L p x v η h)

/-! ## Strictly remote auxiliaries

A segment includes its initial vertex and width more vertices. Read
each vertex, including the last one, in the strict past. Following the
actual outgoing slots verifies contiguity without recovering a time.
The marked first vertex distinguishes the possible j's at the same k.
-/

def oldMove (g : Context x) (v : x.V) : Option (MoveType x.V d) :=
  (g.past.find? fun e => e.1 == v).bind Prod.snd

def segment (g : Context x) : ℕ → x.V → Option (List x.V)
  | 0, v => (oldMove x g v).map fun _ => [v]
  | n+1, v => do
    let a ← oldMove x g v
    let u ← AH.dummyTarget x.P a.1 v a.2
    let r ← segment g n u
    return v::r

inductive Mode
  | flag | open13 | single | open14 | close14
  deriving DecidableEq

def modes : ReqKind → List Mode
  | .f13 => [.flag]
  | .o13 => [.open13]
  | .r14 => [.single,.open14,.close14]
  | .rcd => []

def modeBits : Mode → Bits
  | .flag | .open13 | .single => []
  | .open14 => [false]
  | .close14 => [true]

def sources (a : Probe x.V) (v : x.V) : Mode → Finset x.V
  | .flag => if v = a.center then a.bad else ∅
  | .open13 => if v ∈ a.bad then a.bad else ∅
  | _ => if a.full ∧ v ∈ a.bad then {a.center} else ∅

def auxCode (g : Context x) (mode : Mode) (a : Probe x.V)
    (start : x.V) (seg : List x.V) : Option (Code d) :=
  frame p x g.site (insert g.site seg.toFinset) {start}
    [(a.center,.descriptor,spelling L p x a)] (modeBits mode) (fun _ => [])

def auxWrite (j : Des L p x) : Mode → Write (Des L p x)
  | .flag => .early j .empty .flag
  | .open13 => .early j .empty .opened
  | .single => .late j false false
  | .open14 => .late j false true
  | .close14 => .late j true false

def auxFactor (a : Probe x.V) (j : Des L p x) (v start : x.V)
    (seg : List x.V) (mode : Mode) : ℂ :=
  let remote := a.b start * (seg.tail.map a.u).prod
  match mode with
  | .flag => remote
  | .open13 => remote * a.b v
  | .single | .open14 => a.b v * D7.phase L p x η j
  | .close14 => a.b v

def auxiliary (g : Context x) (s : Code d) (mode : Mode) (a : Probe x.V)
    (u : x.V) : Option (Act L p x) := do
  let j ← desc L p x a
  let A ← segment x g a.width u
  guard (A.Nodup ∧ g.site ∉ A)
  guard (auxCode L p x g mode a u A = some s)
  return ⟨[auxWrite L p x j mode],MvPolynomial.C (auxFactor L p x η a j g.site u A mode)⟩

def lookupAux (g : Context x) (b : Trial) (s : Code d) : List (Act L p x) :=
  (modes (trialKind b)).flatMap fun mode =>
    (probes L p x).toList.flatMap fun a =>
      (sources x a g.site mode).toList.filterMap (auxiliary L p x η g s mode a)


/-! ## A simultaneous trial

The unselected branch is always present. A selected branch spells
one canonical set of pieces and pays for the entire string once.
Keep a scalar parameter for the damped realization in D12.
-/

def menu (h : Priorities x m) (g : Context x) (b : Trial) (s : Code d) :
    List (Act L p x) :=
  match trialKind b with
  | .rcd => lookupRecords Q L p x η h g s
  | _ => lookupAux L p x η g b s

def canonical (s : Code d) : Prop :=
  let ps := pieces s
  ps ≠ [] ∧ [] ∉ ps ∧ ps = ps.toFinset.toList ∧ s = List.intercalate [Fin.last (d+1)] ps

/-- Check typed identifiers on the record trial only. Different
auxiliaries may inspect the same j and must use different cells.
The latter test applies to *every* simultaneous action. -/
def separate (g : Context x) (b : Trial) (ps : List (Code d)) : Prop :=
  let names := fun t => (D10.piece L p x (view x g b t) []).identifiers
  trialKind b = .rcd → ps.Pairwise fun s t => Disjoint (names s) (names t)

open Classical in
def selected (h : Priorities x m) (g : Context x) (b : Trial) (s : Code d) :
    List (Act L p x) :=
  if hit L p x η g b s ∧ canonical s ∧ separate L p x g b (pieces s) then
    (D4.product ((pieces s).map (menu Q L p x η h g b))).map Action.combine
  else []

def shift (α : ℂ) (kind : ReqKind) (v : x.V) (q : ℕ)
    (z : State L p x) (a : Act L p x) : Option (State L p x × RPol) := do
  if h : z.1.val + q ≤ depth L p x then
    let (B,r) ← applyAction L p x kind v a z.2
    let gain := MvPolynomial.C (((p.B : ℂ) * α)^q)
    return ((⟨z.1.val+q,Nat.lt_succ_of_le h⟩,B),gain * r)
  else none

abbrev Column := List (State L p x × RPol)

def trial (α : ℂ) (h : Priorities x m) (g : Context x) (b : Trial)
    (s : Code d) (z : State L p x) : Column L p x :=
  let run := shift L p x α (trialKind b) g.site
  (run 0 z ⟨[],1⟩).toList ++
    (selected Q L p x η h g b s).filterMap (run s.length z)

def advance (f : State L p x → Column L p x) (zs : Column L p x) : Column L p x :=
  zs.flatMap fun z => (f z.1).map fun r => (r.1,z.2*r.2)

def block (α : ℂ) (h : Priorities x m) (n : ℕ) (pre : Option x.V)
    (u : x.V) (ℓ : Letter d) (X : Letters p x) (o : Reports x)
    (zs : Column L p x) (b : Trial) : Column L p x :=
  match context x n pre u ℓ o b with
  | none => zs
  | some g => advance L p x (trial Q L p x η α h g b (List.ofFn (X b).2)) zs

/-- Sparse columns, in trial order f13, o13, r14, rcd. The last raw
step also processes all four trials of the patched dummy context.
D12 uses α = L.atten p.B and restores α^(-grade) at the output. -/
def localStep (α : ℂ) (h : Priorities x m) (n : ℕ) (pre : Option x.V)
    (u : x.V) (ℓ : Letter d) (X : Letters p x) (o : Reports x)
    (z : State L p x) : Column L p x :=
  let out := (List.finRange (4+4)).foldl (block Q L p x η α h n pre u ℓ X o) [(z,1)]
  out.map fun r => (r.1,AH.setE1 r.2)

/-- Private specialization makes the column degree bound independent
of all support and consistency assumptions, including on malformed data. -/
theorem specialize_E0 (f : RPol) : AH.N.rd5i_E0 (AH.setE1 f) := by
  classical
  rw [MvPolynomial.as_sum f, map_sum]
  apply AH.N.rd5i_E0_sum
  intro μ _
  rw [AH.N.rd11_setE1_monomial]
  intro ν hν
  rw [MvPolynomial.mem_support_iff, CritFPTAS.CoefficientRules.coeff_monomial] at hν
  split at hν
  · next h => cases h; simp
  · exact (hν rfl).elim

theorem localStep_E0 (α : ℂ) (h : Priorities x m) (n : ℕ) (pre : Option x.V)
    (u : x.V) (ℓ : Letter d) (X : Letters p x) (o : Reports x) (z : State L p x)
    {r : State L p x × RPol} (hr : r ∈ localStep Q L p x η α h n pre u ℓ X o z) :
    AH.N.rd5i_E0 r.2 := by
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp hr
  exact specialize_E0 b.2

/-! ## Word replay and the tape boundary

For a supported label the read tuple is determined by the port string.
Use the very same block on these reports and on the local operator
input. The last real move is patched only by `context`.
-/

def replayReports (j : Fin x.t) (X : Letters p x) : Reports x :=
  let k := AH.depKey x.P w j
  let terminal := (AH.dummyTarget x.P k.2.1 k.1 (w j)).getD k.1
  fun b =>
    let v := if b.val < 4 then k.1 else terminal
    let visited := AH.decode x.P v (List.ofFn (X b).2)
    visited.map fun u => (u,x.P.pastType (stepHist x.t w j).2 u)

/-- Only values on actual moves are used on a live path. A departure
index supplies a total fallback even when no fixed priority is given. -/
def byKey (ρ : Fin x.t → Fin m) (j : Fin x.t) : Priorities x m :=
  fun k =>
    let owner := (List.finRange x.t).find? fun i => AH.depKey x.P w i == k
    ρ (owner.getD j)

def replay (ρ : Fin x.t → Fin m) (j : Fin x.t) (X : Letters p x) :
    State L p x → Column L p x :=
  let k := AH.depKey x.P w j
  localStep Q L p x η 1 (byKey x w ρ j) (Fin.rev j).val k.2.1 k.1 (w j) X
    (replayReports p x w j X)

def number := Fintype.equivFin (State L p x)

open Classical in
def encode (z : State L p x) : Tape :=
  if z = start L p x then [] else [(number L p x z).val]

def decode : Tape → Option (State L p x)
  | [] => some (start L p x)
  | [i] => if h : i < Fintype.card (State L p x) then
      some ((number L p x).symm ⟨i,h⟩) else none
  | _ => none

@[simp] theorem decode_encode (z : State L p x) :
    decode L p x (encode L p x z) = some z := by
  classical
  unfold encode
  split
  · next h => rw [h]; rfl
  · simp only [decode, dif_pos (number L p x z).isLt, Fin.eta, Equiv.symm_apply_apply]

open Classical in
/-- Forget the grade exactly once. Before this projection even a
blank bank still carries its entire spelling length. -/
def project (j : Fin x.t) (z : State L p x) : Tape :=
  if j.val = 0 ∧ z.2 = blank L p x then [] else encode L p x z

@[simp] theorem project_empty (j : Fin x.t) (hj : j.val = 0) (z : State L p x) :
    project L p x j z = [] ↔ z.2 = blank L p x := by
  classical
  by_cases h : z.2 = blank L p x
  · simp [project,hj,h]
  · have hz : z ≠ start L p x := fun e => h (congrArg Prod.snd e)
    simp [project,h,encode,hz]

end D11

/-- Sparse word semantics. Selection carries the inverse trial mass,
without operator damping, on the polynomial side. -/
def updates : Word d x.t → (Fin x.t → Fin m) → Ω L p x → Fin x.t →
    (Fin (4+4) → ReqLab (cutL p.CQ x.n x.s) d) → Tape → List (Tape × RPol) :=
  fun w ρ η j X tape =>
    (D11.decode L p x tape).toList.flatMap fun z =>
      (D11.replay Q L p x w η ρ j X z).map fun r => (D11.project L p x j r.1,r.2)

theorem D11.updates_E0 (w : Word d x.t) (ρ : Fin x.t → Fin m) (η : Ω L p x)
    (j : Fin x.t) (X : D11.Letters p x) (tape : Tape) {r : Tape × RPol}
    (hr : r ∈ updates Q L p x w ρ η j X tape) : AH.N.rd5i_E0 r.2 := by
  obtain ⟨z,_,hz⟩ := List.mem_flatMap.mp hr
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hz
  unfold D11.replay at hb
  exact D11.localStep_E0 Q L p x η _ _ _ _ _ _ _ _ z hb

/-- The restored empty-to-empty entry minus its empty choice. The
auxiliary polynomial variable was specialized in D11.localStep. -/
def delta : Word d x.t → (Fin x.t → Fin m) → Ω L p x →
    CA2.Labels d x.t (cutL p.CQ x.n x.s) → RPol :=
  fun w ρ η X =>
    let advance := fun (states : List (Tape × RPol)) (j : Fin x.t) =>
      states.flatMap fun s => (updates Q L p x w ρ η j (X j) s.1).map fun b => (b.1,s.2*b.2)
    let out := (List.finRange x.t).reverse.foldl advance [([],1)]
    ((out.filter fun b => b.1.isEmpty).map Prod.snd).sum - 1

end CritFPTAS.CA1V2J
end
