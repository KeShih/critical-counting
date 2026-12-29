import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_D0
import CritFPTAS.CA1V2_D1
import CritFPTAS.SCWordsLocal
import CritFPTAS.ahm2bN_rd8_S

/-!
# CA-1 v2, D2. Signed sources and the initial replay

The three fields are `original x`, `start L p x` and `bracket Q x`. The choice
list is independent of R. The instance uses R in the bit union and in the
placement of that union. The scalar uses the actual spin and priority draws.

Adapt the selection and run rules of ConcreteCA1L_ORIG.lean:39–60,99–108
and the factor indexing of ConcreteCA1L_CFG.lean:36–74. Keep all the data
lost by the projection to bare shapes (ENDPOINT-DIAG.md:182–185).
-/

namespace CritFPTAS.CA1V2J
open Finset AH ReadoutAsm SC.Phi SC.Words CA2
variable {d m t : ℕ}

namespace D2

/-! ## Choices before placement (pivots.md:125–137)

At chronological departure k, the transition ends at pivot k+1. Code 0
uses B_(k+1), code 1 uses B_k times the right complement, and code r+2
uses the long arm from r < k. Its mandatory windows start in (r,k].
-/

abbrev Transitions (t : ℕ) := Fin t → Option ℕ
abbrev Ends := Bool × Bool

def selOpts (k : Fin t) : Finset (Option ℕ) :=
  if k.val + 1 < t then insert none ((range (k.val + 2)).image some) else {none}

def isLong : Option ℕ → Bool
  | some (_ + 2) => true
  | _ => false

/-- Two long arms cannot share a pivot, by the switch test of pivots.md:127. -/
def LongCompat (f : Transitions t) : Prop :=
  ∀ i j : Fin t, i < j → isLong (f i) = true → isLong (f j) = true →
    i.val + 2 < (f j).getD 0

instance (f : Transitions t) : Decidable (LongCompat f) := by
  unfold LongCompat
  infer_instance

def transitions (t : ℕ) : Finset (Transitions t) :=
  (Fintype.piFinset selOpts).filter LongCompat

/-- A true endpoint selects the negative term of that complement (pivots.md:15). -/
def endOpts : Option ℕ → Finset Ends
  | none | some 0 => {(false, false)}
  | some 1 => {(false, false), (false, true)}
  | some (_ + 2) => univ

def optional (b : Bool) (i : ℕ) : Finset ℕ := if b then {i} else ∅

def armNeed (k : ℕ) (e : Ends) : Option ℕ → Finset ℕ
  | none => ∅
  | some 0 => {k + 1}
  | some 1 => {k} ∪ optional e.2 (k + 1)
  | some (r + 2) => Ioc r k ∪ optional e.1 r ∪ optional e.2 (k + 1)

/-! A side has a switch flag and an optional priority variable (false = x,
true = w). This gives the six choices 1, p₀B, xD, wE, −p₀BxD, −p₀BwE,
with a common divisor 1−p₀ on the last four. Each nonunit also has Y/q.
The d−1 positions index the unchosen slots in increasing order, dummies
included. There is no guessed chosen slot, even at an idle departure. -/

abbrev SideChoice := Bool × Option Bool
abbrev Row (d : ℕ) := Fin (d - 1) → SideChoice
abbrev Sides (d t : ℕ) := Fin t → Row d

def selected (a : SideChoice) : Bool := a.1 || a.2.isSome

def labels (v : Row d) : Finset (Fin (d - 1)) := univ.filter fun j => selected (v j)

def axisLabels (v : Row d) (b : Bool) : Finset (Fin (d - 1)) :=
  univ.filter fun j => (v j).2 = some b

def priorityTimes (v : Sides d t) : Finset (Fin t) :=
  univ.filter fun k => ∃ j, (v k j).2.isSome

def sideNeed (k : ℕ) (v : Row d) : Finset ℕ :=
  if ∃ j, (v j).1 = true then {k} else ∅

def sideNeg (v : Row d) : ℕ := ∑ j, ((v j).1 && (v j).2.isSome).toNat

def negCount (e : Fin t → Ends) (v : Sides d t) : ℕ :=
  ∑ k, ((e k).1.toNat + (e k).2.toNat + sideNeg (v k))

def requested (pin : Bool) (f : Transitions t) (e : Fin t → Ends) (v : Sides d t) :
    Finset ℕ :=
  optional pin 0 ∪ (univ.biUnion fun k => armNeed k.val (e k) (f k)) ∪
    (univ.biUnion fun k => sideNeed k.val (v k))

/-! ## Encoding in CA2.Source (CA1V2A-design.md:36–40)

The side array records absence or the window flag, with its last position
unused. The branch tape holds the two complement flags followed by one
axis code per side. The occurrence tape also distinguishes the initial
choice, the transition and the priority split. Each occupied departure
has one fixed-width entry. This is provenance for the whole replay.
-/

def axis : Option Bool → ℕ
  | none => 0
  | some false => 1
  | some true => 2

def readAxis : ℕ → Option Bool
  | 1 => some false
  | 2 => some true
  | _ => none

def sideFlags (v : Row d) (j : Fin d) : Option Bool :=
  if h : j.val < d - 1 then
    let a := v ⟨j.val, h⟩
    if selected a then some a.1 else none
  else none

def branch (e : Ends) (v : Row d) : Tape :=
  e.1.toNat :: e.2.toNat :: List.ofFn (fun j => axis (v j).2)

def entry (k : Fin t) (f : Option ℕ) (e : Ends) (v : Row d) (cen : Bool) : Tape :=
  if f.isSome || decide (labels v).Nonempty then
    [k.val, f.elim 0 Nat.succ, cen.toNat] ++ branch e v ++ List.ofFn (fun j => (v j).1.toNat)
  else []

def source (pin : Bool) (f : Transitions t) (e : Fin t → Ends) (v : Sides d t)
    (C : Finset (Fin t)) : Source d t where
  initial := pin
  transition := f
  sides := fun k => sideFlags (v k)
  branch := fun k => branch (e k) (v k)
  centered := C
  need := requested pin f e v
  xdegree := ∑ k, (axisLabels (v k) false).card
  wdegree := ∑ k, (axisLabels (v k) true).card
  sign := decide (negCount e v % 2 = 1)
  occurrence := pin.toNat :: (List.finRange t).flatMap fun k =>
    entry k (f k) (e k) (v k) (decide (k ∈ C))

def row (s : Source d t) (k : Fin t) : Row d := fun j =>
  let i : Fin d := ⟨j.val, by omega⟩
  ((s.sides k i).getD false, readAxis (((s.branch k).drop 2)[j.val]?.getD 0))

@[simp] theorem row_source (pin : Bool) (f : Transitions t) (e : Fin t → Ends)
    (v : Sides d t) (C : Finset (Fin t)) (k : Fin t) :
    row (source pin f e v C) k = v k := by
  funext j
  simp [row, source, sideFlags, branch, j.isLt]
  rcases v k j with ⟨b, _ | a⟩
  · cases b <;> rfl
  · cases a <;> cases b <;> rfl

/-! Enumerate each finite choice in a definite order. The list map to
sources is deliberately after all finite products, with no deduplication. -/

def ordered {α : Type} [LinearOrder α] (s : Finset α) : List α := s.sort

abbrev optionOrder (α : Type) [LinearOrder α] : LinearOrder (Option α) :=
  LinearOrder.lift' Option.toList (by intro a b h; cases a <;> cases b <;> simp_all)

abbrev tableOrder (n : ℕ) (α : Type) [LinearOrder α] : LinearOrder (Fin n → α) :=
  LinearOrder.lift' List.ofFn List.ofFn_injective

def tables {n : ℕ} {α : Type} [LinearOrder α] (s : Finset (Fin n → α)) :
    List (Fin n → α) :=
  letI := tableOrder n α
  ordered s

def endTables (f : Transitions t) : List (Fin t → Ends) :=
  letI : LinearOrder Ends := LinearOrder.lift' toLex toLex.injective
  tables (Fintype.piFinset fun k => endOpts (f k))

def sideTables (d t : ℕ) : List (Sides d t) :=
  letI := optionOrder Bool
  letI : LinearOrder SideChoice := LinearOrder.lift' toLex toLex.injective
  letI := tableOrder (d - 1) SideChoice
  tables (univ : Finset (Sides d t))

def centers (v : Sides d t) : List (Finset (Fin t)) :=
  letI : LinearOrder (Finset (Fin t)) :=
    LinearOrder.lift' (fun u : Finset (Fin t) => u.sort) (by
      intro a b h
      simpa using congrArg List.toFinset h)
  ordered (priorityTimes v).powerset

def sources (d t : ℕ) : List (Source d t) :=
  letI := optionOrder ℕ
  [false, true].flatMap fun pin =>
    (tables (transitions t)).flatMap fun f =>
      (endTables f).flatMap fun e =>
        (sideTables d t).flatMap fun v =>
          (centers v).map (source pin f e v)

end D2

/-- All signed occurrences before the path is drawn (CA1V2-design.md:73). -/
def original (x : Instc d) : List (Source d x.t) := D2.sources d x.t

namespace D2

/-! ## Placement (words.md:15–17,110–116,136)

The bit with array index q is at paper position q−(R−1). Paper pivot i
has departure index i−1. Thus the site for this bit is q−R, saturated
at the left sentinel. Only the site map saturates. In particular all R
bits of B₀ survive in the degree and the last bit of B_(k+1) is at k.
The forward spin of F at k is a leaf of the star at k.
-/

abbrev Span := ℕ × ℕ

def raw (R : ℕ) (s : Source d t) : Finset ℕ :=
  s.need.biUnion fun i => Ico i (i + R)

def armSites (k : ℕ) : Option ℕ → Finset ℕ
  | none => ∅
  | some (r + 2) => Icc r k
  | some _ => {k}

def support (R : ℕ) (s : Source d t) : Finset ℕ :=
  optional s.initial 0 ∪ ((raw R s).image fun q => q - R) ∪
    (univ.biUnion fun k => armSites k.val (s.transition k)) ∪
    (univ.biUnion fun k => if (labels (row s k)).Nonempty then {k.val} else ∅)

/-- Intrinsic degrees on an absolute span, including repeated and overhanging bits
only once each (CA1V2A-design.md:39–41). -/
def degreeAt (R : ℕ) (s : Source d t) (a : Span) : A3 :=
  let I := Icc a.1 a.2
  let owners := univ.filter fun k : Fin t => k.val ∈ I
  (((raw R s).filter fun q => q - R ∈ I).card,
    ∑ k ∈ owners, (axisLabels (row s k) false).card,
    ∑ k ∈ owners, (axisLabels (row s k) true).card)

/-- Fill exactly the gaps with fewer than g unused sites (ConcreteCA1L_ORIG.lean:99). -/
def closeSet (g t : ℕ) (U : Finset ℕ) : Finset ℕ :=
  (range (t + 1)).filter fun x => ∃ a ∈ U, ∃ b ∈ U, a ≤ x ∧ x ≤ b ∧ b ≤ a + g

def runStarts (C : Finset ℕ) : Finset ℕ := C.filter fun x => x = 0 ∨ x - 1 ∉ C

def runEnd (t : ℕ) (C : Finset ℕ) (a : ℕ) : ℕ :=
  Nat.findGreatest (fun b => a ≤ b ∧ Icc a b ⊆ C) t

def spans (g t : ℕ) (U : Finset ℕ) : List Span :=
  let C := closeSet g t U
  (runStarts C).sort.map fun a => (a, runEnd t C a)

def lastState (s : Source d t) (b : ℕ) : WSt d :=
  if h : b < t then
    let J := labels (row s ⟨b, h⟩)
    if hj : J.Nonempty then .U1 ⟨b, J.min' hj⟩ else .U2 b .F
  else .U2 b .F

/-- A free word starts with its actual final incidence and the mark of
the entire span (SCPhiWords.lean:557–566). -/
def freeWord (R : ℕ) (s : Source d t) (a : Span) : WWord d :=
  let δ := degreeAt R s a
  { s := a.1, e := a.2, N := 1, osp := a.2 + 1 - a.1
    deg := δ.1 + δ.2.1 + δ.2.2, l := 0, jn := 0, sc := 0, stg := 0, rn := 0
    hist := [], wint := [], st := lastState s a.2
    mrk := decide (∃ k ∈ s.centered, k.val ∈ Icc a.1 a.2) }

def item (R : ℕ) (s : Source d t) (P : Finset ℕ) (a : Span) : Item d :=
  if Disjoint P (Icc a.1 a.2) then .wd (freeWord R s a) else .ob a.1 a.2 []

def fixedSpans (g t : ℕ) (P U : Finset ℕ) : List Span :=
  (spans g t (insert 0 (insert t U))).filter fun a => (witOf g P a).isSome

/-- Add only the chosen witness to each touched span before merging paid
pads. An untouched permanent site has no intrinsic wall (words.md:136). -/
def paidWalls (g t : ℕ) (P U : Finset ℕ) (fixed : List Span) : List Span :=
  let sites := fixed.toFinset.biUnion fun a =>
    if Disjoint U (Icc a.1 a.2) then ∅
    else match witOf g P a with
      | some o => Icc (min a.1 o) (max a.2 o)
      | none => ∅
  spans g t sites

/-! The full work list uses the union of all blockers for the gap tests.
The fixed list stores original spans before adding the idle blockers.
The boundary tape starts with both sentinels, then the size and sorted
contents of P, then one least W9 witness per fixed span in order. The
wall list contains only participating hulls (CA1V2A-design.md:48,58).
-/

def beginReplay (g R : ℕ) (Pi : Finset ℕ) (s : Source d t) : Replay d t :=
  let P := insert 0 (insert t Pi)
  let U := support R s
  let fixed := fixedSpans g t P U
  { src := s
    work := (spans g t (U ∪ P)).map (item R s P)
    steps := []
    walls := paidWalls g t P U fixed
    fixed := fixed
    boundary := [0, t, P.card] ++ P.sort ++ fixed.filterMap (witOf g P) }

end D2

/-- Install the permanent set before any translation or run (CA1V2-design.md:75). -/
def start (L : Plan d) (p : Par) (x : Instc d) : Finset ℕ → Source d x.t → Replay d x.t :=
  D2.beginReplay L.block.g p.R

noncomputable section
namespace D2
open AH.N.RD8S

/-! ## The scalar at a fixed spin set (AHPivotData.lean:93–108,187–202)

The negative signs for the two switched ends and for switched priority
terms are in Source.sign. The intrinsic power of −p stays on its arm.
The initial pin remains present even in a combined endpoint obstacle.
-/

def initialVal (d : ℕ) (a : ℝ) (pin : Bool) : ℝ :=
  if pin then (p0 d - a) / (1 - p0 d) else 1

def armVal (d : ℕ) (a : ℕ → ℝ) (k : ℕ) : ℕ → ℝ
  | 0 => 1
  | 1 => p0 d
  | r + 2 => if r < k then (-pd d) ^ (k - r) * (a r - p0 d) else 0

def transitionVal (d : ℕ) (a : ℕ → ℝ) (k : Fin t) : Option ℕ → ℝ
  | none => 1
  | some j =>
    if k.val + 1 < t then
      armVal d a k.val j * fPiv d (a k.val) (a (k.val + 1)) / qd d
    else 0

/-- The increasing enumeration of the slots other than J (pivots.md:3). -/
def sideSlot : {n : ℕ} → Fin n → Fin (n - 1) → Fin n
  | 0, J, _ => Fin.elim0 J
  | _ + 1, J, j => J.succAbove j

def sideVal (d : ℕ) (a z : ℝ) (c : SideChoice) : ℝ :=
  if selected c then
    (if c.1 then p0 d else 1) * (if c.2.isSome then (1 - p0 d)⁻¹ else 1) *
      (yInc d a z / qd d)
  else 1

def spinProduct (a : ℝ) (z : Fin (d - 1) → ℝ) (v : Row d) : ℝ :=
  ∏ j, sideVal d a (z j) (v j)

/-! Split the complete monomial only once. The chosen slot fixes the
indexing of actual sides in every draw. RD8S.piS is the normalized
generating law on that fibre (ahm2bN_rd8_S.lean:161–176). -/

def priority (Q : Quadrature d m) (v : Row d) (e : Letter d × Fin m) : ℝ :=
  (Q.node e.2 - p0 d) ^ (axisLabels v false).card *
    ∏ j ∈ axisLabels v true, (markOf e.1 (sideSlot (slotL e.1) j) - Q.node e.2)

def priorityMean (Q : Quadrature d m) (v : Row d) (J : Fin d) : ℝ :=
  ∑ e, piS Q (fun _ : Fin 1 => J) 0 e * priority Q v e

/-- A formal name j at an unmarked owner is read at β j (words.md:61,134).
The same permutation transports the slot and its priority factor. -/
def relabel (v : Row d) (β : Equiv.Perm (Fin (d - 1))) : Row d := v ∘ β.symm

def meanRow (Q : Quadrature d m) (v : Row d) (J : Fin d)
    (a : ℝ) (z : Fin (d - 1) → ℝ) : ℝ :=
  (∑ β, spinProduct a z (relabel v β) * priorityMean Q (relabel v β) J) /
    (Fintype.card (Equiv.Perm (Fin (d - 1))) : ℝ)

def rowVal (Q : Quadrature d m) (v : Row d) (cen : Bool) (e : Letter d × Fin m)
    (a : ℝ) (z : Fin (d - 1) → ℝ) : ℝ :=
  if cen then spinProduct a z v * (priority Q v e - priorityMean Q v (slotL e.1))
  else if (labels v).Nonempty then meanRow Q v (slotL e.1) a z else 1

/-- The multiplier before Gibbs averaging, with the three powers removed
(CA1V2JSelected.lean:59–62). -/
def scalar (Q : Quadrature d m) (s : Source d t) (e : Fin t → Letter d × Fin m)
    (a : ℕ → ℝ) (z : Fin t → Fin (d - 1) → ℝ) : ℝ :=
  (if s.sign then -1 else 1) * initialVal d (a 0) s.initial *
    (∏ k, transitionVal d a k (s.transition k)) *
    ∏ k, rowVal Q (row s k) (decide (k ∈ s.centered)) (e k) (a k.val) (z k)

end D2

/-- Chronological spins with the shared raw letter and node at each departure
(ConcreteCA1L_CFG.lean:66–74, pivots.md:133–137). -/
def bracket (Q : Quadrature d m) (x : Instc d) :
    Word d x.t → (Fin x.t → Fin m) → Source d x.t → Finset x.V → ℂ :=
  fun w ρ s σ =>
    let e := fun k : Fin x.t => (letterAt w k, ρ (Fin.rev k))
    let a := fun i => if h : i < x.t then spinV σ (pivAt x.P w ⟨i, h⟩) else 0
    let z := fun k j => spinO σ (slotAt x.P w k (D2.sideSlot (AH.N.RD8S.slotL (e k).1) j))
    (D2.scalar Q s e a z : ℂ)

end
end CritFPTAS.CA1V2J
