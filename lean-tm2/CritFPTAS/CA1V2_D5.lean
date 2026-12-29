import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_D4
import CritFPTAS.SCShortDefs

/-!
# CA-1 v2, D5. Cover declarations and physical phase addresses

The five fields are `tags L x`, `reads L p x`, `emissions x`, `M20 L p x`
and `horizon L p x`. The instance update is `tune L p x (M20 L p x)`.
See CA1V2-design.md §3, CA1V2A-design.md:74 and CA1V2B-design.md:78–85.

An address in a part is a position and a spelling. The position selects
a physical issuer from the arrival trace. Only that vertex and the
spelling enter the phase table. A change declares a menu of possible
reads. In one summand it uses the actual window and one joint prescription.
The other entries are dormant. Emissions are present even on static terms.
-/

noncomputable section
namespace CritFPTAS.CA1V2J
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words
variable {d : ℕ}

/-- Count the very declarations used by D4.land. Each filled stretch has
its own entry, also in front of a wall. The paid wall spans and attachments
keep their separate entries. The shifted base and attaining face remain
in the corresponding receipt. -/
def tags (L : Plan d) (x : Instc d) :
    Word d x.t → Part d x.t → List (Finset (Key x.V) × Finset (Key x.V)) :=
  D4.tagSets L x

namespace D5
open ConcreteC (vEnc vDec)

/-! ## Local data of an occurrence -/

abbrev Bits := List Bool

/-- A self-delimiting natural field. In particular the cap and Taylor
order contribute their full sizes to the read length. -/
def tally (n : ℕ) : Bits := List.replicate n true ++ [false]

def fields (ns : List ℕ) : Bits := ns.flatMap tally

def vector (ns : List ℕ) : Bits := tally ns.length ++ fields ns

/-- Neighbour order of AH.portNbr. An absent step gets the index just
past the end. Vertex numbers themselves are never spelled as steps. -/
def port (x : Instc d) (u v : x.V) : ℕ :=
  (x.P.GS.neighborFinset u).toList.idxOf v

def walk (x : Instc d) (vs : List x.V) : Bits :=
  vector (vs.zipWith (port x) vs.tail)

/-- A near incidence gives the direction and the port at the heat-bath
site. A remote input is the final reversed edge of the test leg. -/
def incidence (x : Instc d) (z : x.V) (e : ℕ) : Bits :=
  let (u,v) := D4.undart x e
  if u = z then true :: tally (port x z v) else false :: tally (port x z u)

def output (x : Instc d) (r : RowD) : Bits :=
  let z := vDec x.P (r.site.getD 0)
  tally r.legs.length ++
    r.legs.flatMap (fun vs => walk x (vs.map (vDec x.P))) ++
    match r.matIO with
    | some (a,b) => incidence x z a ++
        (if r.legs.length = 1 then incidence x z b else [])
    | none => r.phase.toList.flatMap (incidence x z)

def channel : RowCh → ℕ
  | .fore => 0
  | .stop => 1
  | .phys => 2
  | .aux => 3
  | .mat => 4

/-- Recover the single consecutive link chosen in D4.stopMenus.
An internal link has no further B22 expansion. -/
def stopGap (I : IRec d) (i : ℕ) : ℕ :=
  let links := I.strPiv.zip (I.strPiv.tail ++ [I.tmark])
  ((links.find? fun a => a.1 == i).map fun a => a.2 - i).getD 0

/-- Left and right extents at the issuer. Charge a stopped direction
only for its link and its own word. -/
def extents (I : IRec d) (r : RowD) : ℕ × ℕ :=
  let i := r.pos
  if r.ch = .stop then
    let u := ((I.strPiv.zip I.str).find? fun a => a.1 == i).map Prod.snd
    ((u.map fun a => i - a.s).getD 0,
      max (stopGap I i) ((u.map fun a => a.e - i).getD 0))
  else (i - I.term.s, max (I.term.e - i) ((r.alt.map Prod.fst).getD 0))

/-- Positions to exempt from Z1, in role order. Repeated pivots retain
both roles. A directional change exempts no ordinary pivot, including
at a stop in front of an ordinary terminal. -/
def own (I : IRec2 d) (q : D4.Inc d) : List ℕ :=
  if q.2.nm.isSome then
    (D4.rows I).flatMap fun a =>
      match a.2.nm with
      | none => []
      | some n => [D4.roleNo n.role, q.1.pos - a.1.pos, a.1.pos - q.1.pos]
  else []

def header (x : Instc d) (I : IRec2 d) (q : D4.Inc d) : Bits :=
  let r := q.1
  let (l,h) := extents I.base r
  let role := (q.2.nm.map fun n => D4.roleNo n.role).getD 0
  let gap := if r.ch = .stop then stopGap I.base r.pos else 0
  fields [role, channel r.ch, r.slot.getD d, r.rho, l, h, gap] ++
    vector (own I q) ++
    (match r.alt with
     | none => [false]
     | some (k,s) => [true,s] ++ tally k) ++ output x r

/-- Walk outwards from the issuer on both sides, including the incoming
neighbour, the word, both signs' full stop window and the Z1 test window
(shortening.md:143). End flags distinguish a clipped walk from an
interior one. Each vertex uses its own prefix, including on failures. -/
def window (L : Plan d) (x : Instc d) (w : Word d x.t) (I : IRec d) (r : RowD) : Bits :=
  let v := SCB25.bareVtx x.P w
  let (l,h) := extents I r
  let radius := 2 * (1 + r.rho) + L.block.Bbuf + 2
  let a := r.pos - max (l + 1) radius
  let b := min x.t (r.pos + max (h + 1) radius)
  [a == 0, b == x.t] ++ walk x (SCShort.bbSeg v r.pos a) ++
    walk x (SCShort.bbSeg v r.pos b)

/-! ## Ordered prescriptions and the analytic remainder -/

open SC.Proj (Pos blockPos)

/-- The two requirements of SCShort.TContour.reqPass and reqFail are
sets. A subset of the stops uses the negative Fourier term of the
complement. A single ordered traversal spells the union of their routes.
An empty subtree takes one bit, irrespective of the remaining depth. -/
def trie {n : ℕ} (pass stop neg : Finset (Pos n)) : ℕ → Pos n → Bits
  | 0, _ => []
  | h+1, v =>
    if ((pass ∪ stop).filter (fun z => v <+: z)).Nonempty then
      [true, decide (v ∈ pass), decide (v ∈ stop), decide (v ∈ neg)] ++
        (List.finRange (n+1)).flatMap fun j => trie pass stop neg h (v ++ [j])
    else [false]

/-- All possible joint prescriptions before the tests of the actual
layout and contour. Disallow contradictory tests at a common root.
The continuous samples of the Fourier factors stay private to a read. -/
def prescriptions (n height : ℕ) : List Bits :=
  let U := blockPos n height
  U.powerset.toList.flatMap fun pass =>
    (U \ pass).powerset.toList.flatMap fun stop =>
      stop.powerset.toList.map fun neg => trie pass stop neg (height+1) []

/-- A Walsh character uses one bit per physical label. The private
table can pay for the complete graph on this branch, whose jet is zero. -/
def walsh (x : Instc d) (A : Finset (x.V × Fin 2)) : Bits :=
  true :: (univ : Finset (x.V × Fin 2)).toList.map fun j => decide (j ∈ A)

def branches (p : Par) (x : Instc d) (r : RowD) : List Bits :=
  let tests := prescriptions (d-1) (1+r.rho)
  let jets := (List.range (H p x + 1)).flatMap fun k =>
    tests.map fun σ => false :: (tally k ++ σ)
  jets ++ (univ : Finset (x.V × Fin 2)).powerset.toList.map (walsh x)

/-- Select this address for the indicated raw spelling and branch.
Keep the absolute position outside the binary descriptor. -/
def address (x : Instc d) (I : IRec2 d) (q : D4.Inc d) (raw branch : Bits) : ℕ × Tape :=
  (q.1.pos, (header x I q ++ raw ++ branch).map Bool.toNat)

/-- Union only over possible spellings of the raw window. In particular
the list of rows is never quotiented by equality of D4's local labels. -/
def menu (L : Plan d) (p : Par) (x : Instc d) (I : IRec2 d) (q : D4.Inc d) :
    List (ℕ × Tape) :=
  if q.1.term = .z4 then
    let raws := (univ : Finset (Word d x.t)).image fun w => window L x w I.base q.1
    raws.toList.flatMap fun raw => (branches p x q.1).map (address x I q raw)
  else []

/-- O uses the two available physical roles even if its leaves coincide.
P is the only leaf of its word. -/
def emission (q : D4.Inc d) : Option (ℕ × Tape) :=
  q.2.nm.map fun n => (q.1.pos, [if n.role = .oB then 1 else 0])

/-- The physical addresses use the length and base of the Z12 table
in ConcreteCA1L_HID. Resolve the position of this occurrence directly,
including when several stopped links have the same local label. -/
def rdEnc (x : Instc d) (w : Word d x.t) (a : ℕ × Tape) : ℕ :=
  Nat.pair (vEnc (SCB25.bareVtx x.P w a.1))
    (Nat.pair a.2.length (Nat.ofDigits (ConcreteCA1.L.codeAT d) a.2))

def emEnc (x : Instc d) (w : Word d x.t) (a : ℕ × Tape) : ℕ :=
  Nat.pair (vEnc (SCB25.bareVtx x.P w a.1)) (a.2.head?.getD 0)

end D5

/-- All potential Z12 requests, in incidence order. -/
def reads (L : Plan d) (p : Par) (x : Instc d) : Part d x.t → List (ℕ × Tape) :=
  fun I => (D4.rows I.recd).flatMap (D5.menu L p x I.recd)

/-- Selection precedes the coefficient expansion. Static O and P leaves
emit as well, and no directional link or wall contributes a label. -/
def emissions (x : Instc d) : Part d x.t → List (ℕ × Tape) :=
  fun I => (D4.rows I.recd).filterMap D5.emission

namespace D5

/-! ## Finite bounds before compatibility, valuation and retention -/

/-- Maximize over entire splits. Equal values may coincide in a maximum,
but the statistic sees the original list with every occurrence intact. -/
def preGridMax (L : Plan d) (p : Par) (x : Instc d)
    (f : Word d x.t → List (Part d x.t) → ℕ) : ℕ := by
  classical
  exact (univ : Finset (Word d x.t)).sup fun w =>
    ((finals L p x (permanents x.P w)).flatMap (split L p x)).toFinset.sup (f w)

theorem le_preGridMax (L : Plan d) (p : Par) (x : Instc d)
    (f : Word d x.t → List (Part d x.t) → ℕ) (w : Word d x.t)
    {a : Replay d x.t} (ha : a ∈ finals L p x (permanents x.P w))
    {c : List (Part d x.t)} (hc : c ∈ split L p x a) :
    f w c ≤ preGridMax L p x f := by
  classical
  unfold preGridMax
  refine Finset.le_sup_of_le (mem_univ w) ?_
  exact Finset.le_sup (f := f w) (List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨a,ha,hc⟩))

/-- Include all occurrence indices and all descriptor lengths, even on
an inconsistent split. -/
def needed (as : List (ℕ × Tape)) : ℕ :=
  max as.length (as.toFinset.sup fun a => max (a.1+1) a.2.length)

end D5

/-- CA1V2I_N_prices.grids_proof's grid at the actual pre-grid maximum. -/
def M20 (L : Plan d) (p : Par) (x : Instc d) : ℕ :=
  let need := D5.preGridMax L p x fun w c => (c.flatMap (tags L x w)).length
  max (max 1 need) (ConcreteCA1.L.M20At L.block.ε0)

/-- Private Z12 horizon. Include the complete menu, with the separate
analytic branch. The public cutoff remains H p x. -/
def horizon (L : Plan d) (p : Par) (x : Instc d) : ℕ :=
  let need := D5.preGridMax L p x fun _ c =>
    D5.needed (c.flatMap (reads L p x) ++ c.flatMap (emissions x))
  max (max (H p x) (Fintype.card x.V)) (max (x.t+1) need)

end CritFPTAS.CA1V2J
end
