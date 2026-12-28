import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_D3
import CritFPTAS.CA1V2_D4
import CritFPTAS.CA1V2_D5
import CritFPTAS.CA1V2_D6
import CritFPTAS.CA1V2_D7
import CritFPTAS.CompT11Defs
import CritFPTAS.KIDDefs
import CritFPTAS.SCCubeDefsDet
import CritFPTAS.RD12LDefs
import CritFPTAS.SCShortN_s4_fourier_tail

/-!
# CA-1 v2, D8. Analytic weights and local jets

CA1V2-design §3.2–3.3. The only part of a free word left in its replay
multiplier is the factor *beside* the exposed incidences. The latter are
evaluated on D4's resolved slots, using the actual D6 rows and D7 sample.

The selected ordinary pivots enter a change through Z12. A finite difference
in the threshold decisions gives a Fourier expansion for the low orders.
The rest is an exact finite Walsh expansion of functions of the selected
labels. The common scalar therefore also specifies the uncut shadow.
-/

noncomputable section
namespace CritFPTAS.CA1V2J

open Finset MeasureTheory AH ReadoutAsm CA2 SC.Phi SC.Words
variable {d m t : ℕ}

namespace D8
open ConcreteC (vEnc vDec)
open SC.Proj (Pos)

variable (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t) (η : Ω L p x)

/-! ## Replay and cover -/

def imageSlot (s : Source d x.t) (β : D3.Beta d x.t) (a : Side d) : Option ℕ :=
  if h : a.piv < x.t then
    let k : Fin x.t := ⟨a.piv,h⟩
    let j := if k ∈ s.centered then a.lab else β k a.lab
    some (D2.sideSlot (AH.N.RD8S.slotL (letterAt w k)) j).val
  else none

def sides (h : Replay d t) : List (Side d) :=
  match D4.terminal h with
  | .ob .. => []
  | .wd u => D3.keptSides u.st

def resolved (I : Part d t) : List ℕ :=
  (D4.rows I.recd).filterMap fun q => if q.2.nm.isSome then q.1.slot else none

/-- Condition by an indicator inside the joint permutation average,
including for two distinct sides of the same pivot (words.md §3). -/
def replayFactor (Q : Quadrature d m) (ρ : Fin x.t → Fin m) (I : Part d x.t) : ℂ :=
  match D4.localLayer Q L.block.g p.R (D3.draw w ρ) I.hist with
  | none => 0
  | some l =>
    let s := I.hist.src
    let f := fun β : D3.Beta d x.t =>
      if (sides I.hist).map (imageSlot x w s β) = (resolved I).map some then
        let σ := D3.physical x w s β η.1.1
        ((SC.Phi.words I.hist.work).map fun wd => l.free wd σ).prod *
          (l.frozen.map fun a => a.2 σ).prod
      else 0
    PhiIn.sgnC I.recd.base.sgn * (((∑ β, f β) / Fintype.card (D3.Beta d x.t) : ℝ) : ℂ)

/-- Each declared set contributes its own product, including the separate
set of a stretch ending at a wall (cover.md §3). -/
def tagValue (demand : Bool) (a : Key x.V) : ℂ :=
  if h : a ∈ D7.tagKeys x then
    let K := D6.Grid L p x
    let jk := D7.cover L p x η ⟨a,h⟩
    if demand then SCAn.A20.a20X (SCAn.A20.a20C K.ε0) K.M20 jk
    else SCAn.A20.a20Y K.ε0 K.M20 jk
  else 0

def coverFactor (I : Part d x.t) : ℂ :=
  ((tags L x w I).map fun e =>
    (∏ a ∈ e.1, tagValue L p x η true a) * ∏ a ∈ e.2, tagValue L p x η false a).prod

/-! ## Projection on a single slot -/

abbrev Dart (x : Instc d) := x.V × x.V
abbrev Mask (d : ℕ) := Finset (Pos (d-1))
abbrev Stops (d : ℕ) := Pos (d-1) → Bool

/- The old PROJ and ROWV modules are outside the wave-21 import
closure. Use their slot conventions with the CompT11 layout and
the D6 frame in place of the old row indexing. -/
section SlotLayout
variable {V : Type} [Fintype V] [DecidableEq V]

structure SlotD (V : Type) (d : ℕ) where
  u : V
  c : SCCutsPre.Cut V (d-1+1)
  J : ℕ → Fin (d-1+1)

def nextIdx (c : SCCutsPre.Cut V (d-1+1)) (v : V) (z : Pos (d-1)) : Fin (d-1+1) :=
  ((List.finRange (d-1+1)).find? fun j => decide (CompT11.layLab c (z ++ [j]) = some v)).getD 0

def chain (c : SCCutsPre.Cut V (d-1+1)) (v : ℕ → V) (k : ℕ) : ℕ → Pos (d-1)
  | 0 => []
  | j+1 =>
    let z := chain c v k j
    z ++ [nextIdx c (v (k+2+j)) z]

def cutC (P : DirectedProblem V d) (T : SCCutsPre.Cut V d) : SCCutsPre.Cut V (d-1+1) :=
  if h : d = d-1+1 then cast (congrArg (SCCutsPre.Cut V) h) T else ⟨∅,∅,fun _ => P.root⟩

def T0D (D : SlotD V d) := CompT11.layT D.c
def sigTD (D : SlotD V d) := SC.Proj.pullS (CompT11.layLab D.c)
def zVD (D : SlotD V d) (z : Pos (d-1)) := (CompT11.layLab D.c z).getD D.u
def occEdgeD (D : SlotD V d) (z : Pos (d-1)) : V × V :=
  (zVD D z, if z = [] then D.u else zVD D z.dropLast)

@[reducible] def ordVV : LinearOrder (V × V) :=
  LinearOrder.lift' D4.dart (by
    intro a b h
    obtain ⟨h₁,h₂⟩ := Nat.pair_eq_pair.mp h
    exact Prod.ext ((Fintype.equivFin V).injective (Fin.ext h₁))
      ((Fintype.equivFin V).injective (Fin.ext h₂)))

def minusBump : ContDiffBump (1/8 : ℝ) := ⟨1/32, 1/16, by norm_num, by norm_num⟩

def fqT (y : V) (q : V × V) : ℝ → ℝ :=
  if q.1 = y then SC.Phi.N2.thBump.normed volume else minusBump.normed volume

def WqT (K : PhiConst2) (y : V) (T : Finset V) (q : V × V) (s : ℝ) : ℝ :=
  if q.2 = y ∧ q.1 ∈ T then 1 - K.hProm s else 1

end SlotLayout

def slot (i : D6.Index d x.t) (depth : ℕ) : SlotD x.V d :=
  let a := D6.physical x w i
  let j := (a.map Prod.fst).getD i.st
  let c := cutC x.P (SCLevels.truncCut (D6.cut x w i a) depth)
  let v := D6.vertex x w
  ⟨v j, c, fun k => nextIdx c (v (j+2+k)) (chain c v j k)⟩

def arm (D : SlotD x.V d) (z : Pos (d-1)) : Option (List ℕ) :=
  (SCShort.armOf D.u (CompT11.layLab D.c) z).map (List.map vEnc)

/-- A missing deformation denotes the pre-shortening value. Even at
zero complex argument the shortened and original layouts can differ. -/
abbrev Deform (d : ℕ) := Option (Stops d × ℂ)

def layout (K : PhiConst2) (D : SlotD x.V d) (s : Deform d) :=
  match s with
  | none => T0D D
  | some (sp,_) => SC.Proj.shortAt K.bblk (T0D D) sp

def terminals (K : PhiConst2) (D : SlotD x.V d) (s : Deform d) : Mask d :=
  (SC.Proj.leaves (layout x K D s)).filter fun γ => (CompT11.layLab D.c γ).isSome

/-- Query the same terminal dart at every truncation and on both sides
of a difference, including at new pins of a shortened piece. -/
def status (i : D6.Index d x.t) : Dart x → Bool :=
  let draw := D6.observed x L p η.1
  let pm := D6.promote x w draw.status (D6.physical x w i)
  fun e => pm e.1 e.2

def marks (D : SlotD x.V d) (pins : Mask d) (pm : Dart x → Bool) : Stops d :=
  fun γ => decide (γ ∈ pins) && pm (occEdgeD D γ)

def heat (K : PhiConst2) (D : SlotD x.V d) (s : Deform d)
    (pins : Mask d) (σ : Finset x.V) (g : Option ℕ) (z : Pos (d-1))
    (pm : Dart x → Bool) : ℂ :=
  let st := marks x D (pins ∪ terminals x K D none)
    (fun e => if e.2 = zVD D z then false else pm e)
  let b := decide (D.u ∈ σ)
  let τ := sigTD D σ
  let coef := match s with
    | none => SCShort.z4KOrig K.Lblk K.bblk K.Bbuf K.omegaK4 g (T0D D) D.J st b τ z
    | some (sp,v) => SCShort.z4K K.Lblk K.bblk K.Bbuf K.omegaK4 g (T0D D) D.J sp st b τ v z
  coef * (SC.Proj.trD b τ z : ℂ)

/-- Reserve one independent W for each matrix output dart. The read
alphabet has base (d+2)^2. A least significant digit 2 is disjoint from
all binary D5 descriptors. The length encodes the second vertex. -/
def matrixW (a : Dart x) : ℂ :=
  let n := Nat.pair (vEnc a.1) (Nat.pair (vEnc a.2 + 1) 2)
  if h : n ∈ (D6.hidden x L p).toV2.Ard then
    D7.W L p x η (.inr (.inr (.inl ⟨n,h⟩)))
  else 0

def cube : Dart x → ℝ :=
  fun q => max 0 (min 1 (Hid2.cube (D6.Grid L p x) (D6.hidden x L p).toV2 η.1 q))

def phase : Dart x → ℂ :=
  Hid2.phases (D6.Grid L p x) (D6.hidden x L p).toV2 η.1

/-- K7–K10 for one trajectory. Differentiate the explicit field factors
at a near input. At a remote input only the Bernoulli parameter varies,
so take the two forced statuses with all other statuses held fixed. -/
def output (r : RowD) (D : SlotD x.V d) (pins : Mask d) (z : Pos (d-1))
    (pm : Dart x → Bool) (R : (Dart x → Bool) → ℂ) : ℂ :=
  let K := D6.Grid L p x
  let y := zVD D z
  let T := (pins.filter fun γ => γ ≠ [] ∧ γ.dropLast = z).image (zVD D)
  let Qz := SC.Cover.incTags x.P.GS y
  let W := WqT K y T
  let f := fqT y
  let field := fun c : ℂ => @SCCube.k8Field (Dart x) _ ordVV Qz (fun _ => c) W f
  let u := cube L p x η
  let B := fun q e => SCCube.Bmat (fun _ : Unit => field (R pm)) () q e u
  let ρ := phase L p x η
  match r.ch with
  | .phys => SCCube.k8Rt Qz (fun _ => R pm) W f u
  | .aux =>
    let q := D4.undart x (r.phase.getD 0)
    (ρ q - 1) * B q q
  | .mat =>
    let (a,b) := r.matIO.getD (0,0)
    let q := D4.undart x a
    let e := D4.undart x b
    let entry :=
      if e ∈ Qz then B q e
      else if ∃ γ ∈ pins, occEdgeD D γ = e ∧ arm x D γ = r.legs[1]? then
        let diff := R (Function.update pm e true) - R (Function.update pm e false)
        (-((deriv K.hProm (u e) : ℝ) : ℂ)) * field diff q u
      else 0
    ρ q * matrixW L p x η q * entry
  | _ => 0

def successor (r : RowD) : Bool :=
  decide ((slotChron w r.pos).map Fin.val = r.slot)

def multiplier (q : D4.Inc d) : ℂ :=
  if q.2.nm.isNone && successor x w q.1 then 1 - (d : ℂ) else 1

/-- One B22 term. D4 has already imposed the two different forbidden
windows, and has included the parity sign in the replay factor. -/
def endpoint (r : RowD) (K : Option ℕ → ℂ) : ℂ :=
  match r.alt with
  | none => K none
  | some (h,positive) =>
    if successor x w r then
      let diff := K (some h) - K none
      if positive then diff else -diff
    else 0

def link (K : PhiConst2) (D : SlotD x.V d) (s : Deform d)
    (st : Stops d) (σ : Finset x.V) (gap : ℕ) : ℂ :=
  let b := decide (D.u ∈ σ)
  let τ := sigTD D σ
  match s with
  | none => SCShort.z4UOrig K.Lblk K.bblk K.Bbuf K.omegaK4 gap (T0D D) D.J st b τ
  | some (sp,v) =>
    SCShort.z4U K.Lblk K.bblk K.Bbuf K.omegaK4 gap (T0D D) D.J sp st b τ v

def vacancy (j : ℕ) : ℂ := ((1 - spinV η.1.1 (D6.vertex x w j) : ℝ) : ℂ)

/-- Whole row at numerical depth. Slot multipliers are outside. The
original terminal list is also read for the reference predictions of
Z4. Only actual pins can name remote matrix inputs (shortening.md §2.1). -/
def atDepth (I : IRec2 d) (r : RowD) (i : D6.Index d x.t) (n : ℕ) (s : Deform d) : ℂ :=
  let K := D6.Grid L p x
  let D := slot x w i n
  let draw := D6.observed x L p η.1
  let pm := status L p x w η i
  let pins := terminals x K D s
  let st := marks x D (pins ∪ terminals x K D none) pm
  match r.ch with
  | .fore =>
    let f := match s with
      | none => (D6.atDepth x w L draw i n : ℂ)
      | some (sp,v) =>
        if (D6.actual x w L draw.status).stat i then (D6.atDepth x w L draw i n : ℂ)
        else (D6.atDepth x w L draw i n : ℂ) -
          SCShort.z4DO_f K.Lblk K.bblk (T0D D) sp st (sigTD D draw.redraw) v
    vacancy L p x w η r.pos * f
  | .stop => link x K D s st draw.spin (D5.stopGap I.base r.pos)
  | _ =>
    ∑ z ∈ SC.Proj.nodes (layout x K D s),
      if arm x D z = some (D4.mainLeg r) then
        endpoint x w r fun g =>
          output L p x η r D pins z pm (heat x K D s pins draw.spin g z)
      else 0

/-! ## First retained levels for the shifted observations

Use all original descendants through the prescription depth. As for the
unshifted D6 test, at a regular slab build the lists before seeing the
path. A reverse port string identifies the originating route from its
centre (levels.md §4.3, stops.md U1 and U6). -/

open SCLevels SCLevelsN1518

abbrev Shift (x : Instc d) := D6.Site x × Wd d × Fin 3

def descendants (T : SCCutsPre.Cut x.V d) (g : ℕ) :=
  (insert [] T.S).filter fun y => y.length ≤ g

def potential (G : LabGeom) (g r : ℕ) : Finset (Shift x) :=
  (D6.potential x G r).biUnion fun a =>
    (descendants x (D6.forward x a.1.1 (D6.center x a.1)) g).image fun y => (a.1,y,a.2)

def listNo (a : Shift x) : ℕ :=
  let b := a.1
  let T := D6.forward x b.1 (D6.center x b)
  let route := (b.1 :: SCCutsPre.route d T a.2.1).reverse
  Nat.pair a.2.2.val (Nat.pair route.length
    (Nat.ofDigits (d+2) (route.zipWith (D5.port x) route.tail)))

def shiftedLabels (s : D6.Status x) (G : LabGeom) (g r : ℕ) :
    LabLevel x.V d ↥(potential x G g r) :=
  let F := D6.graphFrame x s
  let atY := fun a : Shift x => { F with y := fun _ => a.2.1 }
  { lst := fun a => listNo x a.val
    slab := fun a => D6.slab x a.val.1
    sh := fun _ => false
    ctr := fun a => (F.T a.val.1).lab a.val.2.1
    aPre := fun a => (atY a.val).apre (fun _ => a.val.1.1) a.val.1
    T₁ := fun a => (rowPair (atY a.val) r (a.val.1,a.val.2.2)).1
    T₂ := fun a => (rowPair (atY a.val) r (a.val.1,a.val.2.2)).2
    sgn := fun a => rowSign a.val.2.2 }

def retained (hd : 2 ≤ d) (i : D6.Index d x.t) (g r : ℕ) : Prop :=
  let draw := D6.observed x L p η.1
  let σ := ConcreteD4.restrictS4 x.P.S (ConcreteD.bv draw.redraw)
  let G := D0.geometry hd
  let threshold := Real.exp (-(D0.markLoss hd) * r)
  let F := (D6.actual x w L draw.status).F
  match D6.physical x w i with
  | none => False
  | some a =>
    let b := D6.site x w a
    if D6.slab x b < G.Cstar * r then
      ∃ y ∈ descendants x (F.T i) g, ∃ k : Fin 3,
        threshold < |rowS x.P.GS (D6.vertex x w) { F with y := fun _ => y } r (i,k) σ|
    else
      let M := shiftedLabels x draw.status G g r
      ∃ (y : Wd d) (k : Fin 3) (h : (b,y,k) ∈ potential x G g r),
        isRetained (M.prox x.P.GS G.K0 r) (M.mR G.c0 r) threshold
          (M.S x.P.GS) ⟨(b,y,k),h⟩ σ

def first (i : D6.Index d x.t) (g R reach : ℕ) : ℕ :=
  if hd : 2 ≤ d then
    D6.firstIn (SCStops.Ng L.M (D4.firstLevel L) g) R (retained L p x w η hd i reach)
  else R

/-- Forecasts use the actual D6 split, including direct pins. U4's
label carries its actual gap, which is already fixed in the function
being telescoped. RowSplitKind uses zero for that redundant label. -/
def before (I : IRec2 d) (r : RowD) (i : D6.Index d x.t) : ℂ :=
  let draw := D6.observed x L p η.1
  let rp := D6.actual x w L draw.status
  let R := rp.F.R i
  let ρ := D6.cap x w L rp i
  let A := fun n => atDepth L p x w η I r i n none
  match r.ch with
  | .fore =>
    let f : ℝ := match r.term with
      | .static => D6.baseline x w L draw i
      | .shortJ => D6.shortJ x w L draw i
      | .n16A j => D6.incrementA x w L draw i j
      | .n16E j => D6.incrementE x w L draw i j
      | _ => 0
    vacancy L p x w η r.pos * f
  | .stop =>
    let g := D5.stopGap I.base r.pos
    let k := SC.KID.RowSplitKind.u4 A ρ (first L p x w η i g R g) R
    match r.term with
    | .u4E h j => if h = g ∧ j < R then k.termVal 0 (.u4E 0 j) else 0
    | .static => k.termVal 0 .static
    | _ => 0
  | _ =>
    if rp.short i then
      if r.term = .static then A ρ else 0
    else
      let S := (min (R : ℕ∞) (Geo3.capHi x.P.GS (D6.vertex x w) L.Cm r.pos)).toNat
      let g := SCStops.gOf 3 (r.traj + (r.alt.map Prod.fst).getD 0)
      let N := D4.lowRange L r
      -- Include the complete terminal block shell in U1. This fixed
      -- displacement is covered by the additive padding of firstLevel.
      let ℓ := first L p x w η i g R (g + L.block.Dc)
      let k := SC.KID.RowSplitKind.u2 A ρ S ℓ N R
      match r.term with
      | .u2hi j => if N ≤ j ∧ j < R then k.termVal 0 r.term else 0
      | _ => k.termVal 0 r.term

/-! ## Z1 on physical emitters -/

abbrev Label (x : Instc d) := x.V × Fin 2
abbrev Labels (x : Instc d) := Finset (Label x)

def decodeLabel (n : ℕ) : Label x := (vDec x.P n.unpair.1, ⟨n.unpair.2 % 2, by omega⟩)

/-- One graph-wide choice of shortest route. -/
def geodesic (u v : x.V) : List x.V :=
  ((Walks.pl x.P.GS u v).toList.find? fun A =>
    decide (((A.length - 1 : ℕ) : ℕ∞) = x.P.GS.edist u v)).getD []

/-- Compare the reduced walk with both backbone directions. The end
of an equal segment is determined by its length, so a target supplied
by vertex needs no absolute time coordinate. -/
def nonnatural (i : ℕ) (A : List x.V) (v : x.V) : Prop :=
  let bb := D6.vertex x w
  let y := A.getLast?.getD (bb i)
  let B := (SCShort.cancelJoin A (geodesic x y v)).2
  let n := B.length - 1
  v ≠ bb i ∧ A.IsChain x.P.GS.Adj ∧ A.Nodup ∧ A.head? = some (bb i) ∧
    2 ≤ A.length ∧ (1 ≤ i → A[1]? ≠ some (bb (i-1))) ∧
    (∃ l : ℕ, x.P.GS.edist y v = (l : ℕ∞) ∧
      (l : ℝ) ≤ L.block.deltaZ1 * ((A.length - 1 : ℕ) : ℝ)) ∧
    (n ≤ i → B ≠ SCShort.bbSeg bb i (i-n)) ∧
    (i+n ≤ x.t → B ≠ SCShort.bbSeg bb i (i+n))

structure Request (x : Instc d) where
  path : Word d x.t
  recd : IRec2 d
  inc : D4.Inc d
  idx : D6.Index d x.t

variable (a : Request x)

def tree : SlotD x.V d := slot x a.path a.idx a.inc.1.rho

def roots : Mask d :=
  SCShort.regRootsT0 L.block.Lblk L.block.bblk (T0D (tree x a))

def witness (z : Pos (d-1)) (v : x.V) : Prop :=
  let D := tree x a
  ∃ A, SCShort.armOf D.u (CompT11.layLab D.c) z = some A ∧
    nonnatural L x a.path a.inc.1.pos A v

def possible : Prop :=
  SCShort.hasAllPathWitness (T0D (tree x a)) x.t fun z o =>
    witness L x a z (D6.vertex x a.path o)

/-- A directional issuer exempts nobody, even for a link in the
stretch of an ordinary word. An ordinary issuer exempts both roles
of its own word. -/
def exempt : Finset ℕ :=
  if a.inc.2.nm.isSome then
    ((D4.rows a.recd).filterMap D5.emission).toFinset.image (D5.emEnc x a.path)
  else ∅

def decay : ℝ := L.beta / (4 * Real.log d)

def massAt (z : Pos (d-1)) (j : Label x) : ℝ :=
  if Nat.pair (vEnc j.1) j.2.val ∈ exempt x a then 0
  else SCShort.z1W d L.block.Blast (decay L) (T0D (tree x a)) {0} (fun _ => 1)
    (fun y _ => witness L x a y j.1) z

def stopped (B : Mask d) : Stops d :=
  SCShort.stoppedFn L.block.Lblk L.block.bblk (T0D (tree x a))
    (fun z => if z ∈ B then 1 else 0) (fun _ => 1)

/-- A stop changes the whole signed difference in an alternative.
No survival check of a later layout is made in the original term. -/
def change (B : Mask d) (v : ℂ) : ℂ :=
  let f := atDepth L p x a.path η a.recd a.inc.1 a.idx a.inc.1.rho
  f (some (stopped L x a B,v)) - f none

/-! ## Common Z12 trials and Fourier coordinates -/

def placements : List (List (Part d x.t)) := by
  classical
  exact ((finals L p x (permanents x.P w)).flatMap (split L p x)).filter
    (fun c => decide (compatible L p x w c))

def address (bits : D5.Bits) : ℕ :=
  let raw := D5.window L x a.path a.recd.base a.inc.1
  D5.rdEnc x a.path (D5.address x a.recd a.inc raw bits)

def lowBits (b : ℕ) (A neg : Mask d) : D5.Bits :=
  false :: (D5.tally b ++ D5.trie ∅ A neg (1 + a.inc.1.rho + 1) [])

def read (n : ℕ) : ℂ :=
  let X := (D6.hidden x L p).toV2
  let K := D6.Grid L p x
  if h : n ∈ X.Ard then
    SC.Z12.readProd K.BZ12 (Hid2.JA X) (Hid2.ℓA X) {⟨n,h⟩} (Hid2.trials K X η.1)
  else 0

/-- Inverse Cauchy transform of a private uniform. Different tests in
the same read use different indices. D5's trie pays at least one bit
per index, and coordinate zero is spare. -/
def frequency (n : ℕ) (neg : Mask d) (z : Pos (d-1)) : ℝ :=
  if hn : n ∈ (D6.hidden x L p).toV2.Ard then
    let k := neg.toList.idxOf z + 1
    if hk : k < horizon L p x + 1 then
      let t := D7.fourier L p x η ⟨n,hn⟩ ⟨k,hk⟩
      Real.tan (Real.pi * (t - 1/2))
    else 0
  else 0

/-- The compactly supported extension in SCShort.s4_fourier_tail_proof
and the Jacobian of the change of variables from the unit interval. -/
def density (ξ : ℝ) : ℂ :=
  let f : ℝ → ℂ := fun t =>
    ((Real.smoothTransition (t+1) * SCShort.thTail L.block.thDens t : ℝ) : ℂ)
  ((Real.pi * (1 + ξ^2) : ℝ) : ℂ) * FourierTransform.fourier f ξ

def lowPhase (n : ℕ) (neg : Mask d) (j : ℕ) : ℂ :=
  ∏ z ∈ neg, Complex.exp
    (2 * Real.pi * Complex.I * frequency L p x η n neg z * massAt L x a z (decodeLabel x j))

def highPhase (A : Labels x) (j : ℕ) : ℂ := if decodeLabel x j ∈ A then -1 else 1

/-- A table entry specifies phases only. Every read uses its own
coefficient and occurrence. Equal physical codes have the same local
cut, role exemptions, tested roots and frequency indices. -/
def entries : List (ℕ × (ℕ → ℂ)) :=
  let U := roots L x a
  let low := (List.range (H p x + 1)).flatMap fun b =>
    U.powerset.toList.flatMap fun A =>
      A.powerset.toList.map fun neg =>
        let n := address L x a (lowBits x a b A neg)
        (n, lowPhase L p x η a n neg)
  let high := (univ : Labels x).powerset.toList.map fun A =>
    (address L x a (D5.walsh x A), highPhase x A)
  low ++ high

/-- Build the emitter dictionary on all bare successes, independently
of which path is being evaluated. The window stored in the key determines
the natural-segment comparison in Z1. -/
def dictionary : List (ℕ × (ℕ → ℂ)) := by
  classical
  exact ((univ : Finset (Word d x.t)).filter fun u => (x.P.bareRun u).isSome).toList.flatMap
    fun u => (placements L p x u).flatten.flatMap fun I =>
      (D4.rows I.recd).flatMap fun q =>
        if q.1.term = .z4 then
          (D6.index x I.recd q).toList.flatMap fun i =>
            entries L p x η ⟨u,I.recd,q,i⟩
        else []

def phaseAt (b : D7.ReadAddr L p x) : ℕ → ℂ :=
  (((dictionary L p x η).find? fun e => e.1 == b.val).map Prod.snd).getD (fun _ => 1)

/-- The emission factor is present even in a static row. Its law
involves all possible reads, including the unread ones. -/
def emit (I : Part d x.t) : ℂ :=
  let X := (D6.hidden x L p).toV2
  let K := D6.Grid L p x
  let D := ((emissions x I).map (D5.emEnc x w)).toFinset
  SC.Z12.emitProd K.BZ12 (Hid2.JA X) (Hid2.ℓA X) (phaseAt L p x η) D (Hid2.trials K X η.1)

/-! ## The two parts of a change (shortening.md §4)

For a Boolean test table, the coefficient of the product of the tests
in A is its mixed difference over subsets of A. Thus tests not inspected
by a formula term cancel. For each surviving stop probability F expand
1 − (1 − F). Only the negative subset uses Fourier coordinates.
-/

def difference (A : Mask d) (b : ℕ) : ℂ :=
  ∑ B ∈ A.powerset,
    (-1 : ℂ) ^ (A.card - B.card) * taylorCoef b (change L p x η a B)

def testProduct (A : Mask d) (b : ℕ) : ℂ :=
  ∑ neg ∈ A.powerset,
    let n := address L x a (lowBits x a b A neg)
    (-1 : ℂ) ^ neg.card * read L p x η n *
      ∏ z ∈ neg, density L (frequency L p x η n neg z)

def low (v : ℂ) : ℂ :=
  ∑ b ∈ range (H p x + 1), v^b *
    ∑ A ∈ (roots L x a).powerset,
      difference L p x η a A b * testProduct L p x η a A b

/-- The remainder of each mask vanishes through order H separately,
before either Walsh inversion or the hidden integral. -/
def remainder (B : Mask d) (v : ℂ) : ℂ :=
  let f := change L p x η a B
  f v - ∑ b ∈ range (H p x + 1), taylorCoef b f * v^b

def stoppedProb (D : Labels x) (B : Mask d) : ℝ :=
  ∏ z ∈ roots L x a,
    let m := ∑ j ∈ D, massAt L x a z j
    if z ∈ B then SCShort.thCDF L.block.thDens m else SCShort.thTail L.block.thDens m

def response (D : Labels x) (v : ℂ) : ℂ :=
  ∑ B ∈ (roots L x a).powerset,
    (stoppedProb L x a D B : ℂ) * remainder L p x η a B v

/-- Fourier inversion on the finite Boolean cube of physical emissions.
The complete character is in the private alphabet only. -/
def high (v : ℂ) : ℂ :=
  let U : Labels x := univ
  ∑ A ∈ U.powerset,
    read L p x η (address L x a (D5.walsh x A)) *
      ((∑ D ∈ U.powerset, (-1 : ℂ) ^ (A ∩ D).card * response L p x η a D v) /
        (2 : ℂ) ^ U.card)

open Classical in
def deformation (v : ℂ) : ℂ :=
  let rp := D6.actual x a.path L (D6.observed x L p η.1).status
  if a.inc.1.rho = D6.cap x a.path L rp a.idx ∧ possible L x a then
    low L p x η a v + high L p x η a v
  else 0

def row (I : IRec2 d) (q : D4.Inc d) (v : ℂ) : ℂ :=
  match D6.index x I q with
  | none => 0
  | some i =>
    multiplier x w q *
      (if q.1.term = .z4 then deformation L p x η ⟨w,I,q,i⟩ v
       else before L p x w η I q.1 i)

/-- The cover, emission and replay factors occur once per interval.
The numerical schedule and the independent exclusion sign enter in D9. -/
def scalar (Q : Quadrature d m) (ρ : Fin x.t → Fin m) (I : Part d x.t) (v : ℂ) : ℂ :=
  replayFactor L p x w η Q ρ I * coverFactor L p x w η I * emit L p x w η I *
    ((D4.rows I.recd).map fun q => row L p x w η I.recd q v).prod

/-! ## Analytic grades, prior to clipping -/

def uGrade (c : List (Part d t)) : A3 := (c.map Part.intrinsic).sum
def zGrade (c : List (Part d t)) : ℕ := (c.map Part.cost).sum

def uCap : ℕ :=
  max (ConcreteA.cpolyDegA d x.t p.R) (D5.preGridMax L p x fun _ c =>
    let δ := uGrade c
    δ.1 + δ.2.1 + δ.2.2)

def zCap : ℕ := D5.preGridMax L p x fun _ => zGrade

end D8

variable (Q : Quadrature d m) (L : Plan d) (p : Par) (x : Instc d)

/-- The analytic interval, with auxiliary variable set to one. -/
def full : Word d x.t → (Fin x.t → Fin m) → Ω L p x → Part d x.t → U3 → ℂ → ℂ → ℂ :=
  fun w ρ η I u z v => mon I.intrinsic u * z^I.cost * D8.scalar L p x w η Q ρ I v

/-- All six degrees are present until the auxiliary specialization.
Truncate only the nonnegative original, cost and Taylor grades. -/
def jet : Word d x.t → (Fin x.t → Fin m) → Ω L p x → Part d x.t → RPol :=
  fun w ρ η I =>
    let δ := I.intrinsic
    if δ.1 + δ.2.1 + δ.2.2 ≤ H p x ∧ I.cost ≤ H p x then
      ∑ b ∈ range (H p x + 1),
        MvPolynomial.C (taylorCoef b (D8.scalar L p x w η Q ρ I)) *
          RD12L.d7Mono δ I.cost b I.aux
    else 0

/-- Keep occurrence multiplicities in both lists. -/
def shadow : Word d x.t → (Fin x.t → Fin m) → Ω L p x → U3 → ℂ → ℂ → ℂ :=
  fun w ρ η u z v =>
    ((D8.placements L p x w).map fun c =>
      (c.map fun I => full Q L p x w ρ η I u z v).prod).sum

def localVal : Word d x.t → (Fin x.t → Fin m) → Ω L p x → Part d x.t → ℂ → ℂ :=
  fun w ρ η => D8.scalar L p x w η Q ρ

/-- Uncut coefficient of a fixed original and cost grade. The common
exterior factor is applied just once, outside the hidden integral. -/
def phi : Word d x.t → (Fin x.t → Fin m) → A3 → ℕ → ℂ → ℂ :=
  fun w ρ δ k =>
    if (x.P.bareRun w).isSome ∧ δ ∈ boxU (D8.uCap L p x) ∧ k ≤ D8.zCap L p x then
      fun v =>
        (SC.KID.extFull x.P x.Dr p.rb p.bexp x.n x.T x.t w : ℂ) *
          ∫ η, ((D8.placements L p x w).map fun c =>
            if D8.uGrade c = δ ∧ D8.zGrade c = k then
              (c.map fun I => localVal Q L p x w ρ η I v).prod
            else 0).sum ∂μ L p x
    else 0

def du : ℕ := D8.uCap L p x

def dz : ℕ := D8.zCap L p x

/-- D0 reserves a factor of two around the closed interpolation tube. -/
def dom : Set ℂ := Metric.thickening L.K.rv (InterpLog.tube L.K.rv)

end CritFPTAS.CA1V2J
end
