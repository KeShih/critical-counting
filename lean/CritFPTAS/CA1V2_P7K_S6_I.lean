import CritFPTAS.CA1V2_P7K_I
import CritFPTAS.CA1V2_P7_Blockers
import CritFPTAS.CA1V2_P7_alt_agy_Eval

/-!
# CA-1 v2, P7K, Step 6. Sub-interface: (K10) at fixed spins in seven pieces

`Step6` (CA1V2_P7K_I.lean) says `Kexp σ r js = slotTest`. This module defines the
intermediate levels of the chain and states the seven pieces as exact `Prop`s; the glue
`step6_of_pieces` is proved here (axioms standard). Plan and status: reports/P7K-S6-plan.md.
Source: projection.md:134–169 (K9)/(K10), :113–128 (K7)/(K8); shortening.md:43 (Z4 at v = 1);
placement.md:55,59 (B22 faces); levels.md:244, stops.md:32,51 (term menus).

Chain, at a live path `w`, residual final `r`, independent `σ`, joint slot image `js`:

    Kexp                                         (frozen)
      = Kmat                                     6a `MatrixTail`   (P7.matrix_integral)
      = Psi menuVal                              6b `MenuProduct`  (label-level menus)
      = Psi collapsedVal                         6c `CollapseTerms` + 6d `CollapseB22`
      = Psi z4Val                                6e `Z4One`        (agy z4_eval_at_one)
      = slotTest                                 6g `K10Assembly`, using 6f `K3K8Slot`

* `Kmat`: the matrix tail integrated (`Matrix.factor`, initial tail coordinates).
* `preL`: label-level pre-placements, i.e. `pre` with every row menu reduced to its labels
  (`D4.atSlot` without `D4.alternatives` and `D4.terms`); the forbidden-window clauses of
  `validPre` are moved into the rows (`P7.Stretch.window_clauses`), the other obstacle clauses
  stay (`obsRest`).
* `Psi φ`: the sum over groupings and label-level pre-placements of sign, matrix factor and
  the conditional expectation of the product of the row valuations `φ`.
* `menuVal`: the sum of `averagedRow` over the (B22) faces and term menu of a label, with the
  window indicator at the marks of the placement.
* `collapsedVal`: the menu value after `P7.recombine_terms` (6c) and
  `P7.recombine_alternatives` (6d), where their slot hypothesis holds.
* `z4Val`: the forecast and stop rows evaluated at `v = 1` by agy `z4_eval_at_one` (6e), on
  the support of the sample law.
* 6f `K3K8Slot`: the per-slot (K3)/(K4)/(K7)/(K8) identity in menu form (agy
  `slot_k3_k4_k7_k8`, `Bmat_nodeField_eq`), summing the label menus of `D4.outputs`.

Every piece is a `Prop`; nothing is assumed. No piece hides an assertion in a definition.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P7K.S6
open Finset MeasureTheory AH ReadoutAsm CA2 SC.Phi SC.Words
open AH.N.RD8S (slotL)

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

variable {d m : ℕ}

section Defs
variable (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)

/-! ### 6a: the matrix tail -/

/-- The sample with the initial tail (all matrix collision coordinates at the zero atom). -/
def embed0 (z : D6.Sample L p x) : Ω L p x := P7.embed L p x z (P7.Matrix.initial L p x)

/-- `condValue` with the matrix tail integrated (P7.lean:675, CA1V2_P7_Matrix.lean:188). -/
def condMat (σ : Finset x.V) (e : List (Part d x.t)) : ℂ :=
  (e.map (P7.cycleSign x)).prod * P7.Matrix.factor L p x (P7.matrixRows x e) *
    condE σ (fun z => P7.meanProduct L p x w e (embed0 L p x z))

/-- `Kexp` with `condMat` in place of `condValue`. -/
def Kmat (σ : Finset x.V) (r : Replay d x.t) (js : List (Option ℕ)) : ℂ :=
  ((D4.group L.block.g r r.work []).map fun bs =>
    ((pre L p x w (bs.map (D4.restrictTo L.block.g p.R r))).map fun e =>
      if slotsOf x e = js then condMat L p x w σ e else 0).sum).sum

/-! ### 6b: label-level menus (D4.atSlot, D4.sideMenu, D4.terminalRows, D4.stopped, D4.frames
before `D4.alternatives` and `D4.terms`) -/

/-- The labels of one slot: the forecast and all outputs (CA1V2_D4.lean:362). -/
def labelsAt (i : ℕ) (s : Fin d) : List RowD := D4.vacant i s .fore :: D4.outputs x w i s

def atSlotL (wd i : ℕ) (name : Option (TieName d)) (s : Fin d) : List (D4.Inc d) :=
  (labelsAt x w i s).map (D4.annotate wd name)

def sideMenuL (h : Replay d x.t) (u : WWord d) (role : Role) (a : Side d) : List (D4.Inc d) :=
  if hi : a.piv < x.t then
    let i : Fin x.t := ⟨a.piv, hi⟩
    let J := slotL (letterAt w i)
    let labs := if i ∈ h.src.centered then [a.lab] else List.finRange (d-1)
    let nm : TieName d := ⟨u.hist, u.s, role, false⟩
    labs.flatMap fun l => atSlotL x w u.s a.piv (some nm) (D2.sideSlot J l)
  else []

def terminalRowsL (h : Replay d x.t) (s : Fin d) : List (List (D4.Inc d)) := by
  classical
  exact match D4.terminal h with
  | .ob .. => [[]]
  | .wd u =>
    match u.st with
    | .CD i => (atSlotL x w i i none s).map fun r => [r]
    | .CP a => (sideMenuL x w h u .p a).map fun r => [r]
    | .CO a b =>
      (sideMenuL x w h u .oA a).flatMap fun r =>
        (sideMenuL x w h u .oB b).filterMap fun q =>
          if D4.pairOK x a b r.1 q.1 then some [r,q] else none
    | _ => []

/-- The label of a stopped link (CA1V2_D4.lean:349). -/
def stoppedL (ij : D4.Span) : List (D4.Inc d) :=
  if hi : ij.1 < x.t then
    [D4.annotate ij.1 none (D4.vacant ij.1 (slotL (letterAt w ⟨ij.1, hi⟩)) .stop)]
  else []

def stopMenusL (I : IRec d) : List (List (D4.Inc d)) :=
  (I.strPiv.zip (I.strPiv.tail ++ [I.tmark])).map (stoppedL x w)

def framesL (h : Replay d x.t) : List (D4.Frame d x.t) :=
  (D4.slots h).flatMap fun s =>
    let I := D4.skeleton p.R h s
    (D4.product (stopMenusL x w I)).flatMap fun front =>
      (terminalRowsL x w h s).map fun back => ⟨h, D4.project I (front ++ back)⟩

open Classical in
/-- `decoratePre` on the label-level frames. -/
def decorateL (hs : List (Replay d x.t)) : List (List (Part d x.t)) :=
  (D4.product (hs.map (framesL p x w))).flatMap fun fs =>
    let rs := fs.flatMap fun F => D4.rows F.recd
    (D4.product (fs.map (wirePre x rs))).filterMap fun wired =>
      let ms := D4.matrix wired
      if D4.cyclesOK ms then some (wired.map (D4.emit L x w ms)) else none

/-- The clauses of `D4.obstacles` other than the forbidden windows (CA1V2_D4.lean:780). -/
def obsRest (I : IRec2 d) : Prop :=
  if I.base.tkind = .wall then Adv.WallSlice4 L.block (permanents x.P w) I
  else Disjoint (I.base.pad L.block.toV1) (obsOf L.block.g (permanents x.P w))

open Classical in
/-- Label-level pre-placements of one grouping, each once. The forbidden windows of
`validPre` are tested row by row inside `menuVal`. -/
def preL (hs : List (Replay d x.t)) : List (List (Part d x.t)) :=
  (((decorateL L p x w hs).filter fun e => !e.isEmpty).filter fun e =>
    decide (∀ P ∈ e, obsRest L x w P.recd)).dedup

/-- The slot field of a row as an element of `Fin d`. -/
def slotFin (r : RowD) : Option (Fin d) :=
  r.slot.bind fun k => if h : k < d then some ⟨k, h⟩ else none

/-- Copy the matrix wiring of a label row onto one of its variants. -/
def wireLike (q v : D4.Inc d) : D4.Inc d :=
  ({v.1 with tgt := q.1.tgt}, {v.2 with out := q.2.out, rcv := q.2.rcv})

/-- The (B22) faces and the term menu of a label row, annotated and wired as the label. -/
def variants (I : IRec2 d) (q : D4.Inc d) : List (D4.Inc d) :=
  match slotFin q.1 with
  | none => []
  | some s =>
    let dir := q.2.nm.isNone
    let raws := if q.1.ch = .stop then D4.terms L x w s true (D5.stopGap I.base q.1.pos) q.1
      else (D4.alternatives x.t dir q.1).flatMap (D4.terms L x w s dir 0)
    raws.map fun v => wireLike q (D4.annotate q.2.wd q.2.nm v)

/-- The menu value of a label row: its faces and terms, with the forbidden window tested at
all marks of the placement (P7_Blockers.lean:450). -/
def menuVal (η : Ω L p x) (e : List (Part d x.t)) (a : P7.Entry d) : ℂ :=
  ((variants L x w a.1 a.2).map fun v =>
    if Disjoint (P7.Stretch.allMarks (permanents x.P w) e) v.1.forbWin then
      P7.averagedRow L p x w η (a.1, v) (P7.deliveries x w e) else 0).sum

/-- The label-level expansion with row valuation `φ`. -/
def Psi (φ : Ω L p x → List (Part d x.t) → P7.Entry d → ℂ) (σ : Finset x.V)
    (r : Replay d x.t) (js : List (Option ℕ)) : ℂ :=
  ((D4.group L.block.g r r.work []).map fun bs =>
    ((preL L p x w (bs.map (D4.restrictTo L.block.g p.R r))).map fun e =>
      if slotsOf x e = js then
        (e.map (P7.cycleSign x)).prod * P7.Matrix.factor L p x (P7.matrixRows x e) *
          condE σ (fun z => ∏ j : P7.Occ x e, φ (embed0 L p x z) e ((P7.ordered x e).get j))
      else 0).sum).sum

/-! ### 6c, 6d: collapsed rows -/

/-- The actual cap of a row index. -/
def capAt (η : Ω L p x) (i : D6.Index d x.t) : ℕ :=
  D6.cap x w L (D6.actual x w L (D6.observed x L p η.1).status) i

/-- The change row kept by `P7.recombine_terms`, annotated and wired as the label. -/
def changeInc (η : Ω L p x) (i : D6.Index d x.t) (q : D4.Inc d) : D4.Inc d :=
  let z : RowD := {q.1 with traj := legsEdgeCount q.1, term := .z4, rho := capAt L p x w η i}
  (z, {(D4.annotate q.2.wd q.2.nm z).2 with out := q.2.out, rcv := q.2.rcv})

/-- A directional short row: its menu has the (B22) faces. -/
def b22Row (q : D4.Inc d) : Prop := q.2.nm.isNone = true ∧ D4.short q.1 = true

/-- The slot hypothesis of `P7.recombine_terms` (P7_Rows.lean:417). -/
def recombinable (i : D6.Index d x.t) (q : D4.Inc d) : Prop :=
  ∃ s, slotFin q.1 = some s ∧ D6.physical x w i = some (q.1.pos, s)

open Classical in
/-- The menu value after the term (6c) and face (6d) recombinations. -/
def collapsedVal (η : Ω L p x) (e : List (Part d x.t)) (a : P7.Entry d) : ℂ :=
  match D6.index x a.1 a.2 with
  | none => 0
  | some i =>
    if recombinable x w i a.2 then
      D8.multiplier x w a.2 *
        if b22Row a.2 then
          let K := P7.gapProbe L p x w η a.1 i a.2.2.wd a.2.1 (P7.deliveries x w e) 1
          if D8.successor x w a.2.1 then
            SC.KID.kAtFirstMark a.2.1.pos (x.t - a.2.1.pos)
              (P7.Stretch.allMarks (permanents x.P w) e) (fun h => K (some h)) (K none)
          else K none
        else P7.lawProbe L p x η ⟨w, a.1, changeInc L p x w η i a.2, i⟩ (P7.deliveries x w e) 1
    else menuVal L p x w η e a

/-! ### 6e: forecast and stop rows at `v = 1` (CA1V2_P7_alt_agy_Z4.lean:520) -/

/-- The support conditions of `z4_eval_at_one` at a sample. -/
def onSupport (η : Ω L p x) : Prop :=
  η.1.1 ∈ indepSets x.P.G x.P.S ∧ η.1.2.1 ∈ indepSets x.P.G x.P.S ∧
    0 < Hid2.statusLaw (D6.Grid L p x).hProm (D6.hidden x L p).toV2.stDart
      (Hid2.cube (D6.Grid L p x) (D6.hidden x L p).toV2 η.1)
      (Hid2.status (D6.Grid L p x) (D6.hidden x L p).toV2 η.1) ∧
    0 < Hid2.redrawK (D7.PS x)
      (Hid2.act (D7.PS x) (D6.Grid L p x).hProm (Hid2.cube (D6.Grid L p x) (D6.hidden x L p).toV2 η.1))
      η.1.1 η.1.2.1

/-- The slot geometry hypotheses of `z4_eval_at_one` and `slot_k3_k4_k7_k8`. -/
def z4Geom (i : D6.Index d x.t) (j : ℕ) (s₀ : Fin d) (u₀ : x.V) (n : ℕ) : Prop :=
  x.P.GS.Adj (D6.vertex x w j) u₀ ∧
    (D6.previous x w j = none → D6.vertex x w j = x.P.root) ∧
    (∀ v', D6.previous x w j = some v' → x.P.G.Adj v' (D6.vertex x w j)) ∧
    (D6.weight x w i (some (j, s₀)) ≠ 1 → 1 ≤ n)

/-- The (K3)/(K4) forecast value of a slot at status `pm` (agy `slot_k3_k4_k7_k8`, `foreVal`). -/
def foreF (σ : Finset x.V) (i : D6.Index d x.t) (j : ℕ) (s₀ : Fin d) (u₀ : x.V) (n : ℕ)
    (sdef : D8.Deform d) (pm : D8.Dart x → Bool) : ℂ :=
  let K := D6.Grid L p x
  let D := D8.slot x w i n
  let pins := D8.terminals x K D sdef
  let act := SC.Proj.actT K.bblk (D8.T0D D) (P7.altAgy.deformStops sdef)
    (D8.marks x D (pins ∪ D8.terminals x K D none) pm)
  if D6.weight x w i (some (j, s₀)) = 1 then
    ((SC.Words.yInc d (spinV σ (D6.vertex x w j)) (spinV σ u₀) : ℝ) : ℂ)
  else (((1 - spinV σ (D6.vertex x w j)) *
    (SCStops.pD d - SC.Proj.tv act (D8.sigTD D σ) []) : ℝ) : ℂ)

/-- The (K4) stopped scalar of a slot at status `pm` (agy `slot_k3_k4_k7_k8`, `stopVal`). -/
def stopF (σ : Finset x.V) (i : D6.Index d x.t) (j : ℕ) (s₀ : Fin d) (n : ℕ)
    (sdef : D8.Deform d) (g : Option ℕ) (pm : D8.Dart x → Bool) : ℂ :=
  let K := D6.Grid L p x
  let D := D8.slot x w i n
  let sp := P7.altAgy.deformStops sdef
  let pins := D8.terminals x K D sdef
  let act := SC.Proj.actT K.bblk (D8.T0D D) sp (D8.marks x D (pins ∪ D8.terminals x K D none) pm)
  match g with
  | none => 0
  | some g0 =>
    if D6.weight x w i (some (j, s₀)) = 1 then 0
    else (SC.Proj.k4U K.Lblk K.bblk K.Bbuf K.omegaK4 g0 (D8.T0D D) D.J (fun q => sp q = true)
      act (SC.Proj.isRegOf K.Lblk K.bblk (D8.T0D D) sp) (decide (D.u ∈ σ)) (D8.sigTD D σ) : ℂ)

open Classical in
/-- The collapsed value with the forecast and stop rows evaluated at `v = 1` on the support. -/
def z4Val (η : Ω L p x) (e : List (Part d x.t)) (a : P7.Entry d) : ℂ :=
  match D6.index x a.1 a.2 with
  | none => 0
  | some i =>
    match D6.physical x w i with
    | none => collapsedVal L p x w η e a
    | some (j, s₀) =>
      match D4.slotRoot x w j s₀ with
      | none => collapsedVal L p x w η e a
      | some u₀ =>
        if recombinable x w i a.2 ∧ ¬ b22Row a.2 ∧ (a.2.1.ch = .fore ∨ a.2.1.ch = .stop) ∧
            onSupport L p x η ∧ z4Geom x w i j s₀ u₀ (capAt L p x w η i) then
          let areq : D8.Request x := ⟨w, a.1, changeInc L p x w η i a.2, i⟩
          let dB := fun B => if D8.possible L x areq then some (D8.stopped L x areq B, (1 : ℂ))
            else none
          let pm := D8.status L p x w η i
          D8.multiplier x w a.2 * ∑ B ∈ (D8.roots L x areq).powerset,
            (D8.stoppedProb L x areq (P7.deliveries x w e) B : ℂ) *
              (if a.2.1.ch = .fore then
                foreF L p x w η.1.1 i j s₀ u₀ (capAt L p x w η i) (dB B) pm
               else stopF L p x w η.1.1 i j s₀ (capAt L p x w η i) (dB B)
                (some (D5.stopGap a.1.base a.2.1.pos)) pm)
        else collapsedVal L p x w η e a

/-! ### 6f: the slot identity in menu form -/

/-- The output value of a label at a slot, deformation and gap, at status `pm`
(`P7.atGap` with the status free, P7_Rows.lean:479). -/
def outZ (η : Ω L p x) (i : D6.Index d x.t) (n : ℕ) (sdef : D8.Deform d) (g : Option ℕ)
    (r : RowD) (pm : D8.Dart x → Bool) : ℂ :=
  let K := D6.Grid L p x
  let D := D8.slot x w i n
  let pins := D8.terminals x K D sdef
  ∑ z ∈ SC.Proj.nodes (D8.layout x K D sdef),
    if D8.arm x D z = some (D4.mainLeg r) then
      D8.output L p x η r D pins z pm (D8.heat x K D sdef pins η.1.1 g z)
    else 0

end Defs

section Pieces
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)

/-- **6a `MatrixTail`.** On every valid pre-placement of a residual history the matrix tail
integrates to `Matrix.factor` (P7.matrix_integral, P7.lean:675). -/
def MatrixTail : Prop :=
  OK (L₀).K ε p x → ∀ w : Word d x.t, x.P.live w → ∀ r ∈ P7.residual L₀ p x w,
    ∀ bs ∈ D4.group (L₀).block.g r r.work [],
      ∀ e ∈ pre L₀ p x w (bs.map (D4.restrictTo (L₀).block.g p.R r)), ∀ σ : Finset x.V,
        condValue L₀ p x w σ e = condMat L₀ p x w σ e

/-- **6b `MenuProduct`.** The valid pre-placements of all groupings are the label-level
pre-placements times one face and term per row, the windows tested row by row. -/
def MenuProduct : Prop :=
  OK (L₀).K ε p x → ∀ w : Word d x.t, x.P.live w → ∀ r ∈ P7.residual L₀ p x w,
    ∀ σ ∈ indepSets x.P.G x.P.S, ∀ js ∈ P7.images x w r.src (words r.work),
      Kmat L₀ p x w σ r js = Psi L₀ p x w (menuVal L₀ p x w) σ r js

/-- **6c `CollapseTerms`.** Rows without (B22) faces: the term menu sums to the probe at the
actual cap (`P7.recombine_terms`, P7_Rows.lean:417). -/
def CollapseTerms : Prop :=
  OK (L₀).K ε p x → ∀ w : Word d x.t, x.P.live w → ∀ r ∈ P7.residual L₀ p x w,
    ∀ bs ∈ D4.group (L₀).block.g r r.work [],
      ∀ e ∈ preL L₀ p x w (bs.map (D4.restrictTo (L₀).block.g p.R r)),
        ∀ a ∈ P7.ordered x e, ¬ b22Row a.2 → ∀ η : Ω L₀ p x,
          menuVal L₀ p x w η e a = collapsedVal L₀ p x w η e a

/-- **6d `CollapseB22`.** Directional short rows: the valid (B22) faces and terms sum to
`K(g)` at the first mark (`P7.recombine_alternatives`, P7_Rows.lean:552). -/
def CollapseB22 : Prop :=
  OK (L₀).K ε p x → ∀ w : Word d x.t, x.P.live w → ∀ r ∈ P7.residual L₀ p x w,
    ∀ bs ∈ D4.group (L₀).block.g r r.work [],
      ∀ e ∈ preL L₀ p x w (bs.map (D4.restrictTo (L₀).block.g p.R r)),
        ∀ a ∈ P7.ordered x e, b22Row a.2 → ∀ η : Ω L₀ p x,
          menuVal L₀ p x w η e a = collapsedVal L₀ p x w η e a

/-- **6e `Z4One`.** Forecast and stop rows at `v = 1` on the support: (Z4) collapses to
(K3)/(K4) (agy `z4_eval_at_one`, CA1V2_P7_alt_agy_Z4.lean:520). -/
def Z4One : Prop :=
  OK (L₀).K ε p x → ∀ w : Word d x.t, x.P.live w → ∀ r ∈ P7.residual L₀ p x w,
    ∀ bs ∈ D4.group (L₀).block.g r r.work [],
      ∀ e ∈ preL L₀ p x w (bs.map (D4.restrictTo (L₀).block.g p.R r)),
        ∀ a ∈ P7.ordered x e, ∀ η : Ω L₀ p x,
          collapsedVal L₀ p x w η e a = z4Val L₀ p x w η e a

/-- **6f `K3K8Slot`.** Per slot, the status averages of the forecast, physical and auxiliary
labels of `D4.outputs` give (K3)/(K4)/(K7)/(K8) with `B = −∂V` (agy `slot_k3_k4_k7_k8`,
CA1V2_P7_alt_agy_Eval.lean:502), and the matrix labels give the off-diagonal entries
(agy `Bmat_nodeField_eq`, :340). -/
def K3K8Slot : Prop :=
  OK (L₀).K ε p x → ∀ w : Word d x.t, x.P.live w →
    ∀ (i : D6.Index d x.t) (j : ℕ) (s₀ : Fin d) (u₀ : x.V) (n : ℕ),
      D6.physical x w i = some (j, s₀) → D4.slotRoot x w j s₀ = some u₀ →
      z4Geom x w i j s₀ u₀ n →
      ∀ η : Ω L₀ p x, η.1.1 ∈ indepSets x.P.G x.P.S →
      ∀ sdef : D8.Deform d, (∀ sp v, sdef = some (sp, v) → v = 1 ∧
          SCShort.StopRootsOK (D6.Grid L₀ p x).Lblk (D6.Grid L₀ p x).bblk
            (D8.T0D (D8.slot x w i n)) sp) →
      ∀ g : Option ℕ,
        let u := D8.cube L₀ p x η
        let ρ := D8.phase L₀ p x η
        let π : D8.Dart x → ℝ := fun q => (D6.Grid L₀ p x).hProm (u q)
        let F := P7.altAgy.slotField L₀ p x (D8.slot x w i n) sdef η.1.1 g
        (SCCube.statusAvg π (foreF L₀ p x w η.1.1 i j s₀ u₀ n sdef) +
            (((D4.outputs x w j s₀).filter fun lab => lab.ch ≠ .mat).map fun lab =>
              SCCube.statusAvg π (outZ L₀ p x w η i n sdef g lab)).sum =
          ((SC.Words.yInc d (spinV η.1.1 (D6.vertex x w j)) (spinV η.1.1 u₀) : ℝ) : ℂ) -
            SCCube.statusAvg π (stopF L₀ p x w η.1.1 i j s₀ n sdef g) +
            ∑ q : D8.Dart x, ρ q * SCCube.Bmat (fun _ : Unit => F) () q q u) ∧
        ∀ q e : D8.Dart x, q ≠ e →
          (((D4.outputs x w j s₀).filter fun lab =>
              lab.ch = .mat ∧ lab.matIO = some (D4.dart q, D4.dart e)).map fun lab =>
            SCCube.statusAvg π (outZ L₀ p x w η i n sdef g lab)).sum =
          ρ q * D8.matrixW L₀ p x η q * SCCube.Bmat (fun _ : Unit => F) () q e u

/-- **6g `K10Assembly`.** From the slot identities, the label-level expansion at `v = 1` is the
unsplit slot test: groupings (D-word roles), the (K9) slot combination, the matrix matchings
with their cycle signs, the status, phase and cube averages (`SCCube.k10`). -/
def K10Assembly : Prop :=
  K3K8Slot hd Q ε h p x → OK (L₀).K ε p x → ∀ w : Word d x.t, x.P.live w →
    ∀ r ∈ P7.residual L₀ p x w, ∀ σ ∈ indepSets x.P.G x.P.S,
      ∀ js ∈ P7.images x w r.src (words r.work),
        Psi L₀ p x w (z4Val L₀ p x w) σ r js = (P7.slotTest x w r.src σ (words r.work) js : ℂ)

end Pieces

section Glue
variable (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)

/-- `Psi` only reads its valuation on the rows of the label-level pre-placements. -/
theorem psi_congr (φ ψ : Ω L p x → List (Part d x.t) → P7.Entry d → ℂ)
    (σ : Finset x.V) (r : Replay d x.t) (js : List (Option ℕ))
    (hφ : ∀ bs ∈ D4.group L.block.g r r.work [],
      ∀ e ∈ preL L p x w (bs.map (D4.restrictTo L.block.g p.R r)),
        ∀ a ∈ P7.ordered x e, ∀ η : Ω L p x, φ η e a = ψ η e a) :
    Psi L p x w φ σ r js = Psi L p x w ψ σ r js := by
  unfold Psi
  refine congrArg List.sum (List.map_congr_left fun bs hbs => ?_)
  refine congrArg List.sum (List.map_congr_left fun e he => ?_)
  split_ifs
  · congr 2
    funext z
    exact Finset.prod_congr rfl fun j _ =>
      hφ bs hbs e he _ (List.get_mem (P7.ordered x e) j) _
  · rfl

/-- `Kexp = Kmat` from the pre-placement identity. -/
theorem kexp_eq_kmat (σ : Finset x.V) (r : Replay d x.t) (js : List (Option ℕ))
    (h : ∀ bs ∈ D4.group L.block.g r r.work [],
      ∀ e ∈ pre L p x w (bs.map (D4.restrictTo L.block.g p.R r)),
        condValue L p x w σ e = condMat L p x w σ e) :
    Kexp L p x w σ r js = Kmat L p x w σ r js := by
  unfold Kexp Kmat
  refine congrArg List.sum (List.map_congr_left fun bs hbs => ?_)
  refine congrArg List.sum (List.map_congr_left fun e he => ?_)
  rw [h bs hbs e he]

variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
local notation "L₀" => (plan hd Q ε h)

/-- **The seven pieces give Step 6.** -/
theorem step6_of_pieces (h6a : MatrixTail hd Q ε h p x) (h6b : MenuProduct hd Q ε h p x)
    (h6c : CollapseTerms hd Q ε h p x) (h6d : CollapseB22 hd Q ε h p x)
    (h6e : Z4One hd Q ε h p x) (h6f : K3K8Slot hd Q ε h p x)
    (h6g : K10Assembly hd Q ε h p x) : Step6 hd Q ε h p x := by
  intro hx w hw r hr σ hσ js hjs
  rw [kexp_eq_kmat L₀ p x w σ r js fun bs hbs e he => h6a hx w hw r hr bs hbs e he σ,
    h6b hx w hw r hr σ hσ js hjs]
  have hcol : Psi L₀ p x w (menuVal L₀ p x w) σ r js =
      Psi L₀ p x w (collapsedVal L₀ p x w) σ r js := by
    refine psi_congr L₀ p x w _ _ σ r js fun bs hbs e he a ha η => ?_
    by_cases hb : b22Row a.2
    · exact h6d hx w hw r hr bs hbs e he a ha hb η
    · exact h6c hx w hw r hr bs hbs e he a ha hb η
  have hz4 : Psi L₀ p x w (collapsedVal L₀ p x w) σ r js =
      Psi L₀ p x w (z4Val L₀ p x w) σ r js :=
    psi_congr L₀ p x w _ _ σ r js fun bs hbs e he a ha η =>
      h6e hx w hw r hr bs hbs e he a ha η
  rw [hcol, hz4]
  exact h6g h6f hx w hw r hr σ hσ js hjs

end Glue

end CritFPTAS.CA1V2J.P7K.S6
end
