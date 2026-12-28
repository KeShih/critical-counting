import CritFPTAS.CA1V2_P7K_S6_I
import CritFPTAS.KIDN_cube_law_eq_unitCube

/-!
# CA-1 v2, P7K, Step 6, piece 6g (`K10Assembly`). Second-level sub-interface 6g1–6g6

`K10Assembly` (CA1V2_P7K_S6_I.lean) says `Psi z4Val σ r js = slotTest`. This module defines the
intermediate levels and states six exact `Prop`s; `k10Assembly_of_pieces` is proved here.
Plan and status: reports/P7K-S6g-plan.md. Source: projection.md:134–169 ((K9), (K10)),
projection.md:113–128 ((K7), (K8)), cover.md:11 (groupings), words.md:9–13 ((W1), D words).

Chain, at a live path `w`, residual final `r`, independent `σ`, joint slot image `js`:

    Psi z4Val σ r js
      = ∫ u ∫ φ, PsiS σ r js u φ                      6g1 `Disint`
    PsiS σ r js u φ                                   (u in the unit cube)
      = Σ_bs GroupChoiceF bs                          6g2 `GroupExpansion` (one grouping)
      = ChoiceSumF                                    6g4 `Roles` (D-word roles telescope)
      = ChoiceSum                                     6g5 `Protection` (O-word exclusions vanish)
    ∫ u ∫ φ, ChoiceSum = slotTest                     6g6 `DetCube`, with the fields of
                                                      6g3 `IncValues` (from 6f `K3K8Slot`)

* `etaOf σ pm u φ`: the sample with spin and redraw `σ`, status table `pm ∘ stDart`, cube `u`,
  phases `φ` (initial tail). `rowAvg`: the status average of a row of `z4Val` at `etaOf`.
* `PsiS`: `Psi z4Val` with the conditional expectation replaced by the status averages, pointwise
  in the cube and the phases (projection.md:139: "The averages E_S over terminal statuses condition
  on the cube").
* Incidences `Inc r` (projection.md:134: "one row per incidence of O,P in (W2) and one row per D"):
  the side leaves (`sideIncs`, in the order of `leaves`) and the D words (`dirIncs`, in the order
  of `forwardList`). Options (`optList`): for a side incidence the labels of `sideMenuL` at the slot
  fixed by `js`; for a D word the labels of `atSlotL` at all `d` slots and its stopped link
  `stoppedL` (the stretch role). Option values (`optVal`): status averages of `z4V`, the row value
  of `z4Val` with the delivery set `D0`, the successor gap `gapOf` and the canonical record `recOf`
  (the only record data read by a row: terminal record, emissions, stretch link).
* `choiceSumP`: sum over matrix row sets `J`, permutations `π` of `J` (sign, factor `2^{-|J|}`) and
  option choices `c` whose matrix outputs are distinct and whose inputs are the outputs `out ∘ c ∘ π`.
  `ChoiceSum` has no further condition; `ChoiceSumF` keeps the formal O-word exclusions (`pairOK`
  of `terminalRowsL`, no matrix match inside one word, the `matchInput` guard); `GroupChoiceF bs`
  adds the roles of the D words in the grouping `bs`.

Every piece is a `Prop`; nothing is assumed. No piece hides an assertion in a definition.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P7K.S6.G
open Finset MeasureTheory AH ReadoutAsm CA2 SC.Phi SC.Words
open AH.N.RD8S (slotL)

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

variable {d m : ℕ}

/-! ## 1. The abstract choice expansion -/

section Abstract
variable {ι Q : Type} [Fintype ι] [DecidableEq ι] [DecidableEq Q]
  (n : ι → ℕ) (isMat : ∀ k, Fin (n k) → Bool) (out inp : ∀ k, Fin (n k) → Q)
  (f : ∀ k, Fin (n k) → ℂ)

/-- Admissible choices for the matrix row set `J` and the receiver permutation `π`: exactly the
incidences of `J` choose matrix options, their outputs are distinct, and the input of each is the
output of its receiver. -/
def Adm (J : Finset ι) (π : Equiv.Perm J) (c : ∀ k, Fin (n k)) : Prop :=
  (∀ k, k ∈ J ↔ isMat k (c k) = true) ∧
  (∀ k₁ ∈ J, ∀ k₂ ∈ J, out k₁ (c k₁) = out k₂ (c k₂) → k₁ = k₂) ∧
  ∀ k (hk : k ∈ J), inp k (c k) = out (π ⟨k, hk⟩).1 (c (π ⟨k, hk⟩).1)

open Classical in
/-- The choice expansion with a side condition `P` on the choices and a forbidden receiver
relation `R`. -/
def choiceSumP (P : (∀ k, Fin (n k)) → Prop) (R : ι → ι → Prop) : ℂ :=
  ∑ J : Finset ι, ∑ π : Equiv.Perm J,
    (((Equiv.Perm.sign π : ℤ) : ℂ) * ((2 : ℂ) ^ J.card)⁻¹) *
      ∑ c : (∀ k, Fin (n k)),
        if Adm n isMat out inp J π c ∧ P c ∧ ∀ k (hk : k ∈ J), ¬ R k (π ⟨k, hk⟩).1 then
          ∏ k, f k (c k)
        else 0

/-- The full choice expansion. -/
def choiceSum : ℂ := choiceSumP n isMat out inp f (fun _ => True) (fun _ _ => False)

/-- The sum of the scalar options of an incidence. -/
def scalSum (k : ι) : ℂ := ∑ o ∈ univ.filter (fun o => isMat k o = false), f k o

/-- The sum of the matrix options of an incidence with output `q` and input `e`. -/
def matSum (k : ι) (q e : Q) : ℂ :=
  ∑ o ∈ univ.filter (fun o => isMat k o = true ∧ out k o = q ∧ inp k o = e), f k o

end Abstract

/-! ## 2. Status averages at fixed cube and phases (6g1) -/

section Concrete
variable (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)

/-- The sample with spin and redraw `σ`, status table `pm ∘ stDart`, cube `u`, phases `φ`, the
initial tail and default trials and thresholds. -/
def etaOf (σ : Finset x.V) (pm : D8.Dart x → Bool) (u φ : D8.Dart x → ℝ) : Ω L p x :=
  embed0 L p x (σ, σ, fun k => pm ((D6.hidden x L p).toV2.stDart k), fun _ => (false, 0),
    (u, φ, fun _ => 0))

/-- The status average of a row of `z4Val` at fixed cube and phases. -/
def rowAvg (σ : Finset x.V) (u φ : D8.Dart x → ℝ) (e : List (Part d x.t)) (a : P7.Entry d) : ℂ :=
  SCCube.statusAvg (fun q : D8.Dart x => (D6.Grid L p x).hProm (u q))
    (fun pm => z4Val L p x w (etaOf L p x σ pm u φ) e a)

/-- `Psi z4Val` with the conditional expectation replaced by the product of the row status
averages, at fixed cube and phases. -/
def PsiS (σ : Finset x.V) (r : Replay d x.t) (js : List (Option ℕ)) (u φ : D8.Dart x → ℝ) : ℂ :=
  ((D4.group L.block.g r r.work []).map fun bs =>
    ((preL L p x w (bs.map (D4.restrictTo L.block.g p.R r))).map fun e =>
      if slotsOf x e = js then
        (e.map (P7.cycleSign x)).prod * P7.Matrix.factor L p x (P7.matrixRows x e) *
          ∏ j : P7.Occ x e, rowAvg L p x w σ u φ e ((P7.ordered x e).get j)
      else 0).sum).sum

/-! ## 3. The canonical row valuation (`z4Val` with explicit deliveries and successor gap) -/

open Classical in
/-- `collapsedVal` with the delivery set `D` and, for directional short rows at the successor, the
gap `gap` in place of the first mark of the placement; a row without physical label is `0`. -/
def collapsedV (D : D8.Labels x) (gap : Option ℕ) (η : Ω L p x) (a : P7.Entry d) : ℂ :=
  match D6.index x a.1 a.2 with
  | none => 0
  | some i =>
    if recombinable x w i a.2 then
      D8.multiplier x w a.2 *
        if b22Row a.2 then
          P7.gapProbe L p x w η a.1 i a.2.2.wd a.2.1 D 1
            (if D8.successor x w a.2.1 then gap else none)
        else P7.lawProbe L p x η ⟨w, a.1, changeInc L p x w η i a.2, i⟩ D 1
    else 0

open Classical in
/-- `z4Val` with the delivery set `D` and the successor gap `gap` (see `collapsedV`). -/
def z4V (D : D8.Labels x) (gap : Option ℕ) (η : Ω L p x) (a : P7.Entry d) : ℂ :=
  match D6.index x a.1 a.2 with
  | none => 0
  | some i =>
    match D6.physical x w i with
    | none => collapsedV L p x w D gap η a
    | some (j, s₀) =>
      match D4.slotRoot x w j s₀ with
      | none => collapsedV L p x w D gap η a
      | some u₀ =>
        if recombinable x w i a.2 ∧ ¬ b22Row a.2 ∧ (a.2.1.ch = .fore ∨ a.2.1.ch = .stop) ∧
            onSupport L p x η ∧ z4Geom x w i j s₀ u₀ (capAt L p x w η i) then
          let areq : D8.Request x := ⟨w, a.1, changeInc L p x w η i a.2, i⟩
          let dB := fun B => if D8.possible L x areq then some (D8.stopped L x areq B, (1 : ℂ))
            else none
          let pm := D8.status L p x w η i
          D8.multiplier x w a.2 * ∑ B ∈ (D8.roots L x areq).powerset,
            (D8.stoppedProb L x areq D B : ℂ) *
              (if a.2.1.ch = .fore then
                foreF L p x w η.1.1 i j s₀ u₀ (capAt L p x w η i) (dB B) pm
               else stopF L p x w η.1.1 i j s₀ (capAt L p x w η i) (dB B)
                (some (D5.stopGap a.1.base a.2.1.pos)) pm)
        else collapsedV L p x w D gap η a

/-! ## 4. Incidences, options and canonical records -/

/-- The side incidences of a word list, in the order of `P7.leaves`. -/
def sideIncs (ws : List (WWord d)) : List (WWord d × Role × Side d) :=
  ws.flatMap fun v =>
    match v.st with
    | .CO a b => [(v, .oA, a), (v, .oB, b)]
    | .CP a => [(v, .p, a)]
    | _ => []

/-- The D words of a word list, in the order of `P7.forwardList`. -/
def dirIncs (ws : List (WWord d)) : List (WWord d) := ws.filter fun v => v.st.cdPiv.isSome

/-- The issuing pivot of a D word. -/
def pivOf (v : WWord d) : ℕ := v.st.cdPiv.getD 0

/-- The incidences of a residual history. -/
abbrev Inc {t : ℕ} (r : Replay d t) :=
  Fin (sideIncs (words r.work)).length ⊕ Fin (dirIncs (words r.work)).length

/-- A record carrying the terminal record `term`, the stretch pivots, the terminal mark and the rows
`rs` (the data a row valuation reads from its record: `D6.index`, `D5.stopGap`, `D8.exempt`). -/
def canonRec (s0 : Fin d) (term : SC.Phi.Rec d) (piv : List ℕ) (mk : ℕ)
    (rs : List (D4.Inc d)) : IRec2 d :=
  ⟨{ str := [], strPiv := piv, term := term, tkind := .wall, tmark := mk, tslot := s0,
      rows := rs.map Prod.fst, dec := 0, udeg := (0, 0, 0), aux := 0, sgn := false },
    rs.map Prod.snd⟩

/-- The named rows of an O or P word (their emissions are those of every terminal frame). -/
def namedRows (s0 : Fin d) (v : WWord d) : List (D4.Inc d) :=
  match v.st with
  | .CO a b => [D4.annotate v.s (some ⟨v.hist, v.s, .oA, false⟩) (D4.vacant a.piv s0 .fore),
      D4.annotate v.s (some ⟨v.hist, v.s, .oB, false⟩) (D4.vacant b.piv s0 .fore)]
  | .CP a => [D4.annotate v.s (some ⟨v.hist, v.s, .p, false⟩) (D4.vacant a.piv s0 .fore)]
  | _ => []

/-- The canonical record of an incidence. -/
def recOf (s0 : Fin d) (r : Replay d x.t) : Inc r → IRec2 d
  | .inl k =>
    let v := ((sideIncs (words r.work)).get k).1
    canonRec s0 v.toRec [] 0 (namedRows s0 v)
  | .inr k =>
    let v := (dirIncs (words r.work)).get k
    canonRec s0 v.toRec [pivOf v] (P7.Stretch.following r v) []

/-- The successor gap of a D word (`following − vm`, the gap at the first mark); none for sides. -/
def gapOf (r : Replay d x.t) : Inc r → Option ℕ
  | .inl _ => none
  | .inr k =>
    let v := (dirIncs (words r.work)).get k
    some (P7.Stretch.following r v - P7.Stretch.vm v)

/-- The delivery set of every placement of `r`: the decoded emissions of the named rows. -/
def D0 (r : Replay d x.t) : D8.Labels x :=
  (((sideIncs (words r.work)).map fun z =>
      D5.emEnc x w (z.2.2.piv, [if z.2.1 = .oB then 1 else 0])).toFinset).image (D8.decodeLabel x)

/-- The options of an incidence: side labels at the slot fixed by `js`; D labels at every slot and
the stopped link. -/
def optList (r : Replay d x.t) (js : List (Option ℕ)) : Inc r → List (D4.Inc d)
  | .inl k =>
    let z := (sideIncs (words r.work)).get k
    (sideMenuL x w r z.1 z.2.1 z.2.2).filter fun q => decide (q.1.slot = js.getD k none)
  | .inr k =>
    let v := (dirIncs (words r.work)).get k
    ((List.finRange d).flatMap fun s => atSlotL x w (pivOf v) (pivOf v) none s) ++
      stoppedL x w (pivOf v, P7.Stretch.following r v)

/-- The value of an option: the status average of `z4V` on the canonical record. -/
def optVal (s0 : Fin d) (σ : Finset x.V) (r : Replay d x.t) (u φ : D8.Dart x → ℝ)
    (k : Inc r) (q : D4.Inc d) : ℂ :=
  SCCube.statusAvg (fun e : D8.Dart x => (D6.Grid L p x).hProm (u e))
    (fun pm => z4V L p x w (D0 x w r) (gapOf x r k) (etaOf L p x σ pm u φ) (recOf x s0 r k, q))

/-- Matrix option, output dart, input dart. -/
def isMatRow (q : D4.Inc d) : Bool := decide (q.1.ch = .mat)
def outRow (q : D4.Inc d) : D8.Dart x := D4.undart x (q.1.matIO.getD (0, 0)).1
def inRow (q : D4.Inc d) : D8.Dart x := D4.undart x (q.1.matIO.getD (0, 0)).2

/-- The slot test factor of an incidence: `Y_{u,x}` of a side leaf at its slot, `M_i` of a D word
(words.md:10). -/
def Yinc (σ : Finset x.V) (r : Replay d x.t) (js : List (Option ℕ)) : Inc r → ℂ
  | .inl k => (P7.slotSpin x w σ ((sideIncs (words r.work)).get k).2.2 (js.getD k none) : ℂ)
  | .inr k => ((D3.physical x w r.src 1 σ).forward
      (pivOf ((dirIncs (words r.work)).get k), .M) : ℂ)

/-- The word code (`RowX.wd`) of an incidence. -/
def wdOf (r : Replay d x.t) : Inc r → ℕ
  | .inl k => ((sideIncs (words r.work)).get k).1.s
  | .inr k => pivOf ((dirIncs (words r.work)).get k)

/-- Two distinct incidences of one word (the `matchInput` guard). -/
def sameWd (r : Replay d x.t) (k k' : Inc r) : Prop := k ≠ k' ∧ wdOf x r k = wdOf x r k'

/-- The choices of option for every incidence. -/
abbrev Choice (r : Replay d x.t) (js : List (Option ℕ)) :=
  ∀ k : Inc r, Fin (optList x w r js k).length

/-- The chosen row of an incidence. -/
def rowAt {r : Replay d x.t} {js : List (Option ℕ)} (c : Choice x w r js) (k : Inc r) :
    D4.Inc d :=
  (optList x w r js k).get (c k)

/-- `D4.pairOK` on the two chosen rows of every O word (`terminalRowsL`). -/
def pairOKc {r : Replay d x.t} {js : List (Option ℕ)} (c : Choice x w r js) : Prop :=
  ∀ (k : Fin (sideIncs (words r.work)).length) (hk : k.val + 1 < (sideIncs (words r.work)).length),
    ((sideIncs (words r.work)).get k).2.1 = .oA →
      D4.pairOK x ((sideIncs (words r.work)).get k).2.2
        ((sideIncs (words r.work)).get ⟨k.val + 1, hk⟩).2.2
        (rowAt x w c (.inl k)).1 (rowAt x w c (.inl ⟨k.val + 1, hk⟩)).1

/-- The roles of the D words in a grouping: a D word chooses its link exactly when it lies in a
stretch of `bs`. -/
def roleOK {r : Replay d x.t} {js : List (Option ℕ)} (bs : List (D4.Block d))
    (c : Choice x w r js) : Prop :=
  ∀ k : Fin (dirIncs (words r.work)).length,
    (rowAt x w c (.inr k)).1.ch = .stop ↔ (dirIncs (words r.work)).get k ∈ bs.flatMap D4.Block.stretch

/-- The concrete choice expansion with side condition `P` and forbidden receivers `R`. -/
def ChoiceSumP (s0 : Fin d) (σ : Finset x.V) (r : Replay d x.t) (js : List (Option ℕ))
    (u φ : D8.Dart x → ℝ) (P : Choice x w r js → Prop) (R : Inc r → Inc r → Prop) : ℂ :=
  choiceSumP (fun k => (optList x w r js k).length)
    (fun k o => isMatRow ((optList x w r js k).get o))
    (fun k o => outRow x ((optList x w r js k).get o))
    (fun k o => inRow x ((optList x w r js k).get o))
    (fun k o => optVal L p x w s0 σ r u φ k ((optList x w r js k).get o)) P R

/-- The full choice expansion (projection.md:153–158). -/
def ChoiceSum (s0 : Fin d) (σ : Finset x.V) (r : Replay d x.t) (js : List (Option ℕ))
    (u φ : D8.Dart x → ℝ) : ℂ :=
  ChoiceSumP L p x w s0 σ r js u φ (fun _ => True) (fun _ _ => False)

/-- The choice expansion with the formal O-word exclusions. -/
def ChoiceSumF (s0 : Fin d) (σ : Finset x.V) (r : Replay d x.t) (js : List (Option ℕ))
    (u φ : D8.Dart x → ℝ) : ℂ :=
  ChoiceSumP L p x w s0 σ r js u φ (pairOKc x w) (sameWd x r)

/-- The choice expansion of one grouping. -/
def GroupChoiceF (s0 : Fin d) (σ : Finset x.V) (r : Replay d x.t) (js : List (Option ℕ))
    (u φ : D8.Dart x → ℝ) (bs : List (D4.Block d)) : ℂ :=
  ChoiceSumP L p x w s0 σ r js u φ (fun c => roleOK x w bs c ∧ pairOKc x w c) (sameWd x r)

/-- The scalar option sum of an incidence. -/
def scalC (s0 : Fin d) (σ : Finset x.V) (r : Replay d x.t) (js : List (Option ℕ))
    (u φ : D8.Dart x → ℝ) (k : Inc r) : ℂ :=
  scalSum (fun k => (optList x w r js k).length)
    (fun k o => isMatRow ((optList x w r js k).get o))
    (fun k o => optVal L p x w s0 σ r u φ k ((optList x w r js k).get o)) k

/-- The matrix option sum of an incidence with output `q` and input `e`. -/
def matC (s0 : Fin d) (σ : Finset x.V) (r : Replay d x.t) (js : List (Option ℕ))
    (u φ : D8.Dart x → ℝ) (k : Inc r) (q e : D8.Dart x) : ℂ :=
  matSum (fun k => (optList x w r js k).length)
    (fun k o => isMatRow ((optList x w r js k).get o))
    (fun k o => outRow x ((optList x w r js k).get o))
    (fun k o => inRow x ((optList x w r js k).get o))
    (fun k o => optVal L p x w s0 σ r u φ k ((optList x w r js k).get o)) k q e

end Concrete

/-! ## 5. The six pieces -/

section Pieces
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)
local notation "s₀" => (P7.slot0 hd)

/-- **6g1 `Disint`.** The conditional expectation of `Psi z4Val` is the cube and phase average of
the row status averages: support of `condE` (statusLaw, redrawK), no read of the redraw, trials or
thresholds by `z4Val` there, and independence of the status keys of different rows (agy
`statusLaw_prod_indep`, `statusAvg_slot_eq`, CA1V2_P7_alt_agy_Disint.lean:535,593). -/
def Disint : Prop :=
  OK (L₀).K ε p x → ∀ w : Word d x.t, x.P.live w → ∀ r ∈ P7.residual L₀ p x w,
    ∀ σ ∈ indepSets x.P.G x.P.S, ∀ js ∈ P7.images x w r.src (words r.work),
      Psi L₀ p x w (z4Val L₀ p x w) σ r js =
        ∫ u, ∫ φ, PsiS L₀ p x w σ r js u φ ∂Hid2.phaseLaw ∂Hid2.cubeLaw

/-- **6g2 `GroupExpansion`.** The label-level placements of one grouping, with signs, matrix factor
and row status averages, are the choices of the grouping: frames and wirings (`decorateL`,
`cyclesOK`, `cycleSign`, `Matrix.factor`), side slots fixed by `js`, the row values on their
canonical records (deliveries, first-mark gap, stretch links), the O pairs of `terminalRowsL`. -/
def GroupExpansion : Prop :=
  OK (L₀).K ε p x → ∀ w : Word d x.t, x.P.live w → ∀ r ∈ P7.residual L₀ p x w,
    ∀ σ ∈ indepSets x.P.G x.P.S, ∀ js ∈ P7.images x w r.src (words r.work),
      ∀ bs ∈ D4.group (L₀).block.g r r.work [],
        ∀ u ∈ SCCube.unitCube (D8.Dart x), ∀ φ : D8.Dart x → ℝ,
          ((preL L₀ p x w (bs.map (D4.restrictTo (L₀).block.g p.R r))).map fun e =>
            if slotsOf x e = js then
              (e.map (P7.cycleSign x)).prod * P7.Matrix.factor L₀ p x (P7.matrixRows x e) *
                ∏ j : P7.Occ x e, rowAvg L₀ p x w σ u φ e ((P7.ordered x e).get j)
            else 0).sum =
          GroupChoiceF L₀ p x w s₀ σ r js u φ bs

/-- **6g3 `IncValues`.** From the slot identities (6f), each incidence has a `C²` field vanishing
on the faces whose (K9) combination gives its option sums: the scalar options sum to
`Y + Σ_q ρ_q B(q,q)` (the stopped link of a D word cancels the successor's stopped scalar, agy
`dirM_eq_sum_yInc`), the matrix options with output `q` and input `e ≠ q` to `2 ρ_q B(q,e)`
(`matrixW = 2` at the initial tail). -/
def IncValues : Prop :=
  K3K8Slot hd Q ε h p x → OK (L₀).K ε p x → ∀ w : Word d x.t, x.P.live w →
    ∀ r ∈ P7.residual L₀ p x w, ∀ σ ∈ indepSets x.P.G x.P.S,
      ∀ js ∈ P7.images x w r.src (words r.work),
        ∃ V : Inc r → D8.Dart x → (D8.Dart x → ℝ) → ℂ,
          (∀ k q, ContDiff ℝ 2 (V k q)) ∧
          (∀ k q u, u ∈ SCCube.unitCube (D8.Dart x) → (u q = 0 ∨ u q = 1) → V k q u = 0) ∧
          ∀ u ∈ SCCube.unitCube (D8.Dart x), ∀ φ : D8.Dart x → ℝ,
            (∀ k, scalC L₀ p x w s₀ σ r js u φ k =
              Yinc x w σ r js k + ∑ q, Hid2.phaseVal (φ q) * SCCube.Bmat V k q q u) ∧
            (∀ k q e, matC L₀ p x w s₀ σ r js u φ k q e =
              if q = e then 0 else 2 * Hid2.phaseVal (φ q) * SCCube.Bmat V k q e u)

/-- **6g4 `Roles`.** Summing over the groupings, every D word takes both roles independently
(terminal labels or stretch link; `Stretch.final_sum` pattern, CA1V2_P7_Stretches.lean:191). -/
def Roles : Prop :=
  OK (L₀).K ε p x → ∀ w : Word d x.t, x.P.live w → ∀ r ∈ P7.residual L₀ p x w,
    ∀ σ ∈ indepSets x.P.G x.P.S, ∀ js ∈ P7.images x w r.src (words r.work),
      ∀ u φ : D8.Dart x → ℝ,
        ((D4.group (L₀).block.g r r.work []).map fun bs =>
          GroupChoiceF L₀ p x w s₀ σ r js u φ bs).sum = ChoiceSumF L₀ p x w s₀ σ r js u φ

/-- **6g5 `Protection`.** The choices excluded inside an O word (`pairOK`, matrix matches between its
two sides) have value zero: the two side trees have disjoint, nonadjacent interiors (N2
comparisons, `D6.cut`; projection.md:181–183). -/
def Protection : Prop :=
  OK (L₀).K ε p x → ∀ w : Word d x.t, x.P.live w → ∀ r ∈ P7.residual L₀ p x w,
    ∀ σ ∈ indepSets x.P.G x.P.S, ∀ js ∈ P7.images x w r.src (words r.work),
      ∀ u ∈ SCCube.unitCube (D8.Dart x), ∀ φ : D8.Dart x → ℝ,
        ChoiceSumF L₀ p x w s₀ σ r js u φ = ChoiceSum L₀ p x w s₀ σ r js u φ

/-- **6g6 `DetCube`.** For fields as in 6g3, the cube and phase average of the full choice expansion
is the slot test: matchings and signs are the permutation expansion of `det[ρ B°]`, then (K10)
(`SCCube.k10`, continuous phases `KIDN_k10_cont_phase`, cube law `KIDN_cube_law_eq_unitCube`), and
the product of the incidence factors is `slotTest`. -/
def DetCube : Prop :=
  OK (L₀).K ε p x → ∀ w : Word d x.t, x.P.live w → ∀ r ∈ P7.residual L₀ p x w,
    ∀ σ ∈ indepSets x.P.G x.P.S, ∀ js ∈ P7.images x w r.src (words r.work),
      ∀ V : Inc r → D8.Dart x → (D8.Dart x → ℝ) → ℂ,
        (∀ k q, ContDiff ℝ 2 (V k q)) →
        (∀ k q u, u ∈ SCCube.unitCube (D8.Dart x) → (u q = 0 ∨ u q = 1) → V k q u = 0) →
        (∀ u ∈ SCCube.unitCube (D8.Dart x), ∀ φ : D8.Dart x → ℝ,
          (∀ k, scalC L₀ p x w s₀ σ r js u φ k =
            Yinc x w σ r js k + ∑ q, Hid2.phaseVal (φ q) * SCCube.Bmat V k q q u) ∧
          (∀ k q e, matC L₀ p x w s₀ σ r js u φ k q e =
            if q = e then 0 else 2 * Hid2.phaseVal (φ q) * SCCube.Bmat V k q e u)) →
        ∫ u, ∫ φ, ChoiceSum L₀ p x w s₀ σ r js u φ ∂Hid2.phaseLaw ∂Hid2.cubeLaw =
          (P7.slotTest x w r.src σ (words r.work) js : ℂ)

end Pieces

/-! ## 6. Assembly -/

section Glue
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)

/-- Almost every cube point lies in the unit cube. -/
theorem ae_unitCube :
    ∀ᵐ u ∂(Hid2.cubeLaw : Measure (D8.Dart x → ℝ)), u ∈ SCCube.unitCube (D8.Dart x) := by
  have h : (Hid2.cubeLaw : Measure (D8.Dart x → ℝ)) =
      volume.restrict (SCCube.unitCube (D8.Dart x)) :=
    SC.KID.cube_law_eq_unitCube_proof (D8.Dart x)
  rw [h]
  exact ae_restrict_mem measurableSet_Icc

/-- **The six pieces give 6g `K10Assembly`.** -/
theorem k10Assembly_of_pieces (h1 : Disint hd Q ε h p x) (h2 : GroupExpansion hd Q ε h p x)
    (h3 : IncValues hd Q ε h p x) (h4 : Roles hd Q ε h p x) (h5 : Protection hd Q ε h p x)
    (h6 : DetCube hd Q ε h p x) : K10Assembly hd Q ε h p x := by
  intro h6f hx w hw r hr σ hσ js hjs
  obtain ⟨V, hV, hface, hval⟩ := h3 h6f hx w hw r hr σ hσ js hjs
  rw [h1 hx w hw r hr σ hσ js hjs, ← h6 hx w hw r hr σ hσ js hjs V hV hface hval]
  refine integral_congr_ae ?_
  filter_upwards [ae_unitCube x] with u hu
  refine integral_congr_ae (Filter.Eventually.of_forall fun φ => ?_)
  unfold PsiS
  rw [List.map_congr_left fun bs hbs => h2 hx w hw r hr σ hσ js hjs bs hbs u hu φ,
    h4 hx w hw r hr σ hσ js hjs u φ, h5 hx w hw r hr σ hσ js hjs u hu φ]

end Glue

end CritFPTAS.CA1V2J.P7K.S6.G
end
