import Mathlib.Data.List.Sublists
import Mathlib.Data.List.Range
import Mathlib.Tactic.Linarith

/-!
# node D6a: the words §4 reduction as an explicit, terminating algorithm (`SCPhiWords`)

Obligation `d6phi` (D6/D7 freeze, merge M-19).  Design log: `reports/SCPHI-design.md` §3.

## Source

`proof/words.md` §4 ("Process the rightmost unfinished word. … Every unfinished input can be treated
in one of three forms"), §2 ((W5), (W6), (W7)), §3 ((W8), runs), §5 (counts and placement rules), as
written out as a state machine in `reports/WL-words-phi.md` §2.1–§2.2 (W-L), with the binding repairs:

* **R-G7** (CORRECTIONS): termination by the potential `Pot = #free + #unfinished`
  (W-L Theorem T), Lemmas X, C, N, B.
* **R-E1 / repair A** (CORRECTIONS R-E1, `phase0/R01-ai-review-Phi.md` §5): "Unmarked descriptions
  carry **formal** side labels. The true weight of an unmarked description is the uniform average,
  over all bijections β from formal labels to true sides at each clean pivot of the span, of the
  formal function composed with β. (R1) and every pair or partner rule then refer to formal labels.
  … B0 is placement-wise: avg_β Y_{u,β(ℓ)} = E_u/(d−1). Marked words keep true names."  Here a side
  is recorded as `(pivot, formal label)` with labels in `Fin (d − 1)`; the β-average is part of the
  weight (node D6-VALS), not of this combinatorial layer.
* **R-E1-G1**: one fixed S.D pair rule.  We fix **sides-first** (`R01` §5 G1: "two sides → CO; else
  (side, back) or (side, fwd); else (back, fwd)"), with (side, back) before (side, fwd), and the two
  smallest formal labels retained (the rest absorbed).

## What is concrete here

Everything is a computable definition at the level of path positions and formal labels (the
level of W-L's exhaustive simulator `checks/WL/reduction_sim.py` and of `leafsim.py` of R01):
states (`WSt`), words (`WWord`, with description `hist` and the counters used by Lemmas T, C, N),
configurations (`List Item`, obstacles with attached pieces), one stage (`stageAt`: rows A–E, the
scalar chain S.M/S.D/S.T, runs, classification (K0)–(K4), (T±)), the potential `pot`, and the
fuel-bounded execution `exec` (fuel `pot c` suffices by Theorem T, a frozen node in
`SCPhiNodes`).  An unlisted case is the outcome `none` (Lemma X says it never occurs).

## What is not here

The spin functions (multipliers `f_w`, the (W4) decomposition (R3), the (W8) coefficients `c_B`),
the formal coefficients and the β-average: these are the local values of node D6-VALS
(`SCPhiPlace.PhiVals`), consumed only through the final descriptions.  Positions only: the
simulator level, as in W-L §6 ("The simulator does not resolve individual sides of a pivot" is
improved here: formal labels are resolved).
-/

namespace CritFPTAS.SC.Phi

/-! ## 1. Data (W-L §2.1, R01 §2) -/

/-- The final forward factor of forms 2–3 (`words.md` §4): `F_i` or the direction `M_i`. -/
inductive FM
  | F
  | M
  deriving DecidableEq, Repr

/-- A direction along the path. -/
inductive Dir
  | L
  | R
  deriving DecidableEq, Repr

/-- A side leaf (`words.md` §1: "call each side neighbor off the two chain edges a side leaf"),
recorded under repair A by its pivot position and its **formal** label among the `d − 1` sides. -/
structure Side (d : ℕ) where
  piv : ℕ
  lab : Fin (d - 1)
  deriving DecidableEq, Repr

/-- **The six states** (W-L §2.1 table; R01 §2 renaming "the specified side of a form-1 word is part
of the state"): `U1 x` = `Y_{u,x}·f`; `U2 i L` = `f·L_i`; `U3 x i` = `Y_{u,x}·f·M_i` (unfinished,
`words.md` §4 forms 1–3); `CO x y`, `CP x`, `CD i` = the completed types `O, P, D` of (W2). -/
inductive WSt (d : ℕ)
  | U1 (x : Side d)
  | U2 (i : ℕ) (L : FM)
  | U3 (x : Side d) (i : ℕ)
  | CO (x y : Side d)
  | CP (x : Side d)
  | CD (i : ℕ)
  deriving DecidableEq, Repr

namespace WSt

variable {d : ℕ}

/-- Forms 1–3 are unfinished. -/
def unfinished : WSt d → Bool
  | U1 _ => true
  | U2 _ _ => true
  | U3 _ _ => true
  | _ => false

/-- The sides supplied by a completed word when absorbed by a right join (W-L (K): "2 if an
absorbed right neighbour is CO, 1 if it is CP"). -/
def sides : WSt d → List (Side d)
  | CO x y => [x, y]
  | CP x => [x]
  | _ => []

/-- Completed type `P`. -/
def isCP : WSt d → Bool
  | CP _ => true
  | _ => false

/-- The pivot of a completed `D` word. -/
def cdPiv : WSt d → Option ℕ
  | CD j => some j
  | _ => none

end WSt

/-- **One recorded event** of a stage: the bounded-alphabet record of W-L Lemma N ("one
bounded-alphabet record per stage; one nonnegative length per run; at each nonconstant leaf choice
(rows B1, C1, C3), a position in the current working interval"), positions stored **relative** to
the start of the working interval so that descriptions are translation invariant (`words.md` §5). -/
inductive Ev (d : ℕ)
  | rowA
  | rowB0
  | rowB1 (off : ℕ) (ℓ : Fin (d - 1))
  | rowB2
  | rowB3
  | rowC0
  | rowC1 (ℓ : Fin (d - 1)) (off : ℕ) (ℓ' : Fin (d - 1))
  | rowC2 (ℓ : Fin (d - 1))
  | rowC3 (off : ℕ) (ℓ : Fin (d - 1))
  | rowC4
  | rowD1 (ℓ : Fin (d - 1))
  | rowD2
  | rowE1 (ℓ : Fin (d - 1))
  | rowE2
  | sM
  | sD (sides : List (Fin (d - 1))) (back fwd : Bool)
  | sTp
  | sTm
  | succ (dir : Dir) (a : ℕ) (ℓ : Fin (d - 1))
  | exh (dir : Dir) (a : ℕ)
  | absorb (dir : Dir) (len : ℕ)
  | attach (dir : Dir)
  deriving DecidableEq, Repr

/-- **The record of a (piece of a) word** (W-L §2.1: "`w = ([s_w,e_w], σ_w, μ_w, A_w, δ_w, f_w)`"),
without state and mark: the specified span `[s, e]` (including unused padding), `N = |A_w|`, the sum
`osp` of the spans of the constituent original intervals, the total input degree `deg = k_w`, the
continuation steps `l = l_w` ("including re-traversals"), and the counters of Lemmas T, C:
joins `jn` (word joins, (W7) joins and obstacle attachments), successes `sc`, stages `stg`, runs
`rn`; the description `hist` (`δ_w`: original descriptions are the originals' data, plus the
recorded history), and the working intervals `wint` of the nonconstant choices (Lemma N). -/
structure Rec (d : ℕ) where
  s : ℕ
  e : ℕ
  N : ℕ
  osp : ℕ
  deg : ℕ
  l : ℕ
  jn : ℕ
  sc : ℕ
  stg : ℕ
  rn : ℕ
  hist : List (Ev d)
  wint : List (ℕ × ℕ)
  deriving DecidableEq, Repr

/-- The span length `e + 1 − s`. -/
def Rec.span {d : ℕ} (r : Rec d) : ℕ := r.e + 1 - r.s

/-- A free word: a record with its state and mark `μ` ("whether `w` carries a centered priority
factor"). -/
structure WWord (d : ℕ) extends Rec d where
  st : WSt d
  mrk : Bool
  deriving DecidableEq, Repr

/-- A configuration item (W-L §2.1: "the left-to-right list of obstacles and words"): an obstacle
`[a, b]` with its attached pieces (`words.md` §3: "A join at an obstacle attaches the piece
permanently to it"), or a free word. -/
inductive Item (d : ℕ)
  | ob (a b : ℕ) (att : List (Rec d))
  | wd (w : WWord d)
  deriving DecidableEq, Repr

namespace Item

variable {d : ℕ}

/-- First position. -/
def lo : Item d → ℕ
  | ob a _ _ => a
  | wd w => w.s

/-- Last position. -/
def hi : Item d → ℕ
  | ob _ b _ => b
  | wd w => w.e

/-- An unfinished word. -/
def isUnf : Item d → Bool
  | wd w => w.st.unfinished
  | ob .. => false

/-- `1` for a free word. -/
def free : Item d → ℕ
  | wd _ => 1
  | ob .. => 0

/-- `1` for an unfinished word. -/
def unf : Item d → ℕ
  | wd w => if w.st.unfinished then 1 else 0
  | ob .. => 0

end Item

variable {d : ℕ}

/-- The number of unused positions between two consecutive items. -/
def gapB (A B : Item d) : ℕ := B.lo - (A.hi + 1)

/-- **The potential** `Pot = (#free words) + (#unfinished words)` (W-L Theorem T; CORRECTIONS R-G7:
"Replace 'each outcome creating another unfinished input uses a permanent join, hence O(1+k)
stages' by the potential argument Pot = #free + #unfinished words (strictly decreasing)"). -/
def pot (c : List (Item d)) : ℕ := (c.map fun it => it.free + it.unf).sum

/-- The `d − 1` formal side labels. -/
def labels (d : ℕ) : List (Fin (d - 1)) := List.finRange (d - 1)

/-- All sides at the pivots `a, …, a + n − 1`. -/
def sidesRange (d a n : ℕ) : List (Side d) :=
  (List.range' a n).flatMap fun p => (labels d).map fun ℓ => ⟨p, ℓ⟩

/-! ## 2. Joins and attachments -/

/-- Joining the record `b` (absorbed in direction `dir`) into `a`: spans unite, counters add, one
join is counted (W-L Lemma C: "an exhaustion join adds its internal gap … plus the absorbed span;
a T-join adds g plus the absorbed span"), and `b`'s description follows a length marker. -/
def Rec.absorb (a b : Rec d) (dir : Dir) : Rec d where
  s := min a.s b.s
  e := max a.e b.e
  N := a.N + b.N
  osp := a.osp + b.osp
  deg := a.deg + b.deg
  l := a.l + b.l
  jn := a.jn + b.jn + 1
  sc := a.sc + b.sc
  stg := a.stg + b.stg
  rn := a.rn + b.rn
  hist := a.hist ++ Ev.absorb dir b.hist.length :: b.hist
  wint := a.wint ++ b.wint

/-- **(K0)**: "Any join with an obstacle attaches the whole piece permanently to it. This is
terminal."  The attached piece's span includes the internal gap(s) to its obstacle(s); a piece
connecting two obstacles merges them (W-L Lemma C: "For an attached piece that connects two
obstacles there are up to `N_w + 1` joins"). `jL`/`jR`: whether the left/right neighbour was
joined (absorbed or attached to). -/
def attachWin (L : Item d) (r : Rec d) (R : Item d) (jL jR : Bool) : Option (List (Item d)) :=
  match jL, L, jR, R with
  | true, .ob a b att, true, .ob a' b' att' =>
      some [.ob a b' (att ++ [{ r with s := b + 1, e := a' - 1, jn := r.jn + 2, hist := r.hist ++ [.attach .L, .attach .R] }] ++ att')]
  | true, .ob a b att, _, _ =>
      some (.ob a r.e (att ++ [{ r with s := b + 1, jn := r.jn + 1, hist := r.hist ++ [.attach .L] }]) ::
        (if jR then [] else [R]))
  | _, _, true, .ob _ b' att' =>
      some ((if jL then [] else [L]) ++
        [.ob r.s b' ({ r with e := R.lo - 1, jn := r.jn + 1, hist := r.hist ++ [.attach .R] } :: att')])
  | _, _, _, _ => none

/-! ## 3. Runs and the classification (W-L §2.2) -/

/-- A run outcome (`words.md` §3; W-L "Runs"): none (no run), a success after `a` continuations
retaining the side `x`, or the exhaustion after `a` continuations. -/
inductive ROut (d : ℕ)
  | none
  | succ (a : ℕ) (x : Side d)
  | exh (a : ℕ)
  deriving DecidableEq, Repr

/-- **The outcomes of a run** from `p` with `b` unused span positions against the gap `n` (W-L:
"a success `S_a`, for `0 ≤ a ≤ b+n−g−1`. One side at `p+a+1` is retained … exhaustion at
`a* = b+n−g`. This joins R"; left runs symmetric).  The retained side's formal label is recorded
((R5): "retain each `z ∈ B` with weight `1/|B|`"). -/
def runOut (g p b n : ℕ) (dir : Dir) : List (ROut d) :=
  if g ≤ b + n then
    ((List.range (b + n - g)).flatMap fun a => (labels d).map fun ℓ =>
      ROut.succ a ⟨match dir with
        | .R => p + a + 1
        | .L => p - (a + 1), ℓ⟩) ++ [ROut.exh (b + n - g)]
  else []

/-- The record after a success after `a` continuations retaining `x`. -/
def succRec (dir : Dir) (r : Rec d) (a : ℕ) (x : Side d) : Rec d :=
  let s' := match dir with
    | .L => min r.s x.piv
    | .R => r.s
  let e' := match dir with
    | .R => max r.e x.piv
    | .L => r.e
  { r with s := s', e := e', l := r.l + a, sc := r.sc + 1, rn := r.rn + 1, hist := r.hist ++ [.succ dir a x.lab] }

/-- Applying a run outcome: a success extends the span to the success pivot (`words.md` §3: "Extend
the specified span enough to include this success pivot") and retains its side; an exhaustion
joins (the join itself is performed by `classify`). Returns the record, the retained sides (most
recent last), and whether the run joined. -/
def applyRun (dir : Dir) (r : Rec d) (sides : List (Side d)) : ROut d → Rec d × List (Side d) × Bool
  | .none => (r, sides, false)
  | .succ a x =>
      (succRec dir r a x, sides ++ [x], false)
  | .exh a => ({ r with l := r.l + a, rn := r.rn + 1, hist := r.hist ++ [.exh dir a] }, sides, true)

/-- **The classification (K0)–(K4)** after the runs of a pair (W-L §2.2):
* (K0) a join with an obstacle attaches;
* otherwise `s = (retained sides) + (successes) + (2 if an absorbed right neighbour is CO, 1 if CP)`,
  `μ = μ_w ∨ μ_L (if absorbed) ∨ [absorbed R is CP]`;
* (K1) `μ = 1, s ≥ 1 → CP`; (K2) `μ = 0, s ≥ 2 → CO`; (K3) `μ = 0, s = 1 → U3(u,j)` if the absorbed
  `R` is `CD(j)`, otherwise `U1(u)`; (K4) `s = 0 → U2(j,M)` where `R = CD(j)` has been absorbed.

Tie-break (R6): "keep the sides of an absorbed completed right word; then keep the most recently
created side; absorb the rest" (the right run's success counts as more recent than the left
run's).  Guards: an absorbed left word must be unfinished (untouched original, W-L (I2)) and an
absorbed right word completed; otherwise, and for `s = 0` without an absorbed `CD`, the outcome is
`none` (an unlisted case; Lemma X). -/
def classify (L : Item d) (r : Rec d) (mk : Bool) (sides : List (Side d)) (jL jR : Bool)
    (R : Item d) : Option (List (Item d)) :=
  let wL : Option (WWord d) := match jL, L with
    | true, .wd x => some x
    | _, _ => none
  let wR : Option (WWord d) := match jR, R with
    | true, .wd x => some x
    | _, _ => none
  let obJ : Bool := (match jL, L with
    | true, .ob .. => true
    | _, _ => false) || (match jR, R with
    | true, .ob .. => true
    | _, _ => false)
  if (wL.any fun x => !x.st.unfinished) || (wR.any fun x => x.st.unfinished) then none else
  let r1 := match wR with
    | some x => r.absorb x.toRec .R
    | none => r
  let r2 := match wL with
    | some x => r1.absorb x.toRec .L
    | none => r1
  if obJ then attachWin L r2 R jL jR else
  let Rs : List (Side d) := match wR with
    | some x => x.st.sides
    | none => []
  let s := sides.length + Rs.length
  let μ : Bool := mk || (wL.any fun x => x.mrk) || (wR.any fun x => x.st.isCP)
  let ord := Rs ++ sides.reverse
  let cdj : Option ℕ := wR.bind fun x => x.st.cdPiv
  let newSt : Option (WSt d) :=
    if μ && decide (1 ≤ s) then ord.head?.map WSt.CP
    else if !μ && decide (2 ≤ s) then
      (match ord with
        | x :: y :: _ => some (WSt.CO x y)
        | _ => none)
    else if !μ && decide (s = 1) then
      (match ord.head?, cdj with
        | some x, some j => some (WSt.U3 x j)
        | some x, none => some (WSt.U1 x)
        | none, _ => none)
    else cdj.map fun j => WSt.U2 j FM.M
  newSt.map fun st =>
    (if jL then [] else [L]) ++ [Item.wd ⟨r2, st, μ⟩] ++ (if jR then [] else [R])

/-- **A pair** with retained sides `sides` and runs `rl`, `rr` (each `(start pivot, b)`): the
product of the run outcomes ("The two runs of a pair are independent and commute"), then the
classification.  `r` is the current record (stage counted, primary event recorded). -/
def doPair (g : ℕ) (L : Item d) (w : WWord d) (R : Item d) (r : Rec d) (sides : List (Side d))
    (rl rr : Option (ℕ × ℕ)) : List (Option (List (Item d))) :=
  let nL := gapB L (.wd w)
  let nR := gapB (.wd w) R
  let oLs : List (ROut d) := match rl with
    | none => [.none]
    | some (p, b) => runOut g p b nL .L
  let oRs : List (ROut d) := match rr with
    | none => [.none]
    | some (p, b) => runOut g p b nR .R
  oLs.flatMap fun oL => oRs.map fun oR =>
    let x1 := applyRun .L r sides oL
    let x2 := applyRun .R x1.1 x1.2.1 oR
    classify L x2.1 w.mrk x2.2.1 x1.2.2 x2.2.2 R

/-- **S.T**, the (W7) telescope in placement-wise form (W-L §2.2 and Lemma B: "the term `+F_p`
exists iff `n_R = g`, and joins R; the term `−F_{p−1}` exists iff `n_L = g`, and joins L"), with
"(T+) if R is CO, the result is CO; if R is CP, the result is CP; if R is CD(j), the result is
U2(j,M); if R is an obstacle, attach. (T−) if L is an original word, the result is U2(p−1,F) with
mark μ_L; if L is an obstacle, attach." -/
def doT (g : ℕ) (L : Item d) (w : WWord d) (R : Item d) (r : Rec d) (p : ℕ) :
    List (Option (List (Item d))) :=
  let plus : List (Option (List (Item d))) :=
    if gapB (.wd w) R = g then
      [match R with
        | .ob _ b' att' =>
            some [L, .ob r.s b' ({ r with e := R.lo - 1, jn := r.jn + 1, hist := r.hist ++ [.sTp, .attach .R] } :: att')]
        | .wd x =>
            let r' := (({ r with hist := r.hist ++ [.sTp] } : Rec d)).absorb x.toRec .R
            match x.st with
            | .CO y z => some [L, .wd ⟨r', .CO y z, w.mrk || x.mrk⟩]
            | .CP y => some [L, .wd ⟨r', .CP y, true⟩]
            | .CD j => some [L, .wd ⟨r', .U2 j .M, w.mrk || x.mrk⟩]
            | _ => none]
    else []
  let minus : List (Option (List (Item d))) :=
    if gapB L (.wd w) = g then
      [match L with
        | .ob a b att =>
            some [.ob a r.e (att ++ [{ r with s := b + 1, jn := r.jn + 1, hist := r.hist ++ [.sTm, .attach .L] }]), R]
        | .wd x =>
            if x.st.unfinished then
              some [.wd ⟨(({ r with hist := r.hist ++ [.sTm] } : Rec d)).absorb x.toRec .L,
                .U2 (p - 1) .F, x.mrk⟩, R]
            else none]
    else []
  plus ++ minus

/-- The products of at least two of the `d + 1` leaf incidences at a singleton pivot (the (W6)
singleton expansion of `D⁰_p`): a sublist of the side labels, the back incidence, the forward
incidence. -/
def sdProducts (d : ℕ) : List (List (Fin (d - 1)) × Bool × Bool) :=
  ((labels d).sublists.flatMap fun sl => [true, false].flatMap fun bk =>
    [true, false].map fun fw => (sl, bk, fw)).filter fun x =>
      decide (2 ≤ x.1.length + (if x.2.1 then 1 else 0) + (if x.2.2 then 1 else 0))

/-- **The scalar chain at `p`** (W-L §2.2: "The word is now a bare scalar times `F_p` or `E_p`.
Using (W6), `E_p = M_p + (d−1)F_p` and `F_p = (D⁰_p − M_p)/(2d) + T_p/2`"):
* S.M: `M_p` gives `CD(p)`;
* S.D: each product of `D⁰_p` with the **sides-first** rule (R-E1-G1): two sides → `CO` (the two
  smallest formal labels retained); (side, back) → pair{side_p; run L from p, b = p − s_w};
  (side, forward) → pair{side_p; run R from p, b = e_w − p}; (back, forward) → pair{∅; both runs};
* S.T: `doT`.

**Merged `CD` branch (statement review v1, P8(a)).** W-L's simulator `reduction_sim.py` has two `CD(p)`
terms in the chain of row B0: `M_u` from `E_u = M_u + (d−1)F_u`, and `M_u` from the expansion of
`F_u`. Here they are **one** branch (`S.M`, event `.sM`), because they lead to the same final
description; the local value of that branch (node D6-VALS) is the **sum** of both coefficients. -/
def doChain (g : ℕ) (L : Item d) (w : WWord d) (R : Item d) (r : Rec d) (p : ℕ) :
    List (Option (List (Item d))) :=
  [some [L, .wd ⟨{ r with hist := r.hist ++ [.sM] }, .CD p, w.mrk⟩, R]] ++
  ((sdProducts d).flatMap fun x =>
    let r' : Rec d := { r with hist := r.hist ++ [.sD x.1 x.2.1 x.2.2] }
    match x.1 with
    | ℓ₀ :: ℓ₁ :: _ => [some [L, .wd ⟨r', .CO ⟨p, ℓ₀⟩ ⟨p, ℓ₁⟩, w.mrk⟩, R]]
    | [ℓ] =>
        if x.2.1 then doPair g L w R r' [⟨p, ℓ⟩] (some (p, p - w.s)) none
        else doPair g L w R r' [⟨p, ℓ⟩] none (some (p, w.e - p))
    | [] => doPair g L w R r' [] (some (p, p - w.s)) (some (p, w.e - p))) ++
  doT g L w R r p

/-! ## 4. One stage (W-L §2.2 primary operation table) -/

/-- **One stage** on the rightmost unfinished word `w` with neighbours `L`, `R` (W-L §2.2 table):
* A (`μ = 1`, U1 or U3): → CP;
* B (`μ = 0`, U1(u)): (W5) on `W = [s_w, e_w]`, `u` pinned, `x` omitted: B0 → scalar chain at `u`
  (repair A: `avg_β Y_{u,β(ℓ)} = E_u/(d−1)`); B1: `y` a side leaf in `W` → CO (nonconstant
  choice); B2: left path end → pair{x; run L from s_w, b = 0}; B3: right end → pair{x; run R};
* C (`μ = 0`, U2(i,L)): (W5) on `W = [s_w, i]`: C0: `M → CD(i)`, `F →` scalar chain at `i`;
  C1 (`M` only): (side of i, side y < i) → CO; C2 (`M` only): (side of i, left end) → pair;
  C3: (forward of i, side y < i) → pair{y; run R from i, b = e_w − i}; C4: (forward, left end) →
  pair{∅; run L from s_w, b = 0; run R from i, b = e_w − i};
* D (`μ = 1`, U2(i,L)): D1 (`M`): side of i → CP; D2: forward → pair{∅; run R from i};
* E (`μ = 0`, U3(u,i)): E1: side of i → CO; E2: forward → pair{x; run R from i}.

The record counts the stage and the primary event (with the working interval at B1, C1, C3). -/
def stageAt (g : ℕ) (L : Item d) (w : WWord d) (R : Item d) : List (Option (List (Item d))) :=
  let r0 : Rec d := { w.toRec with stg := w.stg + 1 }
  let ev : List (Ev d) → List (ℕ × ℕ) → Rec d := fun es wi =>
    { r0 with hist := r0.hist ++ es, wint := r0.wint ++ wi }
  let fin : Rec d → WSt d → Bool → Option (List (Item d)) := fun r st mk =>
    some [L, .wd ⟨r, st, mk⟩, R]
  match w.mrk, w.st with
  | true, .U1 x => [fin (ev [.rowA] []) (.CP x) true]
  | true, .U3 x _ => [fin (ev [.rowA] []) (.CP x) true]
  | false, .U1 x =>
      doChain g L w R (ev [.rowB0] []) x.piv ++
      ((sidesRange d w.s (w.e + 1 - w.s)).filter (fun y => decide (y ≠ x))).map (fun y =>
        fin (ev [.rowB1 (y.piv - w.s) y.lab] [(w.s, w.e)]) (.CO x y) false) ++
      doPair g L w R (ev [.rowB2] []) [x] (some (w.s, 0)) none ++
      doPair g L w R (ev [.rowB3] []) [x] none (some (w.e, 0))
  | false, .U2 i Lf =>
      (match Lf with
        | .M => [fin (ev [.rowC0] []) (.CD i) false]
        | .F => doChain g L w R (ev [.rowC0] []) i) ++
      (match Lf with
        | .M =>
            ((labels d).flatMap fun ℓ => (sidesRange d w.s (i - w.s)).map fun y =>
              fin (ev [.rowC1 ℓ (y.piv - w.s) y.lab] [(w.s, i)]) (.CO ⟨i, ℓ⟩ y) false) ++
            (labels d).flatMap (fun ℓ =>
              doPair g L w R (ev [.rowC2 ℓ] []) [⟨i, ℓ⟩] (some (w.s, 0)) none)
        | .F => []) ++
      (sidesRange d w.s (i - w.s)).flatMap (fun y =>
        doPair g L w R (ev [.rowC3 (y.piv - w.s) y.lab] [(w.s, i)]) [y] none (some (i, w.e - i))) ++
      doPair g L w R (ev [.rowC4] []) [] (some (w.s, 0)) (some (i, w.e - i))
  | true, .U2 i Lf =>
      (match Lf with
        | .M => (labels d).map fun ℓ => fin (ev [.rowD1 ℓ] []) (.CP ⟨i, ℓ⟩) true
        | .F => []) ++
      doPair g L w R (ev [.rowD2] []) [] none (some (i, w.e - i))
  | false, .U3 x i =>
      (labels d).map (fun ℓ => fin (ev [.rowE1 ℓ] []) (.CO x ⟨i, ℓ⟩) false) ++
      doPair g L w R (ev [.rowE2] []) [x] none (some (i, w.e - i))
  | _, _ => [none]

/-! ## 5. Configurations, the step, the execution -/

/-- The rightmost unfinished word with its neighbours: `(prefix, L, w, R, suffix)`. -/
def focus (c : List (Item d)) :
    Option (List (Item d) × Item d × WWord d × Item d × List (Item d)) :=
  match c.reverse.findIdx? Item.isUnf with
  | none => none
  | some j =>
    let k := c.length - 1 - j
    match k, c[k]?, c[k + 1]? with
    | k' + 1, some (.wd w), some R =>
        match c[k']? with
        | some L => some (c.take k', L, w, R, c.drop (k + 2))
        | none => none
    | _, _, _ => none

/-- Whether some word is unfinished. -/
def unfinishedAny (c : List (Item d)) : Bool := c.any Item.isUnf

/-- **One step**: the branches (terms of the exact identity) of the stage on the rightmost
unfinished word; `[]` on a finished configuration; `none` marks an unlisted case. -/
def step (g : ℕ) (c : List (Item d)) : List (Option (List (Item d))) :=
  if unfinishedAny c then
    match focus c with
    | none => [none]
    | some (pre, L, w, R, suf) => (stageAt g L w R).map (Option.map fun win => pre ++ win ++ suf)
  else []

/-- **The execution with fuel `n`**: all leaves of the branch tree after at most `n` stages
(`none` = an unlisted case was met).  Fuel `pot c` suffices (Theorem T, node `lemmaT_finish`). -/
def exec (g : ℕ) : ℕ → List (Item d) → List (Option (List (Item d)))
  | 0, c => [some c]
  | n + 1, c =>
      if unfinishedAny c then
        (step g c).flatMap fun o => match o with
          | none => [none]
          | some c' => exec g n c'
      else [some c]

/-- The final configurations of the reduction of `c` (fuel `pot c`). -/
def finals (g : ℕ) (c : List (Item d)) : List (Option (List (Item d))) := exec g (pot c) c

/-- Reachability by stages. -/
inductive Reach (g : ℕ) (c : List (Item d)) : List (Item d) → Prop
  | refl : Reach g c c
  | tail {c' c'' : List (Item d)} : Reach g c c' → some c'' ∈ step g c' → Reach g c c''

/-! ## 6. Initial configurations (W-L §2.1 "Initial configuration") -/

/-- The gap rule (W-L (I1); `words.md` §1 "a minimum gap of `g` unused pivots between spans"):
at least `g` unused positions between consecutive items. -/
def GapRule (g : ℕ) : List (Item d) → Prop
  | [] => True
  | [_] => True
  | A :: B :: rest => A.hi + g < B.lo ∧ GapRule g (B :: rest)

/-- **An original word** (W-L §2.1: "One word per free original interval of pivots §4. Its state is
U1(e), if its last used pivot e carries a selected side; U2(e,F) otherwise … Its mark is 1 iff it
carries a centered priority factor. Every original interval has input degree ≥ 1"), with the span
constant `c₁` of W-L Lemma C ("c_1 bounds the span per unit degree of the original intervals
(pivots §4, at most `C_d(1+k_o) ≤ 2C_d k_o`)"). Tie-break (R1) on formal labels (repair A): the
specified side's label is part of the description. -/
def OrigOK (c₁ : ℕ) (w : WWord d) : Prop :=
  w.N = 1 ∧ w.s ≤ w.e ∧ w.osp = w.e + 1 - w.s ∧ 1 ≤ w.deg ∧ w.osp ≤ c₁ * w.deg ∧
    w.l = 0 ∧ w.jn = 0 ∧ w.sc = 0 ∧ w.stg = 0 ∧ w.rn = 0 ∧ w.hist = [] ∧ w.wint = [] ∧
    ((∃ x : Side d, x.piv = w.e ∧ w.st = .U1 x) ∨ w.st = .U2 w.e .F)

/-- An item of an initial configuration: an empty obstacle or an original word. -/
def InitItem (c₁ : ℕ) : Item d → Prop
  | .ob a b att => a ≤ b ∧ att = []
  | .wd w => OrigOK c₁ w

/-- **An initial configuration** (one original placement): the two end sentinels are obstacles
("the two end sentinels"), the gap rule holds, and every item is an empty obstacle or an original
word. -/
def InitOK (g c₁ : ℕ) (c : List (Item d)) : Prop :=
  (∃ a b, c.head? = some (.ob a b [])) ∧ (∃ a b, c.getLast? = some (.ob a b [])) ∧
    GapRule g c ∧ ∀ it ∈ c, InitItem c₁ it

/-- The free words of a configuration. -/
def words (c : List (Item d)) : List (WWord d) :=
  c.filterMap fun it => match it with
    | .wd w => some w
    | .ob .. => none

/-- The attached pieces of a configuration. -/
def attached (c : List (Item d)) : List (Rec d) :=
  c.flatMap fun it => match it with
    | .ob _ _ att => att
    | .wd _ => []

/-- The number of original words. -/
def nWords (c : List (Item d)) : ℕ := (words c).length

/-! ## 7. Proved facts about the definitions -/

/-- On an initial configuration the potential is `2 N₀` (W-L Theorem T: "Pot_0 = 2N_0"). -/
theorem pot_init {g c₁ : ℕ} {c : List (Item d)} (hc : InitOK g c₁ c) : pot c = 2 * nWords c := by
  obtain ⟨-, -, -, hall⟩ := hc
  unfold pot nWords words
  induction c with
  | nil => simp
  | cons it rest ih =>
    have hrest : ∀ x ∈ rest, InitItem c₁ x := fun x hx => hall x (List.mem_cons_of_mem _ hx)
    have hit := hall it List.mem_cons_self
    rcases it with ⟨a, b, att⟩ | w
    · have := ih hrest
      simp only [List.map_cons, List.sum_cons, List.filterMap_cons]
      simpa [Item.free, Item.unf] using this
    · have hw : w.st.unfinished = true := by
        obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hst⟩ := hit
        rcases hst with ⟨x, -, hx⟩ | hx <;> rw [hx] <;> rfl
      have := ih hrest
      simp only [List.map_cons, List.sum_cons, List.filterMap_cons, List.length_cons]
      simp only [Item.free, Item.unf, hw, if_true] at this ⊢
      omega

end CritFPTAS.SC.Phi
