import CritFPTAS.SCPhiWords
import CritFPTAS.SCPhiFilter
import CritFPTAS.SCAnA20
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Algebra.MvPolynomial.Basic

/-!
# node D6: Φ as ONE definition in W-D placement form (`SCPhiPlace`)

Obligation `d6phi` (merge M-19: "Φ as one definition in W-D placement form, shared by D6, D7 and
RD4").  Design log: `reports/SCPHI-design.md` §§2–4.

## Source

`proof/combination.md` preamble (the definition of `Φ(u,z,v)`), frozen as in
`reports/WL-words-phi.md` §4 (W-L: hidden variables, canonical term set `(𝔣, 𝔯, 𝔠, 𝔟, 𝔞)`, cost
`κ1–κ10`, the definition §4.5), written in the **placement form** of `reports/WD-geometry.md`
§2.1–§2.3 (W-D: pieces, padded spans, supports, validity (V1)–(V6), weights after the four
localizations), as decided by `simplify/spincore/G8-readout-B25-B26-D6.md` S7 ("Formalize Φ directly
as Σ over valid placements of products of local piece weights. Apply the four localizations
((B22), (A20), W_q, (Z12)) inside the definition") — with W_q removed (R-21, CORRECTED-DAG NEW-4)
and, by R-02 (`phase0/R02-DECISION.md` §0 item 4), **with** `v`, `θ_v`, `D_O(v)`, `κ9` and the (Z12)
emissions inside Φ.

Binding conventions encoded here:
* **Convention P** (CORRECTIONS R-AC1, R-G1): `ℓ₀ = 1`; an item with specified span `[f, l]` has
  padded span `π = [f − ℓ₀, l + g − ℓ₀]`; (ConvP.1) the gap rule is disjointness of padded spans
  (proved: `padIv_disjoint_iff`).
* **R-AC5**: κ3 of a wall terminal is only the stretch part `μ_wall − f + ℓ₀`.
* **(B22)** (`placement.md` §3): "For a finite `h` add `[i+1,i+h]` to its support in either sign
  choice. For the positive choice forbid marks through `h−1`, for the negative choice through `h`."
* **A20-fin** (R-20, binding decision (5)): the (A20) pairs are the finite grid law of
  `SCAn.A20` (`a20Wt`, `a20X`, `a20Y`, root, proved exact for all moments `≤ M`) — not G8 S9.
* **S7 / (L3)**: a recorded interval that has the implicit shape needs an incoming arrow
  (`packets.md` §4: "If an interval would be implicit except for an incoming arrow, that arrow
  certifies the joined record").

**Statement review v1** (design log §12): rows carry their term data (P2 (i)); (A20) multiplicities
take the path and hidden data (P2 (ii)); (V5) is pairwise along arrows (P2 (iii)); the term set is
taken at the horizon `t` of the path (supports in `[0, t]`, P4 (a)); provenance includes
`u`-degree = summed original degree (P4 (b)).

## What is concrete, what is input (judgment call J1 of the design log)

Concrete (definitions below): constants and Convention P; rows `RowD` with their (K10) choice,
their coefficient term (D6c: (N16), short window, (U2), (U4), (Z4) change), their (B22)
alternative and arrow target; interval records `IRec` (preceding stretch + terminal, built from
the D6a records `Rec` of `SCPhiWords`); padded spans, marks, supports, forbidden windows; the
implicit shape; the cost `κ1–κ10` (`IRec.cost`); provenance from the D6a execution
(`IRec.ProvOK`); validity (V1), (V3), (V4), (L3); forbiddance and permanent forbiddance; the
weight polynomials; the (A20)-fin factor; and **Φ** (`phi`, `phiCoef`).

Input (`PhiIn`, data only, no `Prop` field): the finite universe `U` of interval records, the
permanent padded obstacle set, the (A20) tag multiplicities (per path and hidden data), the
pairwise filter tests between a record and the records its arrows name (computed from the
`Filter.FGeom` of the path), the hidden law of the non-(A20) hidden data
(W-L §4.2: σ, cube, status table, redraw, phases `ρ_q`, thresholds `θ_v`; continuous laws allowed),
and the local values `val` (node **D6-VALS**: the spin-level content of words (W4)–(W8) under the
β-average of repair A, (K10) row values, the split values, `K_Γ`, `D_O(v)`, the (Z12) emissions).
These are definitional nodes of the spin-core clusters (design log §4.3); nothing here asserts
anything about them.
-/

namespace CritFPTAS.SC.Phi

open Finset

/-! ## 1. Constants (`phase0/PARAMS-SC.md` frozen names) -/

/-- The fixed constants of D6: `g = B.g` (minimum gap), `Bbuf = B_buf`, `Blast = B` (the (K1)
last-piece depth), `Dc` (contact radius `D_c ≤ D0cov + 1`), `c₁ = c1WL` (span per unit degree of
the original intervals), `Hc` (the retained cutoff `H_ret`), `ε0 = B.eps0A20`, `M20` (the A20-fin
truncation degree, at least the instance multiplicity). -/
structure PhiConst where
  g : ℕ
  Bbuf : ℕ
  Blast : ℕ
  Dc : ℕ
  c₁ : ℕ
  Hc : ℕ
  ε0 : ℝ
  M20 : ℕ

/-- The side conditions (`words.md` §1 "g ≥ 6"; A-c A2 / cover §1 "g > 4B_buf + 4"; R04 §2.3
"`D_c ≥ 1`"; R04 §2.3 "`B_buf ≥ B + D_c` already gives `β ≥ 3B_buf + D_c + 3`"; `ε0 > 0`). -/
def PhiConst.Ok (K : PhiConst) : Prop :=
  6 ≤ K.g ∧ 4 * K.Bbuf + 4 < K.g ∧ 1 ≤ K.Dc ∧ K.Blast + K.Dc ≤ K.Bbuf ∧ 0 < K.ε0

/-- **`ℓ₀ = 1`** (Convention P, R-G1: "exactly ℓ₀ = 1 time on the left"). -/
def ell0 : ℕ := 1

/-- **The padded span** `π = [f − ℓ₀, l + g − ℓ₀]` of an item with specified span `[f, l]`
(R-AC1). -/
def padIv (g f l : ℕ) : Finset ℕ := Icc (f - ell0) (l + g - ell0)

/-- **The (I2) buffer** `β = 4B_buf + 3 − B` (R04 §5.2; CORRECTIONS R-F). -/
def PhiConst.beta (K : PhiConst) : ℕ := 4 * K.Bbuf + 3 - K.Blast

/-- **(ConvP.1)**: for items with `1 ≤ f₁ ≤ l₁ < f₂ ≤ l₂` and `g ≥ 1`, the padded spans are
disjoint iff there are at least `g` unused positions between the specified spans (the gap rule of
`SCPhiWords.GapRule`). -/
theorem padIv_disjoint_iff {g f₁ l₁ f₂ l₂ : ℕ} (hg : 1 ≤ g) (hf₁ : 1 ≤ f₁) (h₁ : f₁ ≤ l₁)
    (h₁₂ : l₁ < f₂) (h₂ : f₂ ≤ l₂) :
    Disjoint (padIv g f₁ l₁) (padIv g f₂ l₂) ↔ l₁ + g < f₂ := by
  unfold padIv ell0
  constructor
  · intro hd
    by_contra hlt
    rw [not_lt] at hlt
    have hm : f₂ - 1 ∈ Icc (f₁ - 1) (l₁ + g - 1) := by
      simp only [mem_Icc]; omega
    have hm' : f₂ - 1 ∈ Icc (f₂ - 1) (l₂ + g - 1) := by
      simp only [mem_Icc]; omega
    exact (Finset.disjoint_left.mp hd) hm hm'
  · intro hlt
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [mem_Icc] at hx hx'
    omega

/-! ## 2. Rows, coefficient terms, alternatives, arrows (D6b–D6d) -/

/-- **(K10) row choices** (W-L §4.3 item 2: "Each row is a forecast `b_i`, a stopped scalar `c_i`, a
physical output, an auxiliary output, or a matrix row `(q,e)`"). -/
inductive RowCh
  | fore
  | stop
  | phys
  | aux
  | mat
  deriving DecidableEq, Repr

/-- **The coefficient term of a row** (D6c; W-D §2.1: "either the *static* term (`B_i` of (N16),
`B_ig` of (U4), `K_Γ(∞)` or the pre-shortening value), or one *non-static* term: `A_i(r)` or `E_i(r)`
of (N16); a short-window term `J_i`; a (U2) low/high piece; an (U4) correction `E_{ig,r}`; … or a
(Z4) change `D_O`"; W-L §4.3 item 3: "(answer before (Z1)) + D_O(v)"). The (B22) alternative is
recorded separately (`RowD.alt`). -/
inductive CTerm
  | static
  | n16A (r : ℕ)
  | n16E (r : ℕ)
  | shortJ
  | u2lo
  | u2hi (r : ℕ)
  | u4E (g r : ℕ)
  | z4
  deriving DecidableEq, Repr

/-- **A row** (projection §3; W-L §4.3 items 2–5): issuing position, (K10) choice, coefficient term,
(B22) alternative `(h, ±)` on a short label (`none` = `K_Γ(∞)` or not a short label; `true` = the
positive choice), the edges of the trajectory union supplied to the row (κ6, "read per row",
W-L Φ3), the actual (N4) cap `ρ_i` of a change (κ9), the query range of a (U2) low term (κ10), and
the arrow target (the mark of the receiving owner) of a demand or a matrix input (cover §3).

**Term data (statement review v1, P2 (i)).** W-L §4.3 items 2 and 5 distinguish terms by their
(K10) output data, their supplied trajectories and their arrows; so does the row record, so that
terms differing only in these data are distinct records: the slot `x` of a directional output, the
heat-bath site and the phase tag of an output, the matrix output and input `(q, e)` of a matrix row,
the supplied trajectories / genuine legs (vertex lists; vertices of `G` coded in `ℕ`), the (A20) tag
of a demand (a vertex, W-L §4.2), and for an arrow its declared set (a star `N[v_k]` or a ball around
a trajectory vertex, cover §2, coded in `ℕ`) and its named witness (cover §4). They default to
"absent". κ6 stays the count `traj` of trajectory edges (D6-UNIV: `traj` = the number of edges of
the union of `legs`). -/
structure RowD where
  pos : ℕ
  ch : RowCh
  term : CTerm
  alt : Option (ℕ × Bool)
  traj : ℕ
  rho : ℕ
  qry : ℕ
  tgt : Option ℕ
  slot : Option ℕ := none
  site : Option ℕ := none
  phase : Option ℕ := none
  matIO : Option (ℕ × ℕ) := none
  legs : List (List ℕ) := []
  tag : Option ℕ := none
  decl : Option ℕ := none
  wit : Option ℕ := none
  deriving DecidableEq, Repr

namespace RowD

/-- The (B22) support window `[i+1, i+h]` ("in either sign choice"). -/
def suppWin (r : RowD) : Finset ℕ :=
  match r.alt with
  | some (h, _) => Icc (r.pos + 1) (r.pos + h)
  | none => ∅

/-- The (B22) forbidden window ("For the positive choice forbid marks through `h−1`, for the
negative choice through `h`"). -/
def forbWin (r : RowD) : Finset ℕ :=
  match r.alt with
  | some (h, true) => Icc (r.pos + 1) (r.pos + h - 1)
  | some (h, false) => Icc (r.pos + 1) (r.pos + h)
  | none => ∅

/-- A static row without demand (W-D §2.2: "every row uses its static term"; forecasts and stopped
scalars have no legs and no demand). -/
def isStatic (r : RowD) : Bool :=
  decide (r.term = .static) && r.alt.isNone && r.tgt.isNone &&
    (decide (r.ch = .fore) || decide (r.ch = .stop))

/-- **The row charges κ6–κ10** (W-L §4.4): κ6 the trajectory edges; κ7 `1 + h` for a finite (B22)
alternative, **both signs**; κ8 `1 + r` for each level correction `A_i(r)`, `E_i(r)`, `E_{ig,r}`,
`C^hi_r`; κ9 `1 + ρ_i` for a change `D_O`; κ10 the query range of a (U2) low term. -/
def kappa (r : RowD) : ℕ :=
  r.traj +
  (match r.alt with
    | some (h, _) => 1 + h
    | none => 0) +
  (match r.term with
    | .n16A r' => 1 + r'
    | .n16E r' => 1 + r'
    | .u2hi r' => 1 + r'
    | .u4E _ r' => 1 + r'
    | _ => 0) +
  (match r.term with
    | .z4 => 1 + r.rho
    | _ => 0) +
  (match r.term with
    | .u2lo => r.qry
    | _ => 0)

end RowD

/-! ## 3. Interval records (pieces and names) -/

/-- **An interval record** (cover §1; W-D §2.1: "An **interval** is a maximal chain of stopped
scalars concatenated to the next mark, followed by its terminal word or wall"): the D6a records of
the stretch members (stopped D words) with their pivots, the terminal's D6a record (for a wall: its
span), the terminal's kind and mark `μ`, the terminal slot (the slot `x` of a class-D name,
`readout.md:72`), all rows of the interval (stretch links and terminal; W-L §4.3 item 2), the added
decoration length of a wall (κ4), the `(ζ, x, w)`-multidegree, the auxiliary degree of a record
(`packets.md:27`), and the sign `ε` ((W7), (B22), determinant cycles). -/
structure IRec (d : ℕ) where
  str : List (Rec d)
  strPiv : List ℕ
  term : Rec d
  tkind : OKind
  tmark : ℕ
  tslot : Fin d
  rows : List RowD
  dec : ℕ
  udeg : ℕ × ℕ × ℕ
  aux : ℕ
  sgn : Bool
  deriving DecidableEq

namespace IRec

variable {d : ℕ} (K : PhiConst) (I : IRec d)

/-- First specified position. -/
def first : ℕ :=
  match I.str with
  | r :: _ => r.s
  | [] => I.term.s

/-- Last specified position. -/
def last : ℕ := I.term.e

/-- **The padded span** of the interval (cover §1 with Convention P: "single word, or preceding
stretch plus terminal, with filled internal gaps"). -/
def pad : Finset ℕ := padIv K.g I.first I.last

/-- The marks: stretch pivots and the terminal mark (cover §1: "A mark of a D word is its issuing
pivot … an O or P word's mark is its first path site, possibly the predecessor pin"). -/
def marks : Finset ℕ := insert I.tmark I.strPiv.toFinset

/-- The (B22) support windows of the rows. -/
def wins : Finset ℕ := (I.rows.map RowD.suppWin).foldr (· ∪ ·) ∅

/-- The (B22) forbidden windows of the rows. -/
def forb : Finset ℕ := (I.rows.map RowD.forbWin).foldr (· ∪ ·) ∅

/-- The arrow targets (marks of receiving owners). -/
def tgts : Finset ℕ := (I.rows.filterMap RowD.tgt).toFinset

/-- **The time support** (W-D §2.1: "its padded span, with the internal gaps of a preceding stretch
filled; plus every (B22) window `[i+1, i+h]` of the alternatives chosen in it"; R-G2(ii): the
W-support = the set defining maximal components; arrows join their endpoints through the target's
mark). -/
def supp : Finset ℕ := I.pad K ∪ I.wins ∪ I.tgts

/-- **The implicit shape** (W-D §2.2: "its terminal is a free word (O, P or D), not a wall; every row
uses its static term; no arrow … leaves any of its declared sets …; it carries no (Z1) change and no
decoration"); the incoming-arrow clause is the validity condition (L3). -/
def implicitShape : Bool :=
  decide (I.tkind ≠ .wall) && I.rows.all RowD.isStatic && decide (I.dec = 0) && decide (I.aux = 0)

/-- Summed original degree `k` of the interval. -/
def kDeg : ℕ := (I.str.map (·.deg)).sum + I.term.deg

/-- Summed continuation length `l` of the interval. -/
def lCont : ℕ := (I.str.map (·.l)).sum + I.term.l

/-- `G`: the distance from the first D issuer of the preceding stretch to its final stop (the
terminal's mark), `0` for the empty stretch (`readout.md` §2). -/
def Gst : ℕ :=
  match I.strPiv with
  | i₁ :: _ => I.tmark - i₁
  | [] => 0

/-- **The cost** `κ1 + … + κ10` with unit coefficients (W-L §4.4 table, A-c R-AC5): κ1 the total
`u`-degree; κ2 the continuation steps; κ3 the padded span length (for a wall terminal only the
stretch part `μ_wall − f + ℓ₀`); κ4 the added decoration length; κ5 the number of (K10) rows;
κ6–κ10 per row (`RowD.kappa`). -/
def cost : ℕ :=
  (I.udeg.1 + I.udeg.2.1 + I.udeg.2.2) + I.lCont +
  (if I.tkind = .wall then I.tmark + ell0 - I.first else (I.pad K).card) +
  I.dec + I.rows.length + (I.rows.map RowD.kappa).sum

end IRec

/-- The owner kind of a completed D6a state. -/
def kindOf {d : ℕ} : WSt d → OKind
  | .CO .. => .O
  | .CP _ => .P
  | .CD _ => .D
  | _ => .wall

/-- **Provenance from a final D6a configuration** (W-L §4.3 item 1: "𝔣, the final placement …
produced … by the canonical reduction of §2"): the stretch members are consecutive completed `D`
words (with their pivots) of the final configuration `f`, immediately followed by the terminal: a
completed free word (mark = its pivot for `D`, its first site or the predecessor pin for `O`, `P`)
or a (decorated) obstacle (mark its first site or the predecessor pin).  The `u`-degree of the
record is its summed original degree (W-L §4.4 table: "κ1 | total u-degree of τ (= total input
degree k)"; statement review v1, P4 (b)). -/
def IRec.FromFinal {d : ℕ} (I : IRec d) (f : List (Item d)) : Prop :=
  I.udeg.1 + I.udeg.2.1 + I.udeg.2.2 = I.kDeg ∧
  ∃ (pre suf : List (Item d)) (ws : List (WWord d)),
    (∀ x ∈ ws, ∃ j, x.st = .CD j) ∧ I.str = ws.map (·.toRec) ∧
    I.strPiv = ws.map (fun x => x.st.cdPiv.getD 0) ∧
    ((∃ tw : WWord d, f = pre ++ ws.map .wd ++ .wd tw :: suf ∧ tw.toRec = I.term ∧
        tw.st.unfinished = false ∧ I.tkind = kindOf tw.st ∧
        (match tw.st.cdPiv with
          | some j => I.tmark = j
          | none => I.tmark + 1 = tw.s ∨ I.tmark = tw.s)) ∨
      (∃ a b att, f = pre ++ ws.map .wd ++ .ob a b att :: suf ∧ I.tkind = .wall ∧
        I.term.s = a ∧ I.term.e = b ∧ (I.tmark + 1 = a ∨ I.tmark = a)))

/-- **Provenance** of an interval record: it comes from a final configuration of the D6a execution
of a valid initial configuration (constants `g`, `c₁`). -/
def IRec.ProvOK {d : ℕ} (K : PhiConst) (I : IRec d) : Prop :=
  ∃ src f : List (Item d), InitOK K.g K.c₁ src ∧ some f ∈ finals K.g src ∧ I.FromFinal f

/-! ## 4. The input bundle (node D6-VALS and the universe; data only) -/

/-- **The inputs of Φ that this round does not construct** (design log §4.3, each with its owner):
* `Hid`, `μH`: the non-(A20) hidden data and their law (W-L §4.2: σ ~ μ_{G,λ_c}, the cube, the
  status table, the redraw, the phases `ρ_q`, the thresholds `θ_v`; SC-PROJECTION, SC-SHORTENING);
* `U`: a finite universe of interval records containing the term set (D6-UNIV);
* `obs`: the union of the padded permanent obstacles at the path (words §1, §5);
* `Tag`, `dem`, `oth`: the (A20) tags (vertices of `G`, W-L §4.2), with "`X` applied at demands, `Y`
  at other sets' tags" multiplicities of a record (W-L §4.3 item 5; SC-COVER); they depend on the
  path and the hidden data, since declared sets are path-dependent stars and trajectory balls
  (cover §2) (statement review v1, P2 (ii));
* `filt`: the cover §4 filter tests as a function of **pairs** of records (statement review v1,
  P2 (iii)): `filt p η I J` is the product of the tests between the rows of `I` and the named record
  `J` of their arrows ((U-a), (U-b) read the demand's prefix in `I` and the named prefix and position
  in `J`), and `filt p η I I` the tests of `I` against declared sets of its own interval (self-hit);
  `Filter.FGeom.filterInd` of the path's `FGeom` (node FGEOM; Lemma F);
* `val`: the local value of a record at the path, hidden data and `v` (D6-VALS: the β-averaged
  formal coefficients and spin multipliers of words, (K10) row values, split values, `K_Γ`,
  `D_O(v)` and the (Z12) emissions, the retained level). -/
structure PhiIn (d : ℕ) (Pth : Type) where
  Hid : Type
  [msH : MeasurableSpace Hid]
  μH : MeasureTheory.Measure Hid
  U : Finset (IRec d)
  obs : Pth → Finset ℕ
  Tag : Type
  [fTag : Fintype Tag]
  [dTag : DecidableEq Tag]
  dem : Pth → Hid → IRec d → Tag → ℕ
  oth : Pth → Hid → IRec d → Tag → ℕ
  filt : Pth → Hid → IRec d → IRec d → Prop
  val : Pth → IRec d → Hid → ℂ → ℂ

attribute [instance] PhiIn.msH PhiIn.fTag PhiIn.dTag

namespace PhiIn

variable {d : ℕ} {Pth : Type} (K : PhiConst) (In : PhiIn d Pth)

/-- The (A20)-fin hidden data: one grid atom per tag (`SCAn.A20`). -/
abbrev A20H := In.Tag → Fin (2 * K.M20 + 1) × Fin (2 * K.M20 + 1)

/-- The (A20)-fin law: the product of the grid weights over the tags. -/
noncomputable def a20Law (a : In.A20H K) : ℝ :=
  ∏ τ, SCAn.A20.a20Wt K.ε0 (SCAn.A20.a20C K.ε0) K.M20 (a τ)

/-- **The (A20) factor of a record** (W-L §4.3 item 5: "The factor X is applied at demands, Y at
other sets' tags"): `∏_τ X_τ^{m_τ} Y_τ^{n_τ}` with the grid atoms. -/
noncomputable def a20Fac (p : Pth) (I : IRec d) (η : In.Hid) (a : In.A20H K) : ℂ :=
  ∏ τ, SCAn.A20.a20X (SCAn.A20.a20C K.ε0) K.M20 (a τ) ^ In.dem p η I τ *
    SCAn.A20.a20Y K.ε0 K.M20 (a τ) ^ In.oth p η I τ

/-- The `u`-monomial `ζ^a x^b w^e` in the readout variables `y = (ζ, x, w, z, v, e)`. -/
noncomputable def monoU (δ : ℕ × ℕ × ℕ) : MvPolynomial (Fin 6) ℂ :=
  MvPolynomial.X 0 ^ δ.1 * MvPolynomial.X 1 ^ δ.2.1 * MvPolynomial.X 2 ^ δ.2.2

/-- The sign `ε ∈ {±1}`. -/
def sgnC (b : Bool) : ℂ := if b then -1 else 1

/-- **The weight of a record** (W-L §4.5: "`ε_τ · u^{deg τ} · z^{cost τ} · W_τ(v; P,J,π,H)`"), at the
path `p`, hidden data `(η, a)` and `v`, with its auxiliary degree in `e = y 5`. -/
noncomputable def wFun (p : Pth) (I : IRec d) (η : In.Hid) (a : In.A20H K) (v : ℂ) :
    MvPolynomial (Fin 6) ℂ :=
  MvPolynomial.C (sgnC I.sgn * In.val p I η v * In.a20Fac K p I η a) * monoU I.udeg *
    MvPolynomial.X 3 ^ I.cost K * MvPolynomial.X 5 ^ I.aux

/-- The recorded universe at horizon `t`: records with provenance whose support lies in the path
positions `[0, t]` (statement review v1, P4 (a): positions beyond `t` do not exist on a path of
length `t`, and `toSite` is injective on `[0, t]`). -/
noncomputable def pieceSet (t : ℕ) : Finset (IRec d) := by
  classical exact In.U.filter fun I => I.ProvOK K ∧ I.supp K ⊆ range (t + 1)

/-- The names: records of the universe at horizon `t` with the implicit shape. -/
noncomputable def nameSet (t : ℕ) : Finset (IRec d) := by
  classical exact (In.pieceSet K t).filter fun I => I.implicitShape = true

end PhiIn

/-! ## 5. Validity, forbiddance, Φ -/

variable {d : ℕ} {Pth : Type}

/-- **Validity of a recorded configuration** (W-D §2.1 (V1), (V3), (V4), (V5); (L3)):
* (V1) "the padded spans are pairwise disjoint" (distinct indices; equal records at distinct
  indices conflict, "The same applies to different alternatives of one item");
* (V3) "every chosen (B22) alternative satisfies its absence test" (`placement.md` §3: "Conflict with
  another item now includes either item forbidding a mark of the other"; own marks included);
* (V4) "every demand has exactly one arrow": every physical, auxiliary or matrix row carries its
  arrow target, and the receiving owner is present;
* (V5) the cover §4 filters (`filt`, Lemma F), on the recorded family: for every record and every
  record named by one of its arrows (its mark is an arrow target), and for every record with itself
  (statement review v1, P2 (iii));
* (L3) a recorded implicit-shaped interval has an incoming arrow.
(V2) (stops at the next mark) is internal to the stretch record; (V6) cutoffs are applied to the
retained form (D7). -/
def ValidR {ι : Type*} (K : PhiConst) (π : ι → IRec d) (filt : IRec d → IRec d → Prop)
    (R : Finset ι) : Prop :=
  (∀ i ∈ R, ∀ j ∈ R, i ≠ j → Disjoint ((π i).pad K) ((π j).pad K)) ∧
  (∀ i ∈ R, ∀ j ∈ R, Disjoint (π j).marks (π i).forb) ∧
  (∀ i ∈ R, ∀ r ∈ (π i).rows, r.ch = .phys ∨ r.ch = .aux ∨ r.ch = .mat → r.tgt.isSome) ∧
  (∀ i ∈ R, ∀ a ∈ (π i).tgts, ∃ j ∈ R, j ≠ i ∧ (π j).tmark = a) ∧
  (∀ i ∈ R, ∀ j ∈ R, (i = j ∨ (π j).tmark ∈ (π i).tgts) → filt (π i) (π j)) ∧
  (∀ i ∈ R, (π i).implicitShape = true → ∃ j ∈ R, (π i).tmark ∈ (π j).tgts)

/-- **A recorded piece forbids an implicit name** (W-D §2.2: "its padded support meets a recorded
padded support; a mark of `a` lies in the exclusion window of a chosen (B22) alternative of `R`"),
or the name's mark is an arrow target of the piece. -/
def ForbidsR (K : PhiConst) (I a : IRec d) : Prop :=
  ¬ Disjoint (a.pad K) (I.pad K) ∨ ¬ Disjoint a.marks I.forb ∨ a.tmark ∈ I.tgts

/-- **Permanent forbiddance** (W-D §2.2: "its padded support violates a permanent-obstacle test
(packets.md §5)"): the padded span meets the padded permanent obstacles. -/
def PermForbR (K : PhiConst) (obs : Finset ℕ) (a : IRec d) : Prop := ¬ Disjoint (a.pad K) obs

/-- **Validity of a placement `(R, D)`** (W-D (L2): "every record is internally valid; `D(𝔭)` is
padded-disjoint; no member of `D(𝔭)` is forbidden by the recorded part"). -/
def PValidR {ι κ : Type*} (K : PhiConst) (π : ι → IRec d) (ρ : κ → IRec d)
    (filt : IRec d → IRec d → Prop) (obs : Finset ℕ) (R : Finset ι) (D : Finset κ) : Prop :=
  ValidR K π filt R ∧ ((D : Set κ).Pairwise fun a b => Disjoint ((ρ a).pad K) ((ρ b).pad K)) ∧
    ∀ a ∈ D, ¬ (PermForbR K obs (ρ a) ∨ ∃ i ∈ R, ForbidsR K (π i) (ρ a))

namespace PhiIn

variable (K : PhiConst) (In : PhiIn d Pth)

open Classical in
/-- **The placement sum at fixed path and hidden data** (W-D §2.1: "Then the retained coefficient
of Φ(u,z,v) of (B25) equals `E_{h₀} Σ_𝔭 w(𝔭; h₀)`"), as a polynomial in `(u, z, e)` for fixed `v`:
`Σ_{(R, D) valid} ∏_{I ∈ R} w(I) ∏_{a ∈ D} w(a)`, over the records at horizon `t`. -/
noncomputable def phiPoly (t : ℕ) (p : Pth) (η : In.Hid) (a : In.A20H K) (v : ℂ) :
    MvPolynomial (Fin 6) ℂ :=
  ∑ R ∈ (In.pieceSet K t).powerset, ∑ D ∈ (In.nameSet K t).powerset,
    if PValidR K id id (In.filt p η) (In.obs p) R D then
      (∏ I ∈ R, In.wFun K p I η a v) * ∏ J ∈ D, In.wFun K p J η a v
    else 0

/-- Substitution `y ↦ (u, z, v, 1)`. -/
noncomputable def evalAt (u : Fin 3 → ℂ) (z v : ℂ) : Fin 6 → ℂ := ![u 0, u 1, u 2, z, v, 1]

/-- **Φ (node D6)** (`combination.md` preamble; W-L §4.5:
`Φ(u,z,v)(P,J,π) := M_T(P)·c_*·U(P) · E_H [ Σ_{τ∈𝒯(P,J)} ε_τ · u^{deg τ} · z^{cost τ} · W_τ(v; P,J,π,H) ]`),
in placement form: `ext` is the exterior factor `M_T c_* U` (M1's `maskV · cstar · dampU`), the
expectation is over the hidden data `η ~ μH` and the (A20)-fin atoms; `t` is the length of the
path `p`. -/
noncomputable def phi (t : ℕ) (ext : ℝ) (p : Pth) (u : Fin 3 → ℂ) (z v : ℂ) : ℂ :=
  (ext : ℂ) * ∫ η, ∑ a : In.A20H K, (In.a20Law K a : ℂ) *
    MvPolynomial.aeval (evalAt u z v) (In.phiPoly K t p η a v) ∂In.μH

/-- The exponent of `u^α z^k` (auxiliary exponent `0`, `v` exponent `0`). -/
noncomputable def expUZ (α : ℕ × ℕ × ℕ) (k : ℕ) : Fin 6 →₀ ℕ :=
  Finsupp.single 0 α.1 + Finsupp.single 1 α.2.1 + Finsupp.single 2 α.2.2 + Finsupp.single 3 k

/-- Setting the auxiliary variable `e = y 5` to one. -/
noncomputable def setE1 : MvPolynomial (Fin 6) ℂ →ₐ[ℂ] MvPolynomial (Fin 6) ℂ :=
  MvPolynomial.aeval fun i : Fin 6 => if i = 5 then (1 : MvPolynomial (Fin 6) ℂ) else MvPolynomial.X i

/-- **`[u^α z^k] Φ` as a function of `v`** (the field `Φv` of M2's `RDModel`, "including the exterior
factor `M_T c_* U`"). -/
noncomputable def phiCoef (t : ℕ) (ext : ℝ) (p : Pth) (α : ℕ × ℕ × ℕ) (k : ℕ) (v : ℂ) : ℂ :=
  (ext : ℂ) * ∫ η, ∑ a : In.A20H K, (In.a20Law K a : ℂ) *
    AddMonoidAlgebra.coeff (setE1 (In.phiPoly K t p η a v)) (expUZ α k) ∂In.μH

end PhiIn

end CritFPTAS.SC.Phi
