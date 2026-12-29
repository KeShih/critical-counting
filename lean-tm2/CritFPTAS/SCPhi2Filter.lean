import CritFPTAS.SCPhi2Const
import CritFPTAS.SCPhiFilter
import CritFPTAS.Probe2LAYOUTTree

/-!
# D6 round 2: filters, the (K4) case list, the stretch stop and the D6e layout (`SCPhi2Filter`)

Obligation `d6phi2`.  Design log: `reports/SCPHI2-design.md` §§3–4.  Versioned definitions
alongside the v1 file `SCPhiFilter` (never edited).

## Changes applied

* **D-1** (round 1): `FG9s S K m t := t ≤ S(m + K)` (slope form) replaces the lumped v1 `FG9`.
* **D-2** (round 1): `filterInd2` carries a **third record list**, the (G9) records `(r_a, A, r_r, L)` of
  unshifted ordinary arrivals at another word (arm length `m = |A| − 1`, receiving depth
  `t = |L| − 1`).  It is a function of records only (as v1 `filterInd`), so it is applied on the
  common label list before the (U2)/(B22)/(Z4)/Fourier splits (R04 §6 item 6).  `IsG9W` is the
  genuineness predicate of such a record (R04 §4.9; LemmaE′ scope: the receiving word is **another**
  word, PROBE2-SYNTHESIS §1.1 A2).
* **D-3** (round 1, G9 R5 / PRED P2): `FGeom2` adds the **time-blind tested set** `O_*` (a field of
  the path geometry, hence fixed before the (K10) row choices, which are not part of `FGeom`), with
  `tested r = O_*` at D rows and `O_* ∖ W′` at O/P rows; `reached` includes stopped roots and every
  regular root (the slot root included) is tested — both by definition.  The v1 (D4*) fields and the
  strengthened `F_sh` are kept (v1 `FFacts`, `Fsh`).
* **D2-6** (A6/A4 R-A6-5): the stop of every **stretch link** is exactly the next mark
  (`strStop`: the pivot for a D owner, `α_Ω − 1` for O/P/wall).  Scope: stretch links only; the
  (B22) prescribed stops stay parameters of the (K4) case list.
* **D2-5** (LAYOUT L6, replaces round-1 D-4): ONE (K4) case list `k4case2`, exhaustive by definition
  (an if-chain), parametric in the stop `g`.
* **D2-4** (LAYOUT L2, L4, L5, replaces round-1 D-5): the layout of one 4-balanced tree `T⁰` is the
  function `layoutT0 L b T⁰` (L2: a function of `T⁰` only; L4: deterministic, regular ⇔
  `mn ≥ L+b+2`; L5: one tree at a time); shortened/promoted trees inherit it (`inheritLayout`).

Reused: v1 `Filter.FGeom`, `FGeom.Fun`, `FGeom.Fsh`, `FGeom.IsLegPrefix`, `FGeom.filterInd`,
`Filter.IsWalk`, `OKind`; `Probe2Layout.PTree`, `PTree.mn`, `PTree.sub`, `PieceKind`, `lamK`, `la`
(probe round 2, `Probe2LAYOUTTree`/`Probe2LAYOUTCore`).
-/

namespace CritFPTAS.SC.Phi

namespace Filter

variable {V : Type*}

namespace FGeom

variable [DecidableEq V] (X : FGeom V)

/-- **The (G9) test in slope form** (D-1; round-1 synthesis §3.1: "`def FG9 (S K m t : ℕ) : Prop :=
t ≤ S * (m + K)`"; `geometry.md:91` "`t ≤ C_1(1+m)`" frozen affine, G9-VERDICT R1). -/
def FG9s (S K m t : ℕ) : Prop := t ≤ S * (m + K)

/-- **A genuine (G9) record** `(r_a, A, r_r, L)` (R04 §1.5: "kept only for an ordinary arriving row
with arm length `m` at an unshifted witness of receiving depth `t`"; §4.9: "Let the arriving row be
ordinary, issued at `o`, with main leg of length `m` ending at `z`. Let the receiving prefix end at
`w = L′_t`, on a leg of a row of a word `W′` different from the arriving word"; the contact
`dist(z, w) ≤ D_c`): `A` is a main leg of the ordinary (non-D) row `r_a`, `L` a leg prefix of a row
`r_r` of **another** word (LemmaE′: intra-word arrivals have depth 0 and are not (G9) records), and a
walk of at most `D_c` edges joins the end of `A` to the end of `L`.  **Scope (statement review NIT
(3)):** "unshifted" (R04 §1.5) is not encoded here; it is harmless for `filter_exact2` (the factor
only removes records), and restricting the (G9) list to unshifted witnesses is owed by the owner of
the (G9) record list (SC-COVER). -/
def IsG9W (Dc : ℕ) (ra : X.Row) (A : List V) (rr : X.Row) (L : List V) : Prop :=
  A ∈ X.main ra ∧ ¬ X.isD ra ∧ X.owner ra ≠ X.owner rr ∧ X.IsLegPrefix rr L ∧
    ∃ κ : List V, IsWalk X.G κ ∧ κ.head? = A.getLast? ∧ κ.getLast? = L.getLast? ∧
      κ.length ≤ Dc + 1

/-- The (G9) test of one record: `t ≤ S(m + K)` with `m = |A| − 1`, `t = |L| − 1`. -/
def g9Pass (S K : ℕ) (z : X.Row × List V × X.Row × List V) : Prop :=
  FG9s S K (z.2.1.length - 1) (z.2.2.2.length - 1)

/-- **The filter indicator, version 2** (D-2): the v1 product of `F_un` over unshifted records and
`F_sh` over shifted records, times the **(G9) factor** over the (G9) records — a function of records
only. -/
noncomputable def filterInd2 (Dc S K : ℕ) (un : List (X.Row × X.Row × List V × List V))
    (sh : List (X.Row × List V × ℕ)) (g9 : List (X.Row × List V × X.Row × List V)) : ℕ := by
  classical
  exact if (∀ x ∈ un, X.Fun Dc x.1 x.2.1 x.2.2.1 x.2.2.2) ∧ (∀ y ∈ sh, X.Fsh y.1 y.2.1 y.2.2) ∧
      (∀ z ∈ g9, X.g9Pass S K z) then 1 else 0

/-- The (G9) factor alone. -/
noncomputable def g9Ind (S K : ℕ) (g9 : List (X.Row × List V × X.Row × List V)) : ℕ := by
  classical
  exact if ∀ z ∈ g9, X.g9Pass S K z then 1 else 0

/-- **`filterInd2 = filterInd · g9Ind`** (**proved**): version 2 is the v1 indicator times the (G9)
factor. -/
theorem filterInd2_eq_mul (Dc S K : ℕ) (un : List (X.Row × X.Row × List V × List V))
    (sh : List (X.Row × List V × ℕ)) (g9 : List (X.Row × List V × X.Row × List V)) :
    X.filterInd2 Dc S K un sh g9 = X.filterInd Dc un sh * X.g9Ind S K g9 := by
  classical
  unfold filterInd2 filterInd g9Ind
  by_cases h1 : (∀ x ∈ un, X.Fun Dc x.1 x.2.1 x.2.2.1 x.2.2.2) ∧ (∀ y ∈ sh, X.Fsh y.1 y.2.1 y.2.2)
  · by_cases h2 : ∀ z ∈ g9, X.g9Pass S K z
    · rw [if_pos ⟨h1.1, h1.2, h2⟩, if_pos h1, if_pos h2]
    · rw [if_neg (fun h => h2 h.2.2), if_pos h1, if_neg h2]
  · rw [if_neg (fun h => h1 ⟨h.1, h.2.1⟩), if_neg h1, zero_mul]

/-- If every (G9) record passes, version 2 equals v1 (**proved**). -/
theorem filterInd2_of_g9 {Dc S K : ℕ} {un : List (X.Row × X.Row × List V × List V)}
    {sh : List (X.Row × List V × ℕ)} {g9 : List (X.Row × List V × X.Row × List V)}
    (h : ∀ z ∈ g9, X.g9Pass S K z) : X.filterInd2 Dc S K un sh g9 = X.filterInd Dc un sh := by
  classical
  rw [filterInd2_eq_mul]
  unfold g9Ind
  rw [if_pos h, mul_one]

/-- **(I4) at a receiving end** (`shortening.md` §1.1, cited by R04 §4.9 "(I4) gives
`dist(w, v_o) ≥ δt − C_Z`"; the (G9) input, node SC-SHORTENING.I4): every walk from the arriving
pivot `v_o` to the receiving end `w` has at least `δt − C_Z` edges. -/
def I4At (δ CZ : ℝ) (o : ℕ) (w : V) (t : ℕ) : Prop :=
  ∀ κ : List V, IsWalk X.G κ → κ.head? = some (X.v o) → κ.getLast? = some w →
    δ * t - CZ ≤ ((κ.length - 1 : ℕ) : ℝ)

end FGeom

/-! ## The path geometry, version 2: the time-blind tested set (D-3) and the stretch stop (D2-6) -/

/-- **The filter record, version 2** (D-3): the v1 `FGeom` plus the tested set `O_*` of the
shortening construction (`shortening.md:30`; G9-VERDICT R5: "a time-blind O_* fixed before (K10)"),
the set `W′` of an O/P row, the regular block roots (the slot root included) and the stopped roots of
the row's trees.  `O_*` is a field of the path geometry and does not see the (K10) choices (which are
not part of the geometry): it is time-blind and fixed before (K10) **by typing**. -/
structure FGeom2 (V : Type*) extends FGeom V where
  Ostar : Set V
  Wp : Row → Set V
  regRoots : Row → Set V
  stoppedRoots : Row → Set V

namespace FGeom2

variable (X : FGeom2 V)

open Classical in
/-- **The tested set of a row** (D-3: "all of O_* at D rows, O_* ∖ W′ at O/P rows"). -/
noncomputable def tested (r : X.Row) : Set V := if X.isD r then X.Ostar else X.Ostar \ X.Wp r

/-- **Reached roots** (D-3: "'reached' includes stopped roots"). -/
def reached (r : X.Row) : Set V := X.regRoots r ∪ X.stoppedRoots r

/-- **Tested roots** (D-3: "every regular root, including the slot root, is tested"). -/
def testedRoots (r : X.Row) : Set V := X.regRoots r

/-- **The stretch-link stop** (D2-6; A6/A4 R-A6-5: "The (K4) stop of every stretch link is
**exactly** the next mark: the pivot for a D owner, `α_Ω − 1` for O/P/wall"; for a D owner the pivot
is its mark, v1 `FFacts.d3_D`).  Scope: stretch links only. -/
def strStop (Ω : X.Own) : ℕ := if X.kind Ω = OKind.D then X.μ Ω else X.α Ω - 1

theorem strStop_D {Ω : X.Own} (h : X.kind Ω = OKind.D) : X.strStop Ω = X.μ Ω := by
  simp [strStop, h]

theorem strStop_ne_D {Ω : X.Own} (h : X.kind Ω ≠ OKind.D) : X.strStop Ω = X.α Ω - 1 := by
  simp [strStop, h]

end FGeom2

end Filter

/-! ## The D6e layout of `T⁰` (D2-4: LAYOUT L2, L4, L5) -/

namespace Layout2

open Probe2Layout

variable {n : ℕ}

/-- **The block rule** (LAYOUT L4: "The rule is deterministic: regular ⇔ `mn_{T⁰} ≥ L+b+2`. No
optional last pieces"; `projection.md:19`). -/
def blockKind (L b : ℕ) (t : PTree n) : PieceKind :=
  if L + b + 2 ≤ t.mn then .regular else .last

/-- All child paths of length `k`. -/
def pathsLen : ℕ → List (List (Fin (n + 1)))
  | 0 => [[]]
  | k + 1 => (List.finRange (n + 1)).flatMap fun i => (pathsLen k).map (i :: ·)

/-- The recursive layout with fuel: a regular root starts a block of depth `L` and the recursion
restarts at its shell sites (`projection.md:19`: "Start recursively at those shell sites"); a
non-regular root is a last piece. -/
def layoutAux (L b : ℕ) : ℕ → PTree n → List (List (Fin (n + 1)) × PieceKind)
  | 0, t => [([], blockKind L b t)]
  | f + 1, t =>
    if 1 ≤ L ∧ L + b + 2 ≤ t.mn then
      ([], .regular) :: (pathsLen L).flatMap fun p =>
        match t.sub p with
        | some s => (layoutAux L b f s).map fun q => (p ++ q.1, q.2)
        | none => []
    else [([], .last)]

/-- **The layout of one 4-balanced tree `T⁰`** (LAYOUT L2: "The layout is a function of **T⁰**
(the capped, balanced tree before (Z1) and before promotions). 'Pin of the test' := leaf of T⁰";
L5: "Each such tree is laid out **separately**"): the piece roots (paths from the root of `T⁰`)
with their kinds.  Fuel `mx T⁰` (each regular step descends `L ≥ 1` levels). -/
def layoutT0 (L b : ℕ) (t : PTree n) : List (List (Fin (n + 1)) × PieceKind) :=
  layoutAux L b t.mx t

/-- **Inheritance** (LAYOUT L2: "A shortened or promoted tree inherits the layout of T⁰, with
stopped roots as last pieces, and **is never re-laid out**"): stopped roots become **last pieces**
(`PieceKind.last`; statement review NIT (2): v0 marked them `.short`, against L2's "as last
pieces"); roots strictly below a stopped root are removed.  Scope: stopping only; promotions (which
change no piece root, L2 "never re-laid out") are not modelled here (owner SC-SHORTENING). -/
def inheritLayout (lay : List (List (Fin (n + 1)) × PieceKind))
    (stopped : List (Fin (n + 1)) → Bool) : List (List (Fin (n + 1)) × PieceKind) :=
  (lay.filter fun q => !(lay.any fun r => stopped r.1 && decide (r.1 <+: q.1) && decide (r.1 ≠ q.1))).map
    fun q => if stopped q.1 then (q.1, .last) else q

/-- The layout is a function of `T⁰` only (L2) — **by definition** (`rfl`). -/
theorem layoutT0_fun (L b : ℕ) (t : PTree n) : layoutT0 L b t = layoutAux L b t.mx t := rfl

end Layout2

/-! ## ONE (K4) case list (D2-5: LAYOUT L6, parametric in the stop) -/

namespace K4

open Probe2Layout

variable {n : ℕ}

/-- The cases of (K4) (`projection.md:66–70`; LAYOUT L6). -/
inductive K4Case
  /-- (a) bounded gap: no positive block boundary within the bound -/
  | a
  /-- (b) a chain root `c_k` (`kL ≤ l_a`) is not regular in `T⁰`, or the chain exits `T⁰` at depth
  `≤ l_a` (this includes a last piece rooted at `a`): `U := 0`, (K3) unchanged -/
  | b
  /-- (c) all chain roots `c_0 … c_{l_a/L}` regular: the switch at the interior shell site `a` -/
  | c
  /-- (d) a stopped chain root above `a` (shortening; the stopped root is a last piece) -/
  | d
  deriving DecidableEq

/-- The natural chain path of depth `k` (child indices `J 0, …, J (k−1)`). -/
def chainPath (J : ℕ → Fin (n + 1)) (k : ℕ) : List (Fin (n + 1)) := (List.range k).map J

/-- The chain root at depth `k·L` is not regular in `T⁰` (L4 rule on its subtree; a missing subtree
counts as non-regular). -/
def notRegAt (L b : ℕ) (T0 : PTree n) (J : ℕ → Fin (n + 1)) (k : ℕ) : Prop :=
  match T0.sub (chainPath J (k * L)) with
  | some s => s.mn < L + b + 2
  | none => True

/-- The natural chain exits `T⁰` at depth `j` (reaches a leaf = a pin of `T⁰`, or leaves it). -/
def exitsAt (T0 : PTree n) (J : ℕ → Fin (n + 1)) (j : ℕ) : Prop :=
  T0.sub (chainPath J j) = some PTree.leaf ∨ T0.sub (chainPath J j) = none

open Classical in
/-- **ONE (K4) case list** (D2-5; LAYOUT L6: "(a) bounded gap. (b) some chain root `c_k`, `kL ≤ l_a`,
is not regular in T⁰ (this **includes a last piece rooted at a**, as in R04's freeze), or the chain
exits T⁰ at depth `≤ l_a`. (c) `c_0…c_{l_a/L}` all regular, so `a` is an interior shell site and
never promoted. (d) a stopped chain root above `a`"; `projection.md:66–70`: "For bounded `g` where
there is no positive such multiple use `U = Y_{u,x} − (p−t_x)V_u` and no residuals. For larger `g`,
if a last piece occurs before that boundary leave (K3) unchanged and take `U = 0`. Otherwise the
successor chain reaches `a` through regular blocks"), **exhaustive by definition**, parametric in the
stop `g` (PROBE2-SYNTHESIS §2.6: "(K4) is parametric in the stop `g ≤ next mark`"): the boundary
depth is `l_a = la L λ` with `λ = (1−ω)g − 4B_buf − 4` (reused `Probe2Layout.la`, `lamK`).
**Precedence (statement review NIT (5)):** when (b) and (d) both apply, (b) wins (the if-chain
order); L6 does not rank them, so this is a recorded judgment call (design log §13). -/
noncomputable def k4case2 (L b Bbuf : ℕ) (ω : ℝ) (g : ℕ) (T0 : PTree n) (J : ℕ → Fin (n + 1))
    (stopped : List (Fin (n + 1)) → Prop) : K4Case :=
  let lA := la L (lamK ω g Bbuf)
  if lA = 0 then .a
  else if (∃ k ≤ lA / L, notRegAt L b T0 J k) ∨ (∃ j ≤ lA, exitsAt T0 J j) then .b
  else if ∃ k ≤ lA / L, stopped (chainPath J (k * L)) then .d
  else .c

/-- In cases (b)–(d) the case list is entered only at a positive boundary depth (**proved**). -/
theorem k4case2_pos {L b Bbuf : ℕ} {ω : ℝ} {g : ℕ} {T0 : PTree n} {J : ℕ → Fin (n + 1)}
    {stopped : List (Fin (n + 1)) → Prop} (h : k4case2 L b Bbuf ω g T0 J stopped ≠ .a) :
    la L (lamK ω g Bbuf) ≠ 0 := by
  intro h0
  apply h
  unfold k4case2
  simp only [h0, if_true]

end K4

end CritFPTAS.SC.Phi
