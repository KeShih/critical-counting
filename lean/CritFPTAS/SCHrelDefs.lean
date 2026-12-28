import CritFPTAS.d6phiFinal
import CritFPTAS.SCTransportFinal

/-!
# SC-GEOMETRY input H-rel and the (G3) first bound: definitions (`SCHrelDefs`, sorry-free)

Obligation `schrel`.  Design log: `formalization/reports/SCHREL-design.md`.  This module is
**sorry-free**: definitions on explicit objects plus a few proved helpers.  It imports only root
modules (`d6phiFinal`: the cover §4 filter record `FGeom`, its invariants `FFacts` and the proved
FILTER lemmas `filter_a`/`filter_b`/`filter_c`; `SCTransportFinal`: PATHCOUNT-N1 with `pairLen`,
`pcN1a`, `n1a_path`).

## Source

* `proof/geometry.md` §2, lines 31–42:
  "* Test the ends of the arriving arm and the target prefix for distance at most `D_0`, a fixed
  constant. The two pivots must be distinct. Require a nonnatural simple route obtained by splicing
  the two prefixes at an intersection, or by a connector of length at most `D_0` between points of
  the two prefixes, retaining their initial parts.
  * At target length `s=0`, allow instead a signed shift of the receiving pivot by a fixed number of
  backbone steps. The arriving endpoint must hit that shifted pivot or a prescribed simple offshoot
  there of length at most `D_0` omitting both backbone edges. Require the end of the initial natural
  run of the arriving arm to be at a different pivot from the shifted target."
  "For each test let `P_ij` be the total mass of compatible pairs, allowing subsets, bounded
  multiplicity, and bounded factors. In the second test relabel the receiver by its shifted
  position, an injection. Then `Σ_ij P_ij ≤ C(1+r+s)^C Z`, …"
* `geometry.md:56`: "After relaxing extra restrictions we may keep just a test of the two named
  prefixes with (G3). This last assertion is an assumption on how the prefix is named. It will be
  checked using precisely the prefixes in §2."
* `proof/cover.md` §4 (the filters) and `reports/simplify/SC-RISK-REGISTER.md` R-04 (three
  construction invariants, the root `FFacts` fields `i1a`, `i2`, `i3`).
* `reports/simplify/probe3/GEOM-VERDICT.md` §6.1 G-6 (H-rel), §6.2 D-NP (NP1–NP4).

## Objects (all fixed definitions; P16)

* `bb X = [v_0, …, v_N]`: the backbone of the record as the chronological path of (N1).
* `IsSRoute G π`: a nonempty simple walk (vertex list).
* `G3Un X D e l E L`: **(G3) test 1** on an earlier prefix `E` issued at `e` and a later prefix `L`
  issued at `l` (`e < l`, cover.md:56 "Let `i<j` be the issuing positions, irrespective of the arrow
  orientation"): end distance `≤ D`, distinct pivots, and a nonnatural simple route
  `splice E μ L p q` (the root `Filter.splice`) with a connector `μ` of at most `D` edges.
* `RelUn`: the same test irrespective of orientation; `relUnInd` its indicator.
* `IsArm`, `IsOffshoot`, `G3Sh X D i k A`: **(G3) test 2** (shifted target `k`).
* `IsStrHit`: a root stretch witness `IsStrW` together with its side route (cover.md:24), the datum
  the root `IsStrW` does not record.
* `IsStarWg` (v2): the root star witness `IsStarW` with the F3 base rule read on positions (rule
  "`k′+1` for `ω = v_{k′+1}`" only when `k′+1 ≤ N`); `isStarWg_of_isStarW` shows the v1 premise
  `IsStarW ∧ k ≤ N` implies it.
* `NamedPrefix` (**D-NP**, NP2 as fields; NP1 as the proved `NamedPrefix.head`,
  `NamedPrefix.pivOf_pref`), `ShiftRecv` (NP3 as a field), NP4 by construction: `relUnInd` and
  `relShInd` read only issuing positions and named prefixes.
* `CoreCounted G P n a b π`: `π` is a summand of `pairLen G d P n` at the distinct core labels
  `(a, none)`, `(b, none)` (a nonnatural simple route between distinct pivots).
* `HExt`, `HPiv`: the named geometric inputs H-ext (`geometry.md:12, :42, :58`) and H-piv
  (`geometry.md:7`, `:36`).
* `pairMassUn`, `pairMassSh`: the total pair masses `Σ_ij P_ij` of the two relaxed tests.
* `g3C d D C₁ C₂ = C₁ C₂ d^D (D+1)^3`: the explicit constant of the (G3) first bound.

## Proved helpers

`NamedPrefix.head` (NP1), `NamedPrefix.pivOf_pref` (NP1, consumer form `piv ∘ pref = pivR`),
`ShiftRecv.hpiv_shift` (NP3: H-piv at pivots gives H-piv at shifted positions),
`isUnW_symm`, `relUnInd_nonneg`, `relUnInd_le_one`, `relShInd_nonneg`, `relShInd_le_one`,
`g3C_nonneg`; v2: `isStarWg_of_isStarW` (the v1 star premise implies the v2 one), `pivOf_le` (the
pivot read off a list is a position; consumer adapter `Fin (X.N + 1)`).

## Versions

* v1 (frozen 2026-12-23, sha256 `85a720fa…1dca`, kept in `frozen/schrel-v0/`).
* v2 (statement review v1, P1/P2): adds the definition `IsStarWg` and the proved helpers
  `isStarWg_of_isStarW`, `pivOf_le`.  No v1 definition body changed.

Reused (exact names): `CritFPTAS.SC.Phi.Filter.FGeom`, `FGeom.FFacts`, `FGeom.IsUnW`,
`FGeom.IsStarW`, `FGeom.IsStrW`, `FGeom.IsLegPrefix`, `Filter.splice`, `Filter.natRoute`,
`Filter.natRun`, `Filter.IsWalk` (root `SCPhiFilter`); `SCPathCount.labels`, `SCPathCount.img`,
`SCPathCount.natRoute`, `SCPathCount.pairLen`, `SCPathCount.pcN1a` (root `SCPathCountDefs`);
`Walks.pl` (root `WalksCycleA`); `List.isChain_reverse`, `List.IsChain.prefix` (Mathlib).
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS.SC.Hrel

open Finset
open CritFPTAS.SC.Phi.Filter (FGeom IsWalk splice natRun)

variable {V : Type} [DecidableEq V]

/-! ## The backbone list and simple routes -/

/-- The backbone of the filter record as the chronological path `P = [v_0, …, v_N]` on which (N1)
(`SCPathCount.pairLen`) is evaluated. -/
def bb (X : FGeom V) : List V := (List.range (X.N + 1)).map X.v

/-- A **simple route**: a nonempty simple walk, as a vertex list. -/
def IsSRoute (G : SimpleGraph V) (π : List V) : Prop :=
  π ≠ [] ∧ π.Nodup ∧ List.IsChain G.Adj π

/-! ## (G3) test 1 (unshifted) -/

/-- **(G3) test 1 on two named prefixes** (`geometry.md:33`: "Test the ends of the arriving arm and
the target prefix for distance at most `D_0`, a fixed constant. The two pivots must be distinct.
Require a nonnatural simple route obtained by splicing the two prefixes at an intersection, or by a
connector of length at most `D_0` between points of the two prefixes, retaining their initial
parts"), for the earlier prefix `E` issued at `e` and the later prefix `L` issued at `l`
(cover.md:56: "Let `i<j` be the issuing positions, irrespective of the arrow orientation").  The
route is the root splice `E[0..p] ⋆ μ ⋆ L[0..q]^rev` (`Filter.splice`, R04 §3 (a)) with a connector
`μ` of at most `D` edges; *nonnatural* is against the natural route `(v_e, …, v_l)`. -/
def G3Un (X : FGeom V) (D e l : ℕ) (E L : List V) : Prop :=
  e < l ∧ l ≤ X.N ∧ E.head? = some (X.v e) ∧ L.head? = some (X.v l) ∧
    (∃ κ : List V, IsWalk X.G κ ∧ κ.head? = E.getLast? ∧ κ.getLast? = L.getLast? ∧
      κ.length ≤ D + 1) ∧
    ∃ (p q : ℕ) (μ : List V), p < E.length ∧ q < L.length ∧ IsWalk X.G μ ∧ μ.head? = E[p]? ∧
      μ.getLast? = L[q]? ∧ μ.length ≤ D + 1 ∧ IsSRoute X.G (splice E μ L p q) ∧
      splice E μ L p q ≠ Phi.Filter.natRoute X.v e l

/-- The relaxed unshifted test of a contact between the prefix `E` issued at `e` and the prefix `L`
issued at `l`, **irrespective of the arrow orientation** (cover.md:56). -/
def RelUn (X : FGeom V) (D e : ℕ) (E : List V) (l : ℕ) (L : List V) : Prop :=
  G3Un X D e l E L ∨ G3Un X D l e L E

open Classical in
/-- The indicator of the oriented test `G3Un`. -/
noncomputable def g3UnInd (X : FGeom V) (D e : ℕ) (E : List V) (l : ℕ) (L : List V) : ℝ :=
  if G3Un X D e l E L then 1 else 0

open Classical in
/-- **The relaxed unshifted kernel** (NP4: it reads only the two issuing positions and the two
named prefixes). -/
noncomputable def relUnInd (X : FGeom V) (D e : ℕ) (E : List V) (l : ℕ) (L : List V) : ℝ :=
  if RelUn X D e E l L then 1 else 0

/-! ## (G3) test 2 (shifted) -/

/-- An **eligible arm** issued at the backbone position `i`: a simple walk from `v_i` whose first
step omits the incoming backbone edge (R04 (I1a), (I1c); the arms of `geometry.md:7` are
nonreversing with first step off the incoming edge). -/
def IsArm (X : FGeom V) (i : ℕ) (A : List V) : Prop :=
  A.head? = some (X.v i) ∧ A.Nodup ∧ List.IsChain X.G.Adj A ∧
    (1 ≤ i → A[1]? ≠ some (X.v (i - 1)))

/-- A **prescribed simple offshoot** at the backbone site `k` (`geometry.md:34`: "a prescribed simple
offshoot there of length at most `D_0` omitting both backbone edges"; cover.md:24: "all simple side
routes of length at most `D_0` … Each side route omits both backbone edges as first step").  The
trivial offshoot `[v_k]` is the shifted pivot itself.  At `k = N` only the edge to `v_{N−1}` is a
backbone edge. -/
def IsOffshoot (X : FGeom V) (D k : ℕ) (O : List V) : Prop :=
  O.head? = some (X.v k) ∧ O.Nodup ∧ List.IsChain X.G.Adj O ∧ O.length ≤ D + 1 ∧
    (k + 1 ≤ X.N → O[1]? ≠ some (X.v (k + 1))) ∧ (1 ≤ k → O[1]? ≠ some (X.v (k - 1)))

/-- **(G3) test 2** (`geometry.md:34`: "At target length `s=0`, allow instead a signed shift of the
receiving pivot by a fixed number of backbone steps. The arriving endpoint must hit that shifted
pivot or a prescribed simple offshoot there of length at most `D_0` omitting both backbone edges.
Require the end of the initial natural run of the arriving arm to be at a different pivot from the
shifted target"), for the arm `A` issued at `i` and the shifted target `k`. -/
def G3Sh (X : FGeom V) (D i k : ℕ) (A : List V) : Prop :=
  i ≤ X.N ∧ k ≤ X.N ∧ IsArm X i A ∧
    (∃ (O : List V) (z : V), IsOffshoot X D k O ∧ A.getLast? = some z ∧ z ∈ O) ∧
    i + natRun X.v X.N i A ≠ k

open Classical in
/-- **The relaxed shifted kernel** (NP4: it reads only the issuing position, the arm and the shifted
target). -/
noncomputable def relShInd (X : FGeom V) (D i : ℕ) (A : List V) (k : ℕ) : ℝ :=
  if G3Sh X D i k A then 1 else 0

/-- **A genuine stretch hit with its side route** (cover.md:24: the stretch set contains "the
backbone from its first issuer through its last mark `j`, and all simple side routes of length at
most `D_0` from those sites strictly before `j`. Each side route omits both backbone edges as first
step"): the root witness `IsStrW` (which records only `z = v_k ∨ k < μ_Ω`) together with the side
route `O` at the base `k` on which the tag lies. -/
def IsStrHit (X : FGeom V) (D : ℕ) (r : X.Row) (A : List V) (k : ℕ) (Ω : X.Own) : Prop :=
  X.IsStrW r A k Ω ∧ ∃ (O : List V) (z : V), IsOffshoot X D k O ∧ A.getLast? = some z ∧ z ∈ O

/-- **A star witness with the F3 base rule on positions** (v2, statement review v1 P1).  R04 F3
(check §7): "Star bases are `k′` for an off-path or chord neighbour (the chord is a length-1
offshoot), `k′ ± 1` for `ω = v_{k′±1}`, and `k′` for `ω = v_{k′}`"; R04 §1.1: "Integers in `[0, N]`
are *positions*".  This is the root `FGeom.IsStarW` with the presupposition of F3 made explicit:
the rule "`k′ + 1` for `ω = v_{k′+1}`" applies only when `k′ + 1` is a position (`k′ + 1 ≤ N`), and
the rule "`k′` otherwise" is then not blocked by the value `v (N+1)`, which names no position.  (The
root `IsStarW` fires its rule (a) at `k′ = N` on the junk value `v (N+1)` and then gives the base
`N + 1`.)  The root witness with base a position is a special case (`isStarWg_of_isStarW`). -/
def IsStarWg (X : FGeom V) (r : X.Row) (A : List V) (k : ℕ) (Ω : X.Own) : Prop :=
  A ∈ X.main r ∧ Ω ≠ X.owner r ∧ X.kind Ω ≠ Phi.OKind.D ∧
    ∃ k' z, X.α Ω ≤ k' ∧ k' ≤ X.ω Ω ∧ A.getLast? = some z ∧ (z = X.v k' ∨ X.G.Adj (X.v k') z) ∧
      ((k' + 1 ≤ X.N ∧ z = X.v (k' + 1) ∧ k = k' + 1) ∨ (1 ≤ k' ∧ z = X.v (k' - 1) ∧ k + 1 = k') ∨
        ((X.N < k' + 1 ∨ z ≠ X.v (k' + 1)) ∧ (k' = 0 ∨ z ≠ X.v (k' - 1)) ∧ k = k'))

/-! ## Named prefixes (D-NP) -/

/-- **D-NP: named prefixes** of a label family at depth `t` (GEOM-VERDICT §6.2 D-NP, W-D repair 7;
`geometry.md:56` "This last assertion is an assumption on how the prefix is named"; `:81` "the
prefix retaining its pivot").  Fields are what the D6 definitions must supply (NP2); NP1 is the
proved `NamedPrefix.head`/`pivOf_pref`, NP3 is `ShiftRecv.np3`, NP4 holds by construction of
`relUnInd`/`relShInd`.
* `row ℓ`: the row issuing the label (its description and role);
* `t`: the depth; `pref ℓ`: the named prefix (a **function**: one prefix per label, NP2);
* `onLeg`: NP2, the named prefix is a prefix of a genuine leg of the row (the tested leg), or the
  issuer itself (root `IsLegPrefix`, R04 §1.4 "A prefix may have length 0");
* `len`: NP2, the named prefix has depth exactly `t`. -/
structure NamedPrefix (X : FGeom V) (Λ : Type) where
  row : Λ → X.Row
  t : ℕ
  pref : Λ → List V
  onLeg : ∀ ℓ, X.IsLegPrefix (row ℓ) (pref ℓ)
  len : ∀ ℓ, (pref ℓ).length = t + 1

/-- The issuing position (pivot) of a label. -/
def NamedPrefix.ipos {X : FGeom V} {Λ : Type} (N : NamedPrefix X Λ) (ℓ : Λ) : ℕ := X.pos (N.row ℓ)

/-- **Shifted receivers** (`geometry.md:34`, `:36` "In the second test relabel the receiver by its
shifted position, an injection"; D-NP NP3 "translate ↦ issuing position injective at fixed
(description, role, offset)"): the receiving row and its shifted position `kpos`.
* `np3`: NP3, at fixed description, role and offset, the shifted position determines the issuing
  position. -/
structure ShiftRecv (X : FGeom V) (Λ : Type) where
  row : Λ → X.Row
  kpos : Λ → ℕ
  np3 : ∀ ℓ ℓ', kpos ℓ = kpos ℓ' → X.pos (row ℓ) = X.pos (row ℓ')

open Classical in
/-- The backbone position of the head of a list (`0` if there is none): the pivot read off a named
prefix (NP1, consumer form `piv ∘ pref = pivR`). -/
noncomputable def pivOf (X : FGeom V) (π : List V) : ℕ :=
  if h : ∃ k, k ≤ X.N ∧ π.head? = some (X.v k) then Nat.find h else 0

/-! ## Counted routes, geometric inputs, pair masses -/

section counted

variable [Fintype V]

/-- **`π` is counted by `pairLen G d P n`** at the distinct core labels `(a, none)`, `(b, none)`
(levels.md (N1): "For distinct labels `i,j` let `T_{ij,l}` be the total `d^{-l}` weight of length `l`
simple paths between their images other than the physical realization of their natural route"):
`π` is a summand of `Tlen G d P (a, none) (b, none) n`, and the two labels are distinct labels of
the decorated backbone. -/
def CoreCounted (G : SimpleGraph V) [DecidableRel G.Adj] (P : List V) (n a b : ℕ) (π : List V) :
    Prop :=
  ((a, none) : SCPathCount.Label V) ∈ SCPathCount.labels G P ∧
    ((b, none) : SCPathCount.Label V) ∈ (SCPathCount.labels G P).erase (a, none) ∧
    ∃ x y, SCPathCount.img P (a, none) = some x ∧ SCPathCount.img P (b, none) = some y ∧
      π ∈ (Walks.pl G x y).filter
        (fun π => π.length = n + 1 ∧ π ≠ SCPathCount.natRoute P (a, none) (b, none))

end counted

section masses

variable {Λ : Type} [Fintype Λ]

open Classical in
/-- **H-ext** (`geometry.md:12`: "The total mass of extensions to a given depth of a fixed
length-`s` prefix is at most `C d^{-s}`"; `:42` "Discarded lengths have bounded mass relative to the
retained prefixes"; `:58` "The same holds for any named prefix of either arm"): for a family of
labels with arms (or named prefixes) `arm` of one fixed length and masses `μ`, the labels whose arm
extends a fixed prefix of `p` edges carry mass at most `C_ext d^{-p}`. -/
def HExt (d : ℕ) (Cext : ℝ) (arm : Λ → List V) (μ : Λ → ℝ) : Prop :=
  ∀ (Q : List V) (p : ℕ), Q.length = p + 1 →
    ∑ x ∈ univ.filter (fun x => Q <+: arm x), μ x ≤ Cext * ((d : ℝ)⁻¹) ^ p

/-- **H-piv** (`geometry.md:7`, the rows of (G1): the label mass at a fixed pivot is bounded;
`:36`): the mass of the labels at a fixed position `k` of `pos` is at most `C_piv`. -/
def HPiv (Cpiv : ℝ) (pos : Λ → ℕ) (μ : Λ → ℝ) : Prop :=
  ∀ k, ∑ y ∈ univ.filter (fun y => pos y = k), μ y ≤ Cpiv

end masses

/-- **The total pair mass of the relaxed unshifted test** (`geometry.md:36`: "let `P_ij` be the total
mass of compatible pairs"; this is `Σ_ij P_ij` with arriving labels `Λ₁` and receiving labels `Λ₂`).
-/
noncomputable def pairMassUn (X : FGeom V) (D : ℕ) {Λ₁ Λ₂ : Type} [Fintype Λ₁] [Fintype Λ₂]
    (N₁ : NamedPrefix X Λ₁) (μ₁ : Λ₁ → ℝ) (N₂ : NamedPrefix X Λ₂) (μ₂ : Λ₂ → ℝ) : ℝ :=
  ∑ x, ∑ y, μ₁ x * μ₂ y * relUnInd X D (N₁.ipos x) (N₁.pref x) (N₂.ipos y) (N₂.pref y)

/-- **The total pair mass of the relaxed shifted test** (`geometry.md:36`, with the receiver relabelled
by its shifted position). -/
noncomputable def pairMassSh (X : FGeom V) (D : ℕ) {Λ₁ Λ₂ : Type} [Fintype Λ₁] [Fintype Λ₂]
    (N₁ : NamedPrefix X Λ₁) (μ₁ : Λ₁ → ℝ) (R : ShiftRecv X Λ₂) (μ₂ : Λ₂ → ℝ) : ℝ :=
  ∑ x, ∑ y, μ₁ x * μ₂ y * relShInd X D (N₁.ipos x) (N₁.pref x) (R.kpos y)

/-- **The explicit constant** of the (G3) first bound: `C₁ C₂ d^D (D+1)^3`.  It depends only on
`d`, the connector/offshoot bound `D` and the two mass constants (constants before inputs, P16). -/
noncomputable def g3C (d D : ℕ) (C₁ C₂ : ℝ) : ℝ := C₁ * C₂ * (d : ℝ) ^ D * ((D : ℝ) + 1) ^ 3

/-! ## Proved helpers -/

theorem g3C_nonneg (d D : ℕ) {C₁ C₂ : ℝ} (h₁ : 0 ≤ C₁) (h₂ : 0 ≤ C₂) : 0 ≤ g3C d D C₁ C₂ := by
  unfold g3C; positivity

theorem relUnInd_nonneg (X : FGeom V) (D e : ℕ) (E : List V) (l : ℕ) (L : List V) :
    0 ≤ relUnInd X D e E l L := by
  unfold relUnInd; split_ifs <;> norm_num

theorem relUnInd_le_one (X : FGeom V) (D e : ℕ) (E : List V) (l : ℕ) (L : List V) :
    relUnInd X D e E l L ≤ 1 := by
  unfold relUnInd; split_ifs <;> norm_num

theorem relShInd_nonneg (X : FGeom V) (D i : ℕ) (A : List V) (k : ℕ) :
    0 ≤ relShInd X D i A k := by
  unfold relShInd; split_ifs <;> norm_num

theorem relShInd_le_one (X : FGeom V) (D i : ℕ) (A : List V) (k : ℕ) :
    relShInd X D i A k ≤ 1 := by
  unfold relShInd; split_ifs <;> norm_num

theorem g3UnInd_nonneg (X : FGeom V) (D e : ℕ) (E : List V) (l : ℕ) (L : List V) :
    0 ≤ g3UnInd X D e E l L := by
  unfold g3UnInd; split_ifs <;> norm_num

/-- The relaxed unshifted kernel is at most the sum of its two oriented indicators. -/
theorem relUnInd_le_add (X : FGeom V) (D e : ℕ) (E : List V) (l : ℕ) (L : List V) :
    relUnInd X D e E l L ≤ g3UnInd X D e E l L + g3UnInd X D l L e E := by
  classical
  unfold relUnInd g3UnInd RelUn
  by_cases h1 : G3Un X D e l E L <;> by_cases h2 : G3Un X D l e L E <;> simp [h1, h2]

/-- **NP1** (`geometry.md:81` "the prefix retaining its pivot"): a named prefix starts at the pivot
of its row (from NP2 and the root invariant `leg_head`). -/
theorem NamedPrefix.head {X : FGeom V} {Dc G0 β : ℕ} (hX : X.FFacts Dc G0 β) {Λ : Type}
    (N : NamedPrefix X Λ) (ℓ : Λ) : (N.pref ℓ).head? = some (X.v (N.ipos ℓ)) := by
  rcases N.onLeg ℓ with h | ⟨A, hA, hpre, hne⟩
  · rw [h]; rfl
  · have hA0 := hX.leg_head _ A hA
    obtain ⟨u, hu⟩ := hpre
    rw [← hu] at hA0
    cases hP : N.pref ℓ with
    | nil => exact absurd hP hne
    | cons a w =>
      rw [hP] at hA0
      simpa [NamedPrefix.ipos] using hA0

/-- **NP1, consumer form** (`hpiv : ∀ ℓ, piv (pref ℓ) = pivR ℓ` of the SC-GEOMETRY shapes): the pivot
read off the named prefix is the label's issuing position. -/
theorem NamedPrefix.pivOf_pref {X : FGeom V} {Dc G0 β : ℕ} (hX : X.FFacts Dc G0 β) {Λ : Type}
    (N : NamedPrefix X Λ) (ℓ : Λ) : pivOf X (N.pref ℓ) = N.ipos ℓ := by
  classical
  have hle : N.ipos ℓ ≤ X.N := le_trans (hX.d3 (N.row ℓ)).2 (hX.span_le _)
  have hh := N.head hX ℓ
  have hex : ∃ k, k ≤ X.N ∧ (N.pref ℓ).head? = some (X.v k) := ⟨N.ipos ℓ, hle, hh⟩
  unfold pivOf
  rw [dif_pos hex]
  obtain ⟨hs1, hs2⟩ := Nat.find_spec hex
  have hv : X.v (N.ipos ℓ) = X.v (Nat.find hex) := Option.some.inj (hh.symm.trans hs2)
  exact (hX.path_inj _ _ hle hs1 hv).symm

/-- **NP3 gives H-piv at shifted positions** (`geometry.md:36`: "relabel the receiver by its shifted
position, an injection"): H-piv at the issuing positions of the receivers implies H-piv at their
shifted positions, with the same constant. -/
theorem ShiftRecv.hpiv_shift {X : FGeom V} {Λ : Type} [Fintype Λ] (R : ShiftRecv X Λ)
    {Cpiv : ℝ} (hC : 0 ≤ Cpiv) (μ : Λ → ℝ) (hμ : ∀ y, 0 ≤ μ y)
    (h : HPiv Cpiv (fun y => X.pos (R.row y)) μ) : HPiv Cpiv R.kpos μ := by
  classical
  intro k
  by_cases hk : ∃ y₀, R.kpos y₀ = k
  · obtain ⟨y₀, hy₀⟩ := hk
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (fun y hy => ?_) fun y _ _ => hμ y)
      (h (X.pos (R.row y₀)))
    rw [Finset.mem_filter] at hy ⊢
    exact ⟨hy.1, R.np3 y y₀ (hy.2.trans hy₀.symm)⟩
  · simp only [not_exists] at hk
    rw [Finset.filter_false_of_mem (fun y _ => hk y), Finset.sum_empty]
    exact hC

/-- **The root star witness with base a position is a guarded star witness** (v2): the v1 premise
`X.IsStarW r A k Ω ∧ k ≤ X.N` implies the v2 premise `IsStarWg X r A k Ω`, so every v2 statement
taking `IsStarWg` is at least as strong as its v1 form. -/
theorem isStarWg_of_isStarW (X : FGeom V) {r : X.Row} {A : List V} {k : ℕ} {Ω : X.Own}
    (hw : X.IsStarW r A k Ω) (hk : k ≤ X.N) : IsStarWg X r A k Ω := by
  obtain ⟨hA, hne, hkD, k', z, h1, h2, hz, hzadj, hbase⟩ := hw
  refine ⟨hA, hne, hkD, k', z, h1, h2, hz, hzadj, ?_⟩
  rcases hbase with ⟨hz1, hk1⟩ | hb | ⟨hz1, hz2, hk1⟩
  · exact Or.inl ⟨by omega, hz1, hk1⟩
  · exact Or.inr (Or.inl hb)
  · exact Or.inr (Or.inr ⟨Or.inr hz1, hz2, hk1⟩)

/-- The pivot read off a list is a backbone position (consumer adapter: `pivOf` lands in
`Fin (X.N + 1)`, statement review v1 P2 (b)). -/
theorem pivOf_le (X : FGeom V) (π : List V) : pivOf X π ≤ X.N := by
  classical
  unfold pivOf
  split_ifs with h
  · exact (Nat.find_spec h).1
  · exact Nat.zero_le _

/-- The unshifted witness is symmetric in its two prefixes (the connector reversed). -/
theorem isUnW_symm (X : FGeom V) {Dc : ℕ} {r₁ r₂ : X.Row} {E L : List V}
    (h : X.IsUnW Dc r₁ r₂ E L) : X.IsUnW Dc r₂ r₁ L E := by
  obtain ⟨h1, h2, h3, h4, h5, h6, κ, ⟨hκne, hκc⟩, hκ0, hκ1, hκl⟩ := h
  refine ⟨Ne.symm h1, h3, h2, Ne.symm h4, h6, h5, κ.reverse, ⟨by simpa using hκne, ?_⟩, ?_, ?_, ?_⟩
  · rw [List.isChain_reverse]
    exact hκc.imp fun a b hab => hab.symm
  · rw [List.head?_reverse, hκ1]
  · rw [List.getLast?_reverse, hκ0]
  · simpa using hκl

end CritFPTAS.SC.Hrel
