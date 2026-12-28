import CritFPTAS.SCHrelDefs
import CritFPTAS.Probe3LEVELSCore
import CritFPTAS.SCPhi2Place
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# D6 round 3: named prefixes, the geometric normalization, and the levels definitions
(`SCPhi3Geom`)

Obligation `d6phi3`.  Design log: `reports/SCPHI3-design.md`.  This module is **sorry-free**.

## D3-9: the named prefix D-NP, provided to the frozen schrel structure

GEOM-VERDICT §6.2 D-NP: "**Named prefix** (W-D repair 7), as a D6 field. NP1: a prefix retains its
pivot (`piv ∘ pref = pivR`; load-bearing in (b1), Y7). NP2: `pref` is a function, so each label has
exactly one depth-`t` prefix on the tested leg. NP3: translate ↦ issuing position is injective at
fixed (description, role, offset). NP4: the relaxed branch kernel reads only (prefix, issuing
positions, t, m_w)"; `geometry.md:56`: "This last assertion is an assumption on how the prefix is
named."

The parallel line **schrel** froze its own structures `SC.Hrel.NamedPrefix X Λ` and
`SC.Hrel.ShiftRecv X Λ` (`SCHrelDefs.lean`, frozen sha256 `85a720fa…`; "Fields are what the D6
definitions must supply").  Here D6 **provides** them (never a second version):
* `NPFam X Λ` (D6 data: each label is a row with its **tested leg**, a genuine leg of the row, and the
  depth `t`); the named prefix is the depth-`t` prefix of the tested leg, `pref ℓ = take (t+1) (leg ℓ)`
  (NP2: a function of the label; `np2_unique`: it is the only depth-`t` prefix of the tested leg);
  `NPFam.toNP : SC.Hrel.NamedPrefix X Λ` is the bridge; NP1 is schrel's proved `NamedPrefix.head`
  (`NPFam.np1`);
* `ShiftFam X Λ` (a signed shift of the receiving pivot by a fixed number `sh` of backbone steps,
  `geometry.md:34`) with `ShiftFam.toSR : SC.Hrel.ShiftRecv X Λ` (NP3 for the shifted position) and
  NP3 for tie names (`issuePos`, `np3_name`: at fixed description, role and offset, the translate
  determines the issuing position injectively);
* NP4: `relKer` is schrel's relaxed kernel `relUnInd` read at the named prefixes and issuing positions
  only (`relKer_congr`).

## D-NORM

GEOM-VERDICT §6.2 D-NORM: "The geometric layer works in `μ = d^{−m}` at a fixed local mode. The label
majorant `C e^{ε_lab m}` (`ties.md:50`) is applied as `C^k e^{ε_lab M}` per shape": `geoMass d m =
(d⁻¹)^m` (the normalization of schrel's `HExt`), `labelMaj C ε ms = C^k e^{ε M}` with `k = |ms|`,
`M = Σ ms`, and `labelMaj_prod` (the per-label majorants multiply to the per-shape majorant, applied
once).

## D3-10: the levels definitions D6-LV2 and D6-LV3

LEVELS-VERDICT §5.2: "**D6-LV2** Prescriptions are vertices of the slot's original (N2)/cut tree,
reached by the prescribed packet (`≤ e^{C(1+g)}` per row, `|y| ≤ g + C_B`) … **D6-LV3** The caps
`H, F` are pivot-level: induced ball, cycle test, plus a one-sided lag test (the source's earlier-side
`a⁻`), common to all slots. The arm rule 'first step ≠ incoming edge' is a field"; `levels.md:46–51`:
"Let `a_i^-` be the first radius `h ≥ 1` at which the induced graph ball about `v_i` contains a cycle
or contains a pivot `v_j` with `j < i−h`. Use `a_i^+` for the same rule with `|j−i| > h`. Both tests
use infinity as default. Define caps at the slot root by `H_i = C_−(1+a_i^−)`, `F_i = C_+(1+a_i^+)`,
`ρ_i = min(R_i,H_i,F_i)`. … The first two values are common to all slots. `H_i` is known before
drawing the outgoing slot at position `i`."
* `ballLv`, `capTestM` (cycle test + one-sided lag test), `capTestP` (cycle test + two-sided lag
  test), `aOf` (first radius `≥ 1`, default `∞`), `aMinus`, `aPlus`, `capHi = capH C₋ a⁻`,
  `capFi = capH C₊ a⁺`, `rhoN4 = rhoCap R H F` (reusing the LEVELS probe's `capH`, `rhoCap`); common
  to all slots **by typing** (no slot argument); `aMinus_congr`: `H_i` reads the path only up to `i`
  (**proved**).
* `LvArm X i`: an arm from the pivot `v_i` with the field `isArm` (schrel's `IsArm`, which includes
  "first step ≠ incoming edge"; `LvArm.first_ne_in`).
* `LvPresc X d`: the slot's original cut tree (its root paths) and the prescriptions, **typed** as
  elements of that tree; `PrescDepth` (`|y| ≤ g + C_B`) and `OrigRooted` (rooted at the pivot, prefix
  closed) as predicates.

Reused (exact names): `SC.Hrel.NamedPrefix`, `SC.Hrel.NamedPrefix.head`, `SC.Hrel.ShiftRecv`,
`SC.Hrel.relUnInd`, `SC.Hrel.IsArm`, `SC.Hrel.HExt` (`SCHrelDefs`, schrel, frozen);
`Probe3LEVELS.capH`, `Probe3LEVELS.rhoCap` (`Probe3LEVELSCore`, probe round 3);
`Filter.FGeom`, `FGeom.IsLegPrefix`, `FGeom.FFacts` (root `SCPhiFilter`); `TieName` (`SCPhi2Place`);
Mathlib `SimpleGraph.IsAcyclic`, `SimpleGraph.induce`, `SimpleGraph.edist`, `List.prefix_iff_eq_take`,
`List.take_prefix`, `Real.exp_add`.
-/

namespace CritFPTAS.SC.Phi

namespace Geo3

open Finset
open CritFPTAS.SC.Phi.Filter (FGeom)

variable {V : Type}

/-! ## 1. D-NP: named prefixes (D3-9) -/

/-- **The D6 named-prefix data of a label family** (D-NP): each label is a row with its **tested
leg** (a genuine leg of the row), at a common depth `t` not exceeding the leg. -/
structure NPFam (X : FGeom V) (Λ : Type) where
  row : Λ → X.Row
  leg : Λ → List V
  leg_mem : ∀ ℓ, leg ℓ ∈ X.legs (row ℓ)
  t : ℕ
  leg_len : ∀ ℓ, t + 1 ≤ (leg ℓ).length

namespace NPFam

variable {X : FGeom V} {Λ : Type} (F : NPFam X Λ)

/-- **The named prefix** of a label (NP2: a function of the label): the depth-`t` prefix of its
tested leg. -/
def pref (ℓ : Λ) : List V := (F.leg ℓ).take (F.t + 1)

theorem pref_prefix (ℓ : Λ) : F.pref ℓ <+: F.leg ℓ := List.take_prefix _ _

theorem pref_length (ℓ : Λ) : (F.pref ℓ).length = F.t + 1 := by
  unfold pref
  rw [List.length_take]
  exact min_eq_left (F.leg_len ℓ)

theorem pref_ne_nil (ℓ : Λ) : F.pref ℓ ≠ [] := by
  intro h
  have := F.pref_length ℓ
  rw [h] at this
  simp at this

/-- **The bridge to schrel's frozen structure** (D3-9): the D6 named prefixes are a
`SC.Hrel.NamedPrefix`. -/
def toNP : SC.Hrel.NamedPrefix X Λ where
  row := F.row
  t := F.t
  pref := F.pref
  onLeg := fun ℓ => Or.inr ⟨F.leg ℓ, F.leg_mem ℓ, F.pref_prefix ℓ, F.pref_ne_nil ℓ⟩
  len := F.pref_length

/-- **NP2** (**proved**): the named prefix is the only depth-`t` prefix of the tested leg. -/
theorem np2_unique (ℓ : Λ) {E : List V} (hE : E <+: F.leg ℓ) (hl : E.length = F.t + 1) :
    E = F.pref ℓ := by
  rw [List.prefix_iff_eq_take] at hE
  rw [hE, hl]
  rfl

/-- **NP1** (**proved**, schrel's `NamedPrefix.head`): under the construction invariants, a named
prefix starts at the pivot of its row (the prefix retains its pivot). -/
theorem np1 [DecidableEq V] {Dc G0 β : ℕ} (hX : X.FFacts Dc G0 β) (ℓ : Λ) :
    (F.pref ℓ).head? = some (X.v (X.pos (F.row ℓ))) :=
  SC.Hrel.NamedPrefix.head hX F.toNP ℓ

end NPFam

/-- **Shifted receivers** (`geometry.md:34`: "a signed shift of the receiving pivot by a fixed number
of backbone steps"): the receiving rows and one fixed signed shift `sh` (forward if `fwd`); a backward
shift does not pass the path start. -/
structure ShiftFam (X : FGeom V) (Λ : Type) where
  row : Λ → X.Row
  sh : ℕ
  fwd : Bool
  back_le : ∀ ℓ, fwd = false → sh ≤ X.pos (row ℓ)

namespace ShiftFam

variable {X : FGeom V} {Λ : Type} (R : ShiftFam X Λ)

/-- The shifted position of a receiver. -/
def kpos (ℓ : Λ) : ℕ := if R.fwd then X.pos (R.row ℓ) + R.sh else X.pos (R.row ℓ) - R.sh

/-- **NP3 for the shifted test** (**proved**): the shifted position determines the issuing
position. -/
theorem kpos_inj (ℓ ℓ' : Λ) (h : R.kpos ℓ = R.kpos ℓ') : X.pos (R.row ℓ) = X.pos (R.row ℓ') := by
  unfold kpos at h
  cases hf : R.fwd
  · have h1 := R.back_le ℓ hf
    have h2 := R.back_le ℓ' hf
    simp only [hf, Bool.false_eq_true, if_false] at h
    omega
  · simp only [hf, if_true] at h
    omega

/-- **The bridge to schrel's frozen structure** (D3-9): the D6 shifted receivers are a
`SC.Hrel.ShiftRecv`. -/
def toSR : SC.Hrel.ShiftRecv X Λ where
  row := R.row
  kpos := R.kpos
  np3 := R.kpos_inj

end ShiftFam

/-- **The issuing position of a tie name at an offset** (`ties.md:7`: a name is (description,
translate, role, copy); the translate places the description on the path). -/
def issuePos {d : ℕ} (n : TieName d) (off : ℕ) : ℕ := n.tr + off

/-- **NP3 for names** (**proved**): at fixed description, role and offset, the issuing position
determines the translate (the map translate ↦ issuing position is injective). -/
theorem np3_name {d : ℕ} {n n' : TieName d} {off : ℕ} (h : issuePos n off = issuePos n' off) :
    n.tr = n'.tr := by
  unfold issuePos at h
  omega

/-- **NP4: the relaxed branch kernel at the named prefixes** (schrel's `relUnInd`): it reads only the
two issuing positions and the two named prefixes. -/
noncomputable def relKer {X : FGeom V} {Λ₁ Λ₂ : Type} (D : ℕ) (F₁ : NPFam X Λ₁)
    (F₂ : NPFam X Λ₂) (x : Λ₁) (y : Λ₂) : ℝ :=
  SC.Hrel.relUnInd X D (X.pos (F₁.row x)) (F₁.pref x) (X.pos (F₂.row y)) (F₂.pref y)

/-- NP4 (**proved**): labels with the same issuing positions and named prefixes have the same
relaxed kernel. -/
theorem relKer_congr {X : FGeom V} {Λ₁ Λ₂ : Type} (D : ℕ) (F₁ : NPFam X Λ₁) (F₂ : NPFam X Λ₂)
    {x x' : Λ₁} {y y' : Λ₂} (hx : X.pos (F₁.row x) = X.pos (F₁.row x'))
    (hpx : F₁.pref x = F₁.pref x') (hy : X.pos (F₂.row y) = X.pos (F₂.row y'))
    (hpy : F₂.pref y = F₂.pref y') : relKer D F₁ F₂ x y = relKer D F₁ F₂ x' y' := by
  unfold relKer
  rw [hx, hpx, hy, hpy]

/-! ## 2. D-NORM -/

/-- **The geometric mass of a length-`m` label** (D-NORM: "`μ = d^{−m}` at a fixed local mode"), the
normalization of schrel's `HExt` (`C_ext d^{-p}`). -/
noncomputable def geoMass (d m : ℕ) : ℝ := ((d : ℝ)⁻¹) ^ m

/-- **The per-shape label majorant** (D-NORM: "applied as `C^k e^{ε_lab M}` per shape"): for the
label lengths `ms` of the `k = |ms|` labels of a shape, `C^k e^{ε M}` with `M = Σ ms`. -/
noncomputable def labelMaj (C ε : ℝ) (ms : List ℕ) : ℝ := C ^ ms.length * Real.exp (ε * ms.sum)

/-- **The per-label majorants multiply to the per-shape majorant** (**proved**; D-NORM: the label
majorant `C e^{ε_lab m}` of `ties.md:50` is applied once per shape). -/
theorem labelMaj_prod (C ε : ℝ) (ms : List ℕ) :
    (ms.map fun m : ℕ => C * Real.exp (ε * (m : ℝ))).prod = labelMaj C ε ms := by
  unfold labelMaj
  induction ms with
  | nil => simp
  | cons m ms ih =>
    rw [List.map_cons, List.prod_cons, ih, List.length_cons, List.sum_cons, pow_succ]
    push_cast
    rw [mul_add, Real.exp_add]
    ring

/-! ## 3. D6-LV3: shared caps, arms (D3-10) -/

section Caps

variable (G : SimpleGraph V) (v : ℕ → V)

/-- **The induced graph ball** of radius `h` about `c` (`levels.md:46`). -/
def ballLv (c : V) (h : ℕ) : Set V := {u | G.edist c u ≤ h}

/-- **The test of `a_i^-` at radius `h`** (`levels.md:46`: "the induced graph ball about `v_i`
contains a cycle or contains a pivot `v_j` with `j < i−h`"): the cycle test plus the **one-sided** lag
test. -/
def capTestM (i h : ℕ) : Prop :=
  ¬ (G.induce (ballLv G (v i) h)).IsAcyclic ∨ ∃ j, j + h < i ∧ v j ∈ ballLv G (v i) h

/-- **The test of `a_i^+` at radius `h`** (`levels.md:46`: "the same rule with `|j−i| > h`", pivots
`j ≤ N`). -/
def capTestP (N i h : ℕ) : Prop :=
  ¬ (G.induce (ballLv G (v i) h)).IsAcyclic ∨
    ∃ j, j ≤ N ∧ (j + h < i ∨ i + h < j) ∧ v j ∈ ballLv G (v i) h

open Classical in
/-- **The first radius `h ≥ 1` passing a test**, `∞` by default (`levels.md:47`: "Both tests use
infinity as default"). -/
noncomputable def aOf (p : ℕ → Prop) : ℕ∞ :=
  if h : ∃ r, 1 ≤ r ∧ p r then (Nat.find h : ℕ∞) else ⊤

/-- **`a_i^-`** (`levels.md:46`). -/
noncomputable def aMinus (i : ℕ) : ℕ∞ := aOf (capTestM G v i)

/-- **`a_i^+`** (`levels.md:46`). -/
noncomputable def aPlus (N i : ℕ) : ℕ∞ := aOf (capTestP G v N i)

/-- **The cap `H_i = C_−(1 + a_i^−)`** (`levels.md:50`; the LEVELS probe's `capH`), common to all
slots (no slot argument). -/
noncomputable def capHi (Cm i : ℕ) : ℕ∞ := Probe3LEVELS.capH Cm (aMinus G v i)

/-- **The cap `F_i = C_+(1 + a_i^+)`** (`levels.md:50`), common to all slots. -/
noncomputable def capFi (Cp N i : ℕ) : ℕ∞ := Probe3LEVELS.capH Cp (aPlus G v N i)

/-- **The capped depth `ρ_i = min(R_i, H_i, F_i)`** of (N4) (`levels.md:51`; the LEVELS probe's
`rhoCap`). -/
noncomputable def rhoN4 (R Cm Cp N i : ℕ) : ℕ :=
  Probe3LEVELS.rhoCap R (capHi G v Cm i) (capFi G v Cp N i)

/-- **`H_i` is known before drawing the outgoing slot at position `i`** (**proved**; `levels.md:51`):
`a_i^-` (hence `H_i`) reads the path only at positions `≤ i`. -/
theorem aMinus_congr {v v' : ℕ → V} {i : ℕ} (hv : ∀ j ≤ i, v j = v' j) :
    aMinus G v i = aMinus G v' i := by
  have e : capTestM G v i = capTestM G v' i := by
    funext r
    unfold capTestM
    rw [hv i le_rfl]
    apply propext
    constructor
    · rintro (h | ⟨j, hj, hb⟩)
      · exact Or.inl h
      · exact Or.inr ⟨j, hj, by rwa [← hv j (by omega)]⟩
    · rintro (h | ⟨j, hj, hb⟩)
      · exact Or.inl h
      · exact Or.inr ⟨j, hj, by rwa [hv j (by omega)]⟩
  unfold aMinus
  rw [e]

theorem capHi_congr {v v' : ℕ → V} {i : ℕ} (Cm : ℕ) (hv : ∀ j ≤ i, v j = v' j) :
    capHi G v Cm i = capHi G v' Cm i := by
  unfold capHi
  rw [aMinus_congr G hv]

end Caps

/-- **An arm** from the pivot `v_i` (`levels.md:53`: "arms of length `r` from a pivot … always
omitting the incoming edge"; LEVELS-VERDICT §1.1: "An arm is any simple path from the pivot whose
first step is not the incoming edge"): the vertex list with the **field** `isArm` (schrel's `IsArm`:
starts at `v_i`, simple, a walk, first step `≠` the incoming edge). -/
structure LvArm (X : FGeom V) (i : ℕ) where
  path : List V
  isArm : SC.Hrel.IsArm X i path

/-- The arm rule (**proved**, the field). -/
theorem LvArm.first_ne_in {X : FGeom V} {i : ℕ} (A : LvArm X i) (hi : 1 ≤ i) :
    A.path[1]? ≠ some (X.v (i - 1)) :=
  A.isArm.2.2.2 hi

/-! ## 4. D6-LV2: prescriptions in the original cut tree (D3-10) -/

/-- **The levels prescription data** (D6-LV2): for each pivot position `i` and slot `x`, the slot's
**original** (N2)/cut tree as its set of root paths (vertex lists from the pivot; owner SC-LEVELS /
`cuts.md` §2), and the prescriptions, **typed** as root paths of that original tree (never of a
promoted tree). -/
structure LvPresc (X : FGeom V) (d : ℕ) where
  orig : ℕ → Fin d → Finset (List V)
  presc : (i : ℕ) → (x : Fin d) → Finset {y : List V // y ∈ orig i x}

/-- The original trees are rooted at the pivot and closed under nonempty prefixes. -/
def OrigRooted {X : FGeom V} {d : ℕ} (P : LvPresc X d) : Prop :=
  ∀ i x, ∀ y ∈ P.orig i x, y.head? = some (X.v i) ∧ ∀ z, z <+: y → z ≠ [] → z ∈ P.orig i x

/-- **The prescription depth** (LEVELS-VERDICT §5.2 D6-LV2: "`|y| ≤ g + C_B`"; `levels.md:62`: "a
prescribed packet of `k ≤ g+O(1)` steps"): every prescribed route has at most `g + C_B` edges. -/
def PrescDepth {X : FGeom V} {d : ℕ} (P : LvPresc X d) (g CB : ℕ) : Prop :=
  ∀ i x, ∀ y ∈ P.presc i x, y.1.length ≤ g + CB + 1

/-- A prescription is a root path of the slot's original tree (**proved**, by typing). -/
theorem LvPresc.presc_orig {X : FGeom V} {d : ℕ} (P : LvPresc X d) {i : ℕ} {x : Fin d}
    (y : {y : List V // y ∈ P.orig i x}) : y.1 ∈ P.orig i x := y.2

end Geo3

end CritFPTAS.SC.Phi
