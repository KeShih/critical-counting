import CritFPTAS.SCPhi2Const
import CritFPTAS.AHPivotData
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# D6 round 2: node D6-HID, the joint hidden law of Φ (`SCPhi2Hid`)

Obligation `d6phi2`.  Design log: `reports/SCPHI2-design.md` §4 (D6-HID).

## Source

W-L §4.2 (`reports/WL-words-phi.md`, "Hidden variables H (averaged inside Φ)"), with W_q removed
(R-21) and the (Z12) trials included (W-D lists them under `h₀`; "Including them yields the
**same** Φ, because (Z12) is an exact identity for each term"; round-1 D-10 exposes the integrated
form), and D2-9 (A5 §5.2): "`μΦ` is built as `σ ∼ μ ⊗ (status and cube laws) ⊗ (A20/readout laws)`,
independent of the bare path".

| H | index | law | here |
|---|---|---|---|
| σ | `V(G)` | hard-core `μ_{G,λ_c}` | `spinLaw` (reused root `AH.gibbsW` on `indepSets G S`) |
| `u` (the cube) | ordered edges | i.i.d. `U[0,1]` | `cubeLaw` (index `V × V`, see below) |
| status table | (issuing vertex, incoming dart, slot, terminal occurrence `(v,a)`, copy) | given `u`: independent Bernoulli(`h(u_{va})`) | `statusLaw` (`projection.md:104`) |
| `σ′` (redraw) | the active set `𝒜(u)` | given `σ|_{V∖𝒜}` and `u`: `μ(·|σ_{V∖𝒜})` | `redrawK`, `act` (`projection.md:96–98, 175`) |
| `ρ_q` (phases) | ordered edges | i.i.d. `2e^{iφ}`, density `(1+cos φ)/2π` | `phaseLaw` |
| `θ_v` | indexed as the status table | i.i.d., fixed smooth density on `[1/2,1]` | `thLaw` (`PhiConst2.thDens`) |
| (Z12) trials | the possible reads `a` (path-independent universe) | `SC.Z12.law` | `z12Law` |
| `(X_τ, Y_τ)` | tags | (A20)-fin | kept as in v1, summed in `PhiIn2.phi` (`a20Law`); `withA20` for M2 |

**Judgment call (design log J2-3).** The cube and the phases are indexed by all ordered pairs
`V × V`; the coordinates at non-edges are independent and never read (the active set and the status
table read only ordered edges), so the law of everything Φ reads is that of W-L §4.2.

**Independence of the bare path** (D2-9, A5 R4): `muPhi2` takes the problem (graph, `S`, slots) and
the fixed index data only — no word, no priorities — so it is independent of the bare path **by
typing**.  `σ` is independent of `(u, status, ρ, θ, Z12)` (the redraw kernel has mass one in `σ′`),
which is the shape `σ ∼ μ ⊗ τ` of `Probe2A5Bare.jointLaw` refined by the redraw.

**Statement review (2026-12-23).** HIGH-2: the read universe carries, for every code, its
**physical issuer** (`HidIdx.rdIss`, `HidIdx.emIss`: "the code determines its issuer"), a
path-independent function on codes; the path-dependent physical codes of a record are in D6-VALS
(`Vals2.Vals.rdCode/emCode`).  NIT (1): `act` makes every isolated site active (the condition
`∀ v ∼ z` is vacuous), so isolated sites are always redrawn; this matches `projection.md:96–98`
("Isolated sites need no tree coordinate": no coordinate is needed to activate them).  NIT (6): the
continuous phase law has the moments of SNCUBE's finite `SCCube.PhaseLaw` (`E ρ = 1`, `E ρ^b = 0`
for `b ≥ 2`): frozen node `phaseLaw1_moments`.

Everything here is a definition (sorry-free).  The probability property is the frozen node
`muPhi2_isProb` (`d6phi2Nodes`).
-/

namespace CritFPTAS.SC.Phi

namespace Hid2

open Finset MeasureTheory

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}

/-! ## 1. The discrete parts -/

/-- **The spin law** `μ_{G,λ_c}` on independent subsets of `S` (W-L §4.2 row σ; reused `AH.gibbsW`). -/
noncomputable def spinLaw (P : DirectedProblem V d) (σ : Finset V) : ℝ :=
  if σ ∈ indepSets P.G P.S then AH.gibbsW P σ else 0

open Classical in
/-- **The active set** (`projection.md:96–98`: "Call a site active when `z ∈ 𝒜 ⟺ h(u_{zv}) = 1,
h(u_{vz}) = 0` for every `v ∼ z`. This is an independent set of the graph. Isolated sites need no
tree coordinate"). -/
noncomputable def act (P : DirectedProblem V d) (h : ℝ → ℝ) (u : V × V → ℝ) : Finset V :=
  univ.filter fun z => ∀ v, P.G.Adj z v → h (u (z, v)) = 1 ∧ h (u (v, z)) = 0

open Classical in
/-- **The redraw kernel** (`projection.md:175`: "Given all inactive spins, sample an independent
conditional copy of the active spins"; W-L §4.2: "given `σ|_{V∖𝒜}` and `u`: `μ(·|σ_{V∖𝒜})`"). -/
noncomputable def redrawK (P : DirectedProblem V d) (A : Finset V) (σ σ' : Finset V) : ℝ :=
  if σ' ∈ indepSets P.G P.S ∧ σ' \ A = σ \ A then
    AH.gibbsW P σ' / ∑ τ ∈ (indepSets P.G P.S).filter (fun τ => τ \ A = σ \ A), AH.gibbsW P τ
  else 0

/-- **The status law given the cube** (`projection.md:104`: "For each real terminal occurrence
`(v,a)`, promote the cut to `a` independently with probability `h(u_{va})` given the coordinates";
W-L §4.2: "given `u`: independent Bernoulli(`h(u_{va})`) promotions"): `stDart i` is the terminal
occurrence `(v, a)` of the status-table entry `i`. -/
noncomputable def statusLaw {St : Type} [Fintype St] (h : ℝ → ℝ) (stDart : St → V × V)
    (u : V × V → ℝ) (s : St → Bool) : ℝ :=
  ∏ i, if s i then h (u (stDart i)) else 1 - h (u (stDart i))

/-! ## 2. The continuous parts -/

/-- The uniform law on `[0,1]`. -/
noncomputable def unitLaw : Measure ℝ := volume.restrict (Set.Icc 0 1)

/-- **The cube** (`projection.md:96`: "For every ordered edge `q=(v,z)` sample an independent uniform
variable `u_q` on `[0,1]`"). -/
noncomputable def cubeLaw : Measure (V × V → ℝ) := Measure.pi fun _ => unitLaw

/-- One phase angle `φ` with density `(1 + cos φ)/2π` on `[0, 2π)` (W-L §4.2: "`ρ_q` i.i.d.
`2e^{iφ}`, density `(1+cos φ)/2π`"; the phase value is `2e^{iφ}`, `phaseVal`). -/
noncomputable def phaseLaw1 : Measure ℝ :=
  (volume.restrict (Set.Ico 0 (2 * Real.pi))).withDensity fun φ =>
    ENNReal.ofReal ((1 + Real.cos φ) / (2 * Real.pi))

/-- The phase value `ρ = 2e^{iφ}`. -/
noncomputable def phaseVal (φ : ℝ) : ℂ := 2 * Complex.exp (Complex.I * φ)

/-- **The phases** on ordered edges (projection §3 (K10)). -/
noncomputable def phaseLaw : Measure (V × V → ℝ) := Measure.pi fun _ => phaseLaw1

/-- One threshold with the fixed smooth density `thDens` (`shortening.md:13`). -/
noncomputable def thLaw1 (K : PhiConst2) : Measure ℝ :=
  volume.withDensity fun x => ENNReal.ofReal (K.thDens x)

/-- **The thresholds** `θ_v`, indexed as the status table (W-L §4.2). -/
noncomputable def thLaw (K : PhiConst2) (St : Type) [Fintype St] : Measure (St → ℝ) :=
  Measure.pi fun _ => thLaw1 K

/-- The continuous part `(u, ρ, θ)`. -/
abbrev Cont (V St : Type) := (V × V → ℝ) × ((V × V → ℝ) × (St → ℝ))

/-- The law of the continuous part: cube ⊗ phases ⊗ thresholds. -/
noncomputable def contLaw (K : PhiConst2) (St : Type) [Fintype St] : Measure (Cont V St) :=
  cubeLaw.prod (phaseLaw.prod (thLaw K St))

/-! ## 3. The index data and the joint law -/

/-- **The index data of the hidden variables** fixed before the path: the status-table index with
its terminal occurrence (W-L §4.2: "(issuing vertex, incoming dart, slot, terminal occurrence `(v,a)`,
copy `≤ C`)"; the status-table copy of a D row is fixed by `(pivot, slot)` alone, D-8: `copyD`), and
the (Z12) read universe (A6/A4 R-A6-2: "The (Z12) read universe A is path-independent: physical
issuing data, role, ordered prescription, cap and descriptor, with no time index"): a finite set
`Ard` of physical read **codes**, with receptive sets `JZ` of physical emitting-label codes and
charges `ℓZ`, and the **physical issuer** of every read code (`rdIss`) and label code (`emIss`)
(`shortening.md:145`: "using physical vertex and bounded roles"; statement review HIGH-2: "the code
determines its issuer").  None of these takes the path: the trial law is path-independent by
typing. -/
structure HidIdx (V : Type) (d : ℕ) where
  St : Type
  [fSt : Fintype St]
  [dSt : DecidableEq St]
  stDart : St → V × V
  Ccopy : ℕ
  copyD : V → Fin d → Fin (Ccopy + 1)
  Ard : Finset ℕ
  JZ : ℕ → Finset ℕ
  ℓZ : ℕ → ℕ
  /-- the physical issuing vertex encoded in a (Z12) read code -/
  rdIss : ℕ → V
  /-- the physical vertex encoded in a (Z12) emitting-label code -/
  emIss : ℕ → V

attribute [instance] HidIdx.fSt HidIdx.dSt

variable (K : PhiConst2) (P : DirectedProblem V d) (X : HidIdx V d)

/-- The possible reads (the code set as a finite type). -/
abbrev ArdT := {a : ℕ // a ∈ X.Ard}

/-- Receptive sets on the read type. -/
def JA (a : ArdT X) : Finset ℕ := X.JZ a.1

/-- Charges on the read type. -/
def ℓA (a : ArdT X) : ℕ := X.ℓZ a.1

/-- The (Z12) trial outcomes (reused `SC.Z12.Omega` at `B′ = BZ12`). -/
abbrev Z12Om := SC.Z12.Omega K.BZ12 (JA X) (ℓA X)

/-- **The hidden data of Φ, version 2**: `(σ, σ′, status table, Z12 trials, (u, ρ, θ))`. -/
abbrev Hid := Finset V × Finset V × (X.St → Bool) × Z12Om K X × Cont V X.St

/-- **The hidden data without the (Z12) trials** (W-L §4.2: the (Z12) trials "are readout
representation data"; round-1 D-10: they are integrated first).  The values of D6-VALS read only
these coordinates (`Vals2.val`), so the (Z12) trials enter Φ through the (Z12) factor alone — **by
typing**. -/
abbrev Hid0 := Finset V × Finset V × (X.St → Bool) × Cont V X.St

/-- Forgetting the (Z12) trials. -/
def drop (η : Hid K X) : Hid0 X := (η.1, η.2.1, η.2.2.1, η.2.2.2.2)

/-- The (Z12) trial law (reused `SC.Z12.law`). -/
noncomputable def z12Law (ω : Z12Om K X) : ℝ := SC.Z12.law K.BZ12 (JA X) (ℓA X) ω

/-- **The joint hidden law `μΦ`** (D6-HID; D2-9): `σ ∼ μ_{G,λ_c}`, the (Z12) trials, and the
continuous part `(u, ρ, θ)` independent; given `u`, the status table (Bernoulli `h(u_{va})`) and the
redraw `σ′` (the conditional copy of the active spins of `𝒜(u)` given `σ` off `𝒜(u)`).  As a
measure: the sum over the discrete coordinates of their weights times the continuous law with the
`u`-dependent density, pushed to the coordinate tuple. -/
noncomputable def muPhi2 : Measure (Hid K X) :=
  ∑ σ : Finset V, ∑ σ' : Finset V, ∑ s : X.St → Bool, ∑ ω : Z12Om K X,
    ENNReal.ofReal (spinLaw P σ * z12Law K X ω) •
      ((contLaw K X.St).withDensity fun c =>
          ENNReal.ofReal (statusLaw K.hProm X.stDart c.1 s * redrawK P (act P K.hProm c.1) σ σ')).map
        fun c => (σ, σ', s, ω, c)

/-- **The (A20)-fin atoms added** (M2's `ΦHid = Hid × A20H`): the product of a law on `Hid` with
a finite law `w` on the atoms. -/
noncomputable def withA20 {H A : Type} [MeasurableSpace H] [MeasurableSpace A] [Fintype A]
    (μ : Measure H) (w : A → ℝ) : Measure (H × A) :=
  ∑ a, ENNReal.ofReal (w a) • μ.map fun η => (η, a)

/-- The spin of the hidden data (the explicit argument configuration). -/
def spin (η : Hid K X) : Finset V := η.1

/-- The redrawn configuration (used for inactive terminal and promoted-pin arguments,
`projection.md:175`). -/
def spinRedraw (η : Hid K X) : Finset V := η.2.1

/-- The cube of the hidden data. -/
def cube (η : Hid K X) : V × V → ℝ := η.2.2.2.2.1

/-- The status table of the hidden data. -/
def status (η : Hid K X) : X.St → Bool := η.2.2.1

/-- The (Z12) trial outcomes of the hidden data. -/
def trials (η : Hid K X) : Z12Om K X := η.2.2.2.1

/-- The phase values of the hidden data. -/
noncomputable def phases (η : Hid K X) : V × V → ℂ := fun q => phaseVal (η.2.2.2.2.2.1 q)

/-- The thresholds of the hidden data. -/
def thresholds (η : Hid K X) : X.St → ℝ := η.2.2.2.2.2.2

end Hid2

end CritFPTAS.SC.Phi
