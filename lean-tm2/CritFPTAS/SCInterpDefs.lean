import CritFPTAS.AHV8
import CritFPTAS.SCClkSibDefs
import CritFPTAS.SCClkHardDefs
import CritFPTAS.SCSparseDefs
import CritFPTAS.ScaleHYPM
import CritFPTAS.SCGenS1

/-!
# SC-INTERP (obligation `scinterp`): definitions and statement propositions (all sorry-free)

Design report: `formalization/reports/SCINTERP-design.md`. Source: `proof/interpolation.md` (all),
the transfer claim (I2) at `interpolation.md:24–29`. Node row: `reports/simplify/phase0/CORRECTED-DAG.md`
§2.4 SC-INTERP ("(I1)-(I9) => (I2); (I7)-(I9) proved once (M-11); hard labels by HYP-M (R-14); one h*
in (2,2.75] (R-15)"); analyses `reports/simplify/spincore/G5-interp-v6-static-scores.md` (+ `.check.md`),
`reports/simplify/SPINCORE-SIMPLIFIED.md` (SC35-15).

This module contains **only definitions** (fixed Lean definitions, P16 rule 2) and the statement
propositions `…Stmt` of the targets and nodes of SC-INTERP, so that node proofs can assume other
nodes without importing a file with `sorry` (LOCAL_WORKFLOW §4c). It imports only sorry-free
modules: the root (`AHV8`, `ScaleHYPM`, `SCGenS1`, …) and the sorry-free definition modules of the
frozen upstream workstreams `scclksib` (`SCClkSibDefs`), `scclkhard` (`SCScoresDefs`,
`SCClkHardDefs`) and `scsparse` (`SCSparseDefs`).

## §1. Labels and `H` with general slot labels

* `dirDs Qd ρ k = ρ_k − p₀`, `dirEs Qd w ρ k s = M_s − ρ_k` (`interpolation.md:13`, chronological
  departure `k`, slot `s`; the mark `M_s = markOf` of the raw letter); `slotLab … x y` the slot labels
  `u_i(x,w) = p₀ + xD_i + wE_i`.
* `Hlab P Dp rb bexp w lab` — `H` of (I1) with **general complex slot labels** `lab`:
  `U q^{−t} E_G[1{σ_P=0} ∏_i ℓ_{lab_i}(σ_{r(i)})]`, `0` on failed bare paths. `H(x,w) = Hlab(slotLab x w)`
  (`evalC2_Hpoly`, proved in `SCInterpBasic`). The labels of §3 and §4 ("`F(u)` … with respect to the
  ordinary labels", sign perturbations, real tests) are instances.

## §2. Ordinary and exceptional sites (`interpolation.md:91`, §3 first paragraph)

* `termV` the terminal `v_t`; `slotsTo P w k v` the side slots of departure `k` addressing `v`;
  `addrCount`; `ordRoots P w` — the **ordinary roots**: exterior roots addressed by exactly one side
  slot and not adjacent to the terminal ("All other unselected slots have distinct exterior sites,
  called ordinary"; "contact with the terminal" is exceptional); `excSlots`, `nExc` (number of
  exceptional slots plus exceptional roots).
* `ordSep` (ordinary and separated, `interpolation.md:103`), `ordFar` (ordinary and at distance `≥ 2`
  from the observed crowded endpoints, `interpolation.md:143`).
* `dirD`, `dirE`, `rootLabR`, `rootLabC`: the directions and labels transported to the roots (sum over
  the addressing slots; for an ordinary root this is the value of its unique slot).
* `pinGlue Y u U`: labels `u` on `Y`, hard pins `1` on `U`, `0` elsewhere ("Extra real factors on
  exceptional exterior centers can be chosen at fixed labels zero or one").
* `maEvalC`, `labFC`: the complex multiaffine extension of the exterior label function
  `SCScores.labF` (`F(u) = E_H ∏_{i∈X}(1+u_iX_i)`); `Kext` the scalar `K = U q^{−t} Pr_G(σ_{V(l)} = 0)`
  (`interpolation.md:95`: "The scalar restoring `U q^{−t} Pr_G(σ_P=0)` is denoted by `K`").

## §3. Laws, charges, averages

`augLiveAt` (the augmented live sum at one level, `= AH.augLiveSum`), `AugCharge` (a charge on the
augmented bare law: `Z ≥ 1`, `E e^{cZ} ≤ (2n+2)^C`), `avgSgnT` (uniform signs on all slots),
`chosenSeq`, `markSeq`, `genW` (the generative law of `interpolation.md:11`), `condOcc`
(`E_π[σ_i | σ_S = ω]`, for (P3)), `testPt` (the four real tests of (I9)), `YselOK` (admissible
ordinary selections).

## §4. Statement propositions

Targets: `XTubeStmt`, `WDiskStmt` (the two halves of (I2)); exports `I7Stmt`, `I8Stmt`, `I8CStmt`,
`I9Stmt` (M-11; consumers SPARSE-EMIT (S15) and SC-CHAIN `chain.md:167`). Nodes: `ExcStmt`,
`ExcCountStmt`, `GenStmt`, `DiskIdStmt`, `I4Stmt`, `I6RStmt`, `I6MStmt`, `DiskStmt`, `SegStmt`.
INTERFACE-PENDING: `P3Stmt` (CUTS-UL, `cuts.md` (P3), not yet started).
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace CritFPTAS
namespace SCInterp

open Finset AH

/-! ## §1. Labels and `H` with general slot labels -/

section slots

variable {V : Type*} [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)

/-- `D = ρ_k − p₀` at the chronological departure `k` (`interpolation.md:13`). -/
def dirDs {m t : ℕ} (Qd : Quadrature d m) (ρ : Fin t → Fin m) (k : Fin t) : ℝ :=
  Qd.node (ρ (Fin.rev k)) - p0 d

/-- `E_s = M_s − ρ_k` at the side slot `s` of the chronological departure `k`
(`interpolation.md:13`; the mark `M_s` is `markOf` of the raw letter, `interpolation.md:11`). -/
def dirEs {m t : ℕ} (Qd : Quadrature d m) (w : Word d t) (ρ : Fin t → Fin m) (k : Fin t)
    (s : Fin d) : ℝ :=
  markOf (letterAt w k) s - Qd.node (ρ (Fin.rev k))

/-- **The slot labels** `u_i(x,w) = p₀ + xD_i + wE_i` (`interpolation.md:14`), complex `x, w`. -/
def slotLab {m t : ℕ} (Qd : Quadrature d m) (w : Word d t) (ρ : Fin t → Fin m) (x y : ℂ) :
    Fin t → Fin d → ℂ :=
  fun k s => (p0 d : ℂ) + x * (dirDs Qd ρ k : ℂ) + y * (dirEs Qd w ρ k s : ℂ)

/-- **`H` with general complex slot labels** (`interpolation.md:19–22`, (I1)):
`U q^{−t} Σ_I gibbsW(I) 1{σ_P = 0} ∏_{departures k} ∏_{unselected slots s} (1 + lab_{k,s} X_{r(s)})`;
zero on failed bare paths ("Use zero on failed bare paths"). `H(x,w)` is `Hlab` at `slotLab x w`. -/
def Hlab (Dp : V → ℝ) (rb bexp : ℕ) {t : ℕ} (w : Word d t) (lab : Fin t → Fin d → ℂ) : ℂ :=
  if (P.bareRun w).isSome then
    ((P.dampU Dp rb bexp t w * (qd d)⁻¹ ^ t : ℝ) : ℂ) *
      ∑ I ∈ indepSets P.G P.S,
        ((gibbsW P I * ∏ k : Fin t, (1 - spinV I (pivAt P w k)) : ℝ) : ℂ) *
          ∏ k : Fin t, ∏ s ∈ sideSlots (letterAt w k),
            (1 + lab k s * ((Xsp (d := d) I (slotAt P w k s) : ℝ) : ℂ))
  else 0

end slots

/-! ## §2. Ordinary and exceptional sites -/

section sites

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)

/-- The terminal `v_t`, the current vertex of the bare run (the root on a failed bare run, never
read there). -/
def termV {t : ℕ} (w : Word d t) : V :=
  match P.bareRun w with
  | some bs => bs.cur
  | none => P.root

/-- The side slots of the chronological departure `k` addressing `v`. -/
def slotsTo {t : ℕ} (w : Word d t) (k : Fin t) (v : V) : Finset (Fin d) :=
  (sideSlots (letterAt w k)).filter (fun s => slotAt P w k s = some v)

/-- The number of side slots of the path addressing `v`. -/
def addrCount {t : ℕ} (w : Word d t) (v : V) : ℕ := ∑ k : Fin t, (slotsTo P w k v).card

/-- **The ordinary roots** (`interpolation.md:91`: "A departure is exceptional at the two ends, for a
missing slot, an extra pivot adjacency, contact with the terminal, or a multiply attached exterior
site. … All other unselected slots have distinct exterior sites, called ordinary"): the exterior roots
of the bare path addressed by exactly one side slot and not adjacent to the terminal. -/
def ordRoots {t : ℕ} (w : Word d t) : Finset V :=
  (SCForest.exX P (SCGreen.barePath P w)).filter
    (fun i => addrCount P w i = 1 ∧ ¬ P.GS.Adj (termV P w) i)

/-- The exceptional side slots of the departure `k`: those not addressing an ordinary root (dummies,
missing slots, path vertices, multiply attached or terminal-adjacent roots). -/
def excSlots {t : ℕ} (w : Word d t) (k : Fin t) : Finset (Fin d) :=
  (sideSlots (letterAt w k)).filter (fun s => ∀ i ∈ ordRoots P w, slotAt P w k s ≠ some i)

/-- **The number of exceptional sites**: exceptional slots plus exceptional roots
(`interpolation.md:91`: "Their number is `O(1+R)` with a fixed radius"). -/
def nExc {t : ℕ} (w : Word d t) : ℕ :=
  (∑ k : Fin t, (excSlots P w k).card) +
    (SCForest.exX P (SCGreen.barePath P w) \ ordRoots P w).card

/-- **The separated ordinary roots** (`interpolation.md:103`: "In (I5) we may keep only the sets of
differentiated ordinary sites separated by distance greater than three, by classifying the others as
exceptional"; `X_g` = `SCClkHard.sepRoots`). -/
def ordSep {t : ℕ} (w : Word d t) : Finset V :=
  ordRoots P w ∩ SCClkHard.sepRoots P (SCGreen.barePath P w)

/-- **The ordinary roots away from the observed sites** (`interpolation.md:143`: "Use the ordinary
sites of §3 excluding also roots within one step of an observed site"), for a forest `par` and the
spacing `L` (observed set `D = SCArms.crowdSet`). -/
def ordFar {t : ℕ} (w : Word d t) (par : V → Option V) (L : ℕ) : Finset V :=
  (ordRoots P w).filter (fun i =>
    ∀ z ∈ SCArms.crowdSet (SCForest.exH P (SCGreen.barePath P w))
        (SCForest.exX P (SCGreen.barePath P w)) par L,
      i ≠ z ∧ ¬ (SCForest.exH P (SCGreen.barePath P w)).Adj i z)

/-- `D_i` at the root `i` (the sum over the side slots addressing `i`; for an ordinary root, the value
`ρ_{k(i)} − p₀` of its unique slot). -/
def dirD {m t : ℕ} (Qd : Quadrature d m) (w : Word d t) (ρ : Fin t → Fin m) (i : V) : ℝ :=
  ∑ k : Fin t, ((slotsTo P w k i).card : ℝ) * dirDs Qd ρ k

/-- `E_i` at the root `i` (for an ordinary root, `M_i − ρ_{k(i)}` of its unique slot). -/
def dirE {m t : ℕ} (Qd : Quadrature d m) (w : Word d t) (ρ : Fin t → Fin m) (i : V) : ℝ :=
  ∑ k : Fin t, ∑ s ∈ slotsTo P w k i, dirEs Qd w ρ k s

/-- Real root labels `p₀ + xD_i + yE_i` (`x = y = 1`: the marks on the ordinary roots). -/
def rootLabR {m t : ℕ} (Qd : Quadrature d m) (w : Word d t) (ρ : Fin t → Fin m) (x y : ℝ)
    (i : V) : ℝ :=
  p0 d + x * dirD P Qd w ρ i + y * dirE P Qd w ρ i

/-- Complex root labels `p₀ + xD_i + yE_i`. -/
def rootLabC {m t : ℕ} (Qd : Quadrature d m) (w : Word d t) (ρ : Fin t → Fin m) (x y : ℂ)
    (i : V) : ℂ :=
  (p0 d : ℂ) + x * (dirD P Qd w ρ i : ℂ) + y * (dirE P Qd w ρ i : ℂ)

end sites

/-- **Pins** (`interpolation.md:95`: "Extra real factors on exceptional exterior centers can be chosen
at fixed labels zero or one"; `:136`: "expand their factors into `ℓ_0, ℓ_1`"): labels `u` on `Y`,
label `1` on `U`, label `0` elsewhere. -/
def pinGlue {V α : Type*} [DecidableEq V] [Zero α] [One α] (Y : Finset V) (u : V → α)
    (U : Finset V) : V → α :=
  fun i => if i ∈ Y then u i else if i ∈ U then 1 else 0

/-- The complex multiaffine extension of `SCScores.maEval`. -/
def maEvalC {ι : Type*} [DecidableEq ι] (X : Finset ι) (c : Finset ι → ℝ) (u : ι → ℂ) : ℂ :=
  ∑ D ∈ X.powerset, (c D : ℂ) * ∏ i ∈ D, u i

section ext

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)

/-- **The exterior label function at complex labels**: `F(u) = E_H ∏_{i∈X}(1 + u_iX_i)` on the
exterior `H` of the prefix path `l` (`interpolation.md:95`; real version `SCScores.labF`, equal to
`SCScores.maEval` by `SCScores.labF_eq_maEval`). -/
def labFC (l : List V) (u : V → ℂ) : ℂ := maEvalC (SCForest.exX P l) (SCScores.labCoef P l) u

/-- **The scalar `K`** (`interpolation.md:95`: "The scalar restoring `U q^{−t} Pr_G(σ_P=0)` is denoted
by `K`, incorporating any fixed exterior normalization"): `U q^{−t} Z(G[S∖V(l)])/Z(G[S])`, i.e.
`U q^{−t} Pr_G(σ_P = 0) Pr_{G−P}(σ_{v_t} = 0)` for the bare path `l = [v_t, …, v_0]`. -/
def Kext (Dp : V → ℝ) (rb bexp : ℕ) {t : ℕ} (w : Word d t) : ℝ :=
  P.dampU Dp rb bexp t w * (qd d)⁻¹ ^ t *
    (Z P.G (lamc d) (SCClkRows.extV P (SCGreen.barePath P w)) / Z P.G (lamc d) P.S)

open Classical in
/-- **The augmented live sum at one level** (`= AH.augLiveSum`, `SCInterpBasic.augLiveSum_eq`):
`E_live,π f = Σ_{w live} (d!d)^{−t} Σ_ρ postW · f`. -/
def augLiveAt {m : ℕ} (Qd : Quadrature d m) (t : ℕ) (f : Word d t → (Fin t → Fin m) → ℝ) : ℝ :=
  ∑ w : Word d t, if P.live w then mass d t * ∑ ρ, postW Qd w ρ * f w ρ else 0

end ext

section laws

variable {d : ℕ}

/-- **A charge on the augmented bare law** (`interpolation.md:4`: "A charge `Z ≥ 1` has
`E_bare e^{cZ} ≤ (2n+2)^C`"; `:161`: "enlarge `Z` to include a charge on the independent marks"):
`Z ≥ 1` and `Σ_w (d!d)^{−t} Σ_ρ postW e^{cZ} ≤ (2n+2)^C`. -/
def AugCharge {m : ℕ} (Qd : Quadrature d m) (t n : ℕ) (c C : ℝ)
    (Z : Word d t → (Fin t → Fin m) → ℝ) : Prop :=
  (∀ w ρ, 1 ≤ Z w ρ) ∧
    ∑ w : Word d t, mass d t * ∑ ρ, postW Qd w ρ * Real.exp (c * Z w ρ) ≤ (2 * (n : ℝ) + 2) ^ C

/-- The uniform average over sign arrays `ε ∈ {±1}^{t×d}` (`interpolation.md:89`: "Adding independent
mean-zero signs times a sufficiently small fixed constant to the unselected labels"). -/
def avgSgnT {t : ℕ} (φ : (Fin t → Fin d → Bool) → ℝ) : ℝ :=
  ∑ ε, ((2 : ℝ)⁻¹) ^ (t * d) * φ ε

/-- The chosen slots of a word (letter index, most recent first). -/
def chosenSeq {t : ℕ} (w : Word d t) : Fin t → Fin d := fun j => (w j).1 (w j).2

/-- The marks of a word: `M_s = 1` iff the slot `s` sits before the chosen position. -/
def markSeq {t : ℕ} (w : Word d t) : Fin t → Fin d → Bool := fun j s => decide ((w j).1.symm s < (w j).2)

/-- **The generative law of one departure** (`interpolation.md:11`: "draw a priority `ρ_j` … put an
independent Bernoulli bit `M_i` of mean `ρ_j` at each of the `d−1` unchosen slots"): chosen slot
uniform, node `l` with mass `π_l`, independent Bernoulli(`r_l`) marks on the other slots, no mark on
the chosen slot. -/
def genW {m : ℕ} (Qd : Quadrature d m) (c : Fin d) (l : Fin m) (M : Fin d → Bool) : ℝ :=
  (d : ℝ)⁻¹ * Qd.mass l * (if M c then 0 else 1) *
    ∏ s ∈ univ.erase c, (if M s then Qd.node l else 1 - Qd.node l)

/-- The four real tests `B = {(±a,0),(0,±a)}` of (I9) (`interpolation.md:163`). -/
def testPt (a : ℝ) : Fin 4 → ℝ × ℝ := ![(a, 0), (-a, 0), (0, a), (0, -a)]

end laws

/-- `E_π[σ_i | σ_S = ω]` for the hard-core law at activities `b` on `H` (`0` if `ω` is infeasible). -/
def condOcc {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (b : V → ℝ) (S ω : Finset V) (i : V) : ℝ :=
  SCClock.hcE H b univ (fun J => if J ∩ S = ω then SCClock.occ i J else 0) /
    SCClock.hcE H b univ (fun J => if J ∩ S = ω then 1 else 0)

/-- **Admissible ordinary selections** (`interpolation.md:136`: "The estimates above are uniform in a
choice of these exceptional pins made given the bare site path"; `:91`: "One may exclude any further
fixed neighborhood of these defects at the same type of cost"): a set of ordinary roots chosen as a
function of the chosen slots (hence of the bare site path), omitting at most `CY(1+R)` ordinary
roots. -/
def YselOK {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ} (P : DirectedProblem V d) (Dp : V → ℝ)
    (rb : ℕ) (CY : ℝ) {t : ℕ} (Ysel : Word d t → Finset V) : Prop :=
  (∀ w w' : Word d t, chosenSeq w = chosenSeq w' → Ysel w = Ysel w') ∧
    ∀ w : Word d t, P.live w → Ysel w ⊆ ordRoots P w ∧
      ((ordRoots P w \ Ysel w).card : ℝ) ≤ CY * (1 + P.dampCharge Dp rb t w)

/-! ## §4. Statement propositions -/

section stmts

variable (d : ℕ) {m : ℕ} (Qd : Quadrature d m)

/-! ### The targets: the two halves of (I2) -/

/-- **(I2), x-tube half** (`interpolation.md:24–29`: "`sup_{dist(x,[0,1])≤c, |w|≤c} ‖H(x,w)‖_2 … ≤
(2n+2)^C`. One may use the restriction to live histories"), in the damping form of `HYPM` (every
larger damping works, `AHULocal.dampU_antitone`). -/
def XTubeStmt : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ rb₀ : ℕ, ∀ rb : ℕ, rb₀ ≤ rb → ∃ bexp₀ : ℕ, ∀ bexp : ℕ, bexp₀ ≤ bexp →
    ∃ C : ℝ, ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (Dp : V → ℝ)
      (n : ℕ), P.S.card ≤ n → P.DampSandwich Dp n → ∀ t : ℕ, ∀ x y : ℂ,
        x ∈ InterpLog.tube c → ‖y‖ ≤ c →
          augLiveSum P Qd (fun t w ρ => ‖evalC2 x y (Hpoly P Qd Dp rb bexp t w ρ)‖ ^ 2) t ≤
            ((2 * (n : ℝ) + 2) ^ C) ^ 2

/-- **(I2), endpoint-disk half** (`interpolation.md:26–27`: "`+ sup_{|w|≤1+c}‖H(1,w)‖_2 ≤ (2n+2)^C`"). -/
def WDiskStmt : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ rb₀ : ℕ, ∀ rb : ℕ, rb₀ ≤ rb → ∃ bexp₀ : ℕ, ∀ bexp : ℕ, bexp₀ ≤ bexp →
    ∃ C : ℝ, ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (Dp : V → ℝ)
      (n : ℕ), P.S.card ≤ n → P.DampSandwich Dp n → ∀ t : ℕ, ∀ y : ℂ, ‖y‖ ≤ 1 + c →
        augLiveSum P Qd (fun t w ρ => ‖evalC2 1 y (Hpoly P Qd Dp rb bexp t w ρ)‖ ^ 2) t ≤
          ((2 * (n : ℝ) + 2) ^ C) ^ 2

/-! ### INTERFACE-PENDING: (P3) of CUTS-UL (not yet started) -/

/-- **INTERFACE-PENDING (P3)** (`proof/cuts.md:22–28`, verbatim form): "The second estimate concerns
`H=G−P`, `X=N(P)∖P`, and the Gibbs law `π` on `H`, with arbitrary root activities in `{0}∪[λ_−,λ_c]` on
`X`, unchanged critical activities elsewhere. The lower bound `λ_−>0` is fixed. Take a breadth-first
forest in `H` from `X` and let `S` consist of both endpoints of every nonforest edge having a
**different** nonforest edge within a sufficiently large fixed distance. Components not meeting `X`
may be ignored. Then `log E_π exp(c Σ_{i∈X} |E_π[σ_i|σ_S] − E_πσ_i|²) ≤ C Z(P)` (P3). The cost is
common to all admitted choices in either statement". `S` is `SCArms.crowdSet` at the spacing `L`
(the same object as SPARSE-CORE's `D`); `Z(P)` a charge (`SCForest.IsCharge`) common to every forest
and activity choice; the prefix form of the other spin-core interfaces. Reconciled at integration
with the CUTS-UL (P3) milestone (adapter lemma if its statement differs). -/
def P3Stmt : Prop :=
  ∀ lm : ℝ, 0 < lm → ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∃ c C c₁ C₁ : ℝ, 0 < c ∧ 0 ≤ C ∧ 0 < c₁ ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (n : ℕ), P.S.card ≤ n →
      ∀ N : ℕ, ∃ Z : Word d N → ℝ, SCForest.IsCharge d N n c₁ C₁ Z ∧
        ∀ (w : Word d N) (t : ℕ) (ht : t ≤ N), P.bareLiveP t (SCGreen.wpre w t ht) →
          ∀ par : V → Option V, SCForest.IsBFSForest
              (SCForest.exH P (SCGreen.barePath P (SCGreen.wpre w t ht)))
              (SCForest.exX P (SCGreen.barePath P (SCGreen.wpre w t ht))) par →
          ∀ b : V → ℝ,
            (∀ v ∈ SCForest.exX P (SCGreen.barePath P (SCGreen.wpre w t ht)),
              b v = 0 ∨ (lm ≤ b v ∧ b v ≤ lamc d)) →
            (∀ v ∉ SCForest.exX P (SCGreen.barePath P (SCGreen.wpre w t ht)), b v = lamc d) →
            SCClock.hcE (SCForest.exH P (SCGreen.barePath P (SCGreen.wpre w t ht))) b univ
                (fun I => Real.exp (c * ∑ i ∈ SCForest.exX P (SCGreen.barePath P (SCGreen.wpre w t ht)),
                  (condOcc (SCForest.exH P (SCGreen.barePath P (SCGreen.wpre w t ht))) b
                      (SCArms.crowdSet (SCForest.exH P (SCGreen.barePath P (SCGreen.wpre w t ht)))
                        (SCForest.exX P (SCGreen.barePath P (SCGreen.wpre w t ht))) par L)
                      (I ∩ SCArms.crowdSet (SCForest.exH P (SCGreen.barePath P (SCGreen.wpre w t ht)))
                        (SCForest.exX P (SCGreen.barePath P (SCGreen.wpre w t ht))) par L) i -
                    SCClock.hcE (SCForest.exH P (SCGreen.barePath P (SCGreen.wpre w t ht))) b univ
                      (SCClock.occ i)) ^ 2)) ≤
              Real.exp (C * Z w)

/-! ### Exports (I7)–(I9) (merge M-11) -/

/-- **(I7)** (`interpolation.md:149–155`: "The uniform Hessian comparison (S5) gives, for sufficiently
small fixed `max_h|v_h|`, `log L_ω(v₁,v₂) = ⟨μ,v′⟩ + ½(v′)ᵀNv′ + O(‖v′‖²_∞B_ω)` (I7), where `N` is the
signed chord sum (S1). Here take `B_ω` at least `A_ω` in that comparison. We have `πe^{cB_ω} ≤ e^{CT}`
by (S3) and the quadratic projection estimate (P3) applied to the bounded affine scores. The unconditional
means of these scores are `z_i(u)`. All estimates are uniform for the choices of real exceptional pins"),
in the prefix form of SPARSE-CORE: an error `B_ω ≥ Z + #(X∖Y′) + Σ_{i∈Y′}|μ_i|² = A_ω` (independent of the
test labels) with `π e^{c′B} ≤ e^{C₃T}`, `T = Z + #(X∖Y′) + ‖z(u)‖²` (`z_i(u)` the unconditional scores:
`F_ω` at `D = ∅`), and (S5) with `A = B_ω` on the whole `τ`-domain (which contains `u + v′`). -/
def I7Stmt : Prop :=
  ∀ a : ℝ, 0 < a → ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
    ∃ τ c C₁ c' C₃ C : ℝ, 0 < τ ∧ 0 < c ∧ 0 < c' ∧ 0 ≤ C₃ ∧ 0 ≤ C ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (n : ℕ), P.S.card ≤ n →
        ∀ N : ℕ, ∃ Z : Word d N → ℝ, SCForest.IsCharge d N n c C₁ Z ∧
          ∀ (w : Word d N) (t : ℕ) (ht : t ≤ N), P.bareLiveP t (SCGreen.wpre w t ht) →
            ∀ par : V → Option V, SCForest.IsBFSForest
                (SCForest.exH P (SCGreen.barePath P (SCGreen.wpre w t ht)))
                (SCForest.exX P (SCGreen.barePath P (SCGreen.wpre w t ht))) par →
            ∀ Y' : Finset V, Y' ⊆ SCForest.exX P (SCGreen.barePath P (SCGreen.wpre w t ht)) →
            SCSparse.FarFromD (SCForest.exH P (SCGreen.barePath P (SCGreen.wpre w t ht)))
                (SCArms.crowdSet (SCForest.exH P (SCGreen.barePath P (SCGreen.wpre w t ht)))
                  (SCForest.exX P (SCGreen.barePath P (SCGreen.wpre w t ht))) par L) Y' →
            ∀ u : V → ℝ,
              SCArms.LabelsAdm a (SCForest.exX P (SCGreen.barePath P (SCGreen.wpre w t ht))) Y' Y' u →
              ∃ B : Finset V → ℝ,
                (∀ ω : Finset V, Z w +
                    ((SCForest.exX P (SCGreen.barePath P (SCGreen.wpre w t ht)) \ Y').card : ℝ) +
                    ∑ i ∈ Y', ‖SCSparse.gradLog
                      (SCSparse.Fw (SCForest.exH P (SCGreen.barePath P (SCGreen.wpre w t ht)))
                        (SCForest.exX P (SCGreen.barePath P (SCGreen.wpre w t ht))) d u Y'
                        (SCArms.crowdSet (SCForest.exH P (SCGreen.barePath P (SCGreen.wpre w t ht)))
                          (SCForest.exX P (SCGreen.barePath P (SCGreen.wpre w t ht))) par L) ω)
                      i (SCSparse.cl u)‖ ^ 2 ≤ B ω) ∧
                SCClock.hcE (SCForest.exH P (SCGreen.barePath P (SCGreen.wpre w t ht)))
                    (SCArms.extAct d (SCForest.exX P (SCGreen.barePath P (SCGreen.wpre w t ht))) u) univ
                    (fun I => Real.exp (c' * B (I ∩ SCArms.crowdSet
                      (SCForest.exH P (SCGreen.barePath P (SCGreen.wpre w t ht)))
                      (SCForest.exX P (SCGreen.barePath P (SCGreen.wpre w t ht))) par L))) ≤
                  Real.exp (C₃ * (Z w +
                    ((SCForest.exX P (SCGreen.barePath P (SCGreen.wpre w t ht)) \ Y').card : ℝ) +
                    ∑ i ∈ Y', ‖SCSparse.gradLog
                      (SCSparse.Fw (SCForest.exH P (SCGreen.barePath P (SCGreen.wpre w t ht)))
                        (SCForest.exX P (SCGreen.barePath P (SCGreen.wpre w t ht))) d u Y' ∅ ∅)
                      i (SCSparse.cl u)‖ ^ 2)) ∧
                ∀ ω : Finset V, SCSparse.S5Shape Y'
                  (SCSparse.Fw (SCForest.exH P (SCGreen.barePath P (SCGreen.wpre w t ht)))
                    (SCForest.exX P (SCGreen.barePath P (SCGreen.wpre w t ht))) d u Y'
                    (SCArms.crowdSet (SCForest.exH P (SCGreen.barePath P (SCGreen.wpre w t ht)))
                      (SCForest.exX P (SCGreen.barePath P (SCGreen.wpre w t ht))) par L) ω)
                  (SCSparse.cl u)
                  (SCForest.NMat (SCForest.exH P (SCGreen.barePath P (SCGreen.wpre w t ht)))
                    (SCForest.exX P (SCGreen.barePath P (SCGreen.wpre w t ht))) d par) τ C (B ω)

/-- **(I8), with the constant direction included** (`interpolation.md:157–161`: "For `r′=D,E,D+E` we
have `|(r′)ᵀNr′| ≤ CZ` (I8). Here enlarge `Z` to include a charge on the independent marks … The
ordinary sites and forest depend only on the bare site path"; `sparse.md:240`: "In applications the
second assertion is (I8) with the constant direction included"): one augmented charge `Z` per level, at
every bare-live word, priority draw, forest and set `Y` of ordinary roots, for every real combination
`r = α1 + βD + γE` with `|α|,|β|,|γ| ≤ 1` (this contains `D, E, D+E` and the constant direction):
`|Σ_{i,j∈Y} r_i N_ij r_j| ≤ C(Z + #(X∖Y))` (the exceptional count is the one of (S2)). -/
def I8Stmt : Prop :=
  ∃ c C₁ C : ℝ, 0 < c ∧ 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (n : ℕ), P.S.card ≤ n →
      ∀ t : ℕ, ∃ Z : Word d t → (Fin t → Fin m) → ℝ, AugCharge Qd t n c C₁ Z ∧
        ∀ w : Word d t, P.bareLiveP t w → ∀ ρ : Fin t → Fin m,
          ∀ par : V → Option V, SCForest.IsBFSForest (SCForest.exH P (SCGreen.barePath P w))
              (SCForest.exX P (SCGreen.barePath P w)) par →
          ∀ Y : Finset V, Y ⊆ ordRoots P w → ∀ α β γ : ℝ, |α| ≤ 1 → |β| ≤ 1 → |γ| ≤ 1 →
            |∑ i ∈ Y, ∑ j ∈ Y, (α + β * dirD P Qd w ρ i + γ * dirE P Qd w ρ i) *
                SCForest.NMat (SCForest.exH P (SCGreen.barePath P w))
                  (SCForest.exX P (SCGreen.barePath P w)) d par i j *
                (α + β * dirD P Qd w ρ j + γ * dirE P Qd w ρ j)| ≤
              C * (Z w ρ + ((SCForest.exX P (SCGreen.barePath P w) \ Y).card : ℝ))

/-- **(I8), complex span** (`interpolation.md:161`: "By polarization (I8) also controls the quadratic
term in (I7) with any bounded complex coefficients on this span"): the same, for complex coefficients
of modulus `≤ 1` on `span{1, D, E}`, with constant `12C` (polarization; proved from `I8Stmt` in
`SCInterpBasic.i8c_of_i8`). -/
def I8CStmt : Prop :=
  ∃ c C₁ C : ℝ, 0 < c ∧ 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (n : ℕ), P.S.card ≤ n →
      ∀ t : ℕ, ∃ Z : Word d t → (Fin t → Fin m) → ℝ, AugCharge Qd t n c C₁ Z ∧
        ∀ w : Word d t, P.bareLiveP t w → ∀ ρ : Fin t → Fin m,
          ∀ par : V → Option V, SCForest.IsBFSForest (SCForest.exH P (SCGreen.barePath P w))
              (SCForest.exX P (SCGreen.barePath P w)) par →
          ∀ Y : Finset V, Y ⊆ ordRoots P w → ∀ α β γ : ℂ, ‖α‖ ≤ 1 → ‖β‖ ≤ 1 → ‖γ‖ ≤ 1 →
            ‖∑ i ∈ Y, ∑ j ∈ Y, (α + β * (dirD P Qd w ρ i : ℂ) + γ * (dirE P Qd w ρ i : ℂ)) *
                (SCForest.NMat (SCForest.exH P (SCGreen.barePath P w))
                  (SCForest.exX P (SCGreen.barePath P w)) d par i j : ℂ) *
                (α + β * (dirD P Qd w ρ j : ℂ) + γ * (dirE P Qd w ρ j : ℂ))‖ ≤
              C * (Z w ρ + ((SCForest.exX P (SCGreen.barePath P w) \ Y).card : ℝ))

/-- **(I9)** (`interpolation.md:163–167`: "Choose a small fixed `a>0` so that the four real tests
`𝓑={(±a,0),(0,±a)}` remain in the rectangle of §2. Applying (I7) to both signs bounds the modulus of each
linear coefficient by `CB_ω + CΣ_{b∈𝓑}log⁺L_ω(b)`, enlarging `B_ω` by `Z` as just specified. Substitution
in (I7) gives, for every `ε>0` and sufficiently small fixed `|v₁|,|v₂|`,
`|log L_ω(v₁,v₂)| ≤ ε(B_ω + Σ_{b∈𝓑}log⁺L_ω(b))` (I9)"), at the base points `u = u(x₀,0)`, `x₀ ∈ [0,1]`, of
the segment, with real exceptional pins, test roots `Y′` ordinary and away from the observed set
(merge M-11: one statement for the x-tube and for chain (S15), whose base point is `x₀ = 0`). Constants
first (the spacing `L`, then every small test distance `a ≤ a₀` — "Choose a small fixed `a>0` so that the
four real tests remain in the rectangle of §2": the consumer picks `a` below its rectangle — then the
moment constants, the linear constant and the radius function `v₀(ε)`), then the problem and one augmented
charge per level; the error `B_ω` is independent
of `ε` and of the test labels. `L_ω(v₁,v₂) = F_ω(u + v₁D + v₂E)` (`F_ω = SCSparse.Fw`: "`1+v′Y = ℓ_{u+v′}/ℓ_u`"),
`log` = the segment logarithm `SCSparse.logSeg` (`exp(logSeg) = F_ω` is part of (S5)). The linear bound
is also the first assertion of (S15) ("testing at small fixed shifts of either sign"). -/
def I9Stmt : Prop :=
  ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ aT : ℝ, 0 < aT → aT ≤ a₀ →
    ∃ (c₁ C₁ c' C₃ Clin : ℝ) (v₀ : ℝ → ℝ),
    0 < c₁ ∧ 0 < c' ∧ 0 ≤ C₃ ∧ 0 ≤ Clin ∧ (∀ ε : ℝ, 0 < ε → 0 < v₀ ε) ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (n : ℕ), P.S.card ≤ n →
      ∀ t : ℕ, ∃ Z : Word d t → (Fin t → Fin m) → ℝ, AugCharge Qd t n c₁ C₁ Z ∧
        ∀ w : Word d t, P.bareLiveP t w → ∀ ρ : Fin t → Fin m,
        ∀ par : V → Option V, SCForest.IsBFSForest (SCForest.exH P (SCGreen.barePath P w))
            (SCForest.exX P (SCGreen.barePath P w)) par →
        ∀ Y' : Finset V, Y' ⊆ ordRoots P w →
        SCSparse.FarFromD (SCForest.exH P (SCGreen.barePath P w))
            (SCArms.crowdSet (SCForest.exH P (SCGreen.barePath P w))
              (SCForest.exX P (SCGreen.barePath P w)) par L) Y' →
        ∀ x₀ : ℝ, 0 ≤ x₀ → x₀ ≤ 1 →
        ∀ U : Finset V, U ⊆ SCForest.exX P (SCGreen.barePath P w) \ Y' →
          ∃ B : Finset V → ℝ,
            (∀ ω : Finset V, Z w ρ + ((SCForest.exX P (SCGreen.barePath P w) \ Y').card : ℝ) +
                ∑ i ∈ Y', ‖SCSparse.gradLog
                  (SCSparse.Fw (SCForest.exH P (SCGreen.barePath P w))
                    (SCForest.exX P (SCGreen.barePath P w)) d
                    (pinGlue Y' (rootLabR P Qd w ρ x₀ 0) U) Y'
                    (SCArms.crowdSet (SCForest.exH P (SCGreen.barePath P w))
                      (SCForest.exX P (SCGreen.barePath P w)) par L) ω)
                  i (SCSparse.cl (pinGlue Y' (rootLabR P Qd w ρ x₀ 0) U))‖ ^ 2 ≤ B ω) ∧
            SCClock.hcE (SCForest.exH P (SCGreen.barePath P w))
                (SCArms.extAct d (SCForest.exX P (SCGreen.barePath P w))
                  (pinGlue Y' (rootLabR P Qd w ρ x₀ 0) U)) univ
                (fun I => Real.exp (c' * B (I ∩ SCArms.crowdSet (SCForest.exH P (SCGreen.barePath P w))
                  (SCForest.exX P (SCGreen.barePath P w)) par L))) ≤
              Real.exp (C₃ * (Z w ρ + ((SCForest.exX P (SCGreen.barePath P w) \ Y').card : ℝ) +
                ∑ i ∈ Y', ‖SCSparse.gradLog
                  (SCSparse.Fw (SCForest.exH P (SCGreen.barePath P w))
                    (SCForest.exX P (SCGreen.barePath P w)) d
                    (pinGlue Y' (rootLabR P Qd w ρ x₀ 0) U) Y' ∅ ∅)
                  i (SCSparse.cl (pinGlue Y' (rootLabR P Qd w ρ x₀ 0) U))‖ ^ 2)) ∧
            ∀ ω : Finset V,
              (‖∑ i ∈ Y', SCSparse.gradLog
                    (SCSparse.Fw (SCForest.exH P (SCGreen.barePath P w))
                      (SCForest.exX P (SCGreen.barePath P w)) d
                      (pinGlue Y' (rootLabR P Qd w ρ x₀ 0) U) Y'
                      (SCArms.crowdSet (SCForest.exH P (SCGreen.barePath P w))
                        (SCForest.exX P (SCGreen.barePath P w)) par L) ω)
                    i (SCSparse.cl (pinGlue Y' (rootLabR P Qd w ρ x₀ 0) U)) *
                  (dirD P Qd w ρ i : ℂ)‖ +
                ‖∑ i ∈ Y', SCSparse.gradLog
                    (SCSparse.Fw (SCForest.exH P (SCGreen.barePath P w))
                      (SCForest.exX P (SCGreen.barePath P w)) d
                      (pinGlue Y' (rootLabR P Qd w ρ x₀ 0) U) Y'
                      (SCArms.crowdSet (SCForest.exH P (SCGreen.barePath P w))
                        (SCForest.exX P (SCGreen.barePath P w)) par L) ω)
                    i (SCSparse.cl (pinGlue Y' (rootLabR P Qd w ρ x₀ 0) U)) *
                  (dirE P Qd w ρ i : ℂ)‖ ≤
                Clin * (B ω + ∑ b : Fin 4, max 0 (Real.log ‖SCSparse.Fw
                  (SCForest.exH P (SCGreen.barePath P w)) (SCForest.exX P (SCGreen.barePath P w)) d
                  (pinGlue Y' (rootLabR P Qd w ρ x₀ 0) U) Y'
                  (SCArms.crowdSet (SCForest.exH P (SCGreen.barePath P w))
                    (SCForest.exX P (SCGreen.barePath P w)) par L) ω
                  (fun i => ((pinGlue Y' (rootLabR P Qd w ρ x₀ 0) U i : ℝ) : ℂ) +
                    ((testPt aT b).1 : ℂ) * (dirD P Qd w ρ i : ℂ) +
                    ((testPt aT b).2 : ℂ) * (dirE P Qd w ρ i : ℂ))‖))) ∧
              ∀ ε : ℝ, 0 < ε → ∀ v₁ v₂ : ℂ, ‖v₁‖ ≤ v₀ ε → ‖v₂‖ ≤ v₀ ε →
                ‖SCSparse.logSeg
                    (SCSparse.Fw (SCForest.exH P (SCGreen.barePath P w))
                      (SCForest.exX P (SCGreen.barePath P w)) d
                      (pinGlue Y' (rootLabR P Qd w ρ x₀ 0) U) Y'
                      (SCArms.crowdSet (SCForest.exH P (SCGreen.barePath P w))
                        (SCForest.exX P (SCGreen.barePath P w)) par L) ω)
                    Y' (SCSparse.cl (pinGlue Y' (rootLabR P Qd w ρ x₀ 0) U))
                    (fun i => ((pinGlue Y' (rootLabR P Qd w ρ x₀ 0) U i : ℝ) : ℂ) +
                      v₁ * (dirD P Qd w ρ i : ℂ) + v₂ * (dirE P Qd w ρ i : ℂ))‖ ≤
                  ε * (B ω + ∑ b : Fin 4, max 0 (Real.log ‖SCSparse.Fw
                    (SCForest.exH P (SCGreen.barePath P w)) (SCForest.exX P (SCGreen.barePath P w)) d
                    (pinGlue Y' (rootLabR P Qd w ρ x₀ 0) U) Y'
                    (SCArms.crowdSet (SCForest.exH P (SCGreen.barePath P w))
                      (SCForest.exX P (SCGreen.barePath P w)) par L) ω
                    (fun i => ((pinGlue Y' (rootLabR P Qd w ρ x₀ 0) U i : ℝ) : ℂ) +
                      ((testPt aT b).1 : ℂ) * (dirD P Qd w ρ i : ℂ) +
                      ((testPt aT b).2 : ℂ) * (dirE P Qd w ρ i : ℂ))‖))

/-! ### Nodes -/

/-- **[EXC] the exceptional-slot lemma** (`interpolation.md:91`: "On exception sites any products of
the real factors can be removed or imposed at cost `e^{C(1+R)}` in either direction for the
expectation. Indeed on making the sites vacant every factor is at least one and the probability cost is
at most `(1+λ_c)` per site in the remaining model. Dummies and pivot endpoints have known vacant spins";
`:136`: "At complex labels on exceptional slots expand their factors into `ℓ_0,ℓ_1`; the sum of absolute
coefficients is at most `e^{C(1+R)}`. Repeated vacancy indicators collapse, with at most that much
additional scalar loss"; `:95`: "Extra real factors on exceptional exterior centers can be chosen at fixed
labels zero or one, or dropped"), pathwise on a live word, for every set `Y` of ordinary roots (the
others reclassified as exceptional), with the cost written through the exceptional count:
(a) complex labels of modulus `≤ 4` (this contains the x-tube labels and the disk labels
`ρ + w(M−ρ)`, `|w| ≤ 1+c`): `|H(lab)| ≤ e^{C(1+#exc)} K Σ_{pins U} |F(u on Y, pins U)|`;
(b) real labels in `[0,1]`: `K F(u on Y, pins U) ≤ e^{C(1+#exc)} H(lab)` for every pin choice `U`. -/
def ExcStmt : Prop :=
  ∃ CE : ℝ, 0 ≤ CE ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (Dp : V → ℝ) (rb bexp : ℕ),
      (∀ v, 0 ≤ Dp v ∧ Dp v ≤ 1) → ∀ (t : ℕ) (w : Word d t), P.live w →
        ∀ Y : Finset V, Y ⊆ ordRoots P w →
          (∀ (lab : Fin t → Fin d → ℂ) (u : V → ℂ), (∀ k s, ‖lab k s‖ ≤ 4) →
              (∀ k, ∀ s ∈ sideSlots (letterAt w k), ∀ i ∈ Y, slotAt P w k s = some i → lab k s = u i) →
              ‖Hlab P Dp rb bexp w lab‖ ≤
                Real.exp (CE * (1 + (nExc P w : ℝ) + ((ordRoots P w \ Y).card : ℝ))) *
                  Kext P Dp rb bexp w *
                  ∑ U ∈ (SCForest.exX P (SCGreen.barePath P w) \ Y).powerset,
                    ‖labFC P (SCGreen.barePath P w) (pinGlue Y u U)‖) ∧
          (∀ (lab : Fin t → Fin d → ℝ) (u : V → ℝ), (∀ k s, 0 ≤ lab k s ∧ lab k s ≤ 1) →
              (∀ i ∈ Y, 0 ≤ u i ∧ u i ≤ 1) →
              (∀ k, ∀ s ∈ sideSlots (letterAt w k), ∀ i ∈ Y, slotAt P w k s = some i → lab k s = u i) →
              ∀ U : Finset V, U ⊆ SCForest.exX P (SCGreen.barePath P w) \ Y →
                Kext P Dp rb bexp w * SCScores.labF P (SCGreen.barePath P w) (pinGlue Y u U) ≤
                  Real.exp (CE * (1 + (nExc P w : ℝ) + ((ordRoots P w \ Y).card : ℝ))) *
                    ‖Hlab P Dp rb bexp w (fun k s => (lab k s : ℂ))‖)

/-- **[EXC-COUNT]** (`interpolation.md:91`: "Their number is `O(1+R)` with a fixed radius, by charging a
chord at the later end and a multiply attached site by a two-step failure. Only a bounded number can
touch the terminal"; `:103`: "An exterior path of length at most three between roots charges at least a
fixed probability of a short failure at a pivot"): on live words, for every flag radius `rb ≥ r₀`, the
number of exceptional sites and the number of non-separated ordinary roots are at most `C(1 + R_t)`,
`R_t = dampCharge` (it counts the short-failure flags `J^b` of window `rb+1` at the live prefixes). -/
def ExcCountStmt : Prop :=
  ∃ (r₀ : ℕ) (C : ℝ), 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (Dp : V → ℝ),
      (∀ v, 0 ≤ Dp v) → ∀ rb : ℕ, r₀ ≤ rb → ∀ (t : ℕ) (w : Word d t), P.live w →
        (nExc P w : ℝ) ≤ C * (1 + P.dampCharge Dp rb t w) ∧
          ((ordRoots P w \ ordSep P w).card : ℝ) ≤ C * (1 + P.dampCharge Dp rb t w)

/-- **[GEN] the generative form of the augmented law** (`interpolation.md:11`: "At each departure `j`
draw a priority `ρ_j` … Conditional on the priority, put an independent Bernoulli bit `M_i` of mean `ρ_j`
at each of the `d−1` unchosen slots there. This has the exact distribution of the indicators of slots
preceding the chosen one"; `pivots.md:140–143`): for every function of the chosen slots, priorities and
marks, the augmented bare sum equals the sum against the product of the generative laws `genW`. -/
def GenStmt : Prop :=
  ∀ (t : ℕ) (G : (Fin t → Fin d) → (Fin t → Fin m) → (Fin t → Fin d → Bool) → ℝ),
    ∑ w : Word d t, mass d t * ∑ ρ, postW Qd w ρ * G (chosenSeq w) ρ (markSeq w) =
      ∑ c : Fin t → Fin d, ∑ ρ : Fin t → Fin m, ∑ M : Fin t → Fin d → Bool,
        (∏ j, genW Qd (c j) (ρ j) (M j)) * G c ρ M

/-- **[DISK-ID] the Fourier step of the endpoint disk** (`interpolation.md:127–131`: "Conditional on the
priorities, replacing `M` by `ρ+w(M−ρ)` multiplies the independent-bit Fourier component on a set `S` by
`w^{|S|}`. For fixed `M`, the difference operator that removes the mean in each bit of `S` gives precisely
`∂_SF(M)∏_{i∈S}(M_i−ρ_{k(i)})`. Hence orthogonality … give `Σ_A(1+r)^{|A|}‖(KF)_A‖²_{2,M} ≤ …`"), generic:
for a multiaffine `F` with real coefficients, Bernoulli(`ρ`) bits on `Y ⊆ X` (other coordinates fixed),
`r ≥ 0` and `|w|² ≤ 1+r`: `E_M|F(ρ+w(M−ρ))|² ≤ E_M Σ_{D⊆Y} r^{|D|} (∂_DF(M))²` (the step
`|M_i−ρ_i| ≤ 1` included). -/
def DiskIdStmt : Prop :=
  ∀ {ι : Type} [DecidableEq ι] (X Y : Finset ι) (c : Finset ι → ℝ) (u₀ ρ : ι → ℝ), Y ⊆ X →
    (∀ i ∈ Y, 0 ≤ ρ i ∧ ρ i ≤ 1) → ∀ (r : ℝ) (y : ℂ), 0 ≤ r → ‖y‖ ^ 2 ≤ 1 + r →
      SCScores.bernExp Y ρ (fun U => ‖maEvalC X c (fun i => if i ∈ Y then
          (ρ i : ℂ) + y * ((SCScores.indL U i - ρ i : ℝ) : ℂ) else (u₀ i : ℂ))‖ ^ 2) ≤
        SCScores.bernExp Y ρ (fun U => ∑ D ∈ Y.powerset, r ^ D.card *
          SCScores.maDer X c D (fun i => if i ∈ Y then SCScores.indL U i else u₀ i) ^ 2)

/-- **[I4] the real moment on the soft rectangle** (`interpolation.md:35–42`, (I3)/(I4): "Then for all
`s<h` positive and any fixed `C₀`, `E(UL_t)^s e^{C₀R} ≤ C_s` (I4)"; `:89`: "The strict bound persists on
a small closed real rectangle surrounding this segment. We can keep every label in a compact subinterval
of `(0,1)` there. Adding independent mean-zero signs times a sufficiently small fixed constant to the
unselected labels also preserves (I3)"; `:91`: "Thus (I4) also bounds the real moment of `H` for every
fixed `s<3` in the stated regions"; R-15: one exponent `h* ∈ (2, 11/4]`, the sharp case `x=w=1` is not
used (R-14)): one `h ∈ (2, 11/4]`, a rectangle `x ∈ [−c₀,1+c₀]`, `|y| ≤ c₀`, sign size `τ ≤ τ₀`, and for
every large damping a bound `E_live,π E_ε |H(slotLab x y + τε)|^h ≤ (2n+2)^C` (the source's constant
`C_s` is a special case). -/
def I4Stmt : Prop :=
  ∃ h c₀ τ₀ : ℝ, 2 < h ∧ h ≤ 11 / 4 ∧ 0 < c₀ ∧ 0 < τ₀ ∧
    ∃ rb₀ : ℕ, ∀ rb : ℕ, rb₀ ≤ rb → ∃ bexp₀ : ℕ, ∀ bexp : ℕ, bexp₀ ≤ bexp → ∃ C : ℝ,
      ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (Dp : V → ℝ) (n : ℕ),
        P.S.card ≤ n → P.DampSandwich Dp n → ∀ (t : ℕ) (x y τ : ℝ),
          -c₀ ≤ x → x ≤ 1 + c₀ → |y| ≤ c₀ → 0 ≤ τ → τ ≤ τ₀ →
            augLiveAt P Qd t (fun w ρ => avgSgnT (d := d) (fun ε =>
              ‖Hlab P Dp rb bexp w (fun k s => slotLab Qd w ρ (x : ℂ) (y : ℂ) k s +
                ((τ * SCProb.sgn (ε k s) : ℝ) : ℂ))‖ ^ h)) ≤ (2 * (n : ℝ) + 2) ^ C

/-- **[I6R] (I6) on the real rectangle** (`interpolation.md:104–114`: "We first bound the score at
`u=ρ`. Perturb each ordinary label by an independent sign `τε_i`, as in §2. For `L=F(u+τε)/F(u)` one has
`EL=1, ELε_i=τz_i(u)` by multiaffinity. By Jensen and the sum of the one-coordinate relative entropies,
`log EL^h ≥ (h−1)ELlogL ≥ (h−1)τ²‖z(u)‖²/2` … proves `E(KF(u))^h e^{c(‖z(u)‖²+Z)} ≤ (2n+2)^C` (I6) after a
small reduction of `h,c` by Hölder. It holds on the full real rectangle of §2 and absorbs any fixed
additional multiple of `R` by stronger damping"), at the real labels `u(x,y)` on an admissible ordinary
selection, summed over the exceptional pins, with the score weight `e^{c‖z‖²}` (the charge part `e^{cZ}`
is separated by Hölder in the consumers). Inputs: [I4], Lemma S1 (`SCGen.lemmaS1`), [EXC] (b), [GEN],
and `SCScores.LabScoreStmt` (`‖z‖_∞ ≤ C` on the exceptional coordinates). -/
def I6RStmt : Prop :=
  ∃ h c c₀ : ℝ, 2 < h ∧ 0 < c ∧ 0 < c₀ ∧ ∀ CY : ℝ, 0 ≤ CY →
    ∃ rb₀ : ℕ, ∀ rb : ℕ, rb₀ ≤ rb → ∃ bexp₀ : ℕ, ∀ bexp : ℕ, bexp₀ ≤ bexp → ∃ C : ℝ,
      ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (Dp : V → ℝ) (n : ℕ),
        P.S.card ≤ n → P.DampSandwich Dp n → ∀ (t : ℕ) (Ysel : Word d t → Finset V),
          YselOK P Dp rb CY Ysel → ∀ x y : ℝ, -c₀ ≤ x → x ≤ 1 + c₀ → |y| ≤ c₀ →
            augLiveAt P Qd t (fun w ρ =>
              ∑ U ∈ (SCForest.exX P (SCGreen.barePath P w) \ Ysel w).powerset,
                (Kext P Dp rb bexp w * SCScores.labF P (SCGreen.barePath P w)
                    (pinGlue (Ysel w) (rootLabR P Qd w ρ x y) U)) ^ h *
                  Real.exp (c * SCScores.hcZsq P (SCGreen.barePath P w)
                    (pinGlue (Ysel w) (rootLabR P Qd w ρ x y) U))) ≤ (2 * (n : ℝ) + 2) ^ C

/-- **[I6M] (I6) at the marks** (`interpolation.md:116–125`: "To obtain (I6) at `u=M`, condition on the
priorities. Equation (B9) gives `Pr(‖z(M)‖²>A) ≤ 2e^{CZ+C‖z(ρ)‖²−δA}` … The three inputs are (I6) at `ρ`,
the unconditional `h′`-moment at `M`, and one. This proves the claimed extension, taking `c` sufficiently
small"; R-14: every hard-label moment is the formal HYP-M `DampedMoments`, `p₀ > 2`; G5 S1: (I6) at `ρ` by
Lemma S1), at the hard labels (the marks `rootLabR 1 1` on the ordinary selection, pins elsewhere), summed
over the pins, for some `s > 2` and score weight `e^{c‖z(M)‖²}`. Inputs: (B9) `SCScores.ScoresStmt`,
`HYPM`, Lemma S1, [EXC] (b), [GEN], `Hpoly_eval_one_one`, `SCScores.LabScoreStmt`. -/
def I6MStmt : Prop :=
  ∃ s c : ℝ, 2 < s ∧ 0 < c ∧ ∀ CY : ℝ, 0 ≤ CY →
    ∃ rb₀ : ℕ, ∀ rb : ℕ, rb₀ ≤ rb → ∃ bexp₀ : ℕ, ∀ bexp : ℕ, bexp₀ ≤ bexp → ∃ C : ℝ,
      ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (Dp : V → ℝ) (n : ℕ),
        P.S.card ≤ n → P.DampSandwich Dp n → ∀ (t : ℕ) (Ysel : Word d t → Finset V),
          YselOK P Dp rb CY Ysel →
            augLiveAt P Qd t (fun w ρ =>
              ∑ U ∈ (SCForest.exX P (SCGreen.barePath P w) \ Ysel w).powerset,
                (Kext P Dp rb bexp w * SCScores.labF P (SCGreen.barePath P w)
                    (pinGlue (Ysel w) (rootLabR P Qd w ρ 1 1) U)) ^ s *
                  Real.exp (c * SCScores.hcZsq P (SCGreen.barePath P w)
                    (pinGlue (Ysel w) (rootLabR P Qd w ρ 1 1) U))) ≤ (2 * (n : ℝ) + 2) ^ C

/-- **[DISK] the endpoint disk before the moment step** (`interpolation.md:127–132`: "Hence orthogonality
and (I5) give `Σ_A(1+r)^{|A|}‖(KF)_A‖²_{2,M} ≤ 2E_M(KF(M))²e^{η(Z+‖z(M)‖²)}`"; `:136`: exceptional slots
by expansion; (I5) = HARD (C39), `SCClkHard.HardStmt`, on the separated ordinary roots `ordSep`): with the
HARD charge `Z` and radius function `rr` (fixed before the problem), for every damping, `η > 0` and
`|y|² ≤ 1 + rr(η)`: `E_live,π |H(1,y)|² ≤ E_live,π[e^{C(1+#exc)} Σ_U (KF_U(M))² · 2e^{η(Z+‖z_U(M)‖²)}]`.
Inputs: HARD, [DISK-ID], [EXC] (a), [GEN]. -/
def DiskStmt : Prop :=
  ∃ (cZ C₁ CE : ℝ) (rr : ℝ → ℝ), 0 < cZ ∧ (∀ η : ℝ, 0 < η → 0 < rr η) ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (n : ℕ), P.S.card ≤ n →
      ∀ t : ℕ, ∃ Z : Word d t → ℝ, SCForest.IsCharge d t n cZ C₁ Z ∧
        ∀ (Dp : V → ℝ) (rb bexp : ℕ), (∀ v, 0 ≤ Dp v ∧ Dp v ≤ 1) → ∀ η : ℝ, 0 < η →
          ∀ y : ℂ, ‖y‖ ^ 2 ≤ 1 + rr η →
            augLiveAt P Qd t (fun w ρ => ‖Hlab P Dp rb bexp w (slotLab Qd w ρ 1 y)‖ ^ 2) ≤
              augLiveAt P Qd t (fun w ρ =>
                Real.exp (CE * (1 + (nExc P w : ℝ) + ((ordRoots P w \ ordSep P w).card : ℝ))) *
                  ∑ U ∈ (SCForest.exX P (SCGreen.barePath P w) \ ordSep P w).powerset,
                    (Kext P Dp rb bexp w * SCScores.labF P (SCGreen.barePath P w)
                        (pinGlue (ordSep P w) (rootLabR P Qd w ρ 1 1) U)) ^ 2 *
                      (2 * Real.exp (η * (Z w + SCScores.hcZsq P (SCGreen.barePath P w)
                        (pinGlue (ordSep P w) (rootLabR P Qd w ρ 1 1) U)))))

/-- **[SEG] the segment bound, pathwise** (`interpolation.md:169–174`: "Writing `H₀=KF(u)`,
`H_b=KF(u+b₁D+b₂E)`, average (I9) using Hölder on `ω`, with weight `ε` per real test and the remaining
weight on the exponential of `B_ω`. Jensen for its small power and `π max(1,L_ω(b)) ≤ 1+H_b/H₀` give
`|KF(u+v₁D+v₂E)| ≤ e^{CεT}H₀^{1−|𝓑|ε}∏_{b∈𝓑}(H₀+H_b)^ε`. The constant in the exponential is independent of
the chosen small `ε`"), with `K` cancelled (both sides are homogeneous of degree one in `K`), at the base
points `u = u(x₀,0)` with pins `U`, ordinary test roots `Y′` away from the observed set at one fixed
spacing `L`, every small test distance `a ≤ a₀` (chosen by the consumer inside its rectangle),
`T = Z + #(X∖Y′) + ‖z(u)‖²`. Inputs: (I9) and `SCSparse.FwCondStmt` (`F_ω` is the
conditional expectation, so `F(y)/F(u) = π[F_ω(y)]`). -/
def SegStmt : Prop :=
  ∃ (L : ℕ) (a₀ : ℝ), 0 < a₀ ∧ ∀ aT : ℝ, 0 < aT → aT ≤ a₀ →
    ∃ (c₁ C₁ C : ℝ) (v₀ : ℝ → ℝ), 0 < c₁ ∧ 0 ≤ C ∧ (∀ ε : ℝ, 0 < ε → 0 < v₀ ε) ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (n : ℕ), P.S.card ≤ n →
      ∀ t : ℕ, ∃ Z : Word d t → (Fin t → Fin m) → ℝ, AugCharge Qd t n c₁ C₁ Z ∧
        ∀ w : Word d t, P.bareLiveP t w → ∀ ρ : Fin t → Fin m,
        ∀ par : V → Option V, SCForest.IsBFSForest (SCForest.exH P (SCGreen.barePath P w))
            (SCForest.exX P (SCGreen.barePath P w)) par →
        ∀ Y' : Finset V, Y' ⊆ ordRoots P w →
        SCSparse.FarFromD (SCForest.exH P (SCGreen.barePath P w))
            (SCArms.crowdSet (SCForest.exH P (SCGreen.barePath P w))
              (SCForest.exX P (SCGreen.barePath P w)) par L) Y' →
        ∀ x₀ : ℝ, 0 ≤ x₀ → x₀ ≤ 1 →
        ∀ U : Finset V, U ⊆ SCForest.exX P (SCGreen.barePath P w) \ Y' →
        ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 8 → ∀ v₁ v₂ : ℂ, ‖v₁‖ ≤ v₀ ε → ‖v₂‖ ≤ v₀ ε →
          ‖labFC P (SCGreen.barePath P w) (pinGlue Y' (rootLabC P Qd w ρ ((x₀ : ℂ) + v₁) v₂) U)‖ ≤
            Real.exp (C * ε * (Z w ρ + ((SCForest.exX P (SCGreen.barePath P w) \ Y').card : ℝ) +
                SCScores.hcZsq P (SCGreen.barePath P w) (pinGlue Y' (rootLabR P Qd w ρ x₀ 0) U))) *
              SCScores.labF P (SCGreen.barePath P w) (pinGlue Y' (rootLabR P Qd w ρ x₀ 0) U) ^
                (1 - 4 * ε) *
              ∏ b : Fin 4, (SCScores.labF P (SCGreen.barePath P w)
                  (pinGlue Y' (rootLabR P Qd w ρ x₀ 0) U) +
                SCScores.labF P (SCGreen.barePath P w)
                  (pinGlue Y' (rootLabR P Qd w ρ (x₀ + (testPt aT b).1) (testPt aT b).2) U)) ^ ε

end stmts

end SCInterp
end CritFPTAS
