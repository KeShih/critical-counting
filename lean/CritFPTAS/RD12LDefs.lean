import CritFPTAS.Probe2A6A4R18
import CritFPTAS.AHRDv2Model
import CritFPTAS.SCWordsCount
import CritFPTAS.SCStopsDefs
import CritFPTAS.SCPhiPlace

/-!
# RD12 (R18): definitions and statement abbreviations (`RD12LDefs`, sorry-free)

Obligation `rd12` = DAG node `RD12` (`reports/simplify/phase0/CORRECTED-DAG.md:121`); design log
`reports/RD12-design.md`.  Source: `proof/readout.md:29–39` ((R18) and its proof paragraph).

Everything here is a definition or a `Prop`-valued statement abbreviation.  The frozen node
theorems are in `RD12LNodes` (proof `sorry`), the targets in `RD12L` (proved from the nodes).

Reused (imported, never re-created): the probe `Probe2A6A4R18` (`ImplModel`, `TermData`, `termWt`,
`tvImpl`, `LocalPrices`, `r18Const`, `r18_of_local`, `tv_mix_le`), the M2 v2 interface
`AHRDv2Model` (`RDModel`, `RDModel2`, `RDHyps2`, `l1Norm`, `uDeg`, `NKind`), `thetaW`
(`WordsRate`), SC-WORDS `descSet` and `WWord` (`SCWordsCount`), SC-STOPS `Bm` (`SCStopsDefs`), the
(Z12) phase product (`SCZ12Defs`), and the D7 monomial `PhiIn.monoU` (`SCPhiPlace`).

Version v1 (2026-12-25, after the adversarial statement review; v0 in `frozen/rd12-v0/`): `RepAll`
per shape, and the loss budgets `η_W + ε/4 ≤ ε`, `ε₁ + ε/4 ≤ ε` (was `≤ ε/2`); both only weaken
hypotheses.  Changes and reasons: `reports/RD12-design.md`, "Statement review and changes".

## Named hypotheses of the targets (P16 rule 6)

* `ImplRep.Represents` — the static coefficients of the names of one scheduled interval and kind
  are the β-mixture (FIX-5) of literal products of local prices, summed over the histories of
  each name, times monomials of `ℓ¹` norm `≤ 1`; histories have the name's shape; names partition
  histories.  INTERFACE-PENDING (A6.1 + "names ↔ (side, skeleton, descriptions)"; owner RD4 PD-INST
  / D6-VALS, which define the concrete `coef`).
* `ImplRep.Prices` — the local prices `LocalPrices` of every mixture component (one field per
  named step of `readout.md:39`), with no reads (`packets.md:85, 98`).
* `RepAll` — `Represents ∧ Prices` at every path, hidden datum, scheduled interval, kind and shape
  `(k,l,G)`, for the names of that shape (v1: the shape is quantified before the representation).
* `HomRep` — every static coefficient is a finite combination of D7 static monomials of `u`-degree
  `k`, Taylor order `0` and no auxiliary power (`SCPhi2Read.lean:77`).  It is **equivalent** to the
  field shape `R18HomShape` (`RD12LBridge.homRep_iff`), so `rd12_r18hom` is a format adapter; the
  record-level clause for the concrete RD4 model is `RD12LBridgeRD4` (owner RD4 / D6-UNIV).
* `W3CoefStmt` — the frozen SC-WORDS export `w3_coef_forall`, verbatim (`scwords`, sha256
  `07b03cca…`, `SCWordsNodes.lean:501`).
-/

noncomputable section

namespace CritFPTAS.RD12L

open Finset
open CritFPTAS.Probe2A6A4

/-! ## 1. Terms of one shape -/

/-- A term `(s, t)` of an implicit model has shape `(k,l,G)`, degrees and gaps `≥ 1` (`readout.md:29`; `words.md:27`). -/
def IsTerm {Side Desc RA L : Type} (M : ImplModel Side Desc RA L) (k l G : ℕ)
    (h : Side × TermData Desc) : Prop :=
  h.1 ∈ M.sides ∧ (∀ a, 1 ≤ h.2.kk a) ∧ (∀ b, 1 ≤ h.2.gg b) ∧ ∑ a, h.2.kk a = k ∧
    ∑ a, h.2.ll a = l ∧ ∑ b, h.2.gg b = G ∧ ∀ a, h.2.τ a ∈ M.descs (h.2.kk a) (h.2.ll a)

/-! ## 2. The term representation of the static coefficients (the glue's input) -/

/-- Data of a term representation of the static coefficients of one interval (`readout.md:39`; A6A4-VERDICT.md:240). -/
structure ImplRep (Name Side Desc RA L : Type) where
  /-- the Repair-A labels (A6A4-VERDICT.md:444, FIX-5) -/
  Beta : Type
  [fBeta : Fintype Beta]
  /-- the mixture law of the labels (A6A4-VERDICT.md:444, "mass one") -/
  π : Beta → ℝ
  /-- the implicit term model of each label (`readout.md:39`; probe `ImplModel`) -/
  M : Beta → ImplModel Side Desc RA L
  /-- the histories of a name (`readout.md:39`, "Distinct histories at one such name") -/
  hist : Name → Finset (Side × TermData Desc)
  /-- the monomial carried by a history (`readout.md:7`; `SCPhi2Read.lean:77`) -/
  mono : Side × TermData Desc → AH.RPol

attribute [instance] ImplRep.fBeta

variable {Name Side Desc RA L : Type}

/-- The mixed weight `Σ_β π_β termWt_β(h)` of a history (`readout.md:39`; A6A4-VERDICT.md:444, FIX-5). -/
def ImplRep.mix (R : ImplRep Name Side Desc RA L) (h : Side × TermData Desc) : ℂ :=
  ∑ β, (R.π β : ℂ) * termWt (R.M β) h.1 h.2

/-- The static coefficients of `names` are represented by `R` (`readout.md:33, 39`; A6A4-VERDICT.md:413–415). -/
def ImplRep.Represents (R : ImplRep Name Side Desc RA L) (names : Finset Name)
    (shape : Name → ℕ × ℕ × ℕ) (coef : Name → AH.RPol) : Prop :=
  (∀ β, 0 ≤ R.π β) ∧ ∑ β, R.π β = 1 ∧
    (∀ n ∈ names, coef n = ∑ h ∈ R.hist n, MvPolynomial.C (R.mix h) * R.mono h) ∧
    (∀ n ∈ names, ∀ h ∈ R.hist n, AH.l1Norm (R.mono h) ≤ 1) ∧
    (∀ n ∈ names, ∀ β, ∀ h ∈ R.hist n,
      IsTerm (R.M β) (shape n).1 (shape n).2.1 (shape n).2.2 h) ∧
    (∀ n ∈ names, ∀ n' ∈ names, n ≠ n' → Disjoint (R.hist n) (R.hist n'))

/-- The local prices of every mixture component, with no reads (`readout.md:39`; `packets.md:85`). -/
def ImplRep.Prices (R : ImplRep Name Side Desc RA L) (d : ℕ)
    (θ CW ηW Cpr CU ε₁ εA Ctag εZ Cside : ℝ) (p m : ℕ) : Prop :=
  ∀ β, LocalPrices (R.M β) d θ CW ηW Cpr CU ε₁ εA Ctag εZ 0 Cside p m ∧
    ∀ s ∈ (R.M β).sides, ∀ t, (R.M β).Rset s t = ∅

/-! ## 3. The (R18) field shapes of the M2 v2 interface -/

section Fields

variable {V : Type} [Fintype V] [DecidableEq V] {d m : ℕ} {P : DirectedProblem V d}
  {Qd : AH.Quadrature d m} {t H Qlen r₁ : ℕ} {κ c : ℚ} {B : ℕ}

open Classical in
/-- **(R18) field shape** at constant `Cε`, loss `ε`: verbatim body of `RDHyps2.r18` (`readout.md:33–37`; `AHRDv2Model.lean:214`). -/
def R18Shape (𝓜 : AH.RDModel P Qd t H Qlen r₁ κ c B) (Cε ε : ℝ) : Prop :=
  ∀ w ρ η (a : AH.SchedInterval (t + 1) H) (k l G : ℕ) (kd : Option (Fin d)),
    ∑ n ∈ (𝓜.namesOf a).filter (fun n => 𝓜.nShape n = (k, l, G) ∧
        (match kd with
          | none => 𝓜.nKind n = AH.NKind.O ∨ 𝓜.nKind n = AH.NKind.P
          | some x => 𝓜.nKind n = AH.NKind.D x)),
      AH.l1Norm (𝓜.coef w ρ η n) ≤
      Cε ^ k * Real.exp (ε * ((a.len : ℝ) + l + G)) * thetaW d ^ l * ((d : ℝ) ^ G)⁻¹

/-- **(R18) homogeneity field shape**: verbatim body of `RDHyps2.r18hom` (`readout.md:7, 33`; `AHRDv2Model.lean:222`). -/
def R18HomShape (𝓜 : AH.RDModel P Qd t H Qlen r₁ κ c B) : Prop :=
  ∀ w ρ η n μ, μ ∈ (𝓜.coef w ρ η n).support →
    AH.uDeg μ = (𝓜.nShape n).1 ∧ μ 4 = 0 ∧ μ 5 = 0

open Classical in
/-- The names of interval `a` of kind `kd` (`readout.md:11`; the kind clause of `RDHyps2.r18`). -/
def namesK (𝓜 : AH.RDModel P Qd t H Qlen r₁ κ c B) (a : AH.SchedInterval (t + 1) H)
    (kd : Option (Fin d)) : Finset 𝓜.Name :=
  (𝓜.namesOf a).filter fun n => match kd with
    | none => 𝓜.nKind n = AH.NKind.O ∨ 𝓜.nKind n = AH.NKind.P
    | some x => 𝓜.nKind n = AH.NKind.D x

open Classical in
/-- **RepAll**: at every path, hidden datum, interval, kind and shape, a priced term representation of the names of that shape (`readout.md:33–39`). -/
def RepAll (𝓜 : AH.RDModel P Qd t H Qlen r₁ κ c B) (CW ηW Cpr CU ε₁ εA Ctag εZ Cside : ℝ)
    (p : ℕ) : Prop :=
  ∀ w ρ η (a : AH.SchedInterval (t + 1) H) (kd : Option (Fin d)) (k l G : ℕ),
    ∃ (Side Desc RA L : Type) (R : ImplRep 𝓜.Name Side Desc RA L),
      R.Represents ((namesK 𝓜 a kd).filter fun n => 𝓜.nShape n = (k, l, G)) 𝓜.nShape
        (𝓜.coef w ρ η) ∧
      R.Prices d (thetaW d) CW ηW Cpr CU ε₁ εA Ctag εZ Cside p a.len

end Fields

/-! ## 4. D7 static monomials and homogeneity -/

/-- The D7 static monomial `u^δ z^cost v^β e^aux` of `wRet` (`SCPhi2Read.lean:77`; `readout.md:7`). -/
def d7Mono (δ : ℕ × ℕ × ℕ) (cost β aux : ℕ) : AH.RPol :=
  SC.Phi.PhiIn.monoU δ * MvPolynomial.X 3 ^ cost * MvPolynomial.X 4 ^ β * MvPolynomial.X 5 ^ aux

section Hom

variable {V : Type} [Fintype V] [DecidableEq V] {d m : ℕ} {P : DirectedProblem V d}
  {Qd : AH.Quadrature d m} {t H Qlen r₁ : ℕ} {κ c : ℚ} {B : ℕ}

/-- **HomRep**: each static coefficient is a sum of D7 static monomials of `u`-degree `k`; equivalent to `R18HomShape` (`readout.md:7, 33`). -/
def HomRep (𝓜 : AH.RDModel P Qd t H Qlen r₁ κ c B) : Prop :=
  ∀ w ρ η n, ∃ (ι : Type) (s : Finset ι) (cf : ι → ℂ) (δ : ι → ℕ × ℕ × ℕ) (cost β aux : ι → ℕ),
    𝓜.coef w ρ η n = ∑ i ∈ s, MvPolynomial.C (cf i) * d7Mono (δ i) (cost i) (β i) (aux i) ∧
    ∀ i ∈ s, (δ i).1 + (δ i).2.1 + (δ i).2.2 = (𝓜.nShape n).1 ∧ β i = 0 ∧ aux i = 0

end Hom

/-! ## 5. The explicit constant and the loss budget (FIX-2 order) -/

/-- The counting tilt `δ = ε/4`, the `δ` of PARAMS-SC rows 27a, 39, 40 (`readout.md:39`, "by a geometric series"). -/
def rd12Tilt (ε : ℝ) : ℝ := ε / 4

/-- The side-name tilt `t = ε/(4(p+1))` (`readout.md:39`, "polynomial factors"). -/
def rd12Tp (p : ℕ) (ε : ℝ) : ℝ := ε / (4 * ((p : ℝ) + 1))

/-- **The (R18) constant `C_ε`** (`readout.md:37`): `r18Const` at no reads, tilts `rd12Tp`, `rd12Tilt`. -/
def rd12C (d : ℕ) (CW Cpr CU εZ Cside : ℝ) (p : ℕ) (ε : ℝ) : ℝ :=
  r18Const d CW Cpr CU εZ 0 0 Cside p (rd12Tp p ε) (rd12Tilt ε)

/-- The (W3) constant at loss `η` from the SC-WORDS export (`words.md:27–30`; PARAMS-SC.md:269 row 51c). -/
def w3CW (K η Ko Kst Krun : ℝ) : ℝ := K / η ^ 5 * max 1 (Ko * Kst ^ 2 * Krun ^ 4)

/-! ## 6. The upstream export copied verbatim (interface-first, LOCAL_WORKFLOW §4c) -/

open CritFPTAS.SC.Phi CritFPTAS.SC.Words in
/-- **SC-WORDS `w3_coef_forall`**, verbatim statement (`words.md:27–30`; frozen `SCWordsNodes.lean:501`). -/
def W3CoefStmt (d g c₁ : ℕ) : Prop :=
  ∃ K : ℝ, 1 ≤ K ∧ ∀ η : ℝ, 0 < η → η ≤ 1 → ∀ (Ko Kst Krun : ℝ), 0 ≤ Ko → 1 ≤ Kst → 1 ≤ Krun →
    ∀ k l : ℕ,
    (∀ (cf : WWord d → ℝ),
      (∀ D ∈ descSet (d := d) g c₁ k l, |cf D| ≤ Ko ^ k * Kst ^ D.stg * Krun ^ D.rn * thetaW d ^ D.l) →
      ∀ F : Finset (WWord d), (↑F : Set (WWord d)) ⊆ descSet (d := d) g c₁ k l →
        ∑ D ∈ F, |cf D| ≤
          (K / η ^ 5) ^ (1 + k) * Real.exp (η * l) * ((Ko * Kst ^ 2 * Krun ^ 4) ^ k * thetaW d ^ l)) ∧
    (∀ (cf : Rec d → ℝ),
      (∀ D ∈ attSet (d := d) g c₁ k l, |cf D| ≤ Ko ^ k * Kst ^ D.stg * Krun ^ D.rn * thetaW d ^ D.l) →
      ∀ F : Finset (Rec d), (↑F : Set (Rec d)) ⊆ attSet (d := d) g c₁ k l →
        ∑ D ∈ F, |cf D| ≤
          (K / η ^ 5) ^ (1 + k) * Real.exp (η * l) * ((Ko * Kst ^ 2 * Krun ^ 4) ^ k * thetaW d ^ l))

/-! ## 7. Node statements -/

/-- **N-L1SUM**: `ℓ¹` norm of a finite sum (`readout.md:33`, "total variation of coefficients"). -/
def L1SumStmt : Prop :=
  ∀ {ι : Type} (s : Finset ι) (f : ι → AH.RPol), AH.l1Norm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, AH.l1Norm (f i)

/-- **N-TVSUB**: distinct terms of shape `(k,l,G)` sum below `tvImpl` (`readout.md:39`; A6A4-VERDICT.md:241–243). -/
def SumLeTvStmt : Prop :=
  ∀ {Side Desc RA L : Type} (M : ImplModel Side Desc RA L) (k l G : ℕ)
    (Hs : Finset (Side × TermData Desc)), (∀ h ∈ Hs, IsTerm M k l G h) →
    ∑ h ∈ Hs, ‖termWt M h.1 h.2‖ ≤ tvImpl M k l G

/-- **N-BUDGET**: the budgets give the three loss inequalities of `r18_of_local` (`readout.md:39`; PARAMS-SC.md:215). -/
def BudgetStmt : Prop :=
  ∀ (ηW ε₁ εA Ctag ε : ℝ) (p : ℕ), 0 < ε → ηW + ε / 4 ≤ ε → ε₁ + ε / 4 ≤ ε → εA * Ctag ≤ ε / 2 →
    ηW + rd12Tilt ε ≤ ε ∧ ε₁ + rd12Tilt ε ≤ ε ∧ εA * Ctag + p * rd12Tp p ε ≤ ε ∧
      0 < rd12Tp p ε ∧ 0 < rd12Tilt ε

/-- **N-CNONNEG**: `C_ε ≥ 0`, as `RDConst.Ok` needs (`readout.md:37`; `AHRDModel.lean:436`). -/
def RD12CNonnegStmt : Prop :=
  ∀ (d : ℕ), 1 ≤ d → ∀ (CW Cpr CU εZ Cside : ℝ) (p : ℕ) (ε : ℝ), 0 ≤ Cpr → 0 ≤ CU → 0 < ε →
    0 ≤ rd12C d CW Cpr CU εZ Cside p ε

open CritFPTAS.SC.Phi CritFPTAS.SC.Words in
/-- **N-W3**: SC-WORDS export + aggregate (K4) per final record give the (W3) word prices at `w3CW` (`words.md:27–30`; `SCWordsNodes.lean:493–497`). -/
def W3PriceStmt : Prop :=
  ∀ (d g c₁ : ℕ), 2 ≤ d → W3CoefStmt d g c₁ →
    ∃ K : ℝ, 1 ≤ K ∧ ∀ ηW : ℝ, 0 < ηW → ηW ≤ 1 → ∀ (Ko Kst Krun : ℝ), 0 ≤ Ko → 1 ≤ Kst →
      1 ≤ Krun →
      ∀ {Desc : Type} (enc : Desc → WWord d) (descs : ℕ → ℕ → Finset Desc)
        (w : ℕ → ℕ → Desc → ℂ),
        (∀ k' l', ∀ δ ∈ descs k' l', enc δ ∈ descSet (d := d) g c₁ k' l') →
        (∀ k' l', ∀ D ∈ descSet (d := d) g c₁ k' l',
          ∑ δ ∈ (descs k' l').filter (fun δ => enc δ = D), ‖w k' l' δ‖ ≤
            Ko ^ k' * Kst ^ D.stg * Krun ^ D.rn * thetaW d ^ D.l) →
        ∀ k' l', ∑ δ ∈ descs k' l', ‖w k' l' δ‖ ≤
          w3CW K ηW Ko Kst Krun ^ (1 + k') * Real.exp (ηW * l') * thetaW d ^ l'

/-- **N-W3ONE**: `w3CW ≥ 1`, as `r18_of_local` needs (`words.md:27`). -/
def W3CWGeOneStmt : Prop :=
  ∀ (K ηW Ko Kst Krun : ℝ), 1 ≤ K → 0 < ηW → ηW ≤ 1 → 1 ≤ w3CW K ηW Ko Kst Krun

/-- **N-LINK**: the SC-STOPS static (U5) shape `Bm` is the link price (`stops.md:73`; `combination.md:46`). -/
def LinkBmStmt : Prop :=
  ∀ (d : ℕ) (Ce eps : ℝ) (g : ℕ) (x : ℂ), ‖x‖ ≤ SCStops.Bm d Ce eps g →
    ‖x‖ ≤ Ce * ((d : ℝ) ^ g)⁻¹ * Real.exp (eps * g)

open CritFPTAS.SC.Z12 in
/-- **N-Z12**: with no reads the (Z12) phase product obeys the `z12` price at `C_z = 0` (`shortening.md:145–157`; `readout.md:39`). -/
def Z12NoReadStmt : Prop :=
  ∀ {A' L' : Type} [Fintype A'] [DecidableEq A'] [DecidableEq L'] (εZ C : ℝ), 0 < εZ → 0 ≤ C →
    ∀ (J : A' → Finset L') (ℓ : A' → ℕ), (∀ a, 1 ≤ ℓ a) →
    (∀ (j : L') (l : ℕ), ((univ.filter fun a => j ∈ J a ∧ ℓ a = l).card : ℝ) ≤ Real.exp (C * l)) →
    ∀ (u : A' → L' → ℂ), (∀ a j, ‖u a j‖ ≤ 1) →
    ∀ (D : Finset L') (R : Finset A') (ω : Omega (z12B εZ C) J ℓ) (chg : A' → ℕ), R = ∅ →
      ‖phaseProd (z12B εZ C) J ℓ u D R ω‖ ≤
        Real.exp (εZ * D.card + 0 * ∑ a ∈ R, (chg a : ℝ))

/-- **N-MONO**: a D7 static monomial has `ℓ¹` norm `≤ 1` (`readout.md:7`, "modulus at most one"). -/
def L1D7MonoStmt : Prop :=
  ∀ (δ : ℕ × ℕ × ℕ) (cost β aux : ℕ), AH.l1Norm (d7Mono δ cost β aux) ≤ 1

/-- **N-HOM**: sums of D7 static monomials of `u`-degree `k`, `β = aux = 0` are homogeneous (`readout.md:7, 33`). -/
def HomSumStmt : Prop :=
  ∀ {ι : Type} (s : Finset ι) (cf : ι → ℂ) (δ : ι → ℕ × ℕ × ℕ) (cost β aux : ι → ℕ) (k : ℕ),
    (∀ i ∈ s, (δ i).1 + (δ i).2.1 + (δ i).2.2 = k ∧ β i = 0 ∧ aux i = 0) →
    ∀ μ ∈ (∑ i ∈ s, MvPolynomial.C (cf i) * d7Mono (δ i) (cost i) (β i) (aux i)).support,
      AH.uDeg μ = k ∧ μ 4 = 0 ∧ μ 5 = 0

/-- **N-NONVAC** (P16): a one-name system with nonzero coefficient is represented and priced (`readout.md:33`). -/
def NonVacStmt : Prop :=
  ∀ (d : ℕ), 1 ≤ d → ∀ (θ CW ηW Cpr CU ε₁ εA Ctag εZ Cside : ℝ) (p m : ℕ), 0 ≤ θ → 1 ≤ CW →
    1 ≤ Cpr → 0 ≤ CU → 0 ≤ εA → 0 ≤ Ctag → 0 ≤ εZ → 1 ≤ Cside →
    ∃ (R : ImplRep Unit Unit Unit Unit Unit) (coef : Unit → AH.RPol), coef () ≠ 0 ∧
      R.Represents {()} (fun _ => (1, 0, 0)) coef ∧
      R.Prices d θ CW ηW Cpr CU ε₁ εA Ctag εZ Cside p m

end CritFPTAS.RD12L
