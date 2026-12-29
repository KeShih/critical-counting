import CritFPTAS.KIDDefs
import CritFPTAS.KIDN_bare_path_simple
import CritFPTAS.KIDN_kid_empty_path
import CritFPTAS.KIDN_phi3_z12_integrated
import CritFPTAS.KIDN_valid3_z12_disjoint
import CritFPTAS.KIDN_valid3_split_rd
import CritFPTAS.KIDN_a20_exact_avg
import CritFPTAS.KIDN_cover_layer
import CritFPTAS.KIDN_unmatched_vanish
import CritFPTAS.KIDN_phi3_eval_coef
import CritFPTAS.KIDN_poly_coef_unique
import CritFPTAS.KIDN_lrun_integrate
import CritFPTAS.KIDN_pivots_w2_layer
import CritFPTAS.KIDN_phase_cont_moment
import CritFPTAS.KIDN_k10_cont_phase
import CritFPTAS.KIDN_cube_law_eq_unitCube
import CritFPTAS.KIDN_proj_k10_layer
import CritFPTAS.KIDN_coeff_splits_one
import CritFPTAS.KIDN_b22_alt_expand
import CritFPTAS.KIDN_stretch_b22_layer

/-!
# K-ID: assembly (`KIDFinal`)

Obligation `kid`; design log `reports/KID-design.md` (section `agy assembly`).  Restates the frozen skeleton
`KIDNodes.lean` (v2.1, sha256 `2ff6dcd8…`) verbatim, with every node proved by its `KIDN_<node>.lean`
(`<node>_proof`), then the targets and plumbing of the frozen `KID.lean` (sha256 `2632d34c…`) with their
frozen proofs.  All 19 nodes are proved; no node stays open.  Must never be imported together with
`KIDNodes` or `KID` (same names).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SC.KID

open Finset MeasureTheory
open CritFPTAS.SC.Phi

/-! ## Target-critical nodes -/

/-- Live words are bare-live and the bare path `bareVtx` is injective on `[0, t]` (`words.md:15`, `ScaleLocal.lean:1159`). -/
theorem bare_path_simple {V : Type} [Fintype V] [DecidableEq V] {d t : ℕ}
    (P : DirectedProblem V d) (w : Word d t) :
    (P.live w → (P.bareRun w).isSome) ∧ ((P.bareRun w).isSome → BarePathSimple P w) :=
  bare_path_simple_proof P w

/-- Empty path `t = 0` with the `extFac` convention, NOT the consumer's `ext` (`AHPivotData.lean:207`, `pivots.md:28`). -/
theorem kid_empty_path {V : Type} [Fintype V] [DecidableEq V] {d m : ℕ} (hd : 2 ≤ d)
    (P : DirectedProblem V d) (Qd : AH.Quadrature d m) (R : ℕ) (Dp : V → ℝ)
    (rb bexp n : ℕ) (T : ℝ) (w : Word d 0) (ρ : Fin 0 → Fin m)
    {Tag : Type} [Fintype Tag] [DecidableEq Tag] (K : PhiConst2) (hK : K.Ok)
    (X : Hid3.HidIdx3 V d) (hℓ : ∀ a, 1 ≤ Hid2.ℓA X.toV2 a) (Gn : UnivGen d)
    (Vl : Vals3.Vals d m 0 (Hid2.Hid0 X.toV2) Tag V) (Pi : Word d 0 → Finset ℕ) :
    (∀ u : Fin 3 → ℂ,
      (mkIn3Pi K P X Gn Vl Pi).phi K 0 (extFac P Dp rb bexp n T 0 w) (w, ρ) u 1 1 =
        ((extFull P Dp rb bexp n T 0 w : ℝ) : ℂ) *
          AH.evalC3 (u 0) (u 1) (u 2) (AH.Cpoly P Qd R 0 w ρ)) ∧
    (∀ (degZ : ℕ) (α : ℕ × ℕ × ℕ),
      ∑ k ∈ range (degZ + 1),
        (mkIn3Pi K P X Gn Vl Pi).phiCoef K 0 (extFac P Dp rb bexp n T 0 w) (w, ρ) α k 1 =
          ((extFull P Dp rb bexp n T 0 w : ℝ) : ℂ) *
            ((AddMonoidAlgebra.coeff (AH.Cpoly P Qd R 0 w ρ) (AH.monoIdx α) : ℝ) : ℂ)) :=
  kid_empty_path_proof hd P Qd R Dp rb bexp n T w ρ K hK X hℓ Gn Vl Pi

/-- Integrating the (Z12) trials first in Φ v3 gives `phiZ3` (`shortening.md:159`, `d6phi2Final.lean:62`). -/
theorem phi3_z12_integrated {V : Type} [Fintype V] [DecidableEq V] {d m t : ℕ}
    {Tag : Type} [Fintype Tag] [DecidableEq Tag]
    (K : PhiConst2) (hK : K.Ok) (P : DirectedProblem V d) (X : Hid3.HidIdx3 V d)
    (hℓ : ∀ a, 1 ≤ Hid2.ℓA X.toV2 a) (Gn : UnivGen d)
    (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V) (Pi : Word d t → Finset ℕ)
    (tt : ℕ) (ext : ℝ) (p : Word d t × (Fin t → Fin m)) (u : Fin 3 → ℂ) (z v : ℂ)
    (hint : Integrable (fun η =>
      ∑ a : (mkIn3Pi K P X Gn Vl Pi).toIn2.A20H K,
        ((mkIn3Pi K P X Gn Vl Pi).toIn2.a20Law K a : ℂ) *
          MvPolynomial.aeval (PhiIn.evalAt u z v)
            ((mkIn3Pi K P X Gn Vl Pi).phiPoly K tt p η a v)) (X.muPhi3 K P)) :
    (mkIn3Pi K P X Gn Vl Pi).phi K tt ext p u z v = phiZ3 K P X Gn Vl Pi tt ext p u z v :=
  phi3_z12_integrated_proof K hK P X hℓ Gn Vl Pi tt ext p u z v hint

/-- Valid v3 placements on a simple bare path have disjoint (Z12) reads and labels (`shortening.md:145`, `d6phi2Final.lean:82`). -/
theorem valid3_z12_disjoint {V : Type} [Fintype V] [DecidableEq V] {d m t : ℕ}
    {Tag : Type} [Fintype Tag] [DecidableEq Tag]
    (K : PhiConst2) (hK : K.Ok) (P : DirectedProblem V d) (X : Hid3.HidIdx3 V d)
    (Gn : UnivGen d) (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V) (Pi : Word d t → Finset ℕ)
    (p : Word d t × (Fin t → Fin m)) (η : Hid2.Hid K X.toV2) {R D : Finset (IRec2 d)}
    (hR : R ⊆ (mkIn3Pi K P X Gn Vl Pi).toIn2.pieceSet K t)
    (hD : D ⊆ (mkIn3Pi K P X Gn Vl Pi).toIn2.nameSet K t)
    (hv : PValidR3 K id id ((mkIn3Pi K P X Gn Vl Pi).toIn2.filt p η) (Pi p.1) R D)
    (hsimp : BarePathSimple P p.1)
    (hcode : Z12CodeAtBare K P X.toV2 (Vl.toVals2 P.G) p (univ2 K Gn t)) :
    Disjoint R D ∧
      ((R ∪ D : Finset (IRec2 d)) : Set (IRec2 d)).PairwiseDisjoint
        (fun I => Vals2.readsA X.toV2 ((Vl.toVals2 P.G).rdCode p I)) ∧
      ((R ∪ D : Finset (IRec2 d)) : Set (IRec2 d)).PairwiseDisjoint
        ((Vl.toVals2 P.G).emCode p) :=
  valid3_z12_disjoint_proof K hK P X Gn Vl Pi p η hR hD hv hsimp hcode

/-- Bijection `ValidR3Full F ↔ PValidR3 (F ∖ D, D)`, `D` the unhit implicit records (`SCPhi3Valid.lean:187–197`, `placement.md:49`). -/
theorem valid3_split_rd {V : Type} [Fintype V] [DecidableEq V] {d m t : ℕ}
    {Tag : Type} [Fintype Tag] [DecidableEq Tag]
    (K : PhiConst2) (hK : K.Ok) (P : DirectedProblem V d) (X : Hid3.HidIdx3 V d)
    (Gn : UnivGen d) (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V) (Pi : Word d t → Finset ℕ)
    (c : Finset (IRec2 d) → Finset (IRec2 d) → ℂ) (hc : ∀ R D, c R D = c (R ∪ D) ∅)
    (p : Word d t × (Fin t → Fin m)) (η : Hid2.Hid K X.toV2)
    (a : (mkIn3Pi K P X Gn Vl Pi).toIn2.A20H K) (v : ℂ)
    (hsp : SplitUnivOK K ((mkIn3Pi K P X Gn Vl Pi).toIn2.filt p η)
      ((mkIn3Pi K P X Gn Vl Pi).toIn2.pieceSet K t)) :
    phiPolyFullW3 K P X Gn Vl Pi (fun F => c F ∅) t p η a v =
      phiPolyW3 K P X Gn Vl Pi c t p η a v :=
  valid3_split_rd_proof K hK P X Gn Vl Pi c hc p η a v hsp

/-- Multi-tag (A20) grid moments and the cancellation `(m+n−1)^m · Mom = 1` (`cover.md:41`, `SCAnA20.lean:340`). -/
theorem a20_exact_avg : A20ExactStmt :=
  a20_exact_avg_proof

/-- Cover layer: the full `O_*`-direct integrand at `(u,1,1)` is the covered class sum, pointwise in `η` (`cover.md:41–54`). -/
theorem cover_layer (hA20 : A20ExactStmt) {V : Type} [Fintype V] [DecidableEq V] {d m t : ℕ}
    {Tag : Type} [Fintype Tag] [DecidableEq Tag] (K : PhiConst2) (hK : K.Ok)
    (P : DirectedProblem V d) (X : Hid3.HidIdx3 V d) (Gn : UnivGen d)
    (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V) (Pi : Word d t → Finset ℕ)
    (w : Word d t) (ρ : Fin t → Fin m) (pn : KIDPin K X Tag)
    (hcov : CoverOK K P X Gn Vl Pi w ρ pn) (u : Fin 3 → ℂ) (η : Hid2.Hid K X.toV2) :
    fullInt K P X Gn Vl Pi (w, ρ) u η = pn.coveredSum u η :=
  cover_layer_proof hA20 K hK P X Gn Vl Pi w ρ pn hcov u η

/-- Projection §4: the centred unmatched remainder has `muPhi3`-mean zero (`projection.md:175–177`, `d6phi3Final.lean:59`). -/
theorem unmatched_vanish (hPV : SC.Cover.ProjVanishStmt) {V : Type} [Fintype V] [DecidableEq V]
    {d : ℕ} (hd : 2 ≤ d) {Tag : Type} [Fintype Tag] [DecidableEq Tag] (K : PhiConst2)
    (hK : K.Ok) (P : DirectedProblem V d) (X : Hid3.HidIdx3 V d)
    (hℓ : ∀ a, 1 ≤ Hid2.ℓA X.toV2 a) (pn : KIDPin K X Tag)
    (hunm : UnmOK K P X pn) (u : Fin 3 → ℂ) :
    ∫ η, pn.unmatched P u η ∂(X.muPhi3 K P) = 0 :=
  unmatched_vanish_proof hPV hd K hK P X hℓ pn hunm u

/-- `PhiIn3.phi` is the `boxU degU × range (degZ+1)` sum of `phiCoef` (`SCPhi3Valid.lean:357–365`, `combination.md:9`). -/
theorem phi3_eval_coef {d : ℕ} {Pth : Type} (K : PhiConst2) (In : PhiIn3 d Pth)
    (t degU degZ : ℕ) (ext : ℝ) (p : Pth) (v : ℂ)
    (hdeg : Phi3DegBound K In t degU degZ p v) :
    (∀ u : Fin 3 → ℂ, ∀ z : ℂ,
      In.phi K t ext p u z v =
        ∑ α ∈ AH.boxU degU, ∑ k ∈ range (degZ + 1),
          u 0 ^ α.1 * u 1 ^ α.2.1 * u 2 ^ α.2.2 * z ^ k * In.phiCoef K t ext p α k v) ∧
    (∀ α : ℕ × ℕ × ℕ, α ∉ AH.boxU degU → ∀ k : ℕ, In.phiCoef K t ext p α k v = 0) :=
  phi3_eval_coef_proof K In t degU degZ ext p v hdeg

/-- Coefficient uniqueness on `Fin 3 → ℂ`, `Cpoly` expansion, and the `postW` sum to `coefFn` (`AHV8.lean:150`, `pivots.md:108`). -/
theorem poly_coef_unique {V : Type} [Fintype V] [DecidableEq V] {d m t : ℕ}
    (P : DirectedProblem V d) (Qd : AH.Quadrature d m) (R : ℕ) (Dp : V → ℝ)
    (rb bexp n degU : ℕ) (T : ℝ) (w : Word d t) :
    (∀ (f g : ℕ × ℕ × ℕ → ℂ),
      (∀ α, α ∉ AH.boxU degU → f α = 0 ∧ g α = 0) →
      (∀ u : Fin 3 → ℂ,
        ∑ α ∈ AH.boxU degU, u 0 ^ α.1 * u 1 ^ α.2.1 * u 2 ^ α.2.2 * f α =
          ∑ α ∈ AH.boxU degU, u 0 ^ α.1 * u 1 ^ α.2.1 * u 2 ^ α.2.2 * g α) →
      ∀ α, f α = g α) ∧
    (∀ (ρ : Fin t → Fin m), CpolyDegBound P Qd R degU w ρ →
      (∀ u : Fin 3 → ℂ,
        AH.evalC3 (u 0) (u 1) (u 2) (AH.Cpoly P Qd R t w ρ) =
          ∑ α ∈ AH.boxU degU, u 0 ^ α.1 * u 1 ^ α.2.1 * u 2 ^ α.2.2 *
            ((AddMonoidAlgebra.coeff (AH.Cpoly P Qd R t w ρ) (AH.monoIdx α) : ℝ) : ℂ)) ∧
      (∀ α, α ∉ AH.boxU degU →
        AddMonoidAlgebra.coeff (AH.Cpoly P Qd R t w ρ) (AH.monoIdx α) = 0)) ∧
    (∀ (f : (Fin t → Fin m) → ℕ × ℕ × ℕ → ℂ) (α : ℕ × ℕ × ℕ),
      (∀ ρ, f ρ α = ((extFull P Dp rb bexp n T t w : ℝ) : ℂ) *
        ((AddMonoidAlgebra.coeff (AH.Cpoly P Qd R t w ρ) (AH.monoIdx α) : ℝ) : ℂ)) →
      ∑ ρ, (AH.postW Qd w ρ : ℂ) * f ρ α =
        ((AH.coefFn P Qd R Dp rb bexp n T α t w : ℝ) : ℂ)) :=
  poly_coef_unique_proof P Qd R Dp rb bexp n degU T w

/-! ## Route nodes (optional M-20 discharge aid for `ExpandOK`) -/

/-- Gibbs integration of a clean (W8) run via frozen `LRunIface` (`words.md:104`, `SCPhi3Vals.lean:64`). -/
theorem lrun_integrate {V : Type} [DecidableEq V] {d : ℕ} (hd : 2 ≤ d)
    (hLRun : LRunIface.{0}) (P : DirectedProblem V d) (xs : List V)
    (hP : SC.Words.InducedPath P.G xs) (hxs : ∀ x ∈ xs, x ∈ P.S)
    (x0 x1 : V) (F : Finset V → ℂ)
    (hF_indep : ∀ σ, F σ = F (σ \ xs.toFinset))
    (hF_ends : ∀ σ, (x0 ∈ σ ∨ x1 ∈ σ) → F σ = 0) :
    ∑ σ ∈ indepSets P.G P.S,
        (AH.gibbsW P σ : ℂ) *
          ((xs.map fun x => (Vals3.vacR σ x : ℂ)).prod *
            (((SC.Words.sidePat P.G xs x0 x1 (σ \ xs.toFinset)).map (SC.Words.aFac d)).prod : ℂ) *
            F σ) =
      ∑ σ ∈ indepSets P.G P.S,
        (AH.gibbsW P σ : ℂ) *
          ((SC.Words.runRatio d (SC.Words.blockedPat P.G xs (σ \ xs.toFinset)) : ℂ) * F σ) :=
  lrun_integrate_proof hd hLRun P xs hP hxs x0 x1 F hF_indep hF_ends

/-- Route 0→1: pivots §4 grouping and one-stage Gibbs preservation give (W2) exactness (`pivots.md:20–27`, `words.md:47`). -/
theorem pivots_w2_layer {V : Type} [Fintype V] [DecidableEq V] {d m t : ℕ}
    (K : PhiConst2) (hK : K.Ok) (P : DirectedProblem V d) (Qd : AH.Quadrature d m) (R : ℕ)
    (ht : 1 ≤ t) (w : Word d t) (hbare : (P.bareRun w).isSome) (ρ : Fin t → Fin m)
    (X : Hid3.HidIdx3 V d) (Gn : UnivGen d) (L : LayerData K P w X)
    (hpiv : L.PivotsGroupIface Qd R ρ Gn) (hstage : L.StageGibbsIface) (u : Fin 3 → ℂ) :
    AH.evalC3 (u 0) (u 1) (u 2) (AH.Cpoly P Qd R t w ρ) = L.layer1 Gn u :=
  pivots_w2_layer_proof K hK P Qd R ht w hbare ρ X Gn L hpiv hstage u

/-- Continuous product phase law: unit linear moments, vanishing higher moments (`projection.md:167`, `d6phi2Final.lean:146`). -/
theorem phase_cont_moment : PhaseContMomStmt :=
  phase_cont_moment_proof

/-- Continuous-phase (K10) phase expectation equals `k10Plain` (`projection.md:167`, `sncubeFinal.lean:122`). -/
theorem k10_cont_phase (hMom : PhaseContMomStmt) {Q ι : Type} [Fintype Q] [DecidableEq Q]
    [DecidableEq ι] (I : Finset ι) (Y : ι → ℂ) (B : ι → Q → Q → ℂ) :
    (∫ φ : Q → ℝ, SCCube.k10Sum I Y B (fun q => Hid2.phaseVal (φ q))
      ∂(Measure.pi fun _ : Q => Hid2.phaseLaw1)) = SCCube.k10Plain I Y B :=
  k10_cont_phase_proof hMom I Y B

/-- Product uniform law on `[0,1]^Q` is Lebesgue measure restricted to the unit cube (`SCPhi2Hid.lean:93`, `SCCubeCalc.lean:67`). -/
theorem cube_law_eq_unitCube (Q : Type) [Fintype Q] :
    (Measure.pi fun _ : Q => Hid2.unitLaw) = volume.restrict (SCCube.unitCube Q) :=
  cube_law_eq_unitCube_proof Q

/-- Route 1→2: continuous (K10) lifts the (W2) Gibbs expectation to `layer2` (`projection.md:163–167`). -/
theorem proj_k10_layer (hK10 : K10ContStmt) {V : Type} [Fintype V] [DecidableEq V] {d t : ℕ}
    (K : PhiConst2) (P : DirectedProblem V d) (w : Word d t) (X : Hid3.HidIdx3 V d)
    (Gn : UnivGen d) (L : LayerData K P w X) (hproj : L.ProjExpandIface Gn) (u : Fin 3 → ℂ) :
    L.layer1 Gn u = L.layer2 u :=
  proj_k10_layer_proof hK10 K P w X Gn L hproj u

/-- Route 2→3: (N16), (U2), (U4) and (Z4) at `v = 1` split every row value (`levels.md:244`, `stops.md:24–51`, `shortening.md:40`). -/
theorem coeff_splits_one {V : Type} [Fintype V] [DecidableEq V] {d t : ℕ}
    (K : PhiConst2) (P : DirectedProblem V d) (w : Word d t) (X : Hid3.HidIdx3 V d)
    (L : LayerData K P w X) (hz4 : L.Z4AtOneIface) (u : Fin 3 → ℂ) :
    L.layer2 u = L.layer3 u :=
  coeff_splits_one_proof K P w X L hz4 u

/-- (B22) telescoping of a first-mark coefficient into `forbWinAlt` alternatives (`placement.md:53–59`). -/
theorem b22_alt_expand : B22ExpandStmt :=
  b22_alt_expand_proof

/-- Route 3→4: (B22) alternatives and stretch concatenation into `IRec2` (`placement.md:59`, `cover.md:41`). -/
theorem stretch_b22_layer (hB22 : B22ExpandStmt) {V : Type} [Fintype V] [DecidableEq V] {d t : ℕ}
    (K : PhiConst2) (P : DirectedProblem V d) (w : Word d t) (X : Hid3.HidIdx3 V d)
    (L : LayerData K P w X) (Pi : Word d t → Finset ℕ) (hstr : L.StretchConcatIface Pi)
    (u : Fin 3 → ℂ) :
    L.layer3 u = L.layer4 u :=
  stretch_b22_layer_proof hB22 K P w X L Pi hstr u

/-! ## Exported generic lemmas -/

/-- Exact Gibbs integration of `Vals3.runFac` on a clean run via frozen `LRunIface` (`words.md:104`, `SCPhi3Vals.lean:64`). -/
theorem kid_lrun_runFac {V : Type} [DecidableEq V] {d : ℕ} (hd : 2 ≤ d) (hLRun : LRunIface.{0})
    (P : DirectedProblem V d) (ρ : Vals3.RunW V) (x1 : V)
    (hP : SC.Words.InducedPath P.G ρ.piv) (hxs : ∀ x ∈ ρ.piv, x ∈ P.S)
    (hT_indep : ∀ σ, ρ.tail σ = ρ.tail (σ \ ρ.piv.toFinset))
    (hT_end : ∀ σ, x1 ∈ σ → ρ.tail σ = 0) (hx0 : ρ.x0 ∉ ρ.piv)
    (G : Finset V → ℂ) (hG_indep : ∀ σ, G σ = G (σ \ ρ.piv.toFinset)) :
    ∑ σ ∈ indepSets P.G P.S,
        (AH.gibbsW P σ : ℂ) *
          (((-1 : ℝ) ^ ρ.a : ℂ) * (Vals3.vacR σ ρ.x0 : ℂ) *
            (ρ.piv.map fun x => (Vals3.vacR σ x : ℂ)).prod *
            (((SC.Words.sidePat P.G ρ.piv ρ.x0 x1 (σ \ ρ.piv.toFinset)).map (SC.Words.aFac d)).prod : ℂ) *
            (ρ.tail σ : ℂ) * G σ) =
      ∑ σ ∈ indepSets P.G P.S,
        (AH.gibbsW P σ : ℂ) * ((Vals3.runFac d P.G ρ σ : ℂ) * G σ) := by
  set F : Finset V → ℂ := fun σ =>
    ((-1 : ℝ) ^ ρ.a : ℂ) * (Vals3.vacR σ ρ.x0 : ℂ) * (ρ.tail σ : ℂ) * G σ with hFdef
  have hF_indep : ∀ σ, F σ = F (σ \ ρ.piv.toFinset) := by
    intro σ
    simp only [hFdef]
    have hv : Vals3.vacR σ ρ.x0 = Vals3.vacR (σ \ ρ.piv.toFinset) ρ.x0 := by
      unfold Vals3.vacR
      have : ρ.x0 ∈ σ \ ρ.piv.toFinset ↔ ρ.x0 ∈ σ := by simp [hx0]
      simp [this]
    rw [hv, hT_indep σ, hG_indep σ]
  have hF_ends : ∀ σ, (ρ.x0 ∈ σ ∨ x1 ∈ σ) → F σ = 0 := by
    intro σ h
    simp only [hFdef]
    rcases h with h0 | h1
    · simp [Vals3.vacR, h0]
    · simp [hT_end σ h1]
  have hmain := lrun_integrate hd hLRun P ρ.piv hP hxs ρ.x0 x1 F hF_indep hF_ends
  calc
    ∑ σ ∈ indepSets P.G P.S,
        (AH.gibbsW P σ : ℂ) *
          (((-1 : ℝ) ^ ρ.a : ℂ) * (Vals3.vacR σ ρ.x0 : ℂ) *
            (ρ.piv.map fun x => (Vals3.vacR σ x : ℂ)).prod *
            (((SC.Words.sidePat P.G ρ.piv ρ.x0 x1 (σ \ ρ.piv.toFinset)).map (SC.Words.aFac d)).prod : ℂ) *
            (ρ.tail σ : ℂ) * G σ)
      = ∑ σ ∈ indepSets P.G P.S,
          (AH.gibbsW P σ : ℂ) *
            ((ρ.piv.map fun x => (Vals3.vacR σ x : ℂ)).prod *
              (((SC.Words.sidePat P.G ρ.piv ρ.x0 x1 (σ \ ρ.piv.toFinset)).map (SC.Words.aFac d)).prod : ℂ) *
              F σ) := by
        refine Finset.sum_congr rfl fun σ _ => ?_; simp only [hFdef]; ring
    _ = ∑ σ ∈ indepSets P.G P.S,
          (AH.gibbsW P σ : ℂ) *
            ((SC.Words.runRatio d (SC.Words.blockedPat P.G ρ.piv (σ \ ρ.piv.toFinset)) : ℂ) *
              F σ) := hmain
    _ = ∑ σ ∈ indepSets P.G P.S,
          (AH.gibbsW P σ : ℂ) * ((Vals3.runFac d P.G ρ σ : ℂ) * G σ) := by
        refine Finset.sum_congr rfl fun σ _ => ?_
        simp only [hFdef, Vals3.runFac]
        push_cast
        ring

/-- Continuous-phase (K10) on the cube without `W_q` (`projection.md:163–167`; R-21). -/
theorem kid_k10_cont : K10ContStmt := by
  intro Q ι _ _ _ I Y V hV hface
  rw [cube_law_eq_unitCube Q]
  rw [SCCube.k10_unphased I Y V hV hface]
  congr 1
  funext u
  exact (k10_cont_phase phase_cont_moment I Y (fun i q e => SCCube.Bmat V i q e u)).symm

/-- Φ v3 equals its `O_*`-direct (Z12) form on a bare-live path (`shortening.md:145–159`). -/
theorem kid_phi3_z12_direct {V : Type} [Fintype V] [DecidableEq V] {d m t : ℕ}
    {Tag : Type} [Fintype Tag] [DecidableEq Tag]
    (K : PhiConst2) (hK : K.Ok) (P : DirectedProblem V d) (X : Hid3.HidIdx3 V d)
    (hℓ : ∀ a, 1 ≤ Hid2.ℓA X.toV2 a) (Gn : UnivGen d)
    (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V) (Pi : Word d t → Finset ℕ)
    (ext : ℝ) (p : Word d t × (Fin t → Fin m)) (u : Fin 3 → ℂ) (z v : ℂ)
    (hint : Integrable (fun η =>
      ∑ a : (mkIn3Pi K P X Gn Vl Pi).toIn2.A20H K,
        ((mkIn3Pi K P X Gn Vl Pi).toIn2.a20Law K a : ℂ) *
          MvPolynomial.aeval (PhiIn.evalAt u z v)
            ((mkIn3Pi K P X Gn Vl Pi).phiPoly K t p η a v)) (X.muPhi3 K P))
    (hbare : (P.bareRun p.1).isSome)
    (hcode : Z12CodeAtBare K P X.toV2 (Vl.toVals2 P.G) p (univ2 K Gn t)) :
    (mkIn3Pi K P X Gn Vl Pi).phi K t ext p u z v = phiD3 K P X Gn Vl Pi t ext p u z v := by
  rw [phi3_z12_integrated K hK P X hℓ Gn Vl Pi t ext p u z v hint]
  have hsimp : BarePathSimple P p.1 := (bare_path_simple P p.1).2 hbare
  unfold phiZ3 phiD3 phiW3
  refine congrArg ((ext : ℂ) * ·) ?_
  refine integral_congr_ae (Filter.Eventually.of_forall fun η => ?_)
  refine Finset.sum_congr rfl fun a _ => ?_
  refine congrArg (((mkIn3Pi K P X Gn Vl Pi).toIn2.a20Law K a : ℂ) * ·) ?_
  refine congrArg (MvPolynomial.aeval (PhiIn.evalAt u z v)) ?_
  classical
  unfold phiPolyW3
  refine Finset.sum_congr rfl fun R hR => Finset.sum_congr rfl fun D hD => ?_
  split_ifs with hv
  · have hdis := valid3_z12_disjoint K hK P X Gn Vl Pi p η
      (Finset.mem_powerset.mp hR) (Finset.mem_powerset.mp hD) hv hsimp hcode
    have heq : z12Avg3 K P X Vl p η R D = zDirect3 K P X Vl p η R D :=
      z12Avg_eq_zDirect K X.toV2 (Vl.toVals2 P.G) hK hℓ p η hdis.1 hdis.2.1 hdis.2.2
    dsimp only
    rw [heq]
  · rfl

/-! ## Delivered target: the Φ-side normal form -/

/-- **Target (`kid_normal_form`)**: `Φ(u,1,1) = ext · E[unmatched + covered]` on bare paths (`combination.md:9–19`, `cover.md:41–54`). -/
theorem kid_normal_form : KIDNormalFormStmt := by
  intro d hd m K hK hPV V _ _ P t w ρ hbare Tag _ _ X Gn Vl Pi hℓ hT pn hcov hunm ext u
  obtain ⟨hcode, hsplit, hint⟩ := hT
  have hdz : (mkIn3Pi K P X Gn Vl Pi).phi K t ext (w, ρ) u 1 1 =
      phiD3 K P X Gn Vl Pi t ext (w, ρ) u 1 1 :=
    kid_phi3_z12_direct K hK P X hℓ Gn Vl Pi ext (w, ρ) u 1 1 (hint u) hbare hcode
  have h5d : phiFullD3 K P X Gn Vl Pi ext (w, ρ) u = phiD3 K P X Gn Vl Pi t ext (w, ρ) u 1 1 := by
    unfold phiFullD3 phiD3 phiW3
    refine congrArg ((ext : ℂ) * ·) ?_
    refine integral_congr_ae (Filter.Eventually.of_forall fun η => ?_)
    unfold fullInt
    refine Finset.sum_congr rfl fun a _ => ?_
    refine congrArg (((mkIn3Pi K P X Gn Vl Pi).toIn2.a20Law K a : ℂ) * ·) ?_
    refine congrArg (MvPolynomial.aeval (PhiIn.evalAt u 1 1)) ?_
    exact valid3_split_rd K hK P X Gn Vl Pi (zDirect3 K P X Vl (w, ρ) η)
      (fun R' D' => by unfold zDirect3 zDirect; rw [Finset.union_empty]) (w, ρ) η a 1 (hsplit η)
  have hcl : phiFullD3 K P X Gn Vl Pi ext (w, ρ) u =
      (ext : ℂ) * ∫ η, pn.coveredSum u η ∂(X.muPhi3 K P) := by
    unfold phiFullD3
    exact congrArg ((ext : ℂ) * ·) (integral_congr_ae (Filter.Eventually.of_forall fun η =>
      cover_layer a20_exact_avg K hK P X Gn Vl Pi w ρ pn hcov u η))
  have hun := unmatched_vanish hPV hd K hK P X hℓ pn hunm u
  rw [hdz, ← h5d, hcl, integral_add (hunm.2.2.2.2.2.2 u) (hcov.2.2 u), hun, zero_add]

/-! ## Plumbing through `KIDHyps` (conditional on K-ID-EXPAND) -/

/-- Plumbing: `KIDHyps` gives `(B25)(i)` with unit exterior factor (`combination.md:9–19`). -/
theorem kid_core_poly {V : Type} [Fintype V] [DecidableEq V] {d m t : ℕ} (hd : 2 ≤ d)
    (Qd : AH.Quadrature d m) (R : ℕ) (K : PhiConst2) (hK : K.Ok)
    (hPV : SC.Cover.ProjVanishStmt)
    (P : DirectedProblem V d) (w : Word d t) (hbare : (P.bareRun w).isSome)
    (ρ : Fin t → Fin m) {Tag : Type} [Fintype Tag] [DecidableEq Tag]
    (X : Hid3.HidIdx3 V d) (hℓ : ∀ a, 1 ≤ Hid2.ℓA X.toV2 a) (Gn : UnivGen d)
    (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V) (Pi : Word d t → Finset ℕ)
    (hH : KIDHyps K P X Gn Vl Pi w ρ Qd R) (u : Fin 3 → ℂ) :
    (mkIn3Pi K P X Gn Vl Pi).phi K t 1 (w, ρ) u 1 1 =
      AH.evalC3 (u 0) (u 1) (u 2) (AH.Cpoly P Qd R t w ρ) := by
  obtain ⟨pn, hT, hcov, hunm, hid⟩ := hH
  rw [kid_normal_form d hd m K hK hPV V P t w ρ hbare Tag X Gn Vl Pi hℓ hT pn hcov hunm 1 u, hid u,
    Complex.ofReal_one, one_mul]

/-- **Plumbing (`kid_poly_of_expand`)**: `KIDHyps` gives `Φ(u,1,1) = M_T c_* U 𝒞(u)` (`combination.md:12`). -/
theorem kid_poly_of_expand : KIDPolyOfExpandStmt := by
  intro d hd m Qd R K hK hPV V _ _ P Dp rb bexp n t T w ρ hbare Tag _ _ X Gn Vl Pi hℓ hH u
  have hcore := kid_core_poly hd Qd R K hK hPV P w hbare ρ X hℓ Gn Vl Pi hH u
  have hmul : (mkIn3Pi K P X Gn Vl Pi).phi K t (extFull P Dp rb bexp n T t w) (w, ρ) u 1 1 =
      ((extFull P Dp rb bexp n T t w : ℝ) : ℂ) *
        (mkIn3Pi K P X Gn Vl Pi).phi K t 1 (w, ρ) u 1 1 := by
    unfold PhiIn3.phi
    rw [Complex.ofReal_one, one_mul]
  rw [hmul, hcore]

/-- Pointwise-in-`ρ` coefficient form of `(B25)(i)` from `KIDHyps` (`combination.md:12`, `AHRDv2Model.lean:151`). -/
theorem kid_coef_pointwise {V : Type} [Fintype V] [DecidableEq V] {d m t : ℕ} (hd : 2 ≤ d)
    (Qd : AH.Quadrature d m) (R : ℕ) (K : PhiConst2) (hK : K.Ok)
    (hPV : SC.Cover.ProjVanishStmt)
    (P : DirectedProblem V d) (Dp : V → ℝ) (rb bexp n degU degZ : ℕ) (T : ℝ)
    (w : Word d t) (ρ : Fin t → Fin m) (hbare : (P.bareRun w).isSome)
    {Tag : Type} [Fintype Tag] [DecidableEq Tag] (X : Hid3.HidIdx3 V d) (Gn : UnivGen d)
    (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V) (Pi : Word d t → Finset ℕ)
    (hℓ : ∀ a, 1 ≤ Hid2.ℓA X.toV2 a)
    (hdeg : Phi3DegBound K (mkIn3Pi K P X Gn Vl Pi) t degU degZ (w, ρ) 1)
    (hcdeg : CpolyDegBound P Qd R degU w ρ)
    (hH : KIDHyps K P X Gn Vl Pi w ρ Qd R) (α : ℕ × ℕ × ℕ) :
    ∑ k ∈ range (degZ + 1),
        (mkIn3Pi K P X Gn Vl Pi).phiCoef K t (extFull P Dp rb bexp n T t w) (w, ρ) α k 1 =
      ((extFull P Dp rb bexp n T t w : ℝ) : ℂ) *
        ((AddMonoidAlgebra.coeff (AH.Cpoly P Qd R t w ρ) (AH.monoIdx α) : ℝ) : ℂ) := by
  have hpoly := kid_poly_of_expand d hd m Qd R K hK hPV V P Dp rb bexp n t T w ρ hbare Tag X Gn Vl
    Pi hℓ hH
  obtain ⟨heval, hphi0⟩ := phi3_eval_coef K (mkIn3Pi K P X Gn Vl Pi) t degU degZ
    (extFull P Dp rb bexp n T t w) (w, ρ) 1 hdeg
  obtain ⟨huniq, hcpoly, -⟩ := poly_coef_unique P Qd R Dp rb bexp n degU T w
  obtain ⟨hceval, hc0⟩ := hcpoly ρ hcdeg
  set f : ℕ × ℕ × ℕ → ℂ := fun β =>
    ∑ k ∈ range (degZ + 1),
      (mkIn3Pi K P X Gn Vl Pi).phiCoef K t (extFull P Dp rb bexp n T t w) (w, ρ) β k 1
  set g : ℕ × ℕ × ℕ → ℂ := fun β =>
    ((extFull P Dp rb bexp n T t w : ℝ) : ℂ) *
      ((AddMonoidAlgebra.coeff (AH.Cpoly P Qd R t w ρ) (AH.monoIdx β) : ℝ) : ℂ)
  refine huniq f g ?_ ?_ α
  · intro β hβ
    refine ⟨?_, ?_⟩
    · exact Finset.sum_eq_zero fun k _ => hphi0 β hβ k
    · simp [g, hc0 β hβ]
  · intro u
    have h1 := heval u 1
    have h2 := hpoly u
    have h3 := hceval u
    have hLsum :
        (mkIn3Pi K P X Gn Vl Pi).phi K t (extFull P Dp rb bexp n T t w) (w, ρ) u 1 1 =
          ∑ β ∈ AH.boxU degU, u 0 ^ β.1 * u 1 ^ β.2.1 * u 2 ^ β.2.2 * f β := by
      rw [h1]
      refine Finset.sum_congr rfl fun β _ => ?_
      simp only [f, one_pow, mul_one, Finset.mul_sum]
    have hRsum :
        ((extFull P Dp rb bexp n T t w : ℝ) : ℂ) *
            AH.evalC3 (u 0) (u 1) (u 2) (AH.Cpoly P Qd R t w ρ) =
          ∑ β ∈ AH.boxU degU, u 0 ^ β.1 * u 1 ^ β.2.1 * u 2 ^ β.2.2 * g β := by
      rw [h3, Finset.mul_sum]
      refine Finset.sum_congr rfl fun β _ => ?_
      simp only [g]; ring
    rw [← hLsum, ← hRsum, h2]

/-- **Plumbing (`kid_rdhyps2_of_expand`)**: `KIDHyps` gives `AHRDv2Model.RDHyps2.kid` at `t ≥ 1` (`AHRDv2Model.lean:151`). -/
theorem kid_rdhyps2_of_expand : KIDRDHyps2OfExpandStmt := by
  intro d hd m Qd R K hK hPV V _ _ P Dp rb bexp n t degU degZ T ht Tag _ _ X Gn Vl Pi hℓ hhyps
    α w hlive
  have hbare : (P.bareRun w).isSome := (bare_path_simple P w).1 hlive
  obtain ⟨-, -, hpost⟩ := poly_coef_unique P Qd R Dp rb bexp n degU T w
  exact hpost
    (fun ρ β => ∑ k ∈ range (degZ + 1),
      (mkIn3Pi K P X Gn Vl Pi).phiCoef K t (extFull P Dp rb bexp n T t w) (w, ρ) β k 1)
    α fun ρ =>
      let hρ := hhyps w ρ hlive
      kid_coef_pointwise hd Qd R K hK hPV P Dp rb bexp n degU degZ T w ρ hbare X Gn Vl Pi hℓ
        hρ.1 hρ.2.1 hρ.2.2 α

/-- The pin `pn` with both unmatched families dropped (used by `kidHyps_iff`). -/
def KIDPin.dropUnm {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} {K : PhiConst2} {X : Hid3.HidIdx3 V d} {Tag : Type}
    (pn : KIDPin K X Tag) : KIDPin K X Tag :=
  { pn with unmTerms := ∅, unmCoef := fun _ _ _ => 0, auxTerms := ∅, auxCoef := fun _ _ _ => 0 }

/-- **`kidHyps_iff`** (statement review P1): `KIDHyps ⇔ TechOK ∧ (∃ CoverOK pin) ∧ (B25)(i)` at `ext = 1` (`combination.md:9–19`). -/
theorem kidHyps_iff {V : Type} [Fintype V] [DecidableEq V] {d m t : ℕ} (hd : 2 ≤ d)
    (Qd : AH.Quadrature d m) (R : ℕ) (K : PhiConst2) (hK : K.Ok)
    (hPV : SC.Cover.ProjVanishStmt)
    (P : DirectedProblem V d) (w : Word d t) (hbare : (P.bareRun w).isSome)
    (ρ : Fin t → Fin m) {Tag : Type} [Fintype Tag] [DecidableEq Tag]
    (X : Hid3.HidIdx3 V d) (hℓ : ∀ a, 1 ≤ Hid2.ℓA X.toV2 a) (Gn : UnivGen d)
    (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V) (Pi : Word d t → Finset ℕ) :
    KIDHyps K P X Gn Vl Pi w ρ Qd R ↔
      TechOK K P X Gn Vl Pi w ρ ∧ (∃ pn : KIDPin K X Tag, CoverOK K P X Gn Vl Pi w ρ pn) ∧
      ∀ u : Fin 3 → ℂ, (mkIn3Pi K P X Gn Vl Pi).phi K t 1 (w, ρ) u 1 1 =
        AH.evalC3 (u 0) (u 1) (u 2) (AH.Cpoly P Qd R t w ρ) := by
  constructor
  · intro hH
    have hconc := fun u => kid_core_poly hd Qd R K hK hPV P w hbare ρ X hℓ Gn Vl Pi hH u
    obtain ⟨pn, hT, hC, -⟩ := hH
    exact ⟨hT, ⟨pn, hC⟩, hconc⟩
  · rintro ⟨hT, ⟨pn, hC⟩, hconc⟩
    have h0 : ∀ u η, pn.dropUnm.unmatched P u η = 0 := fun u η => by
      simp [KIDPin.unmatched, KIDPin.dropUnm]
    have hC0 : CoverOK K P X Gn Vl Pi w ρ pn.dropUnm := hC
    have hU0 : UnmOK K P X pn.dropUnm := by
      refine ⟨by simp [KIDPin.dropUnm], fun _ j hj => by simp [KIDPin.dropUnm] at hj,
        fun _ j hj => by simp [KIDPin.dropUnm] at hj, fun _ j hj => by simp [KIDPin.dropUnm] at hj,
        fun _ j hj => by simp [KIDPin.dropUnm] at hj, fun _ j hj => by simp [KIDPin.dropUnm] at hj,
        fun u => ?_⟩
      have : pn.dropUnm.unmatched P u = fun _ => 0 := funext (h0 u)
      rw [this]; exact integrable_zero _ _ _
    refine ⟨pn.dropUnm, hT, hC0, hU0, fun u => ?_⟩
    rw [← hconc u, kid_normal_form d hd m K hK hPV V P t w ρ hbare Tag X Gn Vl Pi hℓ hT pn.dropUnm
      hC0 hU0 1 u, Complex.ofReal_one, one_mul]

/-! ## Short paths (statement review P2): the frozen D6 universe is empty for `t < K.g` -/

/-- `K.Ok` forces `K.g ≥ 73`: `Blast ≥ 8`, `Dc ≥ 9`, `Bbuf ≥ 17`, `g > 4 Bbuf + 4` (`SCPhi2Const.lean:145`; statement review P2). -/
theorem g_ge_73 (K : PhiConst2) (hK : K.Ok) : 73 ≤ K.g := by
  have hcov : K.Blast + 1 ≤ K.Dc := hK.cover
  obtain ⟨⟨hg6, hgb, hdc, hbd, -⟩, hL, hBl, -⟩ := hK
  have hB : 8 ≤ K.Blast := by
    have : Probe2Layout.Blast K.Lblk K.bblk ≤ K.Blast := hBl
    unfold Probe2Layout.Blast at this; omega
  dsimp only [PhiConst2.toV1] at hgb hbd hdc hg6
  omega

/-- For `t < K.g` the Φ v3 universe is empty: `WF2` needs `first ≥ 1` and the pad inside `[0, t]` (`SCPhi2Place.lean:396`). -/
theorem pieceSet_empty_of_lt_g {V : Type} [Fintype V] [DecidableEq V] {d m t : ℕ}
    {Tag : Type} [Fintype Tag] [DecidableEq Tag] (K : PhiConst2) (P : DirectedProblem V d)
    (X : Hid3.HidIdx3 V d) (Gn : UnivGen d) (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V)
    (Pi : Word d t → Finset ℕ) (ht : t < K.g) :
    (mkIn3Pi K P X Gn Vl Pi).toIn2.pieceSet K t = ∅ := by
  classical
  ext I
  simp only [Finset.notMem_empty, iff_false]
  intro hI
  have hmem : I ∈ univ2 K Gn t := (Finset.mem_filter.mp hI).1
  have hwf : WF2 K t I := (mem_univ2 hmem).2
  have hfirst1 : 1 ≤ I.base.first := hwf.2.1
  have hfl : I.base.first ≤ I.base.last := hwf.2.2.1
  have hsupp : I.base.supp K.toV1 ⊆ range (t + 1) := hwf.2.2.2.2.2.2.2.1
  have hpad : I.base.last + K.g - 1 ∈ I.base.pad K.toV1 := by
    unfold IRec.pad padIv ell0
    dsimp only [PhiConst2.toV1]
    exact Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
  have hsup : I.base.last + K.g - 1 ∈ I.base.supp K.toV1 :=
    Finset.mem_union_left _ (Finset.mem_union_left _ hpad)
  have hlt := Finset.mem_range.mp (hsupp hsup)
  omega

/-- For `t < K.g`, Φ v3 at `(u,1,1)` and `ext = 1` equals `1` (statement review P2). -/
theorem phi3_short_path {V : Type} [Fintype V] [DecidableEq V] {d m t : ℕ}
    {Tag : Type} [Fintype Tag] [DecidableEq Tag] (hd : 2 ≤ d) (K : PhiConst2) (hK : K.Ok)
    (P : DirectedProblem V d) (X : Hid3.HidIdx3 V d) (hℓ : ∀ a, 1 ≤ Hid2.ℓA X.toV2 a)
    (Gn : UnivGen d) (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V)
    (Pi : Word d t → Finset ℕ) (ht : t < K.g) (p : Word d t × (Fin t → Fin m)) (u : Fin 3 → ℂ) :
    (mkIn3Pi K P X Gn Vl Pi).phi K t 1 p u 1 1 = 1 := by
  classical
  have : IsProbabilityMeasure (Hid2.muPhi2 K P X.toV2) := muPhi2_isProb K hK P hd X.toV2 hℓ
  have ha20 : ∑ a : (mkIn3Pi K P X Gn Vl Pi).toIn2.A20H K,
      ((mkIn3Pi K P X Gn Vl Pi).toIn2.a20Law K a : ℂ) = 1 := by
    have h1 := (a20Law_prob K hK (mkIn3Pi K P X Gn Vl Pi).toIn2).2
    exact_mod_cast h1
  have hp0 := pieceSet_empty_of_lt_g K P X Gn Vl Pi ht
  have hn0 : (mkIn3Pi K P X Gn Vl Pi).toIn2.nameSet K t = ∅ := by
    unfold PhiIn2.nameSet; rw [hp0]; simp
  have hpoly : ∀ η a, (mkIn3Pi K P X Gn Vl Pi).phiPoly K t p η a 1 = 1 := by
    intro η a
    unfold PhiIn3.phiPoly
    rw [hp0, hn0]
    have hval : PValidR3 K id id ((mkIn3Pi K P X Gn Vl Pi).toIn2.filt p η) (Pi p.1)
        (∅ : Finset (IRec2 d)) (∅ : Finset (IRec2 d)) := by
      refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩ <;>
        try (intro i hi; simp at hi)
      · have hrows : rowsOf (id : IRec2 d → IRec2 d) (∅ : Finset (IRec2 d)) = [] := by
          unfold rowsOf; simp
        rw [hrows]
        exact convRows_of_noOut (by simp)
    simp only [Finset.powerset_empty, Finset.sum_singleton, Finset.prod_empty, mul_one]
    exact if_pos hval
  unfold PhiIn3.phi
  simp_rw [hpoly, map_one, mul_one, ha20]
  change ((1 : ℝ) : ℂ) * (∫ _ : Hid2.Hid K X.toV2, (1 : ℂ) ∂(Hid2.muPhi2 K P X.toV2)) = 1
  rw [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul,
    Complex.ofReal_one, one_mul]

/-- On a bare path with `t < K.g` (every `t ≤ 72`), `KIDHyps` forces `𝒞 ≡ 1` (statement review P2). -/
theorem kidHyps_short_forces_one {V : Type} [Fintype V] [DecidableEq V] {d m t : ℕ}
    {Tag : Type} [Fintype Tag] [DecidableEq Tag] (hd : 2 ≤ d) {Qd : AH.Quadrature d m} (R : ℕ)
    (K : PhiConst2) (hK : K.Ok) (hPV : SC.Cover.ProjVanishStmt) (P : DirectedProblem V d)
    (w : Word d t) (hbare : (P.bareRun w).isSome) (ρ : Fin t → Fin m) (X : Hid3.HidIdx3 V d)
    (hℓ : ∀ a, 1 ≤ Hid2.ℓA X.toV2 a) (Gn : UnivGen d)
    (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V) (Pi : Word d t → Finset ℕ) (ht : t < K.g)
    (hH : KIDHyps K P X Gn Vl Pi w ρ Qd R) (u : Fin 3 → ℂ) :
    AH.evalC3 (u 0) (u 1) (u 2) (AH.Cpoly P Qd R t w ρ) = 1 := by
  rw [← kid_core_poly hd Qd R K hK hPV P w hbare ρ X hℓ Gn Vl Pi hH u]
  exact phi3_short_path hd K hK P X hℓ Gn Vl Pi ht (w, ρ) u

/-! ## Route (optional): the M-20 layers give the identity clause of K-ID-EXPAND -/

/-- **Route (`kid_route`)**: layers 0→4 and the tie give the identity clause of `ExpandOK` (`combination.md:3–9`, G8 S8). -/
theorem kid_route : KIDRouteStmt := by
  intro V _ _ d m t K hK hK10 hB22 P Qd R ht w hbare ρ Tag _ _ X Gn Pi pn L hL u
  obtain ⟨hpiv, hstage, hproj, hz4, hstr, htie⟩ := hL
  rw [pivots_w2_layer K hK P Qd R ht w hbare ρ X Gn L hpiv hstage u,
    proj_k10_layer hK10 K P w X Gn L hproj u, coeff_splits_one K P w X L hz4 u,
    stretch_b22_layer hB22 K P w X L Pi hstr u]
  unfold LayerData.layer4
  exact integral_congr_ae (Filter.Eventually.of_forall fun η => htie u η)

end CritFPTAS.SC.KID
