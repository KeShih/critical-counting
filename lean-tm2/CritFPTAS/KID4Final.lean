import CritFPTAS.KID4Defs
import CritFPTAS.KIDFinal
import CritFPTAS.KID4N_phi4_z12_integrated
import CritFPTAS.KID4N_valid4_z12_disjoint_bare
import CritFPTAS.KID4N_valid4_split_rd
import CritFPTAS.KID4N_cover_layer4
import CritFPTAS.KID4N_phi4_eval_coef
import CritFPTAS.KID4N_kid4_empty_path
import CritFPTAS.KID4N_kid4_t0conv_nonvacuous

/-!
# K-ID on D6 v4: the assembly (`KID4Final`, sorry-free)

Obligation `kid4`; design log `reports/KID4-design.md`.  This file is the frozen skeleton `KID4Nodes`
(sha256 in the design log) with each of the seven node bodies replaced by the node proof
`exact <node>_proof …` from `KID4N_<node>.lean`; every statement and every target proof is verbatim.
It is **sorry-free**.  For a root splice the coordinator takes the D6 v4 splice set (`SCPhi4Valid`,
`d6phi4Defs`, the five `d6phi4N_*`, `d6phi4Final`), then `KID4Defs`, the seven `KID4N_*` and this file,
never the skeleton.

Nodes (proved): `phi4_z12_integrated`, `valid4_z12_disjoint_bare`, `valid4_split_rd`, `cover_layer4`,
`phi4_eval_coef`, `kid4_empty_path`, `kid4_t0conv_nonvacuous`.  Targets (assembled):
`kid4_phi_z12_direct`, `kid4_normal_form`, `kid4_core_poly`, `kid4_poly_of_expand`,
`kid4_coef_pointwise`, `kid4_rdhyps2_of_expand`, `kid4Hyps_iff`, `kid4_rdhyps2_t0`, `kid4_rdhyps2`.
Named hypotheses (unchanged in kind from v3): `TechOK4`, `CoverOK4`, `UnmOK`, `ExpandOK` (K-ID-EXPAND,
open, owner D6-VALS-INST), `KID4T0Conv` (D6 v4's `Z3Gen`/`Z3Val`, owner ConcreteA), the frozen
`SC.Cover.ProjVanishStmt`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SC.KID

open Finset MeasureTheory
open CritFPTAS.SC.Phi

/-! ## Nodes -/

/-- Integrating the (Z12) trials first in Φ v4 gives `phiZ4` (`KIDNodes.lean:56`; `shortening.md:159`). -/
theorem phi4_z12_integrated {V : Type} [Fintype V] [DecidableEq V] {d m t : ℕ}
    {Tag : Type} [Fintype Tag] [DecidableEq Tag]
    (K : PhiConst2) (hK : K.Ok) (P : DirectedProblem V d) (X : Hid3.HidIdx3 V d)
    (hℓ : ∀ a, 1 ≤ Hid2.ℓA X.toV2 a) (Gn : UnivGen d)
    (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V) (Pi : Word d t → Finset ℕ)
    (tt : ℕ) (ext : ℝ) (p : Word d t × (Fin t → Fin m)) (u : Fin 3 → ℂ) (z v : ℂ)
    (hint : Integrable (fun η =>
      ∑ a : (mkIn4Pi K P X Gn Vl Pi).toIn2.A20H K,
        ((mkIn4Pi K P X Gn Vl Pi).toIn2.a20Law K a : ℂ) *
          MvPolynomial.aeval (PhiIn.evalAt u z v)
            ((mkIn4Pi K P X Gn Vl Pi).phiPoly K tt p η a v)) (X.muPhi3 K P)) :
    (mkIn4Pi K P X Gn Vl Pi).phi K tt ext p u z v = phiZ4 K P X Gn Vl Pi tt ext p u z v := by
  exact phi4_z12_integrated_proof K hK P X hℓ Gn Vl Pi tt ext p u z v hint

/-- Valid v4 placements on a simple bare path with the clipped coding have disjoint (Z12) reads and labels (`KIDNodes.lean:71`; `shortening.md:145`; `SCPHI4-design.md` §3.2). -/
theorem valid4_z12_disjoint_bare {V : Type} [Fintype V] [DecidableEq V] {d m t : ℕ}
    {Tag : Type} [Fintype Tag] [DecidableEq Tag]
    (K : PhiConst2) (hK : K.Ok) (P : DirectedProblem V d) (X : Hid3.HidIdx3 V d)
    (Gn : UnivGen d) (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V) (Pi : Word d t → Finset ℕ)
    (p : Word d t × (Fin t → Fin m)) (η : Hid2.Hid K X.toV2) {R D : Finset (IRec2 d)}
    (hR : R ⊆ (mkIn4Pi K P X Gn Vl Pi).pieceSet4 K t)
    (hD : D ⊆ (mkIn4Pi K P X Gn Vl Pi).nameSet4 K t)
    (hv : PValidR4 K id id ((mkIn4Pi K P X Gn Vl Pi).toIn2.filt p η) (Pi p.1) R D)
    (hsimp : BarePathSimple P p.1)
    (hcode : Z12CodeAtBare4 K P X.toV2 (Vl.toVals2 P.G) p (univ4 K Gn t)) :
    Disjoint R D ∧
      ((R ∪ D : Finset (IRec2 d)) : Set (IRec2 d)).PairwiseDisjoint
        (fun I => Vals2.readsA X.toV2 ((Vl.toVals2 P.G).rdCode p I)) ∧
      ((R ∪ D : Finset (IRec2 d)) : Set (IRec2 d)).PairwiseDisjoint
        ((Vl.toVals2 P.G).emCode p) := by
  exact valid4_z12_disjoint_bare_proof K hK P X Gn Vl Pi p η hR hD hv hsimp hcode

/-- Bijection `ValidR4Full F ↔ PValidR4 (F ∖ D, D)`, `D` the unhit implicit records (`KIDNodes.lean:89`; `placement.md:49`). -/
theorem valid4_split_rd {V : Type} [Fintype V] [DecidableEq V] {d m t : ℕ}
    {Tag : Type} [Fintype Tag] [DecidableEq Tag]
    (K : PhiConst2) (hK : K.Ok) (P : DirectedProblem V d) (X : Hid3.HidIdx3 V d)
    (Gn : UnivGen d) (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V) (Pi : Word d t → Finset ℕ)
    (c : Finset (IRec2 d) → Finset (IRec2 d) → ℂ) (hc : ∀ R D, c R D = c (R ∪ D) ∅)
    (p : Word d t × (Fin t → Fin m)) (η : Hid2.Hid K X.toV2)
    (a : (mkIn4Pi K P X Gn Vl Pi).toIn2.A20H K) (v : ℂ)
    (hsp : SplitUnivOK K ((mkIn4Pi K P X Gn Vl Pi).toIn2.filt p η)
      ((mkIn4Pi K P X Gn Vl Pi).pieceSet4 K t)) :
    phiPolyFullW4 K P X Gn Vl Pi (fun F => c F ∅) t p η a v =
      phiPolyW4 K P X Gn Vl Pi c t p η a v := by
  exact valid4_split_rd_proof K hK P X Gn Vl Pi c hc p η a v hsp

/-- Cover layer v4: the full `O_*`-direct Φ v4 integrand at `(u,1,1)` is the covered class sum, pointwise in `η` (`KIDNodes.lean:107`; `cover.md:41–54`). -/
theorem cover_layer4 (hA20 : A20ExactStmt) {V : Type} [Fintype V] [DecidableEq V] {d m t : ℕ}
    {Tag : Type} [Fintype Tag] [DecidableEq Tag] (K : PhiConst2) (hK : K.Ok)
    (P : DirectedProblem V d) (X : Hid3.HidIdx3 V d) (Gn : UnivGen d)
    (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V) (Pi : Word d t → Finset ℕ)
    (w : Word d t) (ρ : Fin t → Fin m) (pn : KIDPin K X Tag)
    (hcov : CoverOK4 K P X Gn Vl Pi w ρ pn) (u : Fin 3 → ℂ) (η : Hid2.Hid K X.toV2) :
    fullInt4 K P X Gn Vl Pi (w, ρ) u η = pn.coveredSum u η := by
  exact cover_layer4_proof hA20 K hK P X Gn Vl Pi w ρ pn hcov u η

/-- `PhiIn4.phi` is the `boxU degU × range (degZ+1)` sum of `PhiIn4.phiCoef` (`KIDNodes.lean:126`; `SCPhi4Valid.lean:360–367`). -/
theorem phi4_eval_coef {d : ℕ} {Pth : Type} (K : PhiConst2) (In : PhiIn4 d Pth)
    (t degU degZ : ℕ) (ext : ℝ) (p : Pth) (v : ℂ)
    (hdeg : Phi4DegBound K In t degU degZ p v) :
    (∀ u : Fin 3 → ℂ, ∀ z : ℂ,
      In.phi K t ext p u z v =
        ∑ α ∈ AH.boxU degU, ∑ k ∈ range (degZ + 1),
          u 0 ^ α.1 * u 1 ^ α.2.1 * u 2 ^ α.2.2 * z ^ k * In.phiCoef K t ext p α k v) ∧
    (∀ α : ℕ × ℕ × ℕ, α ∉ AH.boxU degU → ∀ k : ℕ, In.phiCoef K t ext p α k v = 0) := by
  exact phi4_eval_coef_proof K In t degU degZ ext p v hdeg

/-- Empty path `t = 0` under FIX-4 (Z3) with the consumer's `ext = extFull`: `Φ v4 = M_T c_* U 𝒞` (`KIDNodes.lean:38`; `d6phi4Nodes.lean:193`; `pivots.md:111`). -/
theorem kid4_empty_path {V : Type} [Fintype V] [DecidableEq V] {d m : ℕ} (hd : 2 ≤ d) (hd0 : 0 < d)
    (P : DirectedProblem V d) (Qd : AH.Quadrature d m) (R : ℕ) (Dp : V → ℝ)
    (rb bexp n : ℕ) (T : ℝ) (w : Word d 0) (ρ : Fin 0 → Fin m)
    {Tag : Type} [Fintype Tag] [DecidableEq Tag] (K : PhiConst2) (hK : K.Ok)
    (X : Hid3.HidIdx3 V d) (hℓ : ∀ a, 1 ≤ Hid2.ℓA X.toV2 a) (Gn : UnivGen d)
    (Vl : Vals3.Vals d m 0 (Hid2.Hid0 X.toV2) Tag V) (Pi : Word d 0 → Finset ℕ)
    (hZ : Z3Gen K Gn hd0) (hV : Z3Val (mkIn4Pi K P X Gn Vl Pi) hd0) (hPi : Pi w = {0}) :
    (∀ u : Fin 3 → ℂ,
      (mkIn4Pi K P X Gn Vl Pi).phi K 0 (extFull P Dp rb bexp n T 0 w) (w, ρ) u 1 1 =
        ((extFull P Dp rb bexp n T 0 w : ℝ) : ℂ) *
          AH.evalC3 (u 0) (u 1) (u 2) (AH.Cpoly P Qd R 0 w ρ)) ∧
    (∀ (degZ : ℕ), 1 ≤ degZ → ∀ (α : ℕ × ℕ × ℕ),
      ∑ k ∈ range (degZ + 1),
        (mkIn4Pi K P X Gn Vl Pi).phiCoef K 0 (extFull P Dp rb bexp n T 0 w) (w, ρ) α k 1 =
          ((extFull P Dp rb bexp n T 0 w : ℝ) : ℂ) *
            ((AddMonoidAlgebra.coeff (AH.Cpoly P Qd R 0 w ρ) (AH.monoIdx α) : ℝ) : ℂ)) := by
  exact kid4_empty_path_proof hd hd0 P Qd R Dp rb bexp n T w ρ K hK X hℓ Gn Vl Pi hZ hV hPi

/-- Non-vacuity and teeth of the `t = 0` convention (LOCAL_WORKFLOW §2 rule 5): the run generator at `t = 0` with `valsZ3` and `Π ≡ {0}` meets `KID4T0Conv`; the trivial values `valsOne` miss the Z3 value at every path and hidden datum (`d6phi4Nodes.lean:172`; `SCPhi4Valid.lean:529`). -/
theorem kid4_t0conv_nonvacuous {V : Type} [Fintype V] [DecidableEq V] {d m : ℕ} (hd : 2 ≤ d)
    (hd0 : 0 < d) {Tag : Type} [Fintype Tag] [DecidableEq Tag] (K : PhiConst2) (hg : 1 ≤ K.g)
    (P : DirectedProblem V d) (X : Hid3.HidIdx3 V d) :
    KID4T0Conv K P X (GnRun hd0 0 (0, 0, 0)) (valsZ3 d m 0 (Hid2.Hid0 X.toV2) Tag V)
      (fun _ => {0}) hd0 1 ∧
    ∀ (p : Word d 0 × (Fin 0 → Fin m)) (η : Hid2.Hid K X.toV2),
      ¬ ∀ v : ℂ, (mkIn4Pi K P X (GnRun hd0 0 (0, 0, 0)) (valsOne m 0 (Hid2.Hid0 X.toV2) Tag V)
        (fun _ => {0})).toIn2.val p (sentW0 hd0) η v = (((AH.cstar d)⁻¹ - 1 : ℝ) : ℂ) := by
  exact kid4_t0conv_nonvacuous_proof hd hd0 K hg P X

/-! ## Targets (assembled from the nodes) -/

/-- Φ v4 equals its `O_*`-direct (Z12) form on a bare-live path with the clipped coding (`KID.lean:101`; `shortening.md:145–159`; SC-B25 v4 `KIDPhiDirectStmt4`). -/
theorem kid4_phi_z12_direct {V : Type} [Fintype V] [DecidableEq V] {d m t : ℕ}
    {Tag : Type} [Fintype Tag] [DecidableEq Tag]
    (K : PhiConst2) (hK : K.Ok) (P : DirectedProblem V d) (X : Hid3.HidIdx3 V d)
    (hℓ : ∀ a, 1 ≤ Hid2.ℓA X.toV2 a) (Gn : UnivGen d)
    (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V) (Pi : Word d t → Finset ℕ)
    (ext : ℝ) (p : Word d t × (Fin t → Fin m)) (u : Fin 3 → ℂ) (z v : ℂ)
    (hint : Integrable (fun η =>
      ∑ a : (mkIn4Pi K P X Gn Vl Pi).toIn2.A20H K,
        ((mkIn4Pi K P X Gn Vl Pi).toIn2.a20Law K a : ℂ) *
          MvPolynomial.aeval (PhiIn.evalAt u z v)
            ((mkIn4Pi K P X Gn Vl Pi).phiPoly K t p η a v)) (X.muPhi3 K P))
    (hbare : (P.bareRun p.1).isSome)
    (hcode : Z12CodeAtBare4 K P X.toV2 (Vl.toVals2 P.G) p (univ4 K Gn t)) :
    (mkIn4Pi K P X Gn Vl Pi).phi K t ext p u z v = phiD4 K P X Gn Vl Pi t ext p u z v := by
  rw [phi4_z12_integrated K hK P X hℓ Gn Vl Pi t ext p u z v hint]
  have hsimp : BarePathSimple P p.1 := (bare_path_simple P p.1).2 hbare
  unfold phiZ4 phiD4 phiW4
  refine congrArg ((ext : ℂ) * ·) ?_
  refine integral_congr_ae (Filter.Eventually.of_forall fun η => ?_)
  refine Finset.sum_congr rfl fun a _ => ?_
  refine congrArg (((mkIn4Pi K P X Gn Vl Pi).toIn2.a20Law K a : ℂ) * ·) ?_
  refine congrArg (MvPolynomial.aeval (PhiIn.evalAt u z v)) ?_
  classical
  unfold phiPolyW4
  refine Finset.sum_congr rfl fun R hR => Finset.sum_congr rfl fun D hD => ?_
  split_ifs with hv
  · have hdis := valid4_z12_disjoint_bare K hK P X Gn Vl Pi p η
      (Finset.mem_powerset.mp hR) (Finset.mem_powerset.mp hD) hv hsimp hcode
    have heq : z12Avg3 K P X Vl p η R D = zDirect3 K P X Vl p η R D :=
      z12Avg_eq_zDirect K X.toV2 (Vl.toVals2 P.G) hK hℓ p η hdis.1 hdis.2.1 hdis.2.2
    dsimp only
    rw [heq]
  · rfl

/-- **Target (`kid4_normal_form`)**: `Φ v4(u,1,1) = ext · E[unmatched + covered]` on bare paths (`KID.lean:138`; `combination.md:9–19`, `cover.md:41–54`). -/
theorem kid4_normal_form : KID4NormalFormStmt := by
  intro d hd m K hK hPV V _ _ P t w ρ hbare Tag _ _ X Gn Vl Pi hℓ hT pn hcov hunm ext u
  obtain ⟨hcode, hsplit, hint⟩ := hT
  have hdz : (mkIn4Pi K P X Gn Vl Pi).phi K t ext (w, ρ) u 1 1 =
      phiD4 K P X Gn Vl Pi t ext (w, ρ) u 1 1 :=
    kid4_phi_z12_direct K hK P X hℓ Gn Vl Pi ext (w, ρ) u 1 1 (hint u) hbare hcode
  have h5d : phiFullD4 K P X Gn Vl Pi ext (w, ρ) u = phiD4 K P X Gn Vl Pi t ext (w, ρ) u 1 1 := by
    unfold phiFullD4 phiD4 phiW4
    refine congrArg ((ext : ℂ) * ·) ?_
    refine integral_congr_ae (Filter.Eventually.of_forall fun η => ?_)
    unfold fullInt4
    refine Finset.sum_congr rfl fun a _ => ?_
    refine congrArg (((mkIn4Pi K P X Gn Vl Pi).toIn2.a20Law K a : ℂ) * ·) ?_
    refine congrArg (MvPolynomial.aeval (PhiIn.evalAt u 1 1)) ?_
    exact valid4_split_rd K hK P X Gn Vl Pi (zDirect3 K P X Vl (w, ρ) η)
      (fun R' D' => by unfold zDirect3 zDirect; rw [Finset.union_empty]) (w, ρ) η a 1 (hsplit η)
  have hcl : phiFullD4 K P X Gn Vl Pi ext (w, ρ) u =
      (ext : ℂ) * ∫ η, pn.coveredSum u η ∂(X.muPhi3 K P) := by
    unfold phiFullD4
    exact congrArg ((ext : ℂ) * ·) (integral_congr_ae (Filter.Eventually.of_forall fun η =>
      cover_layer4 a20_exact_avg K hK P X Gn Vl Pi w ρ pn hcov u η))
  have hun := unmatched_vanish hPV hd K hK P X hℓ pn hunm u
  rw [hdz, ← h5d, hcl, integral_add (hunm.2.2.2.2.2.2 u) (hcov.2.2 u), hun, zero_add]

/-- Plumbing: `KIDHyps4` gives `(B25)(i)` for Φ v4 with unit exterior factor (`KID.lean:165`; `combination.md:9–19`). -/
theorem kid4_core_poly {V : Type} [Fintype V] [DecidableEq V] {d m t : ℕ} (hd : 2 ≤ d)
    (Qd : AH.Quadrature d m) (R : ℕ) (K : PhiConst2) (hK : K.Ok)
    (hPV : SC.Cover.ProjVanishStmt)
    (P : DirectedProblem V d) (w : Word d t) (hbare : (P.bareRun w).isSome)
    (ρ : Fin t → Fin m) {Tag : Type} [Fintype Tag] [DecidableEq Tag]
    (X : Hid3.HidIdx3 V d) (hℓ : ∀ a, 1 ≤ Hid2.ℓA X.toV2 a) (Gn : UnivGen d)
    (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V) (Pi : Word d t → Finset ℕ)
    (hH : KIDHyps4 K P X Gn Vl Pi w ρ Qd R) (u : Fin 3 → ℂ) :
    (mkIn4Pi K P X Gn Vl Pi).phi K t 1 (w, ρ) u 1 1 =
      AH.evalC3 (u 0) (u 1) (u 2) (AH.Cpoly P Qd R t w ρ) := by
  obtain ⟨pn, hT, hcov, hunm, hid⟩ := hH
  rw [kid4_normal_form d hd m K hK hPV V P t w ρ hbare Tag X Gn Vl Pi hℓ hT pn hcov hunm 1 u, hid u,
    Complex.ofReal_one, one_mul]

/-- **Plumbing (`kid4_poly_of_expand`)**: `KIDHyps4` gives `Φ v4(u,1,1) = M_T c_* U 𝒞(u)` (`KID.lean:180`; `combination.md:12`). -/
theorem kid4_poly_of_expand : KID4PolyOfExpandStmt := by
  intro d hd m Qd R K hK hPV V _ _ P Dp rb bexp n t T w ρ hbare Tag _ _ X Gn Vl Pi hℓ hH u
  have hcore := kid4_core_poly hd Qd R K hK hPV P w hbare ρ X hℓ Gn Vl Pi hH u
  have hmul : (mkIn4Pi K P X Gn Vl Pi).phi K t (extFull P Dp rb bexp n T t w) (w, ρ) u 1 1 =
      ((extFull P Dp rb bexp n T t w : ℝ) : ℂ) *
        (mkIn4Pi K P X Gn Vl Pi).phi K t 1 (w, ρ) u 1 1 := by
    unfold PhiIn4.phi
    rw [Complex.ofReal_one, one_mul]
  rw [hmul, hcore]

/-- Pointwise-in-`ρ` coefficient form of `(B25)(i)` for Φ v4 from `KIDHyps4` (`KID.lean:191`; `AHRDv2Model.lean:151`). -/
theorem kid4_coef_pointwise {V : Type} [Fintype V] [DecidableEq V] {d m t : ℕ} (hd : 2 ≤ d)
    (Qd : AH.Quadrature d m) (R : ℕ) (K : PhiConst2) (hK : K.Ok)
    (hPV : SC.Cover.ProjVanishStmt)
    (P : DirectedProblem V d) (Dp : V → ℝ) (rb bexp n degU degZ : ℕ) (T : ℝ)
    (w : Word d t) (ρ : Fin t → Fin m) (hbare : (P.bareRun w).isSome)
    {Tag : Type} [Fintype Tag] [DecidableEq Tag] (X : Hid3.HidIdx3 V d) (Gn : UnivGen d)
    (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V) (Pi : Word d t → Finset ℕ)
    (hℓ : ∀ a, 1 ≤ Hid2.ℓA X.toV2 a)
    (hdeg : Phi4DegBound K (mkIn4Pi K P X Gn Vl Pi) t degU degZ (w, ρ) 1)
    (hcdeg : CpolyDegBound P Qd R degU w ρ)
    (hH : KIDHyps4 K P X Gn Vl Pi w ρ Qd R) (α : ℕ × ℕ × ℕ) :
    ∑ k ∈ range (degZ + 1),
        (mkIn4Pi K P X Gn Vl Pi).phiCoef K t (extFull P Dp rb bexp n T t w) (w, ρ) α k 1 =
      ((extFull P Dp rb bexp n T t w : ℝ) : ℂ) *
        ((AddMonoidAlgebra.coeff (AH.Cpoly P Qd R t w ρ) (AH.monoIdx α) : ℝ) : ℂ) := by
  have hpoly := kid4_poly_of_expand d hd m Qd R K hK hPV V P Dp rb bexp n t T w ρ hbare Tag X Gn
    Vl Pi hℓ hH
  obtain ⟨heval, hphi0⟩ := phi4_eval_coef K (mkIn4Pi K P X Gn Vl Pi) t degU degZ
    (extFull P Dp rb bexp n T t w) (w, ρ) 1 hdeg
  obtain ⟨huniq, hcpoly, -⟩ := poly_coef_unique P Qd R Dp rb bexp n degU T w
  obtain ⟨hceval, hc0⟩ := hcpoly ρ hcdeg
  set f : ℕ × ℕ × ℕ → ℂ := fun β =>
    ∑ k ∈ range (degZ + 1),
      (mkIn4Pi K P X Gn Vl Pi).phiCoef K t (extFull P Dp rb bexp n T t w) (w, ρ) β k 1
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
        (mkIn4Pi K P X Gn Vl Pi).phi K t (extFull P Dp rb bexp n T t w) (w, ρ) u 1 1 =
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

/-- **Plumbing (`kid4_rdhyps2_of_expand`)**: `KIDHyps4` gives `AHRDv2Model.RDHyps2.kid` at Φ v4 at every `t` (`KID.lean:243`; `AHRDv2Model.lean:151`). -/
theorem kid4_rdhyps2_of_expand : KID4RDHyps2OfExpandStmt := by
  intro d hd m Qd R K hK hPV V _ _ P Dp rb bexp n t degU degZ T Tag _ _ X Gn Vl Pi hℓ hhyps
    α w hlive
  have hbare : (P.bareRun w).isSome := (bare_path_simple P w).1 hlive
  obtain ⟨-, -, hpost⟩ := poly_coef_unique P Qd R Dp rb bexp n degU T w
  exact hpost
    (fun ρ β => ∑ k ∈ range (degZ + 1),
      (mkIn4Pi K P X Gn Vl Pi).phiCoef K t (extFull P Dp rb bexp n T t w) (w, ρ) β k 1)
    α fun ρ =>
      let hρ := hhyps w ρ hlive
      kid4_coef_pointwise hd Qd R K hK hPV P Dp rb bexp n degU degZ T w ρ hbare X Gn Vl Pi hℓ
        hρ.1 hρ.2.1 hρ.2.2 α

/-- **`kid4Hyps_iff`**: `KIDHyps4 ⇔ TechOK4 ∧ (∃ CoverOK4 pin) ∧ (B25)(i)` at `ext = 1` (`KID.lean:262`; `combination.md:9–19`). -/
theorem kid4Hyps_iff {V : Type} [Fintype V] [DecidableEq V] {d m t : ℕ} (hd : 2 ≤ d)
    (Qd : AH.Quadrature d m) (R : ℕ) (K : PhiConst2) (hK : K.Ok)
    (hPV : SC.Cover.ProjVanishStmt)
    (P : DirectedProblem V d) (w : Word d t) (hbare : (P.bareRun w).isSome)
    (ρ : Fin t → Fin m) {Tag : Type} [Fintype Tag] [DecidableEq Tag]
    (X : Hid3.HidIdx3 V d) (hℓ : ∀ a, 1 ≤ Hid2.ℓA X.toV2 a) (Gn : UnivGen d)
    (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V) (Pi : Word d t → Finset ℕ) :
    KIDHyps4 K P X Gn Vl Pi w ρ Qd R ↔
      TechOK4 K P X Gn Vl Pi w ρ ∧ (∃ pn : KIDPin K X Tag, CoverOK4 K P X Gn Vl Pi w ρ pn) ∧
      ∀ u : Fin 3 → ℂ, (mkIn4Pi K P X Gn Vl Pi).phi K t 1 (w, ρ) u 1 1 =
        AH.evalC3 (u 0) (u 1) (u 2) (AH.Cpoly P Qd R t w ρ) := by
  constructor
  · intro hH
    have hconc := fun u => kid4_core_poly hd Qd R K hK hPV P w hbare ρ X hℓ Gn Vl Pi hH u
    obtain ⟨pn, hT, hC, -⟩ := hH
    exact ⟨hT, ⟨pn, hC⟩, hconc⟩
  · rintro ⟨hT, ⟨pn, hC⟩, hconc⟩
    have h0 : ∀ u η, pn.dropUnm.unmatched P u η = 0 := fun u η => by
      simp [KIDPin.unmatched, KIDPin.dropUnm]
    have hC0 : CoverOK4 K P X Gn Vl Pi w ρ pn.dropUnm := hC
    have hU0 : UnmOK K P X pn.dropUnm := by
      refine ⟨by simp [KIDPin.dropUnm], fun _ j hj => by simp [KIDPin.dropUnm] at hj,
        fun _ j hj => by simp [KIDPin.dropUnm] at hj, fun _ j hj => by simp [KIDPin.dropUnm] at hj,
        fun _ j hj => by simp [KIDPin.dropUnm] at hj, fun _ j hj => by simp [KIDPin.dropUnm] at hj,
        fun u => ?_⟩
      have : pn.dropUnm.unmatched P u = fun _ => 0 := funext (h0 u)
      rw [this]; exact integrable_zero _ _ _
    refine ⟨pn.dropUnm, hT, hC0, hU0, fun u => ?_⟩
    rw [← hconc u, kid4_normal_form d hd m K hK hPV V P t w ρ hbare Tag X Gn Vl Pi hℓ hT
      pn.dropUnm hC0 hU0 1 u, Complex.ofReal_one, one_mul]

/-- **Target (`kid4_rdhyps2_t0`)**: at `t = 0` the Z3 convention alone gives `RDHyps2.kid` at Φ v4 (`AHRDv2Model.lean:151`; `COMP-T14.md` §2.5). -/
theorem kid4_rdhyps2_t0 : KID4RDHyps2T0Stmt := by
  intro d hd hd0 m Qd R K hK V _ _ P Dp rb bexp n degZ T Tag _ _ X Gn Vl Pi hℓ hC α w hlive
  obtain ⟨hZ, hV, hPi, hdz⟩ := hC
  obtain ⟨-, -, hpost⟩ := poly_coef_unique P Qd R Dp rb bexp n 0 T w
  exact hpost
    (fun ρ β => ∑ k ∈ range (degZ + 1),
      (mkIn4Pi K P X Gn Vl Pi).phiCoef K 0 (extFull P Dp rb bexp n T 0 w) (w, ρ) β k 1)
    α fun ρ =>
      (kid4_empty_path hd hd0 P Qd R Dp rb bexp n T w ρ K hK X hℓ Gn Vl Pi hZ hV (hPi w)).2
        degZ hdz α

/-- **Target (`kid4_rdhyps2`)**: `AHRDv2Model.RDHyps2.kid` at Φ v4 with `ext = extFull` at every `t` (`AHRDv2Model.lean:151`; `combination.md:12`; `COMP-T14.md` §4). -/
theorem kid4_rdhyps2 : KID4RDHyps2Stmt := by
  intro d hd hd0 m Qd R K hK hPV V _ _ P Dp rb bexp n t degU degZ T Tag _ _ X Gn Vl Pi hℓ h0 h1
    α w hlive
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · exact kid4_rdhyps2_t0 d hd hd0 m Qd R K hK V P Dp rb bexp n degZ T Tag X Gn Vl Pi hℓ (h0 rfl)
      α w hlive
  · exact kid4_rdhyps2_of_expand d hd m Qd R K hK hPV V P Dp rb bexp n t degU degZ T Tag X Gn Vl
      Pi hℓ (h1 ht) α w hlive

end CritFPTAS.SC.KID
