import CritFPTAS.SCB25N_bare_path_props
import CritFPTAS.SCB25N_lemmaS_d6
import CritFPTAS.SCB25N_pi_count_ident
import CritFPTAS.SCB25N_pi_count_robs
import CritFPTAS.SCB25N_predX_d6
import CritFPTAS.SCB25N_pred_supermart_raw
import CritFPTAS.SCB25N_b28_of_b27_atomic
import CritFPTAS.SCB25N_b29_from_b27
import CritFPTAS.SCB25N_b21_fix6_iface
import CritFPTAS.SCB25N_b27_cyclic
import CritFPTAS.SCB25N_b27_scalar
import CritFPTAS.SCB25N_b27_b22_z10_enl
import CritFPTAS.SCB25N_b27_total
import CritFPTAS.SCB25N_lin_b22_cancel
import CritFPTAS.SCB25N_lin_rem_abs
import CritFPTAS.SCB25N_b30_opt
import CritFPTAS.SCB25N_p4_m4_to_twocopy
import CritFPTAS.SCB25N_req_m2_bound
import CritFPTAS.SCB25N_obs_decor_w9_bound
import CritFPTAS.SCB25N_obs_decor_sum
import CritFPTAS.SCB25N_z12_and_jensen_live
import CritFPTAS.SCB25XN_robs_split
import CritFPTAS.SCB25XN_bareVtx_eq_pivAt
import CritFPTAS.SCB25XN_b26Int_of_scoreInt
import CritFPTAS.SCB25XN_kbd_rhs_mono
import CritFPTAS.SCB25KN_kid_bareVtx_eq
import CritFPTAS.SCB25KN_m4CountIface_of_stmt
import CritFPTAS.SCB25KN_p4_clause4_of_copies
import CritFPTAS.SCB25KN_p4_percopy
import CritFPTAS.SCB25KN_dec_id
import CritFPTAS.SCB25KN_ties_inst
import CritFPTAS.SCB25KN_w9_inst
import CritFPTAS.SCB25KN_b28_inst
import CritFPTAS.SCB25KN_b26_inst

/-!
# SC-B25: assembled nodes and targets

Restates the frozen `SCB25*Nodes` and `SCB25{,X,K}` declarations (`reports/SCB25-design.md`).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCB25

open Finset Real MeasureTheory
open CritFPTAS.SC.Phi
open CritFPTAS.SCCube
open CritFPTAS.SCProb (pathSum)
open CriticalCounting.HardCore.Walk.Entropy (ex)

/-! ## Cluster A: Bare path, Lemma S, PI-COUNT, and PRED-X -/

/-- Bare-live words trace a simple path in `P.GS` with missing slots iff degree `< d + 1` (`proof/words.md:15`). -/
theorem bare_path_props {V : Type} [Fintype V] [DecidableEq V] {d t : ℕ}
    (P : DirectedProblem V d) (w : Word d t) (hw : (P.bareRun w).isSome = true) :
    BarePathOK P w := by
  exact bare_path_props_proof P w hw

/-- Every non-clean interior span `[s, e]` on a bare-simple path contains a permanent site (`proof/words.md:15`). -/
theorem lemmaS_d6 {V : Type} [Fintype V] [DecidableEq V] {d t : ℕ}
    (P : DirectedProblem V d) (w : Word d t) (hOK : BarePathOK P w)
    (s e : ℕ) (hs : 1 ≤ s) (hse : s ≤ e) (he : e + 1 ≤ t)
    (hc : ¬ cleanBare P w s e) :
    ∃ i ∈ permBare P w, s ≤ i ∧ i ≤ e := by
  exact lemmaS_d6_proof P w hOK s e hs hse he hc

/-- Permanent set cardinality in terms of missing slots and later ends of identifications (`proof/words.md:15`). -/
theorem pi_count_ident {V : Type} [Fintype V] [DecidableEq V] {d t : ℕ}
    (P : DirectedProblem V d) (w : Word d t) (hOK : BarePathOK P w) :
    (permBare P w).card ≤
      2 + (missBare P w).card + (1 + (d + 1) + (d + 1) * (d + 1)) * (laterEndsBare P w).card := by
  exact pi_count_ident_proof P w hOK

/-- Missing slots and later ends are bounded by the two-move bare-failure count `R^obs` (`proof/interpolation.md:91`). -/
theorem pi_count_robs {V : Type} [Fintype V] [DecidableEq V] {d t : ℕ}
    (hd : 1 ≤ d) (P : DirectedProblem V d) (w : Word d t) (hw : (P.bareRun w).isSome = true) :
    (missBare P w).card ≤ Robs P w ∧ (laterEndsBare P w).card ≤ 2 * Robs P w := by
  exact pi_count_robs_proof hd P w hw

/-- Every invalid formal optional item of `optFormI` meets `Xobs` (`proof/combination.md:94`). -/
theorem predX_d6 {d : ℕ} (K : PhiConst2) (hg : 1 ≤ K.g) (Gn : UnivGen d) (t : ℕ)
    (filt : IRec2 d → IRec2 d → Prop) (Pi : Finset ℕ) (Ostar : Finset (IRec2 d))
    (hLoc : SpatialLoc K Gn t) (hOU : Ostar ⊆ univ2 K Gn t)
    (hOV : ValidR3 K id filt Pi Ostar) :
    PredXOpt K Gn t filt Pi Ostar := by
  exact predX_d6_proof K hg Gn t filt Pi Ostar hLoc hOU hOV

/-! ## Cluster B: PRED-C, (B28), (B29), and FIX-6′ (B21) interface -/

/-- Supermartingale bound for centered predictable directional increments on the raw bare walk (`proof/combination.md:82`). -/
theorem pred_supermart_raw {d : ℕ} (hd : 1 ≤ d) (live : List (Letter d) → Prop)
    [DecidablePred live] (l : List (Letter d) → Fin d → ℂ) (p : ℝ) (n : ℕ) :
    ex (fun _ => rawLaw d) n [] (fun v => Real.exp (2 * p * pathSum (ReL rawSlot live l) v -
      2 * p ^ 2 * pathSum (fun v _ => Bj live l v ^ 2) v)) ≤ 1 := by
  exact pred_supermart_raw_proof hd live l p n

/-- Termwise all-slot envelopes give `(B28)` with constant `d^2` directly from `(B27)` (`proof/combination.md:78`). -/
theorem b28_of_b27_atomic {𝒞 𝒯 : Type*} [DecidableEq 𝒞] (d : ℕ) (Its Rem : Finset 𝒞)
    (hRem : Rem ⊆ Its) (S : 𝒞 → Finset ℕ) (v : 𝒞 → ℝ) (hv : ∀ C ∈ Its, 0 ≤ v C)
    (last : 𝒞 → ℕ) (hlast : ∀ C ∈ Rem, last C ∈ S C) (Tm Trem : 𝒞 → Finset 𝒯)
    (hsub : ∀ C, Trem C ⊆ Tm C) (τv : 𝒯 → Fin d → ℂ)
    (henv : ∀ C ∈ Rem, ∑ x : Fin d, ∑ τ ∈ Tm C, ‖τv τ x‖ ≤ v C)
    (Sites : Finset ℕ) (hS : ∀ C ∈ Its, S C ⊆ Sites) {ξ E : ℝ}
    (hB27 : ∑ i ∈ Sites, load Its S v i ^ 2 ≤ ξ * E) (T : Finset ℕ) :
    ∑ j ∈ T, Bjs d Rem last (fun C x => ∑ τ ∈ Trem C, τv τ x) j ^ 2 ≤
      (d : ℝ) ^ 2 * (ξ * E) := by
  exact b28_of_b27_atomic_proof d Its Rem hRem S v hv last hlast Tm Trem hsub τv henv Sites hS hB27 T

/-- Integrated `(B29)` at `p = 2` from the bare supermartingale, `(B28)`, and integrated `(B26)` (`proof/combination.md:86`). -/
theorem b29_from_b27 {V : Type} [Fintype V] [DecidableEq V] {d m t : ℕ}
    (hd : 2 ≤ d) (P : DirectedProblem V d) (Qd : AH.Quadrature d m) (n : ℕ) (T : ℝ)
    {Hid0 A20 : Type} [MeasurableSpace Hid0] (μ0 : Measure Hid0) [IsProbabilityMeasure μ0]
    [Fintype A20] (a20Law : A20 → ℝ) (ha0 : ∀ a, 0 ≤ a20Law a) (ha1 : ∑ a, a20Law a = 1)
    (score : Word d t → Hid0 → A20 → ℝ) (hE0 : ∀ w η₀ a, 0 ≤ score w η₀ a)
    (lpred : Hid0 → A20 → List (Letter d) → Fin d → ℂ)
    {cStar C26 ξ χ'' : ℝ} (hC26 : 0 ≤ C26) (hconst : 8 * ((d : ℝ) ^ 2 * ξ) + 4 * χ'' ≤ cStar)
    (hB28 : ∀ η₀ a (w : Word d t), (P.bareRun w).isSome = true → AH.maskBare P n T w ≠ 0 →
      pathSum (fun v _ => Bj (fun _ => True) (lpred η₀ a) v ^ 2) (wordToList w) ≤
        (d : ℝ) ^ 2 * ξ * score w η₀ a)
    (hB26 : B26IntIface P Qd n T μ0 a20Law score cStar C26)
    (hint : Integrable (fun η₀ => ∑ a, a20Law a *
      AH.bareE P Qd n T t (fun w _ =>
        Real.exp (2 * pathSum (ReL rawSlot (fun _ => True) (lpred η₀ a)) (wordToList w) +
          2 * χ'' * score w η₀ a))) μ0) :
    ∫ η₀, (∑ a, a20Law a *
      AH.bareE P Qd n T t (fun w _ =>
        Real.exp (2 * pathSum (ReL rawSlot (fun _ => True) (lpred η₀ a)) (wordToList w) +
          2 * χ'' * score w η₀ a))) ∂μ0 ≤
      Real.sqrt (C26 * (2 * (n : ℝ) + 2) ^ C26 * Real.exp (C26 * T)) := by
  exact b29_from_b27_proof hd P Qd n T μ0 a20Law ha0 ha1 score hE0 lpred hC26 hconst hB28 hB26 hint

/-- FIX-6′ `(B21)` marker interface feeding `OptModel` into root `PlacementSys.b21` (`proof/placement.md:36`). -/
theorem b21_fix6_iface {d : ℕ} (M : OptModel d) {η α : ℝ}
    (hM : M.B21Hyps η α) (X : Finset M.Site) (Del : Finset M.Item)
    (hDel : ∀ C ∈ Del, (M.sys.supp C ∩ X).Nonempty) :
    ‖M.Zopt α Del‖ ≤
      Real.exp ((∑ C, MvPolynomial.eval 0 (M.aPol C)).re +
        (b20C η + 1) * M.sys.Qsum η M.wEnv Finset.univ +
        η * X.card + (1 + (M.Ddeg : ℝ)) * α ^ 2 * ∑ i, M.markScale i ^ 2) := by
  exact b21_fix6_iface_proof M hM X Del hDel

/-! ## Cluster C: `(B27)` optional load estimates -/

/-- Directional cyclic optional loads are bounded by `ξ₁ ℰ` for small activity `ρ` (`proof/combination.md:40`). -/
theorem b27_cyclic {ρ₀ C0 ξ₁ : ℝ} (hρ₀ : 0 < ρ₀) (hC0 : 0 ≤ C0) (hξ₁ : 0 < ξ₁) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ ρ₀ ∧
      ∀ {Site Shp : Type*} [Fintype Site] [Fintype Shp]
        (kσ : Shp → ℕ) (hk : ∀ σ, 1 ≤ kσ σ)
        (qCyc : Site → ℝ) (hq0 : ∀ i, 0 ≤ qCyc i)
        (qσ : Shp → Site → ℝ) (hqσ : ∀ σ i, 0 ≤ qσ σ i)
        (Bσ : Shp → ℝ) (hB0 : ∀ σ, 0 ≤ Bσ σ) (Z E : ℝ),
        0 ≤ Z → Z ≤ E →
        (∀ i, qCyc i ≤ ∑ σ, ρ ^ kσ σ * qσ σ i) →
        (∀ σ, ∑ i, qσ σ i ^ 2 ≤ Bσ σ ^ 2 * Z) →
        (∑ σ, ρ₀ ^ kσ σ * Bσ σ ≤ C0) →
        ∑ i, qCyc i ^ 2 ≤ ξ₁ * E := by
  exact b27_cyclic_proof hρ₀ hC0 hξ₁

/-- Unhit directional forecast loads are bounded by `ξ₂ ℰ` for small activity `ρ` (`proof/combination.md:44`). -/
theorem b27_scalar {ρ₀ C0 CU ξ₂ : ℝ} (hρ₀ : 0 < ρ₀) (hC0 : 0 ≤ C0) (hCU : 0 ≤ CU) (hξ₂ : 0 < ξ₂) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ ρ₀ ∧
      ∀ {Site Shp : Type*} [Fintype Site] [Fintype Shp]
        (kσ : Shp → ℕ) (hk : ∀ σ, 1 ≤ kσ σ)
        (qScal : Site → ℝ) (hq0 : ∀ i, 0 ≤ qScal i)
        (uσ : Shp → Site → ℝ) (huσ : ∀ σ i, 0 ≤ uσ σ i)
        (Bσ : Shp → ℝ) (hB0 : ∀ σ, 0 ≤ Bσ σ) (E : ℝ),
        0 ≤ E →
        (∀ i, qScal i ≤ ∑ σ, ρ ^ kσ σ * uσ σ i) →
        (∀ σ, ∑ i, uσ σ i ^ 2 ≤ Bσ σ ^ 2 * (CU * E)) →
        (∑ σ, ρ₀ ^ kσ σ * Bσ σ ≤ C0) →
        ∑ i, qScal i ^ 2 ≤ ξ₂ * E := by
  exact b27_scalar_proof hρ₀ hC0 hCU hξ₂

/-- Enlarged-support, finite `(B22)`, and `(Z10)` loads satisfy `Σ q_i^2 ≤ ξ₃ ℰ` via `(B24)` (`proof/combination.md:48`). -/
theorem b27_b22_z10_enl {η ρ₀ C0 ξ₃ : ℝ} (hη : 0 < η) (hρ₀ : 0 < ρ₀) (hC0 : 0 ≤ C0)
    (hξ₃ : 0 < ξ₃) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ ρ₀ ∧
      ∀ {ι : Type*} [Fintype ι] (supp P : ι → Finset ℤ) (rad : ι → ℤ → ℝ) (v : ι → ℝ)
        (hv : ∀ C, 0 ≤ v C)
        (hcover : ∀ C, ∀ i ∈ supp C, ∃ j ∈ P C, |((i - j : ℤ) : ℝ)| ≤ rad C j)
        (p : ℤ → ℝ) (E : ℝ), 0 ≤ E →
        (∀ j, ∑ C, (if j ∈ P C then v C * Real.exp (η * rad C j) else 0) ≤ ρ * p j) →
        (∑ j ∈ Finset.univ.biUnion P, p j ^ 2 ≤ C0 * E) →
        ∀ T : Finset ℤ, ∑ i ∈ T, (∑ C, if i ∈ supp C then v C else 0) ^ 2 ≤ ξ₃ * E := by
  exact b27_b22_z10_enl_proof hη hρ₀ hC0 hξ₃

/-- Combining cyclic, scalar, and modified optional loads into `(B27)` (`proof/combination.md:56`). -/
theorem b27_total {Site : Type*} [Fintype Site] (q qCyc qScal qMod : Site → ℝ)
    (hq0 : ∀ i, 0 ≤ q i) (hsplit : ∀ i, q i ≤ qCyc i + qScal i + qMod i)
    {ξ₁ ξ₂ ξ₃ E : ℝ}
    (hCyc : ∑ i, qCyc i ^ 2 ≤ ξ₁ * E) (hScal : ∑ i, qScal i ^ 2 ≤ ξ₂ * E)
    (hMod : ∑ i, qMod i ^ 2 ≤ ξ₃ * E) :
    ∑ i, q i ^ 2 ≤ 3 * (ξ₁ + ξ₂ + ξ₃) * E := by
  exact b27_total_proof q qCyc qScal qMod hq0 hsplit hCyc hScal hMod

/-! ## Cluster D: §2.1 linear-sum reduction and `(B30)` -/

/-- Paired `(B22)` sign alternatives cancel in the linear sum, leaving isolated stops (`proof/combination.md:62`). -/
theorem lin_b22_cancel {𝒞 : Type*} [DecidableEq 𝒞] (Its Iso : Finset 𝒞) (hIso : Iso ⊆ Its)
    (a0 : 𝒞 → ℂ) (flip : 𝒞 → 𝒞)
    (hmem : ∀ C ∈ Its \ Iso, flip C ∈ Its \ Iso)
    (hinv : ∀ C ∈ Its \ Iso, flip (flip C) = C)
    (hne : ∀ C ∈ Its \ Iso, flip C ≠ C)
    (hneg : ∀ C ∈ Its \ Iso, a0 (flip C) = -a0 C) :
    B22CancelIface Its Iso a0 := by
  exact lin_b22_cancel_proof Its Iso hIso a0 flip hmem hinv hne hneg

/-- Absolute-value removals of cyclic changes, terminal errors, and changed preceding links (`proof/combination.md:65`). -/
theorem lin_rem_abs {𝒞 J : Type*} [DecidableEq 𝒞] [Fintype J] (Iso : Finset 𝒞) (a0 : 𝒞 → ℂ)
    (linSum remCyc remTerm remLink : ℂ)
    (hdecomp : ∑ C ∈ Iso, a0 C = linSum + remCyc + remTerm + remLink)
    (cLink W : J → ℝ) {ξL E Z : ℝ} (hξ : 0 ≤ ξL) (hE : 0 ≤ E) (hZE : Z ≤ E) (nReq : ℕ)
    (hCyc : ‖remCyc‖ ≤ ξL * (Z + (nReq : ℝ)))
    (hTerm : ‖remTerm‖ ≤ ξL * (E + (nReq : ℝ)))
    (hLink : ‖remLink‖ ≤ ∑ j, |cLink j| * |W j|)
    (hCL : ∑ j, cLink j ^ 2 ≤ ξL ^ 2 * E)
    (hW : ∑ j, W j ^ 2 ≤ E) :
    (∑ C ∈ Iso, a0 C).re ≤ linSum.re + 3 * ξL * (E + (nReq : ℝ)) := by
  exact lin_rem_abs_proof Iso a0 linSum remCyc remTerm remLink hdecomp cLink W hξ hE hZE nReq hCyc hTerm hLink hCL hW

/-- `(B30)` optional sum bound with constants ordered `χ → η → α → (ξ, ξL)` (`proof/combination.md:97`). -/
theorem b30_opt {d : ℕ} (g Ddeg : ℕ) (Cpi Cmk : ℝ) (hCpi : 0 ≤ Cpi) (hCmk : 0 ≤ Cmk)
    {χ : ℝ} (hχ : 0 < χ) :
    ∃ (η α ξ ξL : ℝ), 0 < η ∧ 0 < α ∧ 0 < ξ ∧ 0 < ξL ∧
      ∀ (M : OptModel d), M.Ddeg ≤ Ddeg → M.B21Hyps η α →
        ∀ (X : Finset M.Site) (Del : Finset M.Item)
          (linRe E : ℝ) (nReq enlSum : ℕ),
          0 ≤ E →
          (∀ C ∈ Del, (M.sys.supp C ∩ X).Nonempty) →
          ((X.card : ℝ) ≤ ((g + 1 : ℕ) : ℝ) * (Cpi * E) + (enlSum : ℝ)) →
          M.sys.Qsum η M.wEnv Finset.univ ≤ ξ * E →
          (∑ C, MvPolynomial.eval 0 (M.aPol C)).re ≤ linRe + 3 * ξL * (E + (nReq : ℝ)) →
          (∑ i, M.markScale i ^ 2) ≤ Cmk * E →
          ‖M.Zopt α Del‖ ≤
            Real.exp (linRe + χ * (E + (nReq : ℝ)) + η * (enlSum : ℝ)) := by
  exact b30_opt_proof (d := d) g Ddeg Cpi Cmk hCpi hCmk hχ

/-! ## Cluster E: Priority square `P-4'`, required choices `(M2)`, obstacle decorations, `(B25)(ii)` -/

/-- `P-4'`: `(M4)` priority square and `(B30)` reduce a fixed decoration to the two-copy total (`proof/combination.md:102`). -/
theorem p4_m4_to_twocopy {d m t : ℕ} (hd : 2 ≤ d) (Qd : AH.Quadrature d m) (w : Word d t)
    (M : DecModel d m t) (hcopy : M.reqSys.A.CopyEdge) {linRe χ E : ℝ}
    (hP4 : M.P4Hyps Qd w linRe χ E) :
    ∑ ρ : Fin t → Fin m, AH.postW Qd w ρ * ‖M.Zdec ρ‖ ^ 2 ≤
      2 * Real.exp (2 * linRe + 2 * χ * E) * M.reqSys.tieData.total ∅ := by
  exact p4_m4_to_twocopy_proof hd Qd w M hcopy hP4

/-- v2: two-copy required total `≤ exp(2 χ' ℰ + 4 b60)` via `(M2)` with SC-TIES's budget `b60` (`proof/combination.md:105`; `SCTiesDefs.lean:448`). -/
theorem req_m2_bound {Name Row Wrd SetId Comp : Type*} [Fintype Name] [DecidableEq Name]
    [DecidableEq Row] [Fintype Comp] [DecidableEq Comp]
    (S : Probe2A2.CompSys Name Row Wrd SetId Comp) {χ' E b60 : ℝ}
    (hTies : TiesPerTypeIface S (χ' / 2) E b60) :
    S.tieData.total ∅ ≤ Real.exp (2 * χ' * E + 4 * b60) := by
  exact req_m2_bound_proof S hTies

/-- Obstacle decoration weights sum to `≤ Cdec exp(ε Z)` via `SC-WORDS` `(W9)` and `(W3)` (`proof/combination.md:110`). -/
theorem obs_decor_w9_bound (hW9 : W9WitnessIface) {ε Cpi B0 : ℝ} (hε : 0 < ε) (hCpi : 0 ≤ Cpi)
    (hB0 : 1 ≤ B0) (cW : ℕ) :
    ∃ (ρ Cdec : ℝ), 0 < ρ ∧ 1 ≤ Cdec ∧
      ∀ (g : ℕ) (Pi : Finset ℕ) (Z : ℝ), 0 ≤ Z → (Pi.card : ℝ) ≤ Cpi * Z →
        ∀ {Dec : Type*} [Fintype Dec] (kD rD : Dec → ℕ) (wtD : Dec → ℝ),
          (∀ D, 0 ≤ wtD D) →
          (∀ D, rD D ≤ cW * (1 + kD D)) →
          (∀ k r, ∑ D ∈ Finset.univ.filter (fun D => kD D = k ∧ rD D = r), wtD D ≤
            B0 ^ (1 + k) * ρ ^ k * ((SC.Words.witnessLists g Pi r).ncard : ℝ)) →
          ∑ D : Dec, wtD D ≤ Cdec * Real.exp (ε * Z) := by
  exact obs_decor_w9_bound_proof hW9 hε hCpi hB0 cW

/-- Triangle inequality in conditional `L²(postW)` sums obstacle decorations outside the norm (`proof/combination.md:110`). -/
theorem obs_decor_sum {d m t : ℕ} (hd : 2 ≤ d) (Qd : AH.Quadrature d m) (w : Word d t)
    {Dec : Type*} [Fintype Dec] (Zdec : Dec → (Fin t → Fin m) → ℂ)
    (Ztot : (Fin t → Fin m) → ℂ) (hsum : ∀ ρ, Ztot ρ = ∑ D : Dec, Zdec D ρ)
    (wtD : Dec → ℝ) (hwt0 : ∀ D, 0 ≤ wtD D)
    {linRe χ χ' ε Cdec E Z : ℝ} (hCdec : 0 ≤ Cdec) (hε : 0 ≤ ε) (hZE : Z ≤ E)
    (hD : ∀ D, ∑ ρ : Fin t → Fin m, AH.postW Qd w ρ * ‖Zdec D ρ‖ ^ 2 ≤
      2 * wtD D ^ 2 * Real.exp (2 * linRe + 2 * (χ + χ') * E))
    (hW9 : ∑ D : Dec, wtD D ≤ Cdec * Real.exp (ε * Z)) :
    ∑ ρ : Fin t → Fin m, AH.postW Qd w ρ * ‖Ztot ρ‖ ^ 2 ≤
      (Real.sqrt 2 * Cdec) ^ 2 * Real.exp (2 * linRe + 2 * (χ + χ' + ε) * E) := by
  exact obs_decor_sum_proof hd Qd w Zdec Ztot hsum wtD hwt0 hCdec hε hZE hD hW9

/-- `(Z12)` integration, Jensen over hidden data and priorities, and `(B29)` give `(B25)(ii)` (`proof/combination.md:113`). -/
theorem z12_and_jensen_live {V : Type} [Fintype V] [DecidableEq V] {d m : ℕ}
    (hd : 2 ≤ d) (P : DirectedProblem V d) (Qd : AH.Quadrature d m)
    (Dp : V → ℝ) (hDp : ∀ v, 0 ≤ Dp v ∧ Dp v ≤ 1)
    (rb bexp n t : ℕ) (T : ℝ)
    (Φ : PhiB25Data P Qd Dp rb bexp n t T)
    (u : Fin 3 → ℂ) (z v : ℂ)
    {Ccond C26 χ'' : ℝ} (hCcond : 0 ≤ Ccond) (hC26 : 1 ≤ C26)
    (hCond : ∀ w η₀ a, (P.bareRun w).isSome = true → AH.maskBare P n T w ≠ 0 →
      ∑ ρ : Fin t → Fin m, AH.postW Qd w ρ * ‖Φ.Zdirect w ρ η₀ a u z v‖ ^ 2 ≤
        Ccond ^ 2 * Real.exp (2 * pathSum (ReL rawSlot (fun _ => True)
          (Φ.lpred η₀ a u z v)) (wordToList w) + 2 * χ'' * Φ.score w η₀ a))
    (hB29 : ∫ η₀, (∑ a, Φ.a20Law a *
      AH.bareE P Qd n T t (fun w _ =>
        Real.exp (2 * pathSum (ReL rawSlot (fun _ => True)
          (Φ.lpred η₀ a u z v)) (wordToList w) + 2 * χ'' * Φ.score w η₀ a))) ∂Φ.μ0 ≤
      Real.sqrt (C26 * (2 * (n : ℝ) + 2) ^ C26 * Real.exp (C26 * T))) :
    let CB := max (4 / 3 * Ccond * C26) (max 1 C26)
    ∑ w : Word d t, AH.liveMass (P.toTree hd) w *
        ‖∑ ρ : Fin t → Fin m, (AH.postW Qd w ρ : ℂ) * Φ.Phi w ρ u z v‖ ^ 2 ≤
      (CB * (2 * (n : ℝ) + 2) ^ CB * Real.exp (CB * T)) ^ 2 := by
  exact z12_and_jensen_live_proof hd P Qd Dp hDp rb bexp n t T Φ u z v hCcond hC26 hCond hB29

end CritFPTAS.SCB25

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCB25

open Finset Real MeasureTheory
open CritFPTAS.SC.Phi
open CritFPTAS.SCCube
open CritFPTAS.SCProb (pathSum)

/-! ## Target 1: `SC-B25.LEMMA-S` (`proof/words.md:15`) -/

/-- **Target `SC-B25.LEMMA-S`**: on a bare-simple path, every non-clean interior span `[s, e]`
contains a permanent site (`proof/words.md:15`). -/
theorem target_lemmaS {V : Type} [Fintype V] [DecidableEq V] {d t : ℕ}
    (P : DirectedProblem V d) (w : Word d t) (hw : (P.bareRun w).isSome = true)
    (s e : ℕ) (hs : 1 ≤ s) (hse : s ≤ e) (he : e + 1 ≤ t)
    (hc : ¬ cleanBare P w s e) :
    ∃ i ∈ permBare P w, s ≤ i ∧ i ≤ e :=
  lemmaS_d6 P w (bare_path_props P w hw) s e hs hse he hc

/-! ## Target 2: `SC-B25.PI-COUNT` (`proof/words.md:15`, `proof/interpolation.md:91`; consumer `RD4`) -/

/-- Explicit multiplicative constant `C_π(d) = 1 + 2 (1 + (d+1) + (d+1)²)` for `PI-COUNT`. -/
def piCountC (d : ℕ) : ℕ := 1 + 2 * (1 + (d + 1) + (d + 1) * (d + 1))

/-- **Target `SC-B25.PI-COUNT`** (also exported to `RD4`): cardinality of the permanent set `Π`
in terms of missing slots, later ends, and the two-move bare-failure count `R^obs`. -/
theorem target_pi_count {V : Type} [Fintype V] [DecidableEq V] {d t : ℕ}
    (hd : 1 ≤ d) (P : DirectedProblem V d) (w : Word d t) (hw : (P.bareRun w).isSome = true) :
    (permBare P w).card ≤
      2 + (missBare P w).card + (1 + (d + 1) + (d + 1) * (d + 1)) * (laterEndsBare P w).card ∧
    (missBare P w).card ≤ Robs P w ∧
    (laterEndsBare P w).card ≤ 2 * Robs P w ∧
    (permBare P w).card ≤ 2 + piCountC d * Robs P w := by
  have h1 := pi_count_ident P w (bare_path_props P w hw)
  obtain ⟨h2, h3⟩ := pi_count_robs hd P w hw
  refine ⟨h1, h2, h3, ?_⟩
  set K := 1 + (d + 1) + (d + 1) * (d + 1)
  have hmul : K * (laterEndsBare P w).card ≤ K * (2 * Robs P w) := Nat.mul_le_mul_left K h3
  unfold piCountC
  calc (permBare P w).card ≤ 2 + (missBare P w).card + K * (laterEndsBare P w).card := h1
    _ ≤ 2 + Robs P w + K * (2 * Robs P w) := by omega
    _ = 2 + (1 + 2 * K) * Robs P w := by ring

/-! ## Target 3: `SC-B25.PREDX` (`proof/combination.md:94`; W3X §5.1) -/

/-- **Target `SC-B25.PREDX`**: on D6 v3 objects, (i) every invalid formal optional item meets
`Xobs`, (ii) every record disjoint from `obsOf K.g (permBare P w)` with span in `[1, t - 1]` is
clean, and (iii) `|Xobs| ≤ (g + 1)(2 + C_π R^obs) + Σ_{R ∈ O_*} |enl R|`. -/
theorem target_predX {V : Type} [Fintype V] [DecidableEq V] {d t : ℕ}
    (hd : 1 ≤ d) (P : DirectedProblem V d) (w : Word d t) (hw : (P.bareRun w).isSome = true)
    (K : PhiConst2) (hg : 1 ≤ K.g) (Gn : UnivGen d)
    (filt : IRec2 d → IRec2 d → Prop) (Ostar : Finset (IRec2 d))
    (hLoc : SpatialLoc K Gn t) (hOU : Ostar ⊆ univ2 K Gn t)
    (hOV : ValidR3 K id filt (permBare P w) Ostar) :
    PredXOpt K Gn t filt (permBare P w) Ostar ∧
    (∀ s e : ℕ, 1 ≤ s → s ≤ e → e + 1 ≤ t →
      Disjoint (padIv K.g s e) (obsOf K.g (permBare P w)) → cleanBare P w s e) ∧
    (Xobs K (permBare P w) Ostar).card ≤
      (K.g + 1) * (2 + piCountC d * Robs P w) + ∑ R ∈ Ostar, (enl K R).card := by
  refine ⟨predX_d6 K hg Gn t filt (permBare P w) Ostar hLoc hOU hOV, ?_, ?_⟩
  · intro s e hs hse he hdisj
    by_contra hnc
    obtain ⟨i, hiPi, hsi, hie⟩ := target_lemmaS P w hw s e hs hse he hnc
    have hiPad : i ∈ padIv K.g s e := by
      unfold padIv ell0
      rw [mem_Icc]
      omega
    have hiObs : i ∈ obsOf K.g (permBare P w) := mem_obsOf_self hg hiPi
    exact Finset.disjoint_left.mp hdisj hiPad hiObs
  · have hX := card_Xobs_le K (permBare P w) Ostar
    have hPi := (target_pi_count hd P w hw).2.2.2
    have hmul : (K.g + 1) * (permBare P w).card ≤ (K.g + 1) * (2 + piCountC d * Robs P w) :=
      Nat.mul_le_mul_left (K.g + 1) hPi
    omega

/-! ## Target 4: `(B29)` at `p = 2` (`proof/combination.md:82–89`) -/

/-- **Target `(B29)` at `p = 2`**: given `(B27)` on atomic all-slot envelopes, predictable `lpred`
matching the remaining slot coefficients, and integrated `(B26)` under `8 d^2 ξ + 4 χ'' ≤ c*`,
the integrated `(B29)` exponential moment is bounded by `√(C₂₆ (2n+2)^{C₂₆} e^{C₂₆ T})`. -/
theorem target_b29 {V : Type} [Fintype V] [DecidableEq V] {d m t : ℕ}
    (hd : 2 ≤ d) (P : DirectedProblem V d) (Qd : AH.Quadrature d m) (n : ℕ) (T : ℝ)
    {Hid0 A20 𝒞 𝒯 : Type} [MeasurableSpace Hid0] (μ0 : Measure Hid0) [IsProbabilityMeasure μ0]
    [Fintype A20] [DecidableEq 𝒞] (a20Law : A20 → ℝ) (ha0 : ∀ a, 0 ≤ a20Law a)
    (ha1 : ∑ a, a20Law a = 1)
    (score : Word d t → Hid0 → A20 → ℝ) (hE0 : ∀ w η₀ a, 0 ≤ score w η₀ a)
    (lpred : Hid0 → A20 → List (Letter d) → Fin d → ℂ)
    (Its Rem : Word d t → Hid0 → A20 → Finset 𝒞)
    (S : Word d t → Hid0 → A20 → 𝒞 → Finset ℕ)
    (venv : Word d t → Hid0 → A20 → 𝒞 → ℝ)
    (last : Word d t → Hid0 → A20 → 𝒞 → ℕ)
    (Tm Trem : Word d t → Hid0 → A20 → 𝒞 → Finset 𝒯)
    (τv : Word d t → Hid0 → A20 → 𝒯 → Fin d → ℂ)
    (Sites : Word d t → Hid0 → A20 → Finset ℕ)
    (hRem : ∀ w η₀ a, Rem w η₀ a ⊆ Its w η₀ a)
    (hv : ∀ w η₀ a, ∀ C ∈ Its w η₀ a, 0 ≤ venv w η₀ a C)
    (hlast : ∀ w η₀ a, ∀ C ∈ Rem w η₀ a, last w η₀ a C ∈ S w η₀ a C)
    (hsub : ∀ w η₀ a C, Trem w η₀ a C ⊆ Tm w η₀ a C)
    (henv : ∀ w η₀ a, ∀ C ∈ Rem w η₀ a, ∑ x : Fin d, ∑ τ ∈ Tm w η₀ a C, ‖τv w η₀ a τ x‖ ≤ venv w η₀ a C)
    (hS : ∀ w η₀ a, ∀ C ∈ Its w η₀ a, S w η₀ a C ⊆ Sites w η₀ a)
    (hident : ∀ w η₀ a, (P.bareRun w).isSome = true → AH.maskBare P n T w ≠ 0 →
      ∀ j < t, ∀ x, lpred η₀ a ((wordToList w).take j) x =
        lcoef (Rem w η₀ a) (last w η₀ a) (fun C x => ∑ τ ∈ Trem w η₀ a C, τv w η₀ a τ x) j x)
    {cStar C26 ξ χ'' : ℝ} (hC26 : 0 ≤ C26) (hconst : 8 * ((d : ℝ) ^ 2 * ξ) + 4 * χ'' ≤ cStar)
    (hB27 : ∀ w η₀ a, (P.bareRun w).isSome = true → AH.maskBare P n T w ≠ 0 →
      ∑ i ∈ Sites w η₀ a, load (Its w η₀ a) (S w η₀ a) (venv w η₀ a) i ^ 2 ≤ ξ * score w η₀ a)
    (hB26 : B26IntIface P Qd n T μ0 a20Law score cStar C26)
    (hint : Integrable (fun η₀ => ∑ a, a20Law a *
      AH.bareE P Qd n T t (fun w _ =>
        Real.exp (2 * pathSum (ReL rawSlot (fun _ => True) (lpred η₀ a)) (wordToList w) +
          2 * χ'' * score w η₀ a))) μ0) :
    ∫ η₀, (∑ a, a20Law a *
      AH.bareE P Qd n T t (fun w _ =>
        Real.exp (2 * pathSum (ReL rawSlot (fun _ => True) (lpred η₀ a)) (wordToList w) +
          2 * χ'' * score w η₀ a))) ∂μ0 ≤
      Real.sqrt (C26 * (2 * (n : ℝ) + 2) ^ C26 * Real.exp (C26 * T)) := by
  refine b29_from_b27 hd P Qd n T μ0 a20Law ha0 ha1 score hE0 lpred hC26 hconst ?_ hB26 hint
  intro η₀ a w hbare hmask
  rw [pathSum_eq_sum_take (fun u => Bj (fun _ => True) (lpred η₀ a) u ^ 2) (wordToList w),
    wordToList_length]
  have heq : ∀ j ∈ range t,
      Bj (fun _ => True) (lpred η₀ a) ((wordToList w).take j) ^ 2 =
        Bjs d (Rem w η₀ a) (last w η₀ a)
          (fun C x => ∑ τ ∈ Trem w η₀ a C, τv w η₀ a τ x) j ^ 2 := by
    intro j hj
    unfold Bj Bjs frozen
    simp only [if_true]
    congr 2
    exact sum_congr rfl fun x _ => by rw [hident w η₀ a hbare hmask j (mem_range.mp hj) x]
  rw [sum_congr rfl heq, mul_assoc]
  exact b28_of_b27_atomic d (Its w η₀ a) (Rem w η₀ a) (hRem w η₀ a) (S w η₀ a) (venv w η₀ a)
    (hv w η₀ a) (last w η₀ a) (hlast w η₀ a) (Tm w η₀ a) (Trem w η₀ a) (hsub w η₀ a)
    (τv w η₀ a) (henv w η₀ a) (Sites w η₀ a) (hS w η₀ a) (hB27 w η₀ a hbare hmask) (range t)

/-! ## Target 5: `(B30)` optional sum bound (`proof/combination.md:94–101`) -/

/-- **Target `(B30)`**: constants chosen in PARAMS row 60 order (`χ → η → α → ξ, ξL`), assembling
the optional sum bound from `(B27)`, `(B22)` cancellation, §2.1 removals, and `(B30)`/`(B21)`. -/
theorem target_b30 {d : ℕ} (g Ddeg : ℕ) (Cpi Cmk : ℝ) (hCpi : 0 ≤ Cpi) (hCmk : 0 ≤ Cmk)
    {χ : ℝ} (hχ : 0 < χ) :
    ∃ (η α ξ ξL : ℝ), 0 < η ∧ 0 < α ∧ 0 < ξ ∧ 0 < ξL ∧
      ∀ (M : OptModel d) {J : Type*} [Fintype J]
        (X : Finset M.Site) (Del Iso : Finset M.Item) (flip : M.Item → M.Item)
        (linSum remCyc remTerm remLink : ℂ) (cLink W : J → ℝ)
        (E Z : ℝ) (nReq enlSum : ℕ),
        M.Ddeg ≤ Ddeg → M.B21Hyps η α → 0 ≤ E → Z ≤ E →
        (∀ C ∈ Del, (M.sys.supp C ∩ X).Nonempty) →
        ((X.card : ℝ) ≤ ((g + 1 : ℕ) : ℝ) * (Cpi * E) + (enlSum : ℝ)) →
        (∀ i, 0 ≤ M.sys.load η M.wEnv Finset.univ i) →
        (∀ i, M.sys.load η M.wEnv Finset.univ i ≤ M.qCyc i + M.qScal i + M.qMod i) →
        (∑ i, M.qCyc i ^ 2 ≤ (ξ / 9) * E) →
        (∑ i, M.qScal i ^ 2 ≤ (ξ / 9) * E) →
        (∑ i, M.qMod i ^ 2 ≤ (ξ / 9) * E) →
        Iso ⊆ Finset.univ →
        (∀ C ∈ Finset.univ \ Iso, flip C ∈ Finset.univ \ Iso) →
        (∀ C ∈ Finset.univ \ Iso, flip (flip C) = C) →
        (∀ C ∈ Finset.univ \ Iso, flip C ≠ C) →
        (∀ C ∈ Finset.univ \ Iso, MvPolynomial.eval 0 (M.aPol (flip C)) =
          -MvPolynomial.eval 0 (M.aPol C)) →
        (∑ C ∈ Iso, MvPolynomial.eval 0 (M.aPol C) = linSum + remCyc + remTerm + remLink) →
        ‖remCyc‖ ≤ ξL * (Z + (nReq : ℝ)) →
        ‖remTerm‖ ≤ ξL * (E + (nReq : ℝ)) →
        ‖remLink‖ ≤ ∑ j, |cLink j| * |W j| →
        (∑ j, cLink j ^ 2 ≤ ξL ^ 2 * E) →
        (∑ j, W j ^ 2 ≤ E) →
        (∑ i, M.markScale i ^ 2 ≤ Cmk * E) →
        ‖M.Zopt α Del‖ ≤ Real.exp (linSum.re + χ * (E + (nReq : ℝ)) + η * (enlSum : ℝ)) := by
  obtain ⟨η, α, ξ, ξL, hη, hα, hξ, hξL, hB30⟩ := b30_opt (d := d) g Ddeg Cpi Cmk hCpi hCmk hχ
  refine ⟨η, α, ξ, ξL, hη, hα, hξ, hξL, ?_⟩
  intro M J _ X Del Iso flip linSum remCyc remTerm remLink cLink W E Z nReq enlSum
    hD hB21 hE hZE hDel hX hq0 hsplit hCyc hScal hMod hIso hmem hinv hne hneg hdecomp
    hRC hRT hRL hCL hW hmk
  have hQ : M.sys.Qsum η M.wEnv Finset.univ ≤ ξ * E := by
    unfold PlacementSys.Qsum
    have htot := b27_total (M.sys.load η M.wEnv Finset.univ) M.qCyc M.qScal M.qMod
      hq0 hsplit hCyc hScal hMod
    have heq : 3 * (ξ / 9 + ξ / 9 + ξ / 9) * E = ξ * E := by ring
    linarith
  have hcan := lin_b22_cancel Finset.univ Iso hIso (fun C => MvPolynomial.eval 0 (M.aPol C))
    flip hmem hinv hne hneg
  have hlin : (∑ C, MvPolynomial.eval 0 (M.aPol C)).re ≤ linSum.re + 3 * ξL * (E + (nReq : ℝ)) := by
    rw [hcan.2]
    exact lin_rem_abs Iso (fun C => MvPolynomial.eval 0 (M.aPol C)) linSum remCyc remTerm remLink
      hdecomp cLink W hξL.le hE hZE nReq hRC hRT hRL hCL hW
  exact hB30 M hD hB21 X Del linSum.re E nReq enlSum hE hDel hX hQ hlin hmk

/-! ## Target 6: `(B25)(ii)` / `K-BD` (`proof/combination.md:14–17`; consumer `RDHyps2.kbd`) -/

/-- **Instance-level structural package for `(B25)(ii)`** at one point `(u, z, v)` of the complex
domain: connects `Φ.Zdirect` to its finite obstacle-decoration decomposition `Dec`, each decoration
carrying its `DecModel` (`P-4'` + two-copy required `CompSys`), its `W9` degree/span stratification,
and the `(B27)` load bound feeding `(B28)`/`(B29)` at rate `ξ`. -/
structure B25PointHyps {V : Type} [Fintype V] [DecidableEq V] {d m : ℕ}
    (P : DirectedProblem V d) (Qd : AH.Quadrature d m) (Dp : V → ℝ) (rb bexp n t : ℕ) (T : ℝ)
    (Φ : PhiB25Data P Qd Dp rb bexp n t T) (u : Fin 3 → ℂ) (z v : ℂ)
    (g cW : ℕ) (Cpi B0 ρ χ χ' ξ : ℝ) : Prop where
  /-- `(B28)` quadratic variation bound along bare-simple masked paths at rate `d^2 ξ`. -/
  b28_at : ∀ η₀ a (w : Word d t), (P.bareRun w).isSome = true → AH.maskBare P n T w ≠ 0 →
    pathSum (fun u' _ => Bj (fun _ => True) (Φ.lpred η₀ a u z v) u' ^ 2) (wordToList w) ≤
      (d : ℝ) ^ 2 * ξ * Φ.score w η₀ a
  /-- For every bare-simple masked `(w, η₀, a)`, `Zdirect` decomposes over obstacle decorations
  satisfying `P-4'`, `(M2)` in SC-TIES's v2 shape at `χ' / 2` with budget `b60 ≤ (χ'/8) ℰ`, and
  the `W9` weight stratification (v2, `SCB25-design.md` §9). -/
  decor_at : ∀ (w : Word d t) (η₀ : Φ.Hid0) (a : Φ.A20),
    (P.bareRun w).isSome = true → AH.maskBare P n T w ≠ 0 →
    ∃ (Z : ℝ) (Dec : Type) (_ : Fintype Dec) (MD : Dec → DecModel d m t)
      (wtD : Dec → ℝ) (kD rD : Dec → ℕ) (b60D : Dec → ℝ),
      0 ≤ Z ∧ Z ≤ Φ.score w η₀ a ∧
      ((permBare P w).card : ℝ) ≤ Cpi * Z ∧
      (∀ D, 0 ≤ wtD D) ∧
      (∀ ρ, Φ.Zdirect w ρ η₀ a u z v = ∑ D : Dec, (wtD D : ℂ) * (MD D).Zdec ρ) ∧
      (∀ D, (MD D).reqSys.A.CopyEdge) ∧
      (∀ D, (MD D).P4Hyps Qd w
        (pathSum (ReL rawSlot (fun _ => True) (Φ.lpred η₀ a u z v)) (wordToList w))
        χ (Φ.score w η₀ a)) ∧
      (∀ D, TiesPerTypeIface (MD D).reqSys (χ' / 2) (Φ.score w η₀ a) (b60D D) ∧
        b60D D ≤ χ' / 8 * Φ.score w η₀ a) ∧
      (∀ D, rD D ≤ cW * (1 + kD D)) ∧
      (∀ k r, ∑ D ∈ Finset.univ.filter (fun D => kD D = k ∧ rD D = r), wtD D ≤
        B0 ^ (1 + k) * ρ ^ k * ((SC.Words.witnessLists g (permBare P w) r).ncard : ℝ))

/-- **Target `(B25)(ii)` / `K-BD`** (`proof/combination.md:14–17`; matches `AHRDv2Model.RDHyps2.kbd`
verbatim): constants quantified FIRST before all graph, quadrature, horizon, mask, and complex
domain inputs (P16; PARAMS-SC rows 60–61: `c*` → `χ'' = χ + χ' + ε` with `4 χ'' < c*` → `ξ` with
`8 d² ξ + 4 χ'' ≤ c*` → `ρ`, `C_B`). -/
theorem target_b25_kbd {d : ℕ} (hd : 2 ≤ d) (hW9 : W9WitnessIface)
    (g cW : ℕ) {cStar C26 Cpi B0 : ℝ}
    (hcStar : 0 < cStar) (hC26 : 1 ≤ C26) (hCpi : 0 ≤ Cpi) (hB0 : 1 ≤ B0) :
    ∃ (CB χ χ' ε ξ ρ : ℝ),
      1 ≤ CB ∧ 0 < χ ∧ 0 < χ' ∧ χ' ≤ 1 / 2 ∧ 0 < ε ∧ 0 < ξ ∧ 0 < ρ ∧
      8 * ((d : ℝ) ^ 2 * ξ) + 4 * (χ + χ' + ε) ≤ cStar ∧
      ∀ {V : Type} [Fintype V] [DecidableEq V] {m : ℕ}
        (P : DirectedProblem V d) (Qd : AH.Quadrature d m)
        (Dp : V → ℝ) (hDp : ∀ v, 0 ≤ Dp v ∧ Dp v ≤ 1)
        (rb bexp n t : ℕ) (T : ℝ)
        (Φ : PhiB25Data P Qd Dp rb bexp n t T)
        (hB26 : B26IntIface P Qd n T Φ.μ0 Φ.a20Law Φ.score cStar C26)
        (ρu ν rv : ℝ),
        (∀ u : Fin 3 → ℂ, (∀ i, ‖u i‖ ≤ ρu) → ∀ z : ℂ, ‖z‖ ≤ Real.exp ν →
          ∀ v ∈ InterpLog.tube rv,
            B25PointHyps P Qd Dp rb bexp n t T Φ u z v g cW Cpi B0 ρ χ χ' ξ) →
        ∀ u : Fin 3 → ℂ, (∀ i, ‖u i‖ ≤ ρu) → ∀ z : ℂ, ‖z‖ ≤ Real.exp ν →
          ∀ v ∈ InterpLog.tube rv,
            ∑ w : Word d t, AH.liveMass (P.toTree hd) w *
                ‖∑ ρ' : Fin t → Fin m, (AH.postW Qd w ρ' : ℂ) * Φ.Phi w ρ' u z v‖ ^ 2 ≤
              (CB * (2 * (n : ℝ) + 2) ^ CB * Real.exp (CB * T)) ^ 2 := by
  -- PARAMS-SC row 60 order: fix `χ'' = χ + χ' + ε` with `4 χ'' ≤ cStar / 2` first, then `ξ`, then `ρ`
  set χ : ℝ := min (1 / 2) (cStar / 24) with hχdef
  set χ' : ℝ := min (1 / 2) (cStar / 24) with hχ'def
  set ε : ℝ := min (1 / 2) (cStar / 24) with hεdef
  have hχ : 0 < χ := lt_min (by norm_num) (by positivity)
  have hχ' : 0 < χ' := lt_min (by norm_num) (by positivity)
  have hχ'12 : χ' ≤ 1 / 2 := min_le_left _ _
  have hε : 0 < ε := lt_min (by norm_num) (by positivity)
  have h4χ'' : 4 * (χ + χ' + ε) ≤ cStar / 2 := by
    have h1 : χ ≤ cStar / 24 := min_le_right _ _
    have h2 : χ' ≤ cStar / 24 := min_le_right _ _
    have h3 : ε ≤ cStar / 24 := min_le_right _ _
    linarith
  have hd2 : (0 : ℝ) < (d : ℝ) ^ 2 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    positivity
  set ξ : ℝ := cStar / (16 * (d : ℝ) ^ 2) with hξdef
  have hξ : 0 < ξ := by positivity
  have hrate : 8 * ((d : ℝ) ^ 2 * ξ) + 4 * (χ + χ' + ε) ≤ cStar := by
    have hmul : 8 * ((d : ℝ) ^ 2 * ξ) = cStar / 2 := by
      rw [hξdef]; field_simp; ring
    linarith
  -- v2: the W9 rate is `3ε/4`, freeing `χ'/4` (= `ε/4`, since `χ' = ε`) for the `(M2)` budget `4 b60 ≤ χ'/2 ℰ`
  have hε34 : 0 < 3 * ε / 4 := by positivity
  obtain ⟨ρ, Cdec, hρ, hCdec, hobs⟩ := obs_decor_w9_bound hW9 hε34 hCpi hB0 cW
  set Ccond : ℝ := Real.sqrt 2 * Cdec with hCconddef
  have hCcond : 0 ≤ Ccond := mul_nonneg (Real.sqrt_nonneg _) (by linarith)
  set CB : ℝ := max (4 / 3 * Ccond * C26) (max 1 C26) with hCBdef
  have hCB1 : 1 ≤ CB := le_trans (le_max_left 1 C26) (le_max_right _ _)
  refine ⟨CB, χ, χ', ε, ξ, ρ, hCB1, hχ, hχ', hχ'12, hε, hξ, hρ, hrate, ?_⟩
  intro V _ _ m P Qd Dp hDp rb bexp n t T Φ hB26 ρu ν rv hPt u hu z hz v hv
  have hP := hPt u hu z hz v hv
  have hC26_0 : 0 ≤ C26 := by linarith
  have hE0 : ∀ w η₀ a, 0 ≤ Φ.score w η₀ a := fun w η₀ a => by linarith [Φ.score_ge_one w η₀ a]
  have hB29 := b29_from_b27 hd P Qd n T Φ.μ0 Φ.a20Law Φ.a20_nonneg Φ.a20_sum Φ.score hE0
    (fun η₀ a => Φ.lpred η₀ a u z v) hC26_0 hrate hP.b28_at hB26 (Φ.b29_int u z v (χ + χ' + ε))
  have hCond : ∀ w η₀ a, (P.bareRun w).isSome = true → AH.maskBare P n T w ≠ 0 →
      ∑ ρ' : Fin t → Fin m, AH.postW Qd w ρ' * ‖Φ.Zdirect w ρ' η₀ a u z v‖ ^ 2 ≤
        Ccond ^ 2 * Real.exp (2 * pathSum (ReL rawSlot (fun _ => True)
          (Φ.lpred η₀ a u z v)) (wordToList w) + 2 * (χ + χ' + ε) * Φ.score w η₀ a) := by
    intro w η₀ a hbare hmask
    obtain ⟨Z, Dec, hFDec, MD, wtD, kD, rD, b60D, hZ0, hZE, hPiZ, hwt0, hsumZ, hcopy, hP4, hTies,
      hrD, hstrat⟩ := hP.decor_at w η₀ a hbare hmask
    let : Fintype Dec := hFDec
    set linRe := pathSum (ReL rawSlot (fun _ => True) (Φ.lpred η₀ a u z v)) (wordToList w)
    have hχ'ε : χ' = ε := rfl
    have hD_bd : ∀ D : Dec,
        ∑ ρ' : Fin t → Fin m, AH.postW Qd w ρ' * ‖(wtD D : ℂ) * (MD D).Zdec ρ'‖ ^ 2 ≤
          2 * wtD D ^ 2 * Real.exp (2 * linRe + 2 * (χ + 5 * χ' / 4) * Φ.score w η₀ a) := by
      intro D
      have hp4 := p4_m4_to_twocopy hd Qd w (MD D) (hcopy D) (hP4 D)
      have hm2 := req_m2_bound (MD D).reqSys (hTies D).1
      have hb60 : 2 * χ' * Φ.score w η₀ a + 4 * b60D D ≤ 2 * (5 * χ' / 4) * Φ.score w η₀ a := by
        have := (hTies D).2; linarith
      have hm2' : (MD D).reqSys.tieData.total ∅ ≤ Real.exp (2 * (5 * χ' / 4) * Φ.score w η₀ a) :=
        hm2.trans (Real.exp_le_exp.2 hb60)
      have hpull : ∑ ρ' : Fin t → Fin m, AH.postW Qd w ρ' * ‖(wtD D : ℂ) * (MD D).Zdec ρ'‖ ^ 2 =
          wtD D ^ 2 * ∑ ρ' : Fin t → Fin m, AH.postW Qd w ρ' * ‖(MD D).Zdec ρ'‖ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ρ' _ => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hwt0 D), mul_pow]
        ring
      rw [hpull]
      calc wtD D ^ 2 * ∑ ρ' : Fin t → Fin m, AH.postW Qd w ρ' * ‖(MD D).Zdec ρ'‖ ^ 2
          ≤ wtD D ^ 2 * (2 * Real.exp (2 * linRe + 2 * χ * Φ.score w η₀ a) *
              (MD D).reqSys.tieData.total ∅) :=
            mul_le_mul_of_nonneg_left hp4 (sq_nonneg _)
        _ ≤ wtD D ^ 2 * (2 * Real.exp (2 * linRe + 2 * χ * Φ.score w η₀ a) *
              Real.exp (2 * (5 * χ' / 4) * Φ.score w η₀ a)) := by
            refine mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hm2' (mul_nonneg (by norm_num) (Real.exp_pos _).le))
              (sq_nonneg _)
        _ = 2 * wtD D ^ 2 * Real.exp (2 * linRe + 2 * (χ + 5 * χ' / 4) * Φ.score w η₀ a) := by
            rw [mul_assoc (2 : ℝ), ← Real.exp_add]
            have : 2 * linRe + 2 * χ * Φ.score w η₀ a + 2 * (5 * χ' / 4) * Φ.score w η₀ a =
                2 * linRe + 2 * (χ + 5 * χ' / 4) * Φ.score w η₀ a := by ring
            rw [this]; ring
    have hW9sum : ∑ D : Dec, wtD D ≤ Cdec * Real.exp (3 * ε / 4 * Z) :=
      hobs g (permBare P w) Z hZ0 hPiZ kD rD wtD hwt0 hrD hstrat
    have hsum := obs_decor_sum hd Qd w (fun D ρ' => (wtD D : ℂ) * (MD D).Zdec ρ')
      (fun ρ' => Φ.Zdirect w ρ' η₀ a u z v) hsumZ wtD hwt0 (by linarith) hε34.le hZE hD_bd hW9sum
    have hrate' : χ + 5 * χ' / 4 + 3 * ε / 4 = χ + χ' + ε := by rw [hχ'ε]; ring
    rwa [hrate'] at hsum
  exact z12_and_jensen_live hd P Qd Dp hDp rb bexp n t T Φ u z v hCcond hC26 hCond hB29

end CritFPTAS.SCB25

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCB25

open Finset Real MeasureTheory
open CritFPTAS.SC.Phi

/-- On a bare-live word the frozen `Robs` is SC-B26's `R^obs` plus the terminal flag (`interpolation.md:91`). -/
theorem robs_split {V : Type} [Fintype V] [DecidableEq V] {d t : ℕ}
    (P : DirectedProblem V d) (w : Word d t) (hw : (P.bareRun w).isSome = true) :
    (Robs P w : ℝ) = rObsB P t w + P.bareCloseInd 2 t w := by
  exact robs_split_proof P w hw

/-- Before the terminal, the frozen `bareVtx` is the root pivot `AH.pivAt` (`AHPivotData.lean:136`; `words.md:15`). -/
theorem bareVtx_eq_pivAt {V : Type} [Fintype V] [DecidableEq V] {d t : ℕ}
    (P : DirectedProblem V d) (w : Word d t) (s : ℕ) (hs : s < t) :
    bareVtx P w s = AH.pivAt P w ⟨s, hs⟩ := by
  exact bareVtx_eq_pivAt_proof P w s hs

/-- SUPERSEDED by SC-B26 v1 `b26IntIface_of_atoms` (weaker hypotheses); kept proved: per-atom shape gives `B26IntIface` (`combination.md:23–26`; `SCB26V1Defs.lean:83`). -/
theorem b26Int_of_scoreInt {V : Type} [Fintype V] [DecidableEq V] {d m t : ℕ}
    (P : DirectedProblem V d) (Qd : AH.Quadrature d m) (n : ℕ) (T : ℝ)
    {Hid0 A20 : Type} [MeasurableSpace Hid0] [Fintype A20]
    (μ0 : Measure Hid0) (a20Law : A20 → ℝ) (ha0 : ∀ a, 0 ≤ a20Law a) (ha1 : ∑ a, a20Law a = 1)
    (score : Word d t → Hid0 → A20 → ℝ) (cStar C26 : ℝ)
    (h : ∀ a,
      Integrable (fun η₀ => AH.bareE P Qd n T t (fun w _ => Real.exp (cStar * score w η₀ a))) μ0 ∧
      ∫ η₀, AH.bareE P Qd n T t (fun w _ => Real.exp (cStar * score w η₀ a)) ∂μ0 ≤
        C26 * (2 * (n : ℝ) + 2) ^ C26 * Real.exp (C26 * T)) :
    B26IntIface P Qd n T μ0 a20Law score cStar C26 := by
  exact b26Int_of_scoreInt_proof P Qd n T μ0 a20Law ha0 ha1 score cStar C26 h

/-- The right side of `(B25)(ii)` is monotone in `C_B ≥ 1` when `T ≥ 0` (`combination.md:16`). -/
theorem kbd_rhs_mono (n : ℕ) {T CB CB' : ℝ} (hT : 0 ≤ T) (hCB : 1 ≤ CB) (hle : CB ≤ CB') :
    (CB * (2 * (n : ℝ) + 2) ^ CB * Real.exp (CB * T)) ^ 2 ≤
      (CB' * (2 * (n : ℝ) + 2) ^ CB' * Real.exp (CB' * T)) ^ 2 := by
  exact kbd_rhs_mono_proof n hT hCB hle

end CritFPTAS.SCB25

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCB25

open Finset Real MeasureTheory
open CritFPTAS.SC.Phi

/-! ## Target X1: PI-COUNT against SC-B26's `R^obs` (`interpolation.md:91`; `words.md:15`) -/

/-- **Target X1**: `Robs ≤ R^obs + 1`, `|Π| ≤ (2 + C_π)(1 + R^obs)` and `|Π| ≤ (2 + C_π) Z` for `Z ≥ 1 + R^obs` (`interpolation.md:91`). -/
theorem target_pi_count_rObs {V : Type} [Fintype V] [DecidableEq V] {d t : ℕ}
    (hd : 1 ≤ d) (P : DirectedProblem V d) (w : Word d t) (hw : (P.bareRun w).isSome = true) :
    (Robs P w : ℝ) ≤ rObsB P t w + 1 ∧
    ((permBare P w).card : ℝ) ≤ ((2 + piCountC d : ℕ) : ℝ) * (1 + rObsB P t w) ∧
    ∀ Z : ℝ, 1 + rObsB P t w ≤ Z →
      ((permBare P w).card : ℝ) ≤ ((2 + piCountC d : ℕ) : ℝ) * Z := by
  have hsplit := robs_split P w hw
  have hind := (bareCloseInd_mem P 2 t w).2
  have hr0 := rObsB_nonneg P t w
  have h1 : (Robs P w : ℝ) ≤ rObsB P t w + 1 := by rw [hsplit]; linarith
  have hPi := (target_pi_count hd P w hw).2.2.2
  have hPiR : ((permBare P w).card : ℝ) ≤ 2 + (piCountC d : ℝ) * (Robs P w : ℝ) := by
    exact_mod_cast hPi
  have hC : (0 : ℝ) ≤ piCountC d := Nat.cast_nonneg _
  have hm := mul_le_mul_of_nonneg_left h1 hC
  have h2 : ((permBare P w).card : ℝ) ≤ ((2 + piCountC d : ℕ) : ℝ) * (1 + rObsB P t w) := by
    push_cast
    nlinarith
  refine ⟨h1, h2, fun Z hZ => h2.trans ?_⟩
  exact mul_le_mul_of_nonneg_left hZ (by positivity)

/-! ## Target X2: the D6 v3 path-vertex shift (`SCPhi2Vals.lean:248`; `words.md:15`) -/

/-- **Target X2**: D6 v3 `pathVtx (s+1) = bareVtx s`, `pathVtx 1 = pathVtx 0`, `¬ PathSimple` for `t ≥ 1` (`SCPhi2Vals.lean:248`). -/
theorem target_pathVtx_shift {V : Type} [Fintype V] [DecidableEq V] {d t : ℕ}
    (P : DirectedProblem V d) (w : Word d t) :
    (∀ s (hs : s < t), Vals2.pathVtx P w (s + 1) = bareVtx P w s) ∧
    (1 ≤ t → Vals2.pathVtx P w 1 = Vals2.pathVtx P w 0 ∧ ¬ Vals2.PathSimple P w) := by
  refine ⟨fun s hs => ?_, fun ht => ⟨pathVtx_one_eq_zero P w ht, not_pathSimple P w ht⟩⟩
  rw [bareVtx_eq_pivAt P w s hs]
  simp only [Vals2.pathVtx, dif_pos hs]

/-! ## Target X3: `(B25)(ii)` in the consumer's exact form (`combination.md:14–17`; `AHRDv2Model.lean:156`) -/

/-- **K-BD-INST** (open; split on Φ v3 in `SCB25K`, `SCB25-design.md` §9): a `(Z12)`-integrated carrier of `Ψ` with `(B26)` and `B25PointHyps` on the ball (`combination.md:102`). -/
def KBDInst {V : Type} [Fintype V] [DecidableEq V] {d m t : ℕ}
    (P : DirectedProblem V d) (Qd : AH.Quadrature d m) (Dp : V → ℝ) (rb bexp n : ℕ) (T : ℝ)
    (Ψ : Word d t → (Fin t → Fin m) → (Fin 3 → ℂ) → ℂ → ℂ → ℂ)
    (cStar C26 : ℝ) (g cW : ℕ) (Cpi B0 ρ χ χ' ξ ρu ν rv : ℝ) : Prop :=
  ∃ Φ : PhiB25Data P Qd Dp rb bexp n t T, Φ.Phi = Ψ ∧
    B26IntIface P Qd n T Φ.μ0 Φ.a20Law Φ.score cStar C26 ∧
    ∀ u : Fin 3 → ℂ, (∀ i, ‖u i‖ ≤ ρu) → ∀ z : ℂ, ‖z‖ ≤ Real.exp ν →
      ∀ v ∈ InterpLog.tube rv, B25PointHyps P Qd Dp rb bexp n t T Φ u z v g cW Cpi B0 ρ χ χ' ξ

/-- **Target X3**: `(B25)(ii)` as the body of `RDHyps2.kbd`, constants first, from `KBDInst` at any `C_B' ≥ C_B` (`combination.md:14`). -/
theorem target_kbd_inst {d : ℕ} (hd : 2 ≤ d) (hW9 : W9WitnessIface)
    (g cW : ℕ) {cStar C26 Cpi B0 : ℝ}
    (hcStar : 0 < cStar) (hC26 : 1 ≤ C26) (hCpi : 0 ≤ Cpi) (hB0 : 1 ≤ B0) :
    ∃ (CB χ χ' ε ξ ρ : ℝ),
      1 ≤ CB ∧ 0 < χ ∧ 0 < χ' ∧ χ' ≤ 1 / 2 ∧ 0 < ε ∧ 0 < ξ ∧ 0 < ρ ∧
      8 * ((d : ℝ) ^ 2 * ξ) + 4 * (χ + χ' + ε) ≤ cStar ∧
      ∀ {V : Type} [Fintype V] [DecidableEq V] {m : ℕ}
        (P : DirectedProblem V d) (Qd : AH.Quadrature d m)
        (Dp : V → ℝ), (∀ v, 0 ≤ Dp v ∧ Dp v ≤ 1) →
        ∀ (rb bexp n t : ℕ) (T : ℝ), 0 ≤ T →
        ∀ (Ψ : Word d t → (Fin t → Fin m) → (Fin 3 → ℂ) → ℂ → ℂ → ℂ) (ρu ν rv CB' : ℝ),
          CB ≤ CB' →
          KBDInst P Qd Dp rb bexp n T Ψ cStar C26 g cW Cpi B0 ρ χ χ' ξ ρu ν rv →
          KBDBody hd P Qd Ψ ρu ν rv CB' n T := by
  obtain ⟨CB, χ, χ', ε, ξ, ρ, hCB, hχ, hχ', hχ'12, hε, hξ, hρ, hrate, hmain⟩ :=
    target_b25_kbd hd hW9 g cW hcStar hC26 hCpi hB0
  refine ⟨CB, χ, χ', ε, ξ, ρ, hCB, hχ, hχ', hχ'12, hε, hξ, hρ, hrate, ?_⟩
  intro V _ _ m P Qd Dp hDp rb bexp n t T hT Ψ ρu ν rv CB' hCB' hInst
  obtain ⟨Φ, hΨ, hB26, hPt⟩ := hInst
  intro u hu z hz v hv
  have h := hmain P Qd Dp hDp rb bexp n t T Φ hB26 ρu ν rv hPt u hu z hz v hv
  rw [hΨ] at h
  exact h.trans (kbd_rhs_mono n hT hCB hCB')

end CritFPTAS.SCB25

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCB25

open Finset Real MeasureTheory
open CritFPTAS.SC.Phi
open CritFPTAS.SCCube
open CritFPTAS.SCProb (pathSum)

/-! ## Π alignment (M-19) -/

/-- K-ID's `bareVtx` is SC-B25's, and K-ID's `BarePathSimple` is injectivity of SC-B25's `bareVtx` (`KIDDefs.lean:53`; `SCB25Defs.lean:99`). -/
theorem kid_bareVtx_eq {V : Type} [Fintype V] [DecidableEq V] {d t : ℕ}
    (P : DirectedProblem V d) (w : Word d t) :
    (∀ i, SC.KID.bareVtx P w i = bareVtx P w i) ∧
    (SC.KID.BarePathSimple P w ↔
      ∀ i j : ℕ, i ≤ t → j ≤ t → bareVtx P w i = bareVtx P w j → i = j) := by
  exact kid_bareVtx_eq_proof P w

/-! ## Adapters between SC-TIES and SC-B25 `P-4′` (review item 3: one route, not three) -/

/-- SC-TIES `M4CountStmt` gives SC-B25's `M4CountIface` at the `m4Weight` list weights (`SCTiesDefs.lean:696`; `ties.md:67`). -/
theorem m4CountIface_of_stmt (hM4 : SCTies.M4CountStmt) {ε Cε : ℝ} {Cm : ℕ} (hε : 0 < ε)
    (hCε : 1 ≤ Cε) (hCm : 1 ≤ Cm) {Tm Lst WordInst Desc : Type} [LinearOrder Tm] [DecidableEq Tm]
    [Fintype Lst] [DecidableEq Lst] [DecidableEq Desc]
    (M : SCTies.MarkedListSys Tm Lst WordInst Desc)
    (hdeg : ∀ L : Lst, ∀ w ∈ M.items L,
      1 ≤ M.dDeg (M.wDesc w) ∧ (M.wMarks w).card ≤ Cm * M.dDeg (M.wDesc w))
    (hcnt : ∀ (k l : ℕ) (F : Finset Desc),
      (∀ D ∈ F, (∃ L : Lst, ∃ w ∈ M.items L, M.wDesc w = D) ∧ M.dDeg D = k ∧ M.dLen D = l) →
        (F.card : ℝ) ≤ Cε ^ (1 + k) * Real.exp (ε * (l : ℝ))) :
    M4CountIface M.T (fun L => SCTies.m4Weight (SCTies.m4WeightBase ε Cε Cm) ε (M.totDeg L) (M.totLen L)) := by
  exact m4CountIface_of_stmt_proof hM4 hε hCε hCm M hdeg hcnt

/-- `√w_L ‖c_L‖ ≤ M_ext X_f` and `≤ M_ext X_t` with `M_ext² ≤ e^{2 Re ΣL + 2χℰ}` give `P4Hyps` clause 4 (`combination.md:103`; `SCTiesDefs.lean:731`). -/
theorem p4_clause4_of_copies {d m t : ℕ} (M : DecModel d m t) (L : M.Lst) {Mext linRe χ E : ℝ}
    (hw : 0 ≤ M.wL L) (hM : 0 ≤ Mext)
    (hMext : Mext ^ 2 ≤ Real.exp (2 * linRe + 2 * χ * E))
    (hf : Real.sqrt (M.wL L) * ‖M.cL L‖ ≤
      Mext * Xf M.reqSys.tieData (compCcp M.reqSys) M.reqSys.N.isP (M.listToP L))
    (ht : Real.sqrt (M.wL L) * ‖M.cL L‖ ≤
      Mext * Xt M.reqSys.tieData (compCcp M.reqSys) M.reqSys.N.isP (M.listToP L)) :
    M.wL L * ‖M.cL L‖ ^ 2 ≤ Real.exp (2 * linRe + 2 * χ * E) *
      Xf M.reqSys.tieData (compCcp M.reqSys) M.reqSys.N.isP (M.listToP L) *
      Xt M.reqSys.tieData (compCcp M.reqSys) M.reqSys.N.isP (M.listToP L) := by
  exact p4_clause4_of_copies_proof M L hw hM hMext hf ht

/-! ## P4-INST: per-copy `(B30)` + PREDX ⇒ `P4Hyps` clause 4 -/

/-- **P4-PERCOPY**: per-copy `target_b30`, PREDX on `DelOpt`, absorbed required weights ⇒ `P4Hyps` clause 4 (`combination.md:94–103`). -/
theorem p4_percopy {d m t : ℕ} (K : PhiConst2) (Gn : UnivGen d) (Pi : Finset ℕ)
    {g Ddeg : ℕ} {Cpi Cmk χ η α ξ ξL : ℝ} (hχ : 0 ≤ χ) (hη : 0 ≤ η)
    (hb30 : B30Main d g Ddeg Cpi Cmk χ η α ξ ξL) (hPX : PredXMain K Gn t Pi)
    (MD : DecModel d m t) (L : MD.Lst) {Sel : Type} [Fintype Sel] (Wsel : Sel → ℂ)
    (c : Sel → CopyB30 d) (linRe E : ℝ)
    (hcL : MD.cL L = ∑ s, Wsel s * (c s).M.Zopt α (c s).Del)
    (hc : ∀ s, (c s).Hyps g Ddeg Cpi Cmk η α ξ ξL E ∧ (c s).PredXLink K Gn t Pi ∧
      (c s).linSum.re ≤ linRe)
    (hw : 0 ≤ MD.wL L)
    (hXf : Real.sqrt (MD.wL L) * ∑ s, ‖Wsel s‖ *
        Real.exp (χ * ((c s).nReq : ℝ) + η * ((c s).enlSum : ℝ)) ≤
      Xf MD.reqSys.tieData (compCcp MD.reqSys) MD.reqSys.N.isP (MD.listToP L))
    (hXt : Real.sqrt (MD.wL L) * ∑ s, ‖Wsel s‖ *
        Real.exp (χ * ((c s).nReq : ℝ) + η * ((c s).enlSum : ℝ)) ≤
      Xt MD.reqSys.tieData (compCcp MD.reqSys) MD.reqSys.N.isP (MD.listToP L)) :
    MD.wL L * ‖MD.cL L‖ ^ 2 ≤ Real.exp (2 * linRe + 2 * χ * E) *
      Xf MD.reqSys.tieData (compCcp MD.reqSys) MD.reqSys.N.isP (MD.listToP L) *
      Xt MD.reqSys.tieData (compCcp MD.reqSys) MD.reqSys.N.isP (MD.listToP L) := by
  exact p4_percopy_proof K Gn Pi hχ hη hb30 hPX MD L Wsel c linRe E hcL hc hw hXf hXt

/-! ## DEC-ID, TIES-INST, W9-INST, B28-INST, B26-INST -/

/-- **DEC-ID**: the concrete `O_*`-direct value is the sum over decorations of their fibre sums (`combination.md:103`; `KIDDefs.lean:181`). -/
theorem dec_id {V : Type} [Fintype V] [DecidableEq V] {d m t : ℕ} {Tag : Type} [Fintype Tag]
    [DecidableEq Tag] (K : PhiConst2) (P : DirectedProblem V d) (X : Hid3.HidIdx3 V d)
    (Gn : UnivGen d) (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V) (w : Word d t)
    (ρ : Fin t → Fin m) (η : Hid2.Hid K X.toV2)
    (a : (SC.KID.mkIn3Pi K P X Gn Vl (piBare P)).toIn2.A20H K) (u : Fin 3 → ℂ) (z v : ℂ)
    {Dec : Type} [Fintype Dec] [DecidableEq Dec]
    (decOf : Finset (IRec2 d) → Finset (IRec2 d) → Dec) (wt Zd : Dec → ℂ)
    (hfib : ∀ D₀, ∑ R ∈ ((SC.KID.mkIn3Pi K P X Gn Vl (piBare P)).toIn2.pieceSet K t).powerset,
      ∑ D ∈ ((SC.KID.mkIn3Pi K P X Gn Vl (piBare P)).toIn2.nameSet K t).powerset,
        (if decOf R D = D₀ then termB25 K P X Gn Vl w ρ η a u z v R D else 0) = wt D₀ * Zd D₀) :
    zDirB25 K P X Gn Vl w ρ η a u z v = ∑ D₀, wt D₀ * Zd D₀ := by
  exact dec_id_proof K P X Gn Vl w ρ η a u z v decOf wt Zd hfib

/-- **TIES-INST**: SC-TIES `H60` and the per-type facts at small activity give `TiesPerTypeIface` v2 with `b60 ≤ (χ'/8) ℰ` (`ties.md:50–64`; `combination.md:105`). -/
theorem ties_inst (hH60 : SCTies.H60Stmt) {N κ ε Cext Cpi : ℝ} (hN : 0 ≤ N) (hε : 0 ≤ ε)
    (hεκ : ε < κ) (hCext : 0 ≤ Cext) (hCpi : 0 ≤ Cpi) {χ' : ℝ} (hχ' : 0 < χ') (hχ'1 : χ' ≤ 1) :
    ∃ q₀ : ℝ, 0 < q₀ ∧ ∀ q : ℝ, 0 ≤ q → q ≤ q₀ →
      ∀ {Name Row Wrd SetId Comp : Type} [Fintype Name] [DecidableEq Name] [DecidableEq Row]
        [Fintype Comp] [DecidableEq Comp] (S : Probe2A2.CompSys Name Row Wrd SetId Comp)
        (tp : TiesPt S) (E piCard : ℝ),
        1 ≤ E → 0 ≤ piCard → piCard ≤ Cpi * E → tp.Ok q N κ ε (χ' / 2) E Cext piCard →
        ∃ b60 : ℝ, TiesPerTypeIface S (χ' / 2) E b60 ∧ b60 ≤ χ' / 8 * E := by
  exact ties_inst_proof hH60 hN hε hεκ hCext hCpi hχ' hχ'1

/-- **W9-INST**: per-insertion activity and injective witness codes give the `(W9)` stratification of `decor_at` (`combination.md:110`; `words.md`). -/
theorem w9_inst (hW9 : W9WitnessIface) {B0 ρ : ℝ} (hB0 : 0 ≤ B0) (hρ : 0 ≤ ρ) (cW g : ℕ)
    (Pi : Finset ℕ) {Dec : Type} [Fintype Dec] (wtD : Dec → ℝ) (kD rD : Dec → ℕ)
    (wcode : Dec → List ℕ)
    (hwt : ∀ D, wtD D ≤ B0 ^ (1 + kD D) * ρ ^ kD D)
    (hrD : ∀ D, rD D ≤ cW * (1 + kD D))
    (hcode : ∀ D, wcode D ∈ SC.Words.witnessLists g Pi (rD D))
    (hinj : ∀ D D', kD D = kD D' → rD D = rD D' → wcode D = wcode D' → D = D') :
    ∀ k r, ∑ D ∈ Finset.univ.filter (fun D => kD D = k ∧ rD D = r), wtD D ≤
      B0 ^ (1 + k) * ρ ^ k * ((SC.Words.witnessLists g Pi r).ncard : ℝ) := by
  exact w9_inst_proof hW9 hB0 hρ cW g Pi wtD kD rD wcode hwt hrD hcode hinj

/-- **B28-INST**: the atomic `(B27)` load data give `b28_at` at one point (`combination.md:78`; `SCB25.lean:107`). -/
theorem b28_inst {d t : ℕ} (b : B28Pt d) (w : Word d t) (lp : List (Letter d) → Fin d → ℂ)
    {ξ E : ℝ} (hb : b.Ok w lp ξ E) :
    pathSum (fun u' _ => Bj (fun _ => True) lp u' ^ 2) (wordToList w) ≤ (d : ℝ) ^ 2 * ξ * E := by
  exact b28_inst_proof b w lp hb

/-- **B26-INST**: SC-B26 v1 gives `(B26)` for `ℰ_U + C₀(1 + R^obs)` on D6 `muPhi3`, constants first (`combination.md:23–26`; `SCB26V1.lean:30`). -/
theorem b26_inst {d : ℕ} (hd : 2 ≤ d) (hB26 : B26IfaceStmt d) (Src : KBDSrc) (hSrc : Src.Ok d) :
    ∃ (cStar C26 : ℝ), 0 < cStar ∧ 1 ≤ C26 ∧
      ∀ {V : Type} [Fintype V] [DecidableEq V] {m t : ℕ} {Tag : Type} [Fintype Tag]
        [DecidableEq Tag] (K : PhiConst2), K.Ok → ∀ (P : DirectedProblem V d)
        (Qd : AH.Quadrature d m) (n : ℕ) (T : ℝ) (X : Hid3.HidIdx3 V d),
        (∀ a, 1 ≤ Hid2.ℓA X.toV2 a) → ∀ (Gn : UnivGen d)
        (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V),
        AH.admCard (Fintype.card V) n →
        ∀ (EU : Word d t → Finset V × Finset V → SCB26.PhiEnv K X.toV2 →
          (SC.KID.mkIn3Pi K P X Gn Vl (piBare P)).toIn2.A20H K → ℝ),
          (∀ w p τ a, 0 ≤ EU w p τ a) →
          (∀ w, (P.bareRun w).isSome → ∀ τ a,
            ∑ p, SCB26.jointLaw2 K P X.toV2 τ p * Real.exp (Src.cU * EU w p τ a) ≤
              Real.exp (Src.CU * (Probe2A5.zWord P Src.Zfam w + Probe2A5.biasBare P w))) →
          (∀ w a, Measurable (fun η : Hid2.Hid K X.toV2 =>
            EU w (SCB26.spinPair K X.toV2 η) (SCB26.phiEnv K X.toV2 η) a)) →
          B26IntIface P Qd n T (X.muPhi3 K P) ((SC.KID.mkIn3Pi K P X Gn Vl (piBare P)).toIn2.a20Law K)
            (scoreB26 K P X EU Src.C₀) cStar C26 := by
  exact b26_inst_proof hd hB26 Src hSrc

end CritFPTAS.SCB25

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCB25

open Finset Real MeasureTheory
open CritFPTAS.SC.Phi
open CritFPTAS.SCCube
open CritFPTAS.SCProb (pathSum)

/-- `piCountCK` is the frozen `piCountC` (`SCB25.lean:48`). -/
theorem piCountCK_eq (d : ℕ) : piCountCK d = piCountC d := rfl

/-- The `∀` part of the frozen `target_b30` is `B30Main` (`SCB25.lean:165`). -/
theorem b30Main_of_target {d : ℕ} (g Ddeg : ℕ) (Cpi Cmk : ℝ) (hCpi : 0 ≤ Cpi) (hCmk : 0 ≤ Cmk)
    {χ : ℝ} (hχ : 0 < χ) :
    ∃ (η α ξ ξL : ℝ), 0 < η ∧ 0 < α ∧ 0 < ξ ∧ 0 < ξL ∧ B30Main d g Ddeg Cpi Cmk χ η α ξ ξL := by
  obtain ⟨η, α, ξ, ξL, hη, hα, hξ, hξL, hmain⟩ := target_b30 (d := d) g Ddeg Cpi Cmk hCpi hCmk hχ
  exact ⟨η, α, ξ, ξL, hη, hα, hξ, hξL, fun M J _ X Del Iso flip linSum remCyc remTerm remLink
    cLink W E Z nReq enlSum => hmain M X Del Iso flip linSum remCyc remTerm remLink cLink W E Z
      nReq enlSum⟩

/-- PREDX (i) of the frozen `target_predX` at `Π = permBare P w` (`SCB25.lean:75`). -/
theorem predXMain_of_target {V : Type} [Fintype V] [DecidableEq V] {d t : ℕ} (hd : 1 ≤ d)
    (P : DirectedProblem V d) (w : Word d t) (hw : (P.bareRun w).isSome = true)
    (K : PhiConst2) (hg : 1 ≤ K.g) (Gn : UnivGen d) : PredXMain K Gn t (permBare P w) :=
  fun filt Ostar hLoc hOU hOV => (target_predX hd P w hw K hg Gn filt Ostar hLoc hOU hOV).1

/-- **Target K-BD-INST**: `KBDInst` for the concrete Φ v3, constants first, at every instance with the K-BD value pin (`combination.md:14–17, 102–114`). -/
theorem target_kbd_inst_d3 {d : ℕ} (hd : 2 ≤ d) (K : PhiConst2) (hK : K.Ok) (hg : 1 ≤ K.g)
    (hB26 : B26IfaceStmt d) (hH60 : SCTies.H60Stmt) (hW9 : W9WitnessIface)
    (Src : KBDSrc) (hSrc : Src.Ok d) (rad : KBDTol → ℝ × ℝ × ℝ)
    (hrad : ∀ τ : KBDTol, τ.Pos → 0 < (rad τ).1 ∧ 0 < (rad τ).2.1 ∧ 0 < (rad τ).2.2) :
    ∃ (cStar C26 : ℝ), 0 < cStar ∧ 1 ≤ C26 ∧
      ∀ χ χ' ξ ρ : ℝ, 0 < χ → 0 < χ' → χ' ≤ 1 / 2 → 0 < ξ → 0 < ρ →
        ∃ ρu ν rv : ℝ, 0 < ρu ∧ 0 < ν ∧ 0 < rv ∧
          ∀ {V : Type} [Fintype V] [DecidableEq V] {m : ℕ} (P : DirectedProblem V d)
            (Qd : AH.Quadrature d m) (Dp : V → ℝ) (rb bexp n t : ℕ) (T : ℝ)
            {Tag : Type} [Fintype Tag] [DecidableEq Tag] (X : Hid3.HidIdx3 V d)
            (hℓ : ∀ a, 1 ≤ Hid2.ℓA X.toV2 a) (Gn : UnivGen d)
            (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V),
            AH.admCard (Fintype.card V) n →
            KBDValsAt K P Qd n T X Gn Vl Src rad →
            KBDInst P Qd Dp rb bexp n T (phiB25D3 K P X Gn Vl Dp rb bexp n T) cStar C26 K.g
              Src.cW (cPiB25 d) Src.B0 ρ χ χ' ξ ρu ν rv := by
  obtain ⟨hZ, hcU, hCU, hC₀, hB0, hCmk, hN, hεt, hεκ, hCext⟩ := hSrc
  obtain ⟨cStar, C26, hcS, hC26, hB26i⟩ := b26_inst hd hB26 Src
    ⟨hZ, hcU, hCU, hC₀, hB0, hCmk, hN, hεt, hεκ, hCext⟩
  refine ⟨cStar, C26, hcS, hC26, ?_⟩
  intro χ χ' ξ ρ hχ hχ' hχ'2 hξ hρ
  obtain ⟨η, α, ξ30, ξL, hη, hα, hξ30, hξL, hb30⟩ :=
    b30Main_of_target (d := d) K.g Src.Ddeg (cPiB25 d) Src.Cmk (cPiB25_nonneg d) hCmk hχ
  obtain ⟨q₀, hq₀, hties⟩ := ties_inst hH60 hN hεt hεκ hCext (cPiB25_nonneg d) hχ'
    (by linarith)
  set τ : KBDTol := ⟨χ, χ', ξ, ρ, η, α, ξ30, ξL, q₀⟩ with hτdef
  have hτ : τ.Pos := ⟨hχ, hχ', hχ'2, hξ, hρ, hη, hα, hξ30, hξL, hq₀⟩
  obtain ⟨hρu, hν, hrv⟩ := hrad τ hτ
  refine ⟨(rad τ).1, (rad τ).2.1, (rad τ).2.2, hρu, hν, hrv, ?_⟩
  intro V _ _ m P Qd Dp rb bexp n t T Tag _ _ X hℓ Gn Vl hn hVals
  obtain ⟨pin, hEU0, hR3, hmeas, hZint, hb29, hpt⟩ := hVals τ hτ
  have hd1 : 1 ≤ d := by omega
  have hsc1 := scoreB26_ge_one K P X pin.EU hEU0 hC₀
  refine ⟨carrierD3 hd K hK P Qd Dp rb bexp n T X hℓ Gn Vl (scoreB26 K P X pin.EU Src.C₀) hsc1
    pin.lpred hZint hb29, rfl, ?_, ?_⟩
  · exact hB26i K hK P Qd n T X hℓ Gn Vl hn pin.EU hEU0 hR3 hmeas
  · intro u hu z hz v hv
    refine ⟨?_, ?_⟩
    · -- B28-INST
      intro η₀ a w hbare hmask
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hB28⟩ := hpt u hu z hz v hv w η₀ a hbare hmask
      exact b28_inst (pin.pt w η₀ a u z v).b28 w (pin.lpred η₀ a u z v) hB28
    · -- decor_at
      intro w η₀ a hbare hmask
      have hP := hpt u hu z hz v hv w η₀ a hbare hmask
      set pd := pin.pt w η₀ a u z v with hpd
      set E := scoreB26 K P X pin.EU Src.C₀ w η₀ a with hEdef
      obtain ⟨hW1, hW2, hW3, hW4, hDEC, hCE, hM4, hcen, hmod, hcL, hcopy, hXfXt, hTP, hB28⟩ := hP
      have hE1 : 1 ≤ E := hsc1 w η₀ a
      have hPiE : ((permBare P w).card : ℝ) ≤ cPiB25 d * E :=
        (target_pi_count_rObs hd1 P w hbare).2.2 E (scoreB26_ge K P X pin.EU hEU0 hC₀ w η₀ a)
      have hT : ∀ D, ∃ b60 : ℝ, TiesPerTypeIface (pd.MD D).reqSys (χ' / 2) E b60 ∧
          b60 ≤ χ' / 8 * E := fun D =>
        hties q₀ hq₀.le le_rfl (pd.MD D).reqSys (pd.ties D) E ((permBare P w).card : ℝ) hE1
          (Nat.cast_nonneg _) hPiE (hTP D)
      choose b60D hb60D using hT
      have hPX := predXMain_of_target hd1 P w hbare K hg Gn
      refine ⟨E, pd.Dec, inferInstance, pd.MD, pd.wtD, pd.kD, pd.rD, b60D, by linarith, le_rfl,
        hPiE, fun D => (hW1 D).1, ?_, hCE, ?_, hb60D, hW2, ?_⟩
      · -- DEC-ID
        intro ρ'
        exact dec_id K P X Gn Vl w ρ' η₀ a u z v (pd.decOf ρ') (fun D => (pd.wtD D : ℂ))
          (fun D => (pd.MD D).Zdec ρ') (hDEC ρ')
      · -- P4-INST
        intro D
        refine ⟨hM4 D, hcen D, hmod D, fun L => ?_⟩
        exact p4_percopy K Gn (permBare P w) hχ.le hη.le hb30 hPX (pd.MD D) L (pd.Wsel D L)
          (pd.copy D L) _ E (hcL D L) (fun s => hcopy D L s) ((hM4 D).1 L).le
          (hXfXt D L).1 (hXfXt D L).2
      · -- W9-INST
        exact w9_inst hW9 (by linarith) hρ.le Src.cW K.g (permBare P w) pd.wtD pd.kD pd.rD pd.wcode
          (fun D => (hW1 D).2) hW2 hW3 hW4

/-- **Target K-BD on Φ v3**: the `RDHyps2.kbd` body for the concrete `phiB25D3`, constants first (X3 ∘ K-BD-INST; `combination.md:14–17`). -/
theorem target_kbd_d3 {d : ℕ} (hd : 2 ≤ d) (K : PhiConst2) (hK : K.Ok) (hg : 1 ≤ K.g)
    (hB26 : B26IfaceStmt d) (hH60 : SCTies.H60Stmt) (hW9 : W9WitnessIface)
    (Src : KBDSrc) (hSrc : Src.Ok d) (rad : KBDTol → ℝ × ℝ × ℝ)
    (hrad : ∀ τ : KBDTol, τ.Pos → 0 < (rad τ).1 ∧ 0 < (rad τ).2.1 ∧ 0 < (rad τ).2.2) :
    ∃ CB : ℝ, 1 ≤ CB ∧ ∃ ρu ν rv : ℝ, 0 < ρu ∧ 0 < ν ∧ 0 < rv ∧
      ∀ {V : Type} [Fintype V] [DecidableEq V] {m : ℕ} (P : DirectedProblem V d)
        (Qd : AH.Quadrature d m) (Dp : V → ℝ), (∀ v, 0 ≤ Dp v ∧ Dp v ≤ 1) →
        ∀ (rb bexp n t : ℕ) (T : ℝ), 0 ≤ T →
        ∀ {Tag : Type} [Fintype Tag] [DecidableEq Tag] (X : Hid3.HidIdx3 V d)
          (hℓ : ∀ a, 1 ≤ Hid2.ℓA X.toV2 a) (Gn : UnivGen d)
          (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V),
          AH.admCard (Fintype.card V) n →
          KBDValsAt K P Qd n T X Gn Vl Src rad →
          ∀ CB' : ℝ, CB ≤ CB' →
            KBDBody hd P Qd (phiB25D3 K P X Gn Vl Dp rb bexp n T) ρu ν rv CB' n T := by
  obtain ⟨cStar, C26, hcS, hC26, hInst⟩ :=
    target_kbd_inst_d3 hd K hK hg hB26 hH60 hW9 Src hSrc rad hrad
  obtain ⟨CB, χ, χ', ε, ξ, ρ, hCB, hχ, hχ', hχ'2, hε, hξ, hρ, hrate, hX3⟩ :=
    target_kbd_inst hd hW9 K.g Src.cW hcS hC26 (cPiB25_nonneg d) hSrc.2.2.2.2.1
  obtain ⟨ρu, ν, rv, hρu, hν, hrv, hI⟩ := hInst χ χ' ξ ρ hχ hχ' hχ'2 hξ hρ
  refine ⟨CB, hCB, ρu, ν, rv, hρu, hν, hrv, ?_⟩
  intro V _ _ m P Qd Dp hDp rb bexp n t T hT Tag _ _ X hℓ Gn Vl hn hVals CB' hCB'
  exact hX3 P Qd Dp hDp rb bexp n t T hT _ ρu ν rv CB' hCB'
    (hI P Qd Dp rb bexp n t T X hℓ Gn Vl hn hVals)

/-- **Target K-BD on the actual Φ v3** (`mkIn3Pi … .phi`, PHI-EQ through K-ID `kid_phi3_z12_direct`; `combination.md:14–17`). -/
theorem target_kbd_phi3 {d : ℕ} (hd : 2 ≤ d) (K : PhiConst2) (hK : K.Ok) (hg : 1 ≤ K.g)
    (hB26 : B26IfaceStmt d) (hH60 : SCTies.H60Stmt) (hW9 : W9WitnessIface)
    (hKID : KIDPhiDirectStmt)
    (Src : KBDSrc) (hSrc : Src.Ok d) (rad : KBDTol → ℝ × ℝ × ℝ)
    (hrad : ∀ τ : KBDTol, τ.Pos → 0 < (rad τ).1 ∧ 0 < (rad τ).2.1 ∧ 0 < (rad τ).2.2) :
    ∃ CB : ℝ, 1 ≤ CB ∧ ∃ ρu ν rv : ℝ, 0 < ρu ∧ 0 < ν ∧ 0 < rv ∧
      ∀ {V : Type} [Fintype V] [DecidableEq V] {m : ℕ} (P : DirectedProblem V d)
        (Qd : AH.Quadrature d m) (Dp : V → ℝ), (∀ v, 0 ≤ Dp v ∧ Dp v ≤ 1) →
        ∀ (rb bexp n t : ℕ) (T : ℝ), 0 ≤ T →
        ∀ {Tag : Type} [Fintype Tag] [DecidableEq Tag] (X : Hid3.HidIdx3 V d)
          (hℓ : ∀ a, 1 ≤ Hid2.ℓA X.toV2 a) (Gn : UnivGen d)
          (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V),
          AH.admCard (Fintype.card V) n →
          KBDValsAt K P Qd n T X Gn Vl Src rad →
          (∀ (w : Word d t) (ρ' : Fin t → Fin m), (P.bareRun w).isSome = true →
            SC.KID.Z12CodeAtBare K P X.toV2 (Vl.toVals2 P.G) (w, ρ') (univ2 K Gn t)) →
          (∀ (w : Word d t) (ρ' : Fin t → Fin m) (u : Fin 3 → ℂ) (z v : ℂ), Integrable (fun η =>
            ∑ a : (SC.KID.mkIn3Pi K P X Gn Vl (piBare P)).toIn2.A20H K,
              ((SC.KID.mkIn3Pi K P X Gn Vl (piBare P)).toIn2.a20Law K a : ℂ) *
                MvPolynomial.aeval (PhiIn.evalAt u z v)
                  ((SC.KID.mkIn3Pi K P X Gn Vl (piBare P)).phiPoly K t (w, ρ') η a v))
            (X.muPhi3 K P)) →
          ∀ CB' : ℝ, CB ≤ CB' →
            KBDBody hd P Qd (phiB25V3 K P X Gn Vl Dp rb bexp n T) ρu ν rv CB' n T := by
  obtain ⟨CB, hCB, ρu, ν, rv, hρu, hν, hrv, hD3⟩ :=
    target_kbd_d3 hd K hK hg hB26 hH60 hW9 Src hSrc rad hrad
  refine ⟨CB, hCB, ρu, ν, rv, hρu, hν, hrv, ?_⟩
  intro V _ _ m P Qd Dp hDp rb bexp n t T hT Tag _ _ X hℓ Gn Vl hn hVals hcode hint CB' hCB'
  refine kbdBody_congr hd P Qd _ _ ρu ν rv CB' n T ?_
    (hD3 P Qd Dp hDp rb bexp n t T hT X hℓ Gn Vl hn hVals CB' hCB')
  intro w ρ' hlive u _ z _ v _
  have hbare : (P.bareRun w).isSome = true := by
    obtain ⟨st, hst⟩ := Option.isSome_iff_exists.mp hlive
    obtain ⟨bs, hbs, -⟩ := P.live_bare w st hst
    simp [hbs]
  exact (hKID K hK P X hℓ Gn Vl (piBare P) _ (w, ρ') u z v (hint w ρ' u z v) hbare
    (hcode w ρ' hbare)).symm

end CritFPTAS.SCB25
