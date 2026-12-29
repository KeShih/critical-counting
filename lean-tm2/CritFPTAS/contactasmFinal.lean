import CritFPTAS.ContactAsmN_ballL
import CritFPTAS.ContactAsmN_tidxL
import CritFPTAS.ContactAsmN_kAggQ_eq
import CritFPTAS.ContactAsmN_tabConst_jointQ
import CritFPTAS.ContactAsmN_tabBound_jointQ
import CritFPTAS.ContactAsmN_layerCCP_kronObj
import CritFPTAS.ContactAsmN_layerCCP_bsum
import CritFPTAS.ContactAsmN_foldE_sq_le
import CritFPTAS.ContactAsmN_termsQ_bounds
import CritFPTAS.ContactAsmN_compQ_size
import CritFPTAS.ContactAsmN_compQ_endpoint
import CritFPTAS.specv3Final
import CritFPTAS.lopercFinal
import CritFPTAS.engaFinal

/-!
# CONTACT-ASM: assembly (all twelve nodes proved)

Design log `formalization/reports/CONTACTASM-design.md` (DAG §4, section "agy assembly"). Every
frozen node statement of `ContactAsmNodes.lean` and the target and consumer statements of
`ContactAsm.lean` are restated verbatim (names suffixed `_final`). Each node is proved from its
proof file `ContactAsmN_<node>.lean`, composing the assumed nodes in topological order; the target
keeps its frozen proof (`contactQ_spec_of_nodes`, ContactAsmDefsNodes.lean:429), with the nodes
replaced by the `_final` theorems. No skeleton (`ContactAsmNodes`, `ContactAsm`) is imported.
No remaining hypotheses. The CITN-M statements (`CITNMNodes.lean`) are not part of this module.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS.ContactAsm

variable {d : ℕ}

section Nodes

open Finset
open CritFPTAS.I4 CritFPTAS.KEnum

/-- CA-B1 (ContactAsmNodes.lean:24), by ContactAsmN_ballL.lean:63. -/
theorem ballL_sub_final {V : Type} [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (r : ℕ)
    (p : Option V) (c z : V) : z ∈ ballL P r p c → z ∈ P.gsBall r c :=
  N.ballL_sub P r p c z

/-- CA-B2 (ContactAsmNodes.lean:30), by ContactAsmN_ballL.lean:118. -/
theorem ballL_complete_final {V : Type} [Fintype V] [DecidableEq V] (P : DirectedProblem V d) {t : ℕ}
    (w : Word d t) (st : WalkState V) : P.run w = some st → ∀ (r : ℕ) (z : V),
      z ∈ P.gsBall r st.cur → z ∈ ballL P r st.pred st.cur :=
  N.ballL_complete P w st

/-- CA-K (ContactAsmNodes.lean:38), by ContactAsmN_kAggQ_eq.lean:321 from CA-B1, CA-B2. -/
theorem kAggQ_eq_final {V : Type} [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (rt Rb : ℕ)
    (𝔗K : PublicTable V d) (c : CPRepT V d) (s₀ : ℕ) (ℓs : Letter d) (useStep : Bool)
    (spec : BallView d rt × (Letter d → Bool) → Letter d → ℚ) (j : ℕ) (w : Word d j) :
    P.live w →
    tableAgg P ((substTab 𝔗K s₀ ℓs).append (ballReadQ P Rb)) (ratVec c.u)
        (kMatsE (sched P rt (substTab 𝔗K s₀ ℓs).k c s₀ ℓs useStep spec)) j w =
      tableAgg P ((substTab 𝔗K s₀ ℓs).append (PublicTable.ballRead P Rb)) (ratVec c.u)
        (kMatsE (sched P rt (substTab 𝔗K s₀ ℓs).k c s₀ ℓs useStep spec)) j w :=
  N.kAggQ_eq_proof (@ballL_sub_final d) (@ballL_complete_final d) P rt Rb 𝔗K c s₀ ℓs useStep spec
    j w

/-- CA-I (ContactAsmNodes.lean:50), by ContactAsmN_tidxL.lean:37. -/
theorem tidxL_spec_final {V : Type} [DecidableEq V] {Lv : ℕ} (x : LPair V d Lv) (t : ℕ) :
    (tidxL x t).Nodup ∧ ∀ i, i ∈ tidxL x t :=
  N.tidxL_spec x t

/-- CA-TC (ContactAsmNodes.lean:56), by ContactAsmN_tabConst_jointQ.lean:83 from CA-B1. -/
theorem tabConst_jointQ_final {V : Type} [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (Rb : ℕ)
    {a CJ : ℝ} {k₀ : ℕ} : 0 < a → ∀ {𝔗U 𝔗K : PublicTable V d}, TabConst a CJ k₀ 𝔗U →
    TabConst a CJ k₀ 𝔗K → ∀ (s : ℕ) (ℓs : Letter d),
      TabConst a (CJ + (CJ + CBc d a Rb)) (k₀ + (k₀ + 1))
        (𝔗U.append ((substTab 𝔗K s ℓs).append (ballReadQ P Rb))) :=
  tabConst_jointQ_proof (@ballL_sub_final d) P Rb

/-- CA-TB (ContactAsmNodes.lean:65), by ContactAsmN_tabBound_jointQ.lean:76 from CA-B1. -/
theorem tabBound_jointQ_final {V : Type} [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (Rb : ℕ)
    (_v₀ : V) (_ℓ₀ : Letter d) {𝔗U 𝔗K : PublicTable V d} {k₀ K Ns mm B : ℕ} : 𝔗U.k ≤ k₀ →
    𝔗K.k ≤ k₀ → TabBound 𝔗U K Ns mm B → TabBound 𝔗K K Ns mm B → ∀ (s : ℕ) (ℓs : Letter d),
      ∃ K' Ns' mm' B' : ℕ,
        TabBound (𝔗U.append ((substTab 𝔗K s ℓs).append (ballReadQ P Rb))) K' Ns' mm' B' ∧
        tabW d K' Ns' mm' B' ≤
          (tabW d K Ns mm B + 2) ^ ((4 * k₀ + 2) + 1 + qEff d ^ ((2 * k₀ + 1) * (d + 2) ^ Rb)) :=
  N.tabBound_jointQ (@ballL_sub_final d) P Rb _v₀ _ℓ₀

/-- CA-KD (ContactAsmNodes.lean:77), by ContactAsmN_termsQ_bounds.lean:147 from CA-I, CA-TC, CA-TB. -/
theorem termsQ_bounds_final (hd : 2 ≤ d) {rt : ℕ} (tab : LocalTable d rt) (a CJ : ℝ) (k₀ : ℕ) :
    0 < a → 0 ≤ CJ →
  ∃ C₁ : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d)
    (tabs : ℕ → PublicTable V d) (sEs : (t : ℕ) → SuppEnum (tabs t)) (Lv : ℕ) (x : LPair V d Lv)
    (t ρ : ℕ) (cmp : Bool),
    (∀ t', TabConst a CJ k₀ (tabs t')) → x.1.Adm → x.2.Adm →
    (∀ t' : Fin Lv, (x.1 t').gauge ≤ ρ ∧ (x.2 t').gauge ≤ ρ) →
    sigTot (termsE tab hd P tabs sEs x t cmp) ≤ (ρ : ℚ) * C₁ + C₁ ∧
    (termsE tab hd P tabs sEs x t cmp).length ≤ (Fintype.card V + x.1.size + x.2.size + 2) ^ C₁ ∧
    ∀ τE ∈ termsE tab hd P tabs sEs x t cmp, τE.τ.Contr ∧ τE.τ.hU = t ∧
      TabConst a (CJ + (CJ + CBc d a (rt + 2))) (k₀ + (k₀ + 1)) τE.τ.tab ∧
      τE.τ.size ≤ (x.1.size + x.2.size + t + 2) ^ C₁ ∧
      ∀ K Ns mm B : ℕ, (∀ t', TabBound (tabs t') K Ns mm B) →
        ∃ K' Ns' mm' B' : ℕ, TabBound τE.τ.tab K' Ns' mm' B' ∧
          tabW d K' Ns' mm' B' ≤ (tabW d K Ns mm B + 2) ^ C₁ :=
  termsQ_bounds_proof (@tidxL_spec_final d) (@tabConst_jointQ_final d) (@tabBound_jointQ_final d)
    hd tab a CJ k₀

/-- CA-S (ContactAsmNodes.lean:97), by ContactAsmN_compQ_size.lean:232. -/
theorem compQ_size_final (hd : 2 ≤ d) {rt : ℕ} (tab : LocalTable d rt) (C₀ C₁ : ℕ) : ∃ G : ℕ,
  ∀ (p : Prec) (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d)
    (tabs : ℕ → PublicTable V d) (sEs : (t : ℕ) → SuppEnum (tabs t)) (Lv : ℕ) (x : LPair V d Lv)
    (t : ℕ) (η : ℚ) (ρ : ℕ) (cmp : Bool) (K Ns mm B : ℕ), 0 < η →
    sigTot (termsE tab hd P tabs sEs x t cmp) ≤ (ρ : ℚ) * C₁ + C₁ →
    (termsE tab hd P tabs sEs x t cmp).length ≤ (Fintype.card V + x.1.size + x.2.size + 2) ^ C₁ →
    (∀ τE ∈ termsE tab hd P tabs sEs x t cmp, τE.τ.Contr ∧
      τE.τ.size ≤ (x.1.size + x.2.size + t + 2) ^ C₁ ∧
      ∃ K' Ns' mm' B' : ℕ, TabBound τE.τ.tab K' Ns' mm' B' ∧
        tabW d K' Ns' mm' B' ≤ (tabW d K Ns mm B + 2) ^ C₁ ∧
        ∀ η' : ℚ, 0 < η' → (CITN.citN p V P τE.τ.tab τE.sE τE.τ.h η').size ≤
          (Fintype.card V + tabW d K' Ns' mm' B' + τE.τ.h + ⌈η'⁻¹⌉₊ + 2) ^ C₀) →
    (compQ tab hd p P tabs sEs x t η cmp).size ≤
      (Fintype.card V + tabW d K Ns mm B + x.1.size + x.2.size + ρ + Lv + t + ⌈η⁻¹⌉₊ + 2) ^ G :=
  compQ_size hd tab C₀ C₁

/-- CA-C1 (ContactAsmNodes.lean:115), by ContactAsmN_layerCCP_kronObj.lean:133. -/
theorem layerCCP_kronObj_final {V : Type} [DecidableEq V] (τ : JTerm V d) :
    (∀ κ, IsContrQ (τ.A κ)) → ∀ (o : ObjRepT V d) (t : ℕ), o.LayerCCP t →
      (kronObj τ o).LayerCCP t :=
  layerCCP_kronObj_proof τ

/-- CA-C2 (ContactAsmNodes.lean:122), by ContactAsmN_layerCCP_bsum.lean:133. -/
theorem layerCCP_bsum_final {V : Type} [DecidableEq V] (a b : ObjRepT V d) (t : ℕ) :
    a.LayerCCP t → b.LayerCCP t → (ObjRepT.bsum a b).LayerCCP t :=
  layerCCP_bsum_proof a b t

/-- CA-E1 (ContactAsmNodes.lean:128), by ContactAsmN_foldE_sq_le.lean:112. -/
theorem foldE_sq_le_final {V : Type} [DecidableEq V] (o : ObjRepT V d) (h j : ℕ) : j < h →
    o.LayerCCP h →
    ∑ y, ((o.foldE j y : ℚ) : ℝ) ^ 2 ≤ (1 + 1 / ((h : ℝ) + 1)) ^ 2 * ∑ y, ((o.e y : ℚ) : ℝ) ^ 2 :=
  N.foldE_sq_le_proof o h j

/-- CA-E2 (ContactAsmNodes.lean:135), by ContactAsmN_compQ_endpoint.lean:340 from CA-E1, CA-C1. -/
theorem compQ_endpoint_final (hd : 2 ≤ d) {rt : ℕ} (tab : LocalTable d rt) (C₁ : ℕ) : ∃ G : ℕ,
  ∀ (p : Prec) (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d)
    (tabs : ℕ → PublicTable V d) (sEs : (t : ℕ) → SuppEnum (tabs t)) (Lv : ℕ) (x : LPair V d Lv)
    (t : ℕ) (η : ℚ) (ρ : ℕ) (cmp : Bool) (K Ns mm B : ℕ), 0 < η →
    sigTot (termsE tab hd P tabs sEs x t cmp) ≤ (ρ : ℚ) * C₁ + C₁ →
    (termsE tab hd P tabs sEs x t cmp).length ≤ (Fintype.card V + x.1.size + x.2.size + 2) ^ C₁ →
    (∀ τE ∈ termsE tab hd P tabs sEs x t cmp, τE.τ.Contr ∧ τE.τ.hU = t ∧ ∀ η' : ℚ, 0 < η' →
      (CITN.citN p V P τE.τ.tab τE.sE τE.τ.h η').LayerCCP τE.τ.h ∧
      (CITN.citN p V P τE.τ.tab τE.sE τE.τ.h η').EndpointLE 1) →
    (compQ tab hd p P tabs sEs x t η cmp).EndpointLE
      (((Fintype.card V + tabW d K Ns mm B + x.1.size + x.2.size + ρ + Lv + t + ⌈η⁻¹⌉₊ + 2) ^ G
        : ℕ) : ℝ) :=
  compQ_endpoint_proof (@foldE_sq_le_final d) (@layerCCP_kronObj_final d) hd tab C₁

/-! Splice checks (as ContactAsmNodes.lean:150): each restated node is its proposition. -/

example : P_ballL_sub (d := d) := @ballL_sub_final d
example : P_ballL_complete (d := d) := @ballL_complete_final d
example : P_kAggQ_eq (d := d) := @kAggQ_eq_final d
example : P_tidxL_spec (d := d) := @tidxL_spec_final d
example : P_tabConst_jointQ (d := d) := @tabConst_jointQ_final d
example : P_tabBound_jointQ (d := d) := @tabBound_jointQ_final d
example : P_termsQ_bounds (d := d) := @termsQ_bounds_final d
example : P_compQ_size (d := d) := @compQ_size_final d
example : P_layerCCP_kronObj (d := d) := @layerCCP_kronObj_final d
example : P_layerCCP_bsum (d := d) := @layerCCP_bsum_final d
example : P_foldE_sq_le (d := d) := @foldE_sq_le_final d
example : P_compQ_endpoint (d := d) := @compQ_endpoint_final d

end Nodes

/-- TARGET `contactQ_spec` (ContactAsm.lean:33), its frozen proof over the `_final` nodes. -/
theorem contactQ_spec_final (hd : 2 ≤ d) {rt : ℕ} (tab : LocalTable d rt) :
    ∃ kθ₀ : ℕ, ∀ kθ : ℕ, kθ₀ ≤ kθ → ∀ (a CJ : ℝ) (k₀ : ℕ), 0 < a → 0 ≤ CJ →
      ∃ kp₀ : ℕ, ∀ kp kc : ℕ, kp₀ ≤ kp →
        ContactIntSpecTEAt hd tab a CJ k₀ (contactQE hd tab ⟨kθ, kp, kc⟩) ∧
        ContactEndpointEAt a CJ k₀ (contactQE hd tab ⟨kθ, kp, kc⟩) :=
  contactQ_spec_of_nodes (@kAggQ_eq_final d) (@tidxL_spec_final d) (@termsQ_bounds_final d)
    (@compQ_size_final d) (@compQ_endpoint_final d) (@layerCCP_kronObj_final d)
    (@layerCCP_bsum_final d) hd tab

/-- Consumer 1 `contactQ_famAt` (ContactAsm.lean:42), its frozen proof. -/
theorem contactQ_famAt_final (hd : 2 ≤ d) {rt : ℕ} (tab : LocalTable d rt) (sel : SESel d) :
    ∃ kθ₀ : ℕ, ∀ kθ : ℕ, kθ₀ ≤ kθ →
      ContactFamAt hd tab kθ (fun p => (contactQE hd tab p).withSE sel) ∧
      ContactEndpointFamAt kθ (fun p => (contactQE hd tab p).withSE sel) := by
  obtain ⟨kθ₀, h⟩ := contactQ_spec_final hd tab
  refine ⟨kθ₀, fun kθ hkθ => ⟨fun a CJ k₀ ha hCJ => ?_, fun a CJ k₀ ha hCJ => ?_⟩⟩
  · obtain ⟨kp₀, hk⟩ := h kθ hkθ a CJ k₀ ha hCJ
    exact ⟨kp₀, fun kp kc hkp => (hk kp kc hkp).1.withSE sel⟩
  · obtain ⟨kp₀, hk⟩ := h kθ hkθ a CJ k₀ ha hCJ
    exact ⟨kp₀, fun kp kc hkp => (hk kp kc hkp).2.withSE sel⟩

/-- Consumer 2 `precFamSpecV3E_contactQ` (ContactAsm.lean:55), its frozen proof. -/
theorem precFamSpecV3E_contactQ_final (hd : 2 ≤ d) {rt : ℕ} (tab : LocalTable d rt) (sel : SESel d)
    (compressF : Prec → CompressProcT d)
    (hC : ∃ kθ₁ : ℕ, ∀ kθ : ℕ, kθ₁ ≤ kθ → CompressFamAt hd kθ compressF) :
    PrecFamSpecV3E hd tab compressF (fun p => (contactQE hd tab p).withSE sel) := by
  obtain ⟨kθ₀, h⟩ := contactQ_famAt_final hd tab sel
  obtain ⟨kθ₁, h₁⟩ := hC
  exact ⟨max kθ₀ kθ₁, (h _ (le_max_left _ _)).1, (h _ (le_max_left _ _)).2,
    h₁ _ (le_max_right _ _)⟩

/-- Consumer 3 `fptasT_contactQ` (ContactAsm.lean:67), its frozen proof. -/
theorem fptasT_contactQ_final (hd : 2 ≤ d) (hAH : ApproxHypT d hd) :
    ∃ (r : ℕ) (tab : LocalTable d r) (tabsF : TableCon d) (c : AlgConsts),
      ∀ compressF : Prec → CompressProcT d,
      (∃ kθ₁ : ℕ, ∀ kθ : ℕ, kθ₁ ≤ kθ → CompressFamAt hd kθ compressF) →
      ∃ p : Prec,
      (∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
        (nbl : V → List V) (hnbl : ∀ v u, u ∈ nbl v ↔ G.Adj v u) (hnodup : ∀ v, (nbl v).Nodup)
        (hdeg : ∀ v, (nbl v).length ≤ d + 1) (order : List V), (∀ v, v ∈ order) → order.Nodup →
        ∀ ε : ℚ, 0 < ε → ε ≤ 1 →
        |((fptasEstT c tabsF DampQ.dampQ (compressF p) LOPerc.lmoPerc (contactQ hd tab p) G nbl
            hnbl hnodup hdeg order ε : ℚ) : ℝ) / Z G (lamc d) Finset.univ - 1| ≤ ε) ∧
      (∃ D : ℕ, RunPolyBoundT c tabsF (compressF p) LOPerc.lmoPerc (contactQ hd tab p) D) ∧
      ∃ D : ℕ, RunEndpointBoundT c tabsF (compressF p) LOPerc.lmoPerc (contactQ hd tab p) D := by
  obtain ⟨r, tab, tabsF, c, h⟩ := proposition_fptasT_v3_prec_endpoint hd hAH
  exact ⟨r, tab, tabsF, c, fun compressF hC => h compressF LOPerc.lmoPerc (contactQ hd tab)
    DampQ.dampQ (precFamSpecV3E_contactQ_final hd tab selToList compressF hC)
    LOPerc.linOracleSpecCCP_lmoPerc_kla (DampQ.dampSpecT_dampQ hd)⟩

end CritFPTAS.ContactAsm
