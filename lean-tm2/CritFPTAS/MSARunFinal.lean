import CritFPTAS.MSARunDefs
import CritFPTAS.MSARunN_algParM_time
import CritFPTAS.MSARunN_algParM_val
import CritFPTAS.MSARunN_compQM_val
import CritFPTAS.MSARunN_compressQSM_time
import CritFPTAS.MSARunN_compressQSM_val
import CritFPTAS.MSARunN_contactQEM_time
import CritFPTAS.MSARunN_cutsQM_val
import CritFPTAS.MSARunN_decKeyM_val
import CritFPTAS.MSARunN_jLawM_val
import CritFPTAS.MSARunN_jtermQM_time
import CritFPTAS.MSARunN_jtermQM_val
import CritFPTAS.MSARunN_matTabsM_time
import CritFPTAS.MSARunN_mixUVM_val
import CritFPTAS.MSARunN_nbOKM_facts
import CritFPTAS.MSARunN_nbOKM_time
import CritFPTAS.MSARunN_outRepM_val
import CritFPTAS.MSARunN_repIterM_val
import CritFPTAS.MSARunN_repStepM_time
import CritFPTAS.MSARunN_rootValCM_val
import CritFPTAS.MSARunN_runE_bounds
import CritFPTAS.MSARunN_schedM_val
import CritFPTAS.MSARunN_selHSM_val
import CritFPTAS.MSARunN_zhatRunM_time

/-!
# RUN-M final assembly (`MSARunFinal`, coordinator, 2026-12-26)

Each of the 24 staged RUN-M statements is checked against its proof in MSARunN_*.
Where the proof takes earlier lemmas as arguments, the applications below supply them.
The targets are those of the staged MSARun.lean. No import of the node skeleton.
The upstream statements stay explicit hypotheses (U_* below, copied from `MSARunNodes.lean`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.MSARun

open CriticalCounting.Ising.Cost
open CritFPTAS.KEnum
open CritFPTAS.MSA (MSAConsts TabParams)
open MSA.FPTASInputQ

/-! ## 0. Upstream statements (verbatim) -/

/-- CN-M1 `CITNM.citNM_val` (`CITNMNodes.lean:25`). -/
def U_citNM_val : Prop :=
  ∀ {d : ℕ} (p : Prec) (ceK : ℕ) {V : Type} [Fintype V] [DecidableEq V]
    (P : DirectedProblem V d) (𝔗 : PublicTable V d) (sE : SuppEnum 𝔗)
    (lawM : Fin 𝔗.k → ℕ → Option V → V → Letter d → List V → TimeM ℚ)
    (hL : ∀ i j p c ℓ T, (lawM i j p c ℓ T).val = 𝔗.law i j p c ℓ T) (h : ℕ) (η : ℚ),
    (CITNM.citNM p (Fintype.card V) ceK P 𝔗 sE lawM h η).val = CITN.citN p V P 𝔗 sE h η

/-- CN-M2 `CITNM.citNM_time_le` (`CITNMNodes.lean:42`, v1). -/
def U_citNM_time : Prop :=
  ∀ {d : ℕ}, ∀ kθ kp : ℕ, ∃ C : ℕ, ∀ (kc ceK cL N : ℕ) (V : Type) [Fintype V]
    [DecidableEq V] (P : DirectedProblem V d) (𝔗 : PublicTable V d) (sE : SuppEnum 𝔗)
    (lawM : Fin 𝔗.k → ℕ → Option V → V → Letter d → List V → TimeM ℚ) (h : ℕ) (η : ℚ)
    (K Ns mm B : ℕ), 0 < η → CITNM.LawHonest 𝔗 lawM cL →
    (∀ i j p c ℓ, (sE.L i j p c ℓ).length ≤ N) → TabBound 𝔗 K Ns mm B →
      (CITNM.citNM ⟨kθ, kp, kc⟩ (Fintype.card V) ceK P 𝔗 sE lawM h η).time ≤
        (ceK + 1) *
          (Fintype.card V + tabW d K Ns mm B + (N + 1) ^ 𝔗.k + h + sizeQ η + ⌈η⁻¹⌉₊ + cL + 2) ^ C

/-- TM-LAW `MSATab.tabLawM_val` (`MSATabNodes.lean:147`). -/
def U_tabLawM_val : Prop :=
  ∀ {d : ℕ} (tp : TabParams) (V : Type) [Fintype V] [DecidableEq V]
    (P : DirectedProblem V d) (Dp : V → ℚ) (n : ℕ) (q : ℚ) (t : ℕ)
    (i : Fin (MSATab.tabQ tp V P Dp n q t).tab.k) (p : Option V) (c : V) (ℓ : Letter d)
    (T : List V),
    (MSATab.tabLawM tp P n q i.val p c ℓ T).val = (MSATab.tabQ tp V P Dp n q t).tab.law i t p c ℓ T

/-- TM-TIME rows `MSATab.tabRowM_time` (`MSATabNodes.lean:154`). -/
def U_tabRowM_time : Prop :=
  ∀ {d : ℕ} (tp : TabParams), ∃ C : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V]
    (P : DirectedProblem V d) (n : ℕ) (q : ℚ) (p : Option V) (c : V) (ℓ : Letter d),
    (MSATab.tabRowM tp P n q p c ℓ).time ≤
      (Fintype.card V + n + sizeQ q + 2) ^ C * (d + 2) ^ (C * MSATab.kOf tp n q)

/-- TM-TIME law `MSATab.tabLawM_time` (`MSATabNodes.lean:165`, restated 2026-12-25 ~22:40: trials
`i : Fin (tabQ …).tab.k`; the first freeze's unbounded `i : ℕ` is refuted upstream,
`MSATab.tabLawM_time_refute`). -/
def U_tabLawM_time : Prop :=
  ∀ {d : ℕ} (tp : TabParams), ∃ C : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V]
    (P : DirectedProblem V d) (Dp : V → ℚ) (n : ℕ) (q : ℚ) (t : ℕ)
    (i : Fin (MSATab.tabQ tp V P Dp n q t).tab.k) (p : Option V) (c : V) (ℓ : Letter d)
    (T : List V),
    (MSATab.tabLawM tp P n q i.val p c ℓ T).time ≤
      (Fintype.card V + n + sizeQ q + 2) ^ C * (d + 2) ^ (C * MSATab.kOf tp n q)

/-- TM-LEN `MSATab.tabEnum_length` (`MSATabNodes.lean:175`). -/
def U_tabEnum_length : Prop :=
  ∀ {d : ℕ} (tp : TabParams), ∃ C : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V]
    (P : DirectedProblem V d) (Dp : V → ℚ) (n : ℕ) (q : ℚ) (t : ℕ)
    (i : Fin (MSATab.tabQ tp V P Dp n q t).tab.k) (p : Option V) (c : V) (ℓ : Letter d),
    ((MSATab.tabQ tp V P Dp n q t).enum.L i t p c ℓ).length ≤ C * (d + 2) ^ (C * MSATab.kOf tp n q)

variable {d : ℕ}

/-! ## 1. The run objects (pure, for the statements) -/

section Objects

variable (K : MSAConsts d) (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d)
  (n : ℕ) (ε : ℚ)

/-- The pure run's level tables (`MSA.runTabs MSATab.tabQ`). -/
abbrev tabsR : ℕ → PublicTable V d := fun t => (MSA.runTabs MSATab.tabQ K V P n ε t).tab

/-- The pure run's enumerations. -/
abbrev sEsR : (t : ℕ) → SuppEnum (tabsR K V P n ε t) :=
  fun t => (MSA.runTabs MSATab.tabQ K V P n ε t).enum

/-- The pure run's iterates (`MSA.repIterE` of `MSA.repZhatE MSATab.tabQ K`). -/
abbrev itR : ℕ → LPair V d n :=
  MSA.repIterE (CompC.compressQS K.p) LOPerc.lmoPerc (ContactAsm.contactQE K.hd K.tab K.p) V P
    (tabsR K V P n ε) (sEsR K V P n ε) n (K.c.R d n ε) (K.c.gamma d n ε) (K.c.etaLT d n ε)
    (K.c.etaCT d n ε)

/-- The contact objectives of step `j` at level `t`. -/
abbrev conR (j t : ℕ) : ObjRepT V d × ObjRepT V d :=
  ContactAsm.contactQE K.hd K.tab K.p V P (tabsR K V P n ε) (sEsR K V P n ε) n
    (scalePairL (K.c.R d n ε) (itR K V P n ε j)) t (K.c.etaLT d n ε)

/-- The oracle outputs of step `j`. -/
abbrev linR (j : ℕ) : LPair V d n :=
  MSA.linPairE (ContactAsm.contactQE K.hd K.tab K.p) LOPerc.lmoPerc V P (tabsR K V P n ε)
    (sEsR K V P n ε) (scalePairL (K.c.R d n ε) (itR K V P n ε j)) (K.c.etaLT d n ε)

end Objects

/-! ## 2. Value nodes -/

section Val

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **V1 `decKeyM_val`**: the list-form key decodes to `I4.decKey` (`IntegT4KFac.lean:285`). -/
theorem decKeyM_val (P : DirectedProblem V d) (rt : ℕ) (p : Option V) (cur : V)
    (o : TrialReport V d) :
    keyOfL rt (decKeyM P rt p cur o).val = I4.decKey P rt p cur o := by
  exact decKeyM_val_proof P rt p cur o

/-- **V2 `schedM_val`**: the known matrices (`I4.sched`, `IntegT4KFac.lean:330`). -/
theorem schedM_val (ce : ℕ) (P : DirectedProblem V d) (rt kK : ℕ) (c : CPRepT V d) (s₀ : ℕ)
    (ℓs : Letter d) (useStep : Bool) (spec : BallView d rt × (Letter d → Bool) → Letter d → ℚ)
    (j : ℕ) (p : Option V) (cur : V) (ℓ : Letter d) (rest : List (TrialReport V d)) :
    (schedM ce P rt kK c s₀ ℓs useStep (fun k ℓ' => spec (keyOfL rt k) ℓ') j p cur ℓ rest).val =
      I4.sched P rt kK c s₀ ℓs useStep spec j p cur ℓ rest := by
  exact schedM_val_proof decKeyM_val ce P rt kK c s₀ ℓs useStep spec j p cur ℓ rest

/-- **V3 `jLawM_val`**: the joint law callback computes the law of the joint table. -/
theorem jLawM_val (P : DirectedProblem V d) (tabs : ℕ → PublicTable V d)
    (lawT : ℕ → Option V → V → Letter d → List V → TimeM ℚ)
    (hT : ∀ t' (i : Fin (tabs t').k) j q c ℓ T, (lawT i.val q c ℓ T).val = (tabs t').law i j q c ℓ T)
    (hk : ∀ t' t'', (tabs t').k = (tabs t'').k) (t tK Rb s₀ : ℕ) (ℓs : Letter d)
    (i : Fin ((tabs t).append ((I4.substTab (tabs tK) s₀ ℓs).append
      (ContactAsm.ballReadQ P Rb))).k) (j : ℕ) (q : Option V) (c : V) (ℓ : Letter d) (T : List V) :
    (jLawM P lawT (tabs t).k Rb s₀ ℓs i.val j q c ℓ T).val =
      ((tabs t).append ((I4.substTab (tabs tK) s₀ ℓs).append (ContactAsm.ballReadQ P Rb))).law
        i j q c ℓ T := by
  exact jLawM_val_proof P tabs lawT hT hk t tK Rb s₀ ℓs i j q c ℓ T

/-- **V4 `jtermQM_val`**: one joint term (`ContactAsm.jtermQ` of `kTermE`). -/
theorem jtermQM_val (Hcv : U_citNM_val) (p : Prec) (n ceK : ℕ) {rt : ℕ} (tab : LocalTable d rt)
    (P : DirectedProblem V d) (tabs : ℕ → PublicTable V d) (sEs : (t : ℕ) → SuppEnum (tabs t))
    (lawT : ℕ → Option V → V → Letter d → List V → TimeM ℚ)
    (hT : ∀ t' (i : Fin (tabs t').k) j q c ℓ T, (lawT i.val q c ℓ T).val = (tabs t').law i j q c ℓ T)
    (hk : ∀ t' t'', (tabs t').k = (tabs t'').k) (hn : n = Fintype.card V) (t tK h : ℕ)
    (cp : CPRepT V d) (s₀ : ℕ) (ℓs : Letter d) (useStep : Bool) (cmp : Bool) (sel : SpecSel d)
    (σ η : ℚ) :
    (jtermQM p n ceK P rt tabs sEs lawT t tK h cp s₀ ℓs useStep ((locC tab).spec cmp sel) σ η).val =
      ContactAsm.jtermQ p P (ContactAsm.kTermE tab P tabs sEs t (tabs tK) (sEs tK) h cp s₀ ℓs
        useStep (specOf tab cmp sel) σ) η := by
  exact jtermQM_val_proof Hcv p n ceK tab P tabs sEs lawT hT hk hn t tK h cp s₀ ℓs useStep cmp sel σ η

/-- **V5 `compQM_val`**: one component of the contact procedure (`ContactAsm.compQ`). -/
theorem compQM_val (Hcv : U_citNM_val) (p : Prec) (n ceK : ℕ) {rt : ℕ} (tab : LocalTable d rt)
    (hd : 2 ≤ d) (sCard : ℕ) (P : DirectedProblem V d) (tabs : ℕ → PublicTable V d)
    (sEs : (t : ℕ) → SuppEnum (tabs t)) (lawT : ℕ → Option V → V → Letter d → List V → TimeM ℚ)
    (hT : ∀ t' (i : Fin (tabs t').k) j q c ℓ T, (lawT i.val q c ℓ T).val = (tabs t').law i j q c ℓ T)
    (hk : ∀ t' t'', (tabs t').k = (tabs t'').k) (hn : n = Fintype.card V) (hS : sCard = P.S.card)
    {Lv : ℕ} (x : LPair V d Lv) (t : ℕ) (η : ℚ) (cmp : Bool) :
    (compQM p n ceK (locC tab) hd sCard P tabs sEs lawT x t η cmp).val =
      ContactAsm.compQ tab hd p P tabs sEs x t η cmp := by
  exact compQM_val_proof jtermQM_val Hcv p n ceK tab hd sCard P tabs sEs lawT hT hk hn hS x t η cmp

/-- **V6 `mixUVM_val`**: the endpoints of MIX-Q. -/
theorem mixUVM_val (m : MixRepT V d) (τ : ℚ) :
    (mixUVM m τ).val = ((CompC.mixQ m τ).u, (CompC.mixQ m τ).v) := by
  exact mixUVM_val_proof m τ

/-- **V7 `fAM_val`**: the key matrices of MIX-Q. -/
theorem fAM_val (ce : ℕ) (m : MixRepT V d) (τ : ℚ) (κ : TKey V d) :
    (fAM ce m κ).val = (CompC.mixQ m τ).A κ := by
  exact fAM_val_proof ce m τ κ

/-- **V8 `selHSM_val`**: SEL-HS. -/
theorem selHSM_val {r : ℕ} (C : Matrix (Fin r) (Fin r) ℚ) (θ : ℚ) (N f : ℕ)
    (Q : Matrix (Fin r) (Fin r) ℚ) (bs : List (Fin r → ℚ)) :
    (selHSM C θ N f Q bs).val = CompC.selHS C θ N f Q bs := by
  exact selHSM_val_proof C θ N f Q bs

/-- **V9 `cutsQM_val`**: the cuts (`CompC.cutsQ (citN p) p.kc`). -/
theorem cutsQM_val (Hcv : U_citNM_val) (p : Prec) (n ceK : ℕ) (P : DirectedProblem V d)
    (𝔗 : PublicTable V d) (sE : SuppEnum 𝔗) (lawT : ℕ → Option V → V → Letter d → List V → TimeM ℚ)
    (hT : ∀ (i : Fin 𝔗.k) j q c ℓ T, (lawT i.val q c ℓ T).val = 𝔗.law i j q c ℓ T)
    (hn : n = Fintype.card V) (X : ℕ) (m : MixRepT V d) (τ : ℚ) (j : ℕ) :
    (cutsQM p n ceK P 𝔗 sE lawT X m (CompC.mixQ m τ).u j).val =
      CompC.cutsQ (CITN.citN p) p.kc P 𝔗 sE X (CompC.mixQ m τ) j := by
  exact cutsQM_val_proof selHSM_val Hcv p n ceK P 𝔗 sE lawT hT hn X m τ j

/-- **V10 `outRepM_val`**: the output product (`CompC.outRep`). -/
theorem outRepM_val (n ceK : ℕ) (P : DirectedProblem V d) {𝔗 : PublicTable V d}
    (sE : SuppEnum 𝔗) (hn : n = Fintype.card V) (m : MixRepT V d) (τ : ℚ)
    (cs : List (CompC.CutQ (∑ i, (m.comp i).r))) (t : ℕ) (η : ℚ) :
    (outRepM n ceK P sE m (CompC.mixQ m τ).u (CompC.mixQ m τ).v cs t η).val =
      CompC.outRep P sE (CompC.mixQ m τ) cs t η := by
  exact outRepM_val_proof n ceK P sE hn m τ cs t η

/-- **V11 `rootValCM_val`**: the scalar output (`CompC.rootVal`). -/
theorem rootValCM_val (m : MixRepT V d) (τ η : ℚ) :
    (rootValCM (CompC.mixQ m τ).u (CompC.mixQ m τ).v η).val = CompC.rootVal (CompC.mixQ m τ) η := by
  exact rootValCM_val_proof m τ η

/-- **V14 `compressQSM_val`** (from V6, V9, V10, V11): COMPRESS-M computes `CompC.compressQS`. -/
theorem compressQSM_val (Hcv : U_citNM_val) (p : Prec) (n ceK : ℕ) (P : DirectedProblem V d)
    (𝔗 : PublicTable V d) (sE : SuppEnum 𝔗) (lawT : ℕ → Option V → V → Letter d → List V → TimeM ℚ)
    (hT : ∀ (i : Fin 𝔗.k) j q c ℓ T, (lawT i.val q c ℓ T).val = 𝔗.law i j q c ℓ T)
    (hn : n = Fintype.card V) (t : ℕ) (m : MixRepT V d) (η : ℚ) :
    (compressQSM p n ceK P 𝔗 sE lawT t m η).val = CompC.compressQS p V P 𝔗 sE t m η := by
  exact compressQSM_val_proof cutsQM_val outRepM_val Hcv p n ceK P 𝔗 sE lawT hT hn t m η

/-- **V15 `repIterM_val`** (from V5, V14, `LOPerc.lmoPercM_val`): the mirror's iterates are those of
`MSA.repIterE` with the concrete procedures. -/
theorem repIterM_val (Hcv : U_citNM_val) (p : Prec) (n ceK : ℕ) {rt : ℕ} (tab : LocalTable d rt)
    (hd : 2 ≤ d) (sCard : ℕ) (P : DirectedProblem V d) (tabs : ℕ → PublicTable V d)
    (sEs : (t : ℕ) → SuppEnum (tabs t)) (lawT : ℕ → Option V → V → Letter d → List V → TimeM ℚ)
    (hT : ∀ t' (i : Fin (tabs t').k) j q c ℓ T, (lawT i.val q c ℓ T).val = (tabs t').law i j q c ℓ T)
    (hk : ∀ t' t'', (tabs t').k = (tabs t'').k) (hn : n = Fintype.card V) (hS : sCard = P.S.card)
    (Lv : ℕ) (R γ ηL ηC : ℚ) (j : ℕ) :
    (repIterM p n ceK (locC tab) hd sCard P tabs sEs lawT Lv R γ ηL ηC j).val =
      MSA.repIterE (CompC.compressQS p) LOPerc.lmoPerc (ContactAsm.contactQE hd tab p) V P tabs sEs
        Lv R γ ηL ηC j := by
  exact repIterM_val_proof compQM_val compressQSM_val Hcv p n ceK tab hd sCard P tabs sEs lawT hT hk hn hS Lv R γ ηL ηC j

end Val

/-- **V12 `algParM_val`**: the run constants. -/
theorem algParM_val (c : AlgConsts) (d n : ℕ) (ε : ℚ) :
    (algParM c d n ε).val =
      (c.s d n ε, c.R d n ε, c.gamma d n ε, c.etaLT d n ε, c.etaCT d n ε, c.steps d n ε) := by
  exact algParM_val_proof c d n ε

/-- **V13 `nbOKM_facts`**: on the true neighbour lists and the root conditions of `zhatFamE`, the
charged root test passes and the facts hold. -/
theorem nbOKM_facts (x : FPTASInput) (hdeg : DegOK d x) (Tl : List (Fin x.n)) (u : Fin x.n)
    (hu : u ∈ Tl.toFinset) (hdir : (Tl.toFinset.filter (x.graph.Adj u)).card ≤ d) (hnd : Tl.Nodup) :
    (nbOKM d x (MSA.graphSpec x) Tl u).val = true ∧ NbFacts d x Tl u := by
  exact nbOKM_facts_proof x hdeg Tl u hu hdir hnd

/-! ## 3. Time nodes -/

/-- **T1 `nbOKM_time`**: the root test is polynomial in the input length. -/
theorem nbOKM_time : ∃ C : ℕ, ∀ (x : FPTASInput) (Tl : List (Fin x.n)) (u : Fin x.n), Tl.Nodup →
    (nbOKM d x (MSA.graphSpec x) Tl u).time + (rootSlotsM x (MSA.graphSpec x) Tl).time ≤
      ((inputEnc x).length + 2) ^ C := by
  exact nbOKM_time_proof (d := d)

/-- **T2 `algParM_time`**: the run constants at `ε = 1/N` (time and the sizes of `s, R, γ, ηL, ηC`). -/
theorem algParM_time (c : AlgConsts) : ∃ C : ℕ, ∀ n N : ℕ, 1 ≤ N →
    (algParM c d n (epsN N)).time ≤ (n + N + 2) ^ C ∧
    sizeQ (algParM c d n (epsN N)).val.1 + sizeQ (algParM c d n (epsN N)).val.2.1 +
      sizeQ (algParM c d n (epsN N)).val.2.2.1 + sizeQ (algParM c d n (epsN N)).val.2.2.2.1 +
      sizeQ (algParM c d n (epsN N)).val.2.2.2.2.1 ≤ (n + N + 2) ^ C := by
  exact algParM_time_proof (d := d) c

/-- **T3 `matTabsM_time`** (TABLE-M materialization, from TM-TIME rows): time, trial count and
tuple length. -/
theorem matTabsM_time (Hrow : U_tabRowM_time) (tp : TabParams) (Rb : ℕ) :
    ∃ C : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (vs : List V)
      (n : ℕ) (q : ℚ),
      (matTabsM tp P vs n q Rb).time + (matTabsM tp P vs n q Rb).val.1.1 +
          (matTabsM tp P vs n q Rb).val.1.2 ≤
        (Fintype.card V + vs.length + n + sizeQ q + 2) ^ C * (d + 2) ^ (C * MSATab.kOf tp n q) := by
  exact matTabsM_time_proof (d := d) Hrow tp Rb

/-- **T5 `jtermQM_time`** (from CN-M1, CN-M2): one joint term, at the level tables of a run
(uniform trial count `≤ K`, law callback honest at `cL`, rows of length `≤ N`). -/
theorem jtermQM_time (Hcv : U_citNM_val) (Hct : U_citNM_time) {rt : ℕ} (tab : LocalTable d rt)
    (kθ kp : ℕ) : ∃ C : ℕ, ∀ (kc ceK cL N K Ns mm B : ℕ) (V : Type) [Fintype V] [DecidableEq V]
      (P : DirectedProblem V d) (tabs : ℕ → PublicTable V d) (sEs : (t : ℕ) → SuppEnum (tabs t))
      (lawT : ℕ → Option V → V → Letter d → List V → TimeM ℚ) (t tK h : ℕ) (cp : CPRepT V d)
      (s₀ : ℕ) (ℓs : Letter d) (useStep cmp : Bool) (sel : SpecSel d) (σ η : ℚ), 0 < η →
      (∀ t' (i : Fin (tabs t').k) j q c ℓ T, (lawT i.val q c ℓ T).val = (tabs t').law i j q c ℓ T ∧
        (lawT i.val q c ℓ T).time ≤ cL) →
      (∀ t' t'', (tabs t').k = (tabs t'').k) →
      (∀ t' i j q c ℓ, ((sEs t').L i j q c ℓ).length ≤ N) →
      (∀ t', TabBound (tabs t') K Ns mm B) →
      (jtermQM ⟨kθ, kp, kc⟩ (Fintype.card V) ceK P rt tabs sEs lawT t tK h cp s₀ ℓs useStep
          ((locC tab).spec cmp sel) σ η).time ≤
        (ceK + 1) * (Fintype.card V + tabW d K Ns mm B + (N + 2) ^ (2 * K + 2) + cp.size +
          t + h + s₀ + sizeQ σ + sizeQ η + ⌈η⁻¹⌉₊ + cL + 2) ^ C := by
  exact jtermQM_time_proof Hcv Hct tab kθ kp

/-- **T6 `contactQEM_time`** (from T5): CONTACT-M, polynomial in the table size, the state size,
the gauge bound `ρ`, the level count and the accuracy (as `ContactIntSpecTEAt`'s size clause,
`ContactAsmDefs.lean:279`), times the key price. -/
theorem contactQEM_time (Hcv : U_citNM_val) (Hct : U_citNM_time) {rt : ℕ}
    (tab : LocalTable d rt) (hd : 2 ≤ d) (kθ kp : ℕ) : ∃ C : ℕ, ∀ (kc ceK cL N K Ns mm B : ℕ)
      (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d)
      (tabs : ℕ → PublicTable V d) (sEs : (t : ℕ) → SuppEnum (tabs t))
      (lawT : ℕ → Option V → V → Letter d → List V → TimeM ℚ) (Lv : ℕ) (x : LPair V d Lv)
      (t : ℕ) (η : ℚ) (ρ : ℕ), 0 < η →
      (∀ t' (i : Fin (tabs t').k) j q c ℓ T, (lawT i.val q c ℓ T).val = (tabs t').law i j q c ℓ T ∧
        (lawT i.val q c ℓ T).time ≤ cL) →
      (∀ t' t'', (tabs t').k = (tabs t'').k) →
      (∀ t' i j q c ℓ, ((sEs t').L i j q c ℓ).length ≤ N) →
      (∀ t', TabBound (tabs t') K Ns mm B) →
      (∀ t' : Fin Lv, (x.1 t').gauge ≤ ρ ∧ (x.2 t').gauge ≤ ρ) →
      (contactQEM ⟨kθ, kp, kc⟩ (Fintype.card V) ceK (locC tab) hd P.S.card P tabs sEs lawT x t
          η).time ≤
        (ceK + 1) * (Fintype.card V + tabW d K Ns mm B + (N + 2) ^ (2 * K + 2) + x.1.size +
          x.2.size + ρ + Lv + t + sizeQ η + ⌈η⁻¹⌉₊ + cL + 2) ^ C := by
  exact contactQEM_time_proof Hcv Hct tab hd kθ kp

/-- **T7 `compressQSM_time`** (from CN-M1, CN-M2): COMPRESS-M, polynomial in the table size, the
input size, the level and the accuracy, times the key price (`kc` before `C`: the SEL-HS fuel
`288 X^{24kc+16} + 1`). -/
theorem compressQSM_time (Hcv : U_citNM_val) (Hct : U_citNM_time) (kθ kp kc : ℕ) :
    ∃ C : ℕ, ∀ (ceK cL N K Ns mm B : ℕ) (V : Type) [Fintype V] [DecidableEq V]
      (P : DirectedProblem V d) (𝔗 : PublicTable V d) (sE : SuppEnum 𝔗)
      (lawT : ℕ → Option V → V → Letter d → List V → TimeM ℚ) (t : ℕ) (m : MixRepT V d) (η : ℚ),
      0 < η →
      (∀ (i : Fin 𝔗.k) j q c ℓ T, (lawT i.val q c ℓ T).val = 𝔗.law i j q c ℓ T ∧
        (lawT i.val q c ℓ T).time ≤ cL) →
      (∀ i j q c ℓ, (sE.L i j q c ℓ).length ≤ N) → TabBound 𝔗 K Ns mm B →
      (compressQSM ⟨kθ, kp, kc⟩ (Fintype.card V) ceK P 𝔗 sE lawT t m η).time ≤
        (ceK + 1) * (Fintype.card V + tabW d K Ns mm B + (N + 2) ^ (2 * K + 2) + m.size + t +
          sizeQ η + ⌈η⁻¹⌉₊ + cL + 2) ^ C := by
  exact compressQSM_time_proof (d := d) Hcv Hct kθ kp kc

/-- **T8 `runE_bounds`** (transport of `BoundsK`, via N2 `repZhat_eq`'s step identity and
`DampQ.dampSpecT_dampQ`): steps, iterate sizes, gauges `≤ 1`, contact and oracle output sizes and
contact endpoints of the pure run, polynomial in `n + N`. -/
theorem runE_bounds (K : MSAConsts d) (hB : MSA.BoundsK MSATab.tabQ K) :
    ∃ D : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (N : ℕ), 1 ≤ N →
      K.c.steps d (Fintype.card V) (epsN N) ≤ (Fintype.card V + N + 2) ^ D ∧
      ∀ j : ℕ,
        (itR K V P (Fintype.card V) (epsN N) j).1.size +
            (itR K V P (Fintype.card V) (epsN N) j).2.size ≤ (Fintype.card V + N + 2) ^ D ∧
        ∀ t : Fin (Fintype.card V),
          ((itR K V P (Fintype.card V) (epsN N) j).1 t).gauge ≤ 1 ∧
          ((itR K V P (Fintype.card V) (epsN N) j).2 t).gauge ≤ 1 ∧
          (conR K V P (Fintype.card V) (epsN N) j t).1.size +
              (conR K V P (Fintype.card V) (epsN N) j t).2.size ≤ (Fintype.card V + N + 2) ^ D ∧
          ((linR K V P (Fintype.card V) (epsN N) j).1 t).size +
              ((linR K V P (Fintype.card V) (epsN N) j).2 t).size ≤
            (Fintype.card V + N + 2) ^ D ∧
          (conR K V P (Fintype.card V) (epsN N) j t).1.EndpointLE
            (((Fintype.card V + N + 2) ^ D : ℕ) : ℝ) ∧
          (conR K V P (Fintype.card V) (epsN N) j t).2.EndpointLE
            (((Fintype.card V + N + 2) ^ D : ℕ) : ℝ) := by
  exact runE_bounds_proof K hB

/-- **T9 `repStepM_time`** (from T6, T7, `LOPerc.lmoPercM_time_le_kla`): one step of the mirror
on the level tables `tabQ K.tp V P _ n q`, polynomial in a common size bound `S` of the step's
inputs and pure outputs, the table size and the law price, times the key price. -/
theorem repStepM_time (Hcv : U_citNM_val) (Hct : U_citNM_time) (Hlaw : U_tabLawM_val)
    (K : MSAConsts d) : ∃ C : ℕ, ∀ (ceK cL N Kt Ns mm B S : ℕ) (V : Type) [Fintype V]
      [DecidableEq V] (P : DirectedProblem V d) (q R γ ηL ηC : ℚ)
      (x : LPair V d (Fintype.card V)),
      0 < ηL → 0 < ηC →
      (∀ t (i : Fin (MSATab.tabQ K.tp V P (fun _ => 0) (Fintype.card V) q t).tab.k) p c ℓ T,
        (MSATab.tabLawM K.tp P (Fintype.card V) q i.val p c ℓ T).time ≤ cL) →
      (∀ t (i : Fin (MSATab.tabQ K.tp V P (fun _ => 0) (Fintype.card V) q t).tab.k) j p c ℓ,
        ((MSATab.tabQ K.tp V P (fun _ => 0) (Fintype.card V) q t).enum.L i j p c ℓ).length ≤ N) →
      (∀ t, TabBound (MSATab.tabQ K.tp V P (fun _ => 0) (Fintype.card V) q t).tab Kt Ns mm B) →
      Fintype.card V ≤ S → x.1.size + x.2.size ≤ S →
      (∀ t : Fin (Fintype.card V), (x.1 t).gauge ≤ 1 ∧ (x.2 t).gauge ≤ 1) →
      |R| ≤ S → sizeQ R + sizeQ γ + sizeQ ηL + sizeQ ηC + ⌈ηL⁻¹⌉₊ + ⌈ηC⁻¹⌉₊ ≤ S →
      (∀ t : Fin (Fintype.card V),
        (ContactAsm.contactQE K.hd K.tab K.p V P
            (fun t => (MSATab.tabQ K.tp V P (fun _ => 0) (Fintype.card V) q t).tab)
            (fun t => (MSATab.tabQ K.tp V P (fun _ => 0) (Fintype.card V) q t).enum)
            (Fintype.card V) (scalePairL R x) t ηL).1.size +
          (ContactAsm.contactQE K.hd K.tab K.p V P
            (fun t => (MSATab.tabQ K.tp V P (fun _ => 0) (Fintype.card V) q t).tab)
            (fun t => (MSATab.tabQ K.tp V P (fun _ => 0) (Fintype.card V) q t).enum)
            (Fintype.card V) (scalePairL R x) t ηL).2.size ≤ S ∧
        (ContactAsm.contactQE K.hd K.tab K.p V P
            (fun t => (MSATab.tabQ K.tp V P (fun _ => 0) (Fintype.card V) q t).tab)
            (fun t => (MSATab.tabQ K.tp V P (fun _ => 0) (Fintype.card V) q t).enum)
            (Fintype.card V) (scalePairL R x) t ηL).1.EndpointLE (S : ℝ) ∧
        (ContactAsm.contactQE K.hd K.tab K.p V P
            (fun t => (MSATab.tabQ K.tp V P (fun _ => 0) (Fintype.card V) q t).tab)
            (fun t => (MSATab.tabQ K.tp V P (fun _ => 0) (Fintype.card V) q t).enum)
            (Fintype.card V) (scalePairL R x) t ηL).2.EndpointLE (S : ℝ) ∧
        ((MSA.linPairE (ContactAsm.contactQE K.hd K.tab K.p) LOPerc.lmoPerc V P
            (fun t => (MSATab.tabQ K.tp V P (fun _ => 0) (Fintype.card V) q t).tab)
            (fun t => (MSATab.tabQ K.tp V P (fun _ => 0) (Fintype.card V) q t).enum)
            (scalePairL R x) ηL).1 t).size +
          ((MSA.linPairE (ContactAsm.contactQE K.hd K.tab K.p) LOPerc.lmoPerc V P
            (fun t => (MSATab.tabQ K.tp V P (fun _ => 0) (Fintype.card V) q t).tab)
            (fun t => (MSATab.tabQ K.tp V P (fun _ => 0) (Fintype.card V) q t).enum)
            (scalePairL R x) ηL).2 t).size ≤ S) →
      (repStepM K.p (Fintype.card V) ceK (locC K.tab) K.hd P.S.card P
          (fun t => (MSATab.tabQ K.tp V P (fun _ => 0) (Fintype.card V) q t).tab)
          (fun t => (MSATab.tabQ K.tp V P (fun _ => 0) (Fintype.card V) q t).enum)
          (fun i p c ℓ T => MSATab.tabLawM K.tp P (Fintype.card V) q i p c ℓ T) R γ ηL ηC x).time ≤
        (ceK + 1) * (tabW d Kt Ns mm B + (N + 2) ^ (2 * Kt + 2) + S + cL + 2) ^ C := by
  exact repStepM_time_proof compQM_val contactQEM_time compressQSM_time Hcv Hct Hlaw K

/-- **T10 `zhatRunM_time`** (from T2, T3, T8, T9, the value chain, TM-TIME law, TM-LEN and the
`TableRes` clause of `BoundsK`): the run on a directed problem at `ε = 1/N` is polynomial in
`n + N`, and so is its answer's size. -/
theorem zhatRunM_time (Hcv : U_citNM_val) (Hct : U_citNM_time) (Hlaw : U_tabLawM_val)
    (Hrow : U_tabRowM_time) (HlawT : U_tabLawM_time) (Hlen : U_tabEnum_length)
    (K : MSAConsts d) (hB : MSA.BoundsK MSATab.tabQ K) :
    ∃ C : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (vs : List V)
      (cover : ∀ v, v ∈ vs) (N : ℕ), 1 ≤ N → vs.length ≤ Fintype.card V →
      (zhatRunM K V P vs cover (Fintype.card V) P.S.card (epsN N)).time ≤ (Fintype.card V + N + 2) ^ C ∧
      sizeQ (zhatRunM K V P vs cover (Fintype.card V) P.S.card (epsN N)).val ≤
        (Fintype.card V + N + 2) ^ C := by
  exact zhatRunM_time_proof repIterM_val repStepM_time Hcv Hct Hlaw Hrow HlawT Hlen K hB

open CriticalCounting.Ising.Cost
open CriticalCounting.Ising.Cost.TimeM
open CriticalCounting.Walks.Cost (sumF tabF sumF_val)
open CritFPTAS.KEnum
open CritFPTAS.MSA (MSAConsts TabParams)
open MSA.FPTASInputQ

/-! ## 1. CONTACT-M and the root value -/

/-- CONTACT-M computes `ContactAsm.contactQE` (from V5). -/
theorem contactQEM_val (Hcv : U_citNM_val) {V : Type} [Fintype V] [DecidableEq V] (p : Prec)
    (n ceK : ℕ) {rt : ℕ} (tab : LocalTable d rt) (hd : 2 ≤ d) (sCard : ℕ) (P : DirectedProblem V d)
    (tabs : ℕ → PublicTable V d) (sEs : (t : ℕ) → SuppEnum (tabs t))
    (lawT : ℕ → Option V → V → Letter d → List V → TimeM ℚ)
    (hT : ∀ t' (i : Fin (tabs t').k) j q c ℓ T, (lawT i.val q c ℓ T).val = (tabs t').law i j q c ℓ T)
    (hk : ∀ t' t'', (tabs t').k = (tabs t'').k) (hn : n = Fintype.card V) (hS : sCard = P.S.card)
    {Lv : ℕ} (x : LPair V d Lv) (t : ℕ) (η : ℚ) :
    (contactQEM p n ceK (locC tab) hd sCard P tabs sEs lawT x t η).val =
      ContactAsm.contactQE hd tab p V P tabs sEs Lv x t η := by
  simp only [contactQEM, val_bind, val_pure]
  rw [compQM_val Hcv p n ceK tab hd sCard P tabs sEs lawT hT hk hn hS x t η true,
    compQM_val Hcv p n ceK tab hd sCard P tabs sEs lawT hT hk hn hS x t η false]
  rfl

/-- The root value of a per-level representation. -/
theorem rootValLM_val {V : Type} [DecidableEq V] {Lv : ℕ} (x : LRep V d Lv) :
    (rootValLM x).val = x.rootVal := by
  unfold rootValLM LRep.rootVal MixRepT.rootVal
  simp only [Costfix.checkedM_eq]
  by_cases h : 0 < Lv
  · simp only [val_bind, dif_pos h, readF, val_charge, sumF_val, mulQ]
  · simp only [val_bind, dif_neg h, val_pure]

/-! ## 2. The run and the value field -/

/-- **The run computes `repZhatE`** (from V12, V15, TM-LAW). -/
theorem zhatRunM_val (Hcv : U_citNM_val) (Hlaw : U_tabLawM_val) (K : MSAConsts d) (V : Type)
    [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (vs : List V) (cover : ∀ v, v ∈ vs) (n sCard : ℕ) (ε : ℚ)
    (hn : n = Fintype.card V) (hS : sCard = P.S.card) :
    (zhatRunM K V P vs cover n sCard ε).val = MSA.repZhatE MSATab.tabQ K V P n ε := by
  have hT : ∀ t' (i : Fin (MSATab.tabQ K.tp V P (fun _ => 0) n (K.c.s d n ε) t').tab.k) j q c ℓ T,
      (MSATab.tabLawM K.tp P n (K.c.s d n ε) i.val q c ℓ T).val =
        (MSATab.tabQ K.tp V P (fun _ => 0) n (K.c.s d n ε) t').tab.law i j q c ℓ T :=
    fun t' i j q c ℓ T => Hlaw K.tp V P (fun _ => 0) n (K.c.s d n ε) j i q c ℓ T
  have hk : ∀ t' t'', (MSATab.tabQ K.tp V P (fun _ => 0) n (K.c.s d n ε) t').tab.k =
      (MSATab.tabQ K.tp V P (fun _ => 0) n (K.c.s d n ε) t'').tab.k := fun _ _ => rfl
  simp only [zhatRunM, val_bind]
  rw [algParM_val]
  simp only [runCoreM, val_bind, val_certify, prepare, storedEnum_eq, storedBalls_eq, mulQ, val_charge]
  erw [rootValLM_val, repIterM_val Hcv K.p n _ K.tab K.hd sCard P _ _ _ hT hk hn hS]
  rfl

/-- **The RUN-M value field** `MSAKit.OK.zhatM_val` (`MSADefs.lean:443`) for `kitQ d`. -/
theorem zhatM_val_kitQ (Hcv : U_citNM_val) (Hlaw : U_tabLawM_val) :
    ∀ (K : MSAConsts d) (x : FPTASInput) (hdeg : DegOK d x) (Tl : List (Fin x.n))
      (u : Fin x.n) (hu : u ∈ Tl.toFinset)
      (hdir : (Tl.toFinset.filter (x.graph.Adj u)).card ≤ d) (ε : ℚ), 0 < ε → ε ≤ 1 → Tl.Nodup →
      ((kitQ d).zhatM K x (MSA.graphSpec x) Tl u ε).val =
        MSA.repZhatE (kitQ d).tabQ K (Fin x.n)
          (DirectedProblem.ofLists x.graph (nblOf x) (nblOf_mem x) (nblOf_nodup x) hdeg
            Tl.toFinset u hu hdir) (Fintype.card (Fin x.n)) ε := by
  intro K x hdeg Tl u hu hdir ε _ _ hnd
  obtain ⟨_, hF⟩ := nbOKM_facts x hdeg Tl u hu hdir hnd
  classical
  show (zhatM K x (MSA.graphSpec x) Tl u ε).val = _
  simp only [zhatM, Costfix.checkedM_eq, val_bind, dif_pos hF,
    storedProblem_eq, lengthL, val_charge]
  rw [zhatRunM_val Hcv Hlaw K (Fin x.n) _ (List.finRange x.n) List.mem_finRange x.n Tl.length ε
    (Fintype.card_fin x.n).symm (List.toFinset_card_of_nodup hnd).symm, Fintype.card_fin]
  rfl

/-! ## 3. The time field -/

/-- `a^C₁ + b + c^C₂ ≤ X^(C₁ + C₂ + 2)` for `a, b, c ≤ X`, `X ≥ 2`. -/
theorem three_le_pow {X a b c C₁ C₂ : ℕ} (hX : 2 ≤ X) (ha : a ≤ X) (hb : b ≤ X) (hc : c ≤ X) :
    a ^ C₁ + b + c ^ C₂ ≤ X ^ (C₁ + C₂ + 2) := by
  have hM : 1 ≤ X ^ (C₁ + C₂) := Nat.one_le_pow _ _ (by omega)
  have h1 : a ^ C₁ ≤ X ^ (C₁ + C₂) :=
    (Nat.pow_le_pow_left ha _).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have h2 : c ^ C₂ ≤ X ^ (C₁ + C₂) :=
    (Nat.pow_le_pow_left hc _).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have h3 : b ≤ X * X ^ (C₁ + C₂) := hb.trans (by nlinarith)
  have he : X ^ (C₁ + C₂ + 2) = X * X * X ^ (C₁ + C₂) := by ring
  rw [he]
  nlinarith

/-- **The RUN-M time field** `MSAKit.OK.zhatM_time` (`MSADefs.lean:453`) for `kitQ d` (from T1,
T10 and `MilestoneA.inputEnc_length_ge_edges`). -/
theorem zhatM_time_kitQ (Hcv : U_citNM_val) (Hct : U_citNM_time) (Hlaw : U_tabLawM_val)
    (Hrow : U_tabRowM_time) (HlawT : U_tabLawM_time) (Hlen : U_tabEnum_length) :
    ∀ K : MSAConsts d, MSA.BoundsK (kitQ d).tabQ K → ∃ C : ℕ, ∀ (x : FPTASInput)
      (Tl : List (Fin x.n)) (u : Fin x.n) (N : ℕ), DegOK d x → Tl.Nodup → u ∈ Tl → 1 ≤ N →
      ((kitQ d).zhatM K x (MSA.graphSpec x) Tl u (epsN N)).time ≤ ((inputEnc x).length + N + 2) ^ C ∧
        sizeQ ((kitQ d).zhatM K x (MSA.graphSpec x) Tl u (epsN N)).val ≤
          ((inputEnc x).length + N + 2) ^ C := by
  intro K hB
  obtain ⟨C₁, h₁⟩ := nbOKM_time (d := d)
  obtain ⟨C₂, h₂⟩ := zhatRunM_time Hcv Hct Hlaw Hrow HlawT Hlen K hB
  refine ⟨C₁ + C₂ + 2, fun x Tl u N _ hnd _ hN => ?_⟩
  have hE := MilestoneA.inputEnc_length_ge_edges x
  set X := (inputEnc x).length + N + 2 with hX
  have hX2 : 2 ≤ X := by omega
  have hnb : (nbOKM d x (MSA.graphSpec x) Tl u).time + (rootSlotsM x (MSA.graphSpec x) Tl).time ≤ X ^ C₁ :=
    (h₁ x Tl u hnd).trans (Nat.pow_le_pow_left (by omega) _)
  have hTl : Tl.length ≤ x.n := by
    simpa using (List.toFinset_card_of_nodup hnd).symm.trans_le (Finset.card_le_univ _)
  show (zhatM K x (MSA.graphSpec x) Tl u (epsN N)).time ≤ X ^ (C₁ + C₂ + 2) ∧
    sizeQ (zhatM K x (MSA.graphSpec x) Tl u (epsN N)).val ≤ X ^ (C₁ + C₂ + 2)
  have hXpos : 1 ≤ X ^ (C₁ + C₂ + 2) := Nat.one_le_pow _ _ (by omega)
  unfold zhatM
  classical
  simp only [Costfix.checkedM_eq]
  by_cases hF : NbFacts d x Tl u
  · obtain ⟨hr₁, hr₂⟩ := h₂ (Fin x.n)
      (DirectedProblem.ofLists x.graph (nblOf x) (nblOf_mem x) (nblOf_nodup x) hF.2.1 Tl.toFinset u hF.2.2.1 hF.2.2.2) (List.finRange x.n) List.mem_finRange N hN (by simp)
    have hS : (DirectedProblem.ofLists x.graph (nblOf x) (nblOf_mem x) (nblOf_nodup x)
        hF.2.1 Tl.toFinset u hF.2.2.1 hF.2.2.2).S.card = Tl.length := List.toFinset_card_of_nodup hnd
    rw [hS, Fintype.card_fin] at hr₁ hr₂
    have hrun : (zhatRunM K (Fin x.n) (DirectedProblem.ofLists x.graph (nblOf x) (nblOf_mem x) (nblOf_nodup x) hF.2.1 Tl.toFinset u hF.2.2.1 hF.2.2.2) (List.finRange x.n) List.mem_finRange x.n Tl.length
        (epsN N)).time ≤ X ^ C₂ := hr₁.trans (Nat.pow_le_pow_left (by omega) _)
    have hsz : sizeQ (zhatRunM K (Fin x.n) (DirectedProblem.ofLists x.graph (nblOf x) (nblOf_mem x) (nblOf_nodup x) hF.2.1 Tl.toFinset u hF.2.2.1 hF.2.2.2) (List.finRange x.n) List.mem_finRange x.n Tl.length
        (epsN N)).val ≤ X ^ C₂ := hr₂.trans (Nat.pow_le_pow_left (by omega) _)
    simp only [time_bind, val_bind, dif_pos hF, time_certify, storedProblem_eq, lengthL, time_charge, val_charge]
    constructor
    · have := three_le_pow (C₁ := C₁) (C₂ := C₂) hX2 (le_refl X) (show Tl.length + 1 ≤ X by omega)
        (le_refl X)
      omega
    · exact hsz.trans (Nat.pow_le_pow_right (by omega) (by omega))
  · simp only [time_bind, val_bind, dif_neg hF, time_pure, val_pure]
    have h3 := three_le_pow (C₁ := C₁) (C₂ := C₂) hX2 (le_refl X) (Nat.zero_le X) (le_refl X)
    constructor
    · omega
    · simp only [sizeQ_zero]; omega

/-! ## 4. The kit -/

/-- **`(kitQ d).OK` from TABLE-CONSTRUCT's field** (`MSATab.tab_uadat_tabQ`, `MSATab.lean`) and
the upstream statements. -/
theorem kitQ_ok_of (Hcv : U_citNM_val) (Hct : U_citNM_time) (Hlaw : U_tabLawM_val)
    (Hrow : U_tabRowM_time) (HlawT : U_tabLawM_time) (Hlen : U_tabEnum_length)
    (htab : ∀ hd : 2 ≤ d, MSA.LiveIn d hd →
      ∃ (r : ℕ) (tab : LocalTable d r) (Km C a CJ : ℝ) (tp : TabParams),
        MSA.UADATBodyVQ hd tab Km C a CJ (MSATab.tabQ (d := d)) tp) :
    (kitQ d).OK :=
  ⟨htab, zhatM_val_kitQ Hcv Hlaw, zhatM_time_kitQ Hcv Hct Hlaw Hrow HlawT Hlen⟩

end CritFPTAS.MSARun
