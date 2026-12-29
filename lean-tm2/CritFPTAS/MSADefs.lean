import CritFPTAS.MilestoneA
import CritFPTAS.PropositionLive
import CritFPTAS.RQ1Final
import CritFPTAS.contactasmFinal
import CritFPTAS.CompCFinal
import CritFPTAS.lopercFinal
import CritFPTAS.engaFinal
import CritFPTAS.ShortShared4AH

/-!
# MS-A closure, part 1: definitions (obligation `msa`; design log `reports/MSA-design.md`)

Source: `reports/MILESTONE-A-STATEMENT.md` §1 (frozen headline `MilestoneAHeadline`), §4.3 (review
C0–C10), §7 (E1–E17); `reports/simplify/COMPUTABLE-SIMPLIFIED.md` §3 Step 8; GAPS.md 2026-12-23
~13:30 (Q1 = D2: `∃ K` in the headline; D-P1: computable procedures take support enumerations).

This file contains **definitions and elementary proved bridges only** (no `sorry`).

## What is fixed here

* `TabParams`, `MSAConsts d`, `κA Δ = MSAConsts (Δ - 1)` — the first-order constant data `K` of the
  headline (E1, E4, E5, E6, E8, E13, E16), `Countable`.
* `TabE`, `TabFamE` — the type of a computable level-table construction **with** its support
  enumeration (D-P1), at a **rational** level accuracy `q`.
* The D-P1 run `linPairE … fptasEstE` (verbatim copies of `linPairT … fptasEstT`,
  `AlgTRun.lean:138–168`, `AlgTBridge.lean:118–150`, threading the enumerations), the input
  parsing `nblOf`, `DegOK`, and the pure core `coreOf` (E17).
* Proof-only objects (noncomputable, never called by the algorithm): the hybrid table family
  `tabsH` (a `TableCon d` agreeing with the computable family at every rational accuracy), and
  the selector-wrapped procedures `contactP`, `compressP` (a `ContactIntProcT`/`CompressProcT`
  that, on the run of `fptasEstT`, calls `contactQE`/`compressQS` with the run's own
  enumerations, recovered from the accuracy argument `η` and the tables).
* `UADATBodyVQ`, `AccK`, `BoundsK`, `LiveIn` — the predicates of the nodes.
* `MSAKit d` and `MSAKit.OK` — the **component interface** (interface-first, LOCAL_WORKFLOW
  §4c): the computable table construction (TABLE-CONSTRUCT) and the per-problem estimator mirror
  (RUN-M, which contains CONTACT-COMPUTABLE, COMPRESS-COMPUTABLE and CITN-M). The final target
  instantiates a fixed `kitQ` (see `MSA.lean`).
* The assembly mirror `coreMOf` and its honest-charging notes are in `MSAMirror.lean` (a
  separate file, so that G3 applies to mirror text only).
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS.MSA

open Finset
open CriticalCounting.Ising.Cost

/-! ## 1. The constant data `K` (first-order, countable) -/

/-- **The table parameters** (MILESTONE-A-STATEMENT.md E4–E6, E16): the readout parameters
`κ c : ℚ`, `B r₁ : ℕ`, the natural cutoff constants `CH CQ` (R3), the UA-DA-T radius `R`, the
natural upper bounds `Cv ≥ ⌈C_v⌉` and `X ≥ C₁·CH` of the rational inner accuracy `ŝ` (E6), and two
spare lists for parameters fixed by TABLE-CONSTRUCT's own design (first-order data only).

**κ rule (MILESTONE-A-STATEMENT.md:233–241; a point of the C0–C10 review of `kitQ`):**
`extraN`, `extraQ` may be read by `kitQ.tabQ`/`kitQ.zhatM` only as numeric constants (bounds,
radii, exponents), never as program codes, lookup tables of answers or interpreter input. They are
to be replaced by named fields when TC-0 freezes. -/
structure TabParams where
  κ : ℚ
  c : ℚ
  B : ℕ
  r₁ : ℕ
  R : ℕ
  CH : ℕ
  CQ : ℕ
  Cv : ℕ
  X : ℕ
  extraN : List ℕ
  extraQ : List ℚ
  deriving DecidableEq

namespace TabParams

/-- The injection into a product of countable types. -/
def toTuple (tp : TabParams) : ℚ × ℚ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℚ :=
  (tp.κ, tp.c, tp.B, tp.r₁, tp.R, tp.CH, tp.CQ, tp.Cv, tp.X, tp.extraN, tp.extraQ)

theorem toTuple_injective : Function.Injective toTuple := by
  intro a b h
  cases a
  cases b
  simp only [toTuple, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  subst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  rfl

instance : Countable TabParams := toTuple_injective.countable

end TabParams

/-- `AlgConsts` is first-order data (four naturals). -/
theorem algConsts_injective :
    Function.Injective (fun c : AlgConsts => (c.Kop, c.Cg, c.Cf, c.Kb)) := by
  intro a b h
  cases a
  cases b
  simp only [Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  subst h1 h2 h3 h4
  rfl

instance : Countable AlgConsts := algConsts_injective.countable

/-- **The constant data of the headline at `d = Δ - 1`** (MILESTONE-A-STATEMENT.md §9 item 3,
"KAPPA-RECORD"): the proof `2 ≤ d` (so the record is empty for `Δ < 3`), the HYP-M local table
(E1), the algorithm constants (E8), the precision record (E13) and the table parameters. -/
structure MSAConsts (d : ℕ) where
  hd : 2 ≤ d
  r : ℕ
  tab : LocalTable d r
  c : AlgConsts
  p : Prec
  tp : TabParams

namespace MSAConsts

variable {d : ℕ}

/-- The injection forgetting the proof field. -/
def toSigma (K : MSAConsts d) : Σ r : ℕ, LocalTable d r × AlgConsts × Prec × TabParams :=
  ⟨K.r, K.tab, K.c, K.p, K.tp⟩

theorem toSigma_injective : Function.Injective (toSigma (d := d)) := by
  intro a b h
  cases a
  cases b
  simp only [toSigma, Sigma.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  subst h1
  simp only [heq_eq_eq, Prod.mk.injEq] at h2
  obtain ⟨h3, h4, h5, h6⟩ := h2
  subst h3 h4 h5 h6
  rfl

instance : Countable (MSAConsts d) := toSigma_injective.countable

end MSAConsts

/-- **The constant type of the headline** (`MilestoneAHeadline κA fptasCore fptasCoreM`). -/
abbrev κA (Δ : ℕ) : Type := MSAConsts (Δ - 1)

instance (Δ : ℕ) : Countable (κA Δ) := inferInstanceAs (Countable (MSAConsts (Δ - 1)))

/-! ## 2. Computable level tables with their support enumerations -/

/-- A public table together with a support enumeration (D-P1). -/
structure TabE (V : Type) [DecidableEq V] (d : ℕ) where
  tab : PublicTable V d
  enum : KEnum.SuppEnum tab

/-- **A level-table construction at rational accuracy, with enumerations** (TABLE-CONSTRUCT's
deliverable type): parameters, problem, `D⁺`, size `n`, rational level accuracy `q`, level `t`. -/
abbrev TabFamE (d : ℕ) : Type 1 :=
  TabParams → (V : Type) → [Fintype V] → [DecidableEq V] → DirectedProblem V d → (V → ℚ) →
    ℕ → ℚ → ℕ → TabE V d

/-! ## 3. The D-P1 run and the pure core -/

section Run

variable {d : ℕ}

/-- `linPairT` (`AlgTRun.lean:138`) with the level tables' enumerations threaded. -/
def linPairE (ci : ContactAsm.ContactIntProcE d) (linOracle : LinOracleProcT d) (V : Type)
    [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (tabs : ℕ → PublicTable V d)
    (sEs : (t : ℕ) → KEnum.SuppEnum (tabs t)) {Lv : ℕ} (x : LPair V d Lv) (η : ℚ) :
    LPair V d Lv :=
  (fun t => linOracle V (ci V P tabs sEs Lv x t η).1 t η,
    fun t => linOracle V (ci V P tabs sEs Lv x t η).2 t η)

/-- `compressPairT` (`AlgTRun.lean:146`) with the enumerations threaded. -/
def compressPairE (cp : CompC.CompressProcS d) (V : Type) [Fintype V] [DecidableEq V]
    (P : DirectedProblem V d) (tabs : ℕ → PublicTable V d)
    (sEs : (t : ℕ) → KEnum.SuppEnum (tabs t)) {Lv : ℕ} (m : LPair V d Lv) (η : ℚ) :
    LPair V d Lv :=
  (fun t => cp V P (tabs t) (sEs t) t (m.1 t) η, fun t => cp V P (tabs t) (sEs t) t (m.2 t) η)

/-- `repStepT` (`AlgTRun.lean:153`) with the enumerations threaded. -/
def repStepE (cp : CompC.CompressProcS d) (linOracle : LinOracleProcT d)
    (ci : ContactAsm.ContactIntProcE d) (V : Type) [Fintype V] [DecidableEq V]
    (P : DirectedProblem V d) (tabs : ℕ → PublicTable V d)
    (sEs : (t : ℕ) → KEnum.SuppEnum (tabs t)) {Lv : ℕ} (R γ ηL ηC : ℚ) (p : LPair V d Lv) :
    LPair V d Lv :=
  compressPairE cp V P tabs sEs
    (mixPairL γ p (linPairE ci linOracle V P tabs sEs (scalePairL R p) ηL)) ηC

/-- `repIterT` (`AlgTRun.lean:160`) with the enumerations threaded. -/
def repIterE (cp : CompC.CompressProcS d) (linOracle : LinOracleProcT d)
    (ci : ContactAsm.ContactIntProcE d) (V : Type) [Fintype V] [DecidableEq V]
    (P : DirectedProblem V d) (tabs : ℕ → PublicTable V d)
    (sEs : (t : ℕ) → KEnum.SuppEnum (tabs t)) (Lv : ℕ) (R γ ηL ηC : ℚ) :
    ℕ → LPair V d Lv
  | 0 => (LRep.zero, LRep.zero)
  | j + 1 => repStepE cp linOracle ci V P tabs sEs R γ ηL ηC
      (repIterE cp linOracle ci V P tabs sEs Lv R γ ηL ηC j)

/-- The run's level tables at `(P, n, ε)`: `D⁺ = dampQ`, level accuracy `c.s d n ε`. -/
def runTabs (T : TabFamE d) (K : MSAConsts d) (V : Type) [Fintype V] [DecidableEq V]
    (P : DirectedProblem V d) (n : ℕ) (ε : ℚ) (t : ℕ) : TabE V d :=
  T K.tp V P (DampQ.dampQ V P n) n (K.c.s d n ε) t

/-- **`repZhatT` (`AlgTBridge.lean:118`) for the concrete procedures and the computable tables**:
`D⁺ := dampQ`, the level tables and enumerations from `T` at level accuracy `c.s d n ε`,
`contactQE`, `compressQS`, `lmoPerc` at the precision `K.p`. -/
def repZhatE (T : TabFamE d) (K : MSAConsts d) (V : Type) [Fintype V] [DecidableEq V]
    (P : DirectedProblem V d) (n : ℕ) (ε : ℚ) : ℚ :=
  K.c.R d n ε * (repIterE (CompC.compressQS K.p) LOPerc.lmoPerc
    (ContactAsm.contactQE K.hd K.tab K.p) V P (fun t => (runTabs T K V P n ε t).tab)
    (fun t => (runTabs T K V P n ε t).enum) n (K.c.R d n ε) (K.c.gamma d n ε)
    (K.c.etaLT d n ε) (K.c.etaCT d n ε) (K.c.steps d n ε)).2.rootVal

/-- `zhatFamT` (`AlgTBridge.lean:128`) with `repZhatE`. -/
def zhatFamE (T : TabFamE d) (K : MSAConsts d) {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (nbl : V → List V)
    (hnbl : ∀ v u, u ∈ nbl v ↔ G.Adj v u) (hnodup : ∀ v, (nbl v).Nodup)
    (hdeg : ∀ v, (nbl v).length ≤ d + 1) (ε : ℚ) : Finset V → V → ℚ :=
  fun T' u =>
    if h : u ∈ T' ∧ (T'.filter (G.Adj u)).card ≤ d then
      repZhatE T K V (DirectedProblem.ofLists G nbl hnbl hnodup hdeg T' u h.1 h.2)
        (Fintype.card V) ε
    else 0

/-- `fptasEstT` (`AlgTBridge.lean:141`) with `zhatFamE`. -/
def fptasEstE (T : TabFamE d) (K : MSAConsts d) {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (nbl : V → List V)
    (hnbl : ∀ v u, u ∈ nbl v ↔ G.Adj v u) (hnodup : ∀ v, (nbl v).Nodup)
    (hdeg : ∀ v, (nbl v).length ≤ d + 1) (order : List V) (ε : ℚ) : ℚ :=
  zEstQ (lamcQ d) nbl (zhatFamE T K G nbl hnbl hnodup hdeg (epsRound ε)) Finset.univ order

end Run

/-! ### Input parsing -/

namespace FPTASInputQ

/-- The neighbour list of `v` in `x.graph`, in the order of `Fin x.n`. -/
def nblOf (x : FPTASInput) (v : Fin x.n) : List (Fin x.n) :=
  (List.finRange x.n).filter fun u => decide (x.graph.Adj v u)

theorem nblOf_mem (x : FPTASInput) (v u : Fin x.n) : u ∈ nblOf x v ↔ x.graph.Adj v u := by
  simp [nblOf, List.mem_filter, List.mem_finRange]

theorem nblOf_nodup (x : FPTASInput) (v : Fin x.n) : (nblOf x v).Nodup :=
  (List.nodup_finRange x.n).filter _

/-- The degree check on the neighbour lists. -/
def DegOK (d : ℕ) (x : FPTASInput) : Prop := ∀ v : Fin x.n, (nblOf x v).length ≤ d + 1

instance (d : ℕ) (x : FPTASInput) : Decidable (DegOK d x) := by
  unfold DegOK
  infer_instance

end FPTASInputQ

open FPTASInputQ

/-- **The pure computable core** (MILESTONE-A-STATEMENT.md E17): on inputs passing the degree
check with `m ≥ 1`, the estimator `fptasEstE` on `x.graph` along `List.finRange x.n` at accuracy
`1/m`; `0` otherwise. -/
def coreOf {d : ℕ} (T : TabFamE d) (K : MSAConsts d) (x : FPTASInput) : ℚ :=
  if h : DegOK d x ∧ 1 ≤ x.m then
    fptasEstE T K x.graph (nblOf x) (nblOf_mem x) (nblOf_nodup x) h.1 (List.finRange x.n)
      (1 / (x.m : ℚ))
  else 0

/-! ## 4. Proof-only objects -/

section ProofOnly

variable {d : ℕ}

/-- A rational representative of a real accuracy: `s` itself if `s` is rational, otherwise a
rational in `(s/2, s)` (any choice; `0` if none exists, i.e. `s ≤ 0`). -/
noncomputable def qOf (s : ℝ) : ℚ := by
  classical
  exact if h : ∃ q : ℚ, (q : ℝ) = s then h.choose
    else if h' : ∃ q : ℚ, s / 2 < q ∧ (q : ℝ) < s then h'.choose else 0

theorem qOf_cast (q : ℚ) : qOf (q : ℝ) = q := by
  classical
  have h : ∃ q' : ℚ, (q' : ℝ) = q := ⟨q, rfl⟩
  unfold qOf
  rw [dif_pos h]
  exact_mod_cast h.choose_spec

/-- **The hybrid table family** (proof-only): the computable tables at the rational
representative of the accuracy. -/
noncomputable def tabsH (T : TabFamE d) (tp : TabParams) : TableCon d :=
  fun {V} _ _ P Dp n s t => (T tp V P Dp n (qOf s) t).tab

theorem tabsH_cast (T : TabFamE d) (tp : TabParams) {V : Type} [Fintype V] [DecidableEq V]
    (P : DirectedProblem V d) (Dp : V → ℚ) (n : ℕ) (q : ℚ) (t : ℕ) :
    tabsH T tp P Dp n (q : ℝ) t = (T tp V P Dp n q t).tab := by
  simp only [tabsH, qOf_cast]

/-- **The contact selector** (proof-only): if the accuracy `η` is the run's `c.etaLT` at some
`ε ∈ (0,1]` and the tables are the run's tables at that `ε`, the run's own enumerations;
otherwise `Finset.toList`. -/
noncomputable def selI (T : TabFamE d) (K : MSAConsts d) (V : Type) [Fintype V] [DecidableEq V]
    (P : DirectedProblem V d) (tabs : ℕ → PublicTable V d) (η : ℚ) :
    (t : ℕ) → KEnum.SuppEnum (tabs t) := by
  classical
  exact if h : ∃ ε : ℚ, 0 < ε ∧ ε ≤ 1 ∧ η = K.c.etaLT d (Fintype.card V) ε ∧
      tabs = fun t => (runTabs T K V P (Fintype.card V) ε t).tab then
    fun t => cast (congrArg (fun f : ℕ → PublicTable V d => KEnum.SuppEnum (f t))
      h.choose_spec.2.2.2.symm) (runTabs T K V P (Fintype.card V) h.choose t).enum
    else fun t => CITN.suppEnumOf (tabs t)

/-- **The compression selector** (proof-only): as `selI`, from `η = c.etaCT` and the level. -/
noncomputable def selC (T : TabFamE d) (K : MSAConsts d) (V : Type) [Fintype V] [DecidableEq V]
    (P : DirectedProblem V d) (𝔗 : PublicTable V d) (t : ℕ) (η : ℚ) : KEnum.SuppEnum 𝔗 := by
  classical
  exact if h : ∃ ε : ℚ, 0 < ε ∧ ε ≤ 1 ∧ η = K.c.etaCT d (Fintype.card V) ε ∧
      𝔗 = (runTabs T K V P (Fintype.card V) ε t).tab then
    cast (congrArg KEnum.SuppEnum h.choose_spec.2.2.2.symm)
      (runTabs T K V P (Fintype.card V) h.choose t).enum
    else CITN.suppEnumOf 𝔗

/-- **The selector-wrapped contact procedure** (proof-only). -/
noncomputable def contactP (T : TabFamE d) (K : MSAConsts d) : ContactIntProcT d :=
  fun V _ _ P tabs Lv x t η =>
    ContactAsm.contactQE K.hd K.tab K.p V P tabs (selI T K V P tabs η) Lv x t η

/-- **The selector-wrapped compression procedure** (proof-only). -/
noncomputable def compressP (T : TabFamE d) (K : MSAConsts d) : CompressProcT d :=
  fun V _ _ P 𝔗 t m η => CompC.compressQS K.p V P 𝔗 (selC T K V P 𝔗 t η) t m η

/-- The D-P1 contact spec gives the V3 spec of every argument-dependent selection. -/
theorem contactIntSpecTAt_of_E {hd : 2 ≤ d} {rt : ℕ} {tab : LocalTable d rt} {a CJ : ℝ}
    {k₀ : ℕ} {ci : ContactAsm.ContactIntProcE d} (h : ContactAsm.ContactIntSpecTEAt hd tab a CJ k₀ ci)
    (sel : (V : Type) → [Fintype V] → [DecidableEq V] → DirectedProblem V d →
      (tabs : ℕ → PublicTable V d) → ℚ → (t : ℕ) → KEnum.SuppEnum (tabs t)) :
    ContactIntSpecTAt hd tab a CJ k₀
      (fun V _ _ P tabs Lv x t η => ci V P tabs (sel V P tabs η) Lv x t η) := by
  obtain ⟨C, hC⟩ := h
  exact ⟨C, fun V _ _ P tabs Lv x t η ρ => hC V P tabs (sel V P tabs η) Lv x t η ρ⟩

/-- The D-P1 endpoint clause gives the V3 one for every argument-dependent selection. -/
theorem contactEndpointAt_of_E {a CJ : ℝ} {k₀ : ℕ} {ci : ContactAsm.ContactIntProcE d}
    (h : ContactAsm.ContactEndpointEAt a CJ k₀ ci)
    (sel : (V : Type) → [Fintype V] → [DecidableEq V] → DirectedProblem V d →
      (tabs : ℕ → PublicTable V d) → ℚ → (t : ℕ) → KEnum.SuppEnum (tabs t)) :
    ContactEndpointAt a CJ k₀
      (fun V _ _ P tabs Lv x t η => ci V P tabs (sel V P tabs η) Lv x t η) := by
  obtain ⟨C, hC⟩ := h
  exact ⟨C, fun V _ _ P tabs Lv x t η ρ => hC V P tabs (sel V P tabs η) Lv x t η ρ⟩

/-- The S-compression spec gives the V3 spec of every argument-dependent selection. -/
theorem compressSpecTAt_of_S' (hd : 2 ≤ d) {a CJ : ℝ} {k₀ : ℕ} {cp : CompC.CompressProcS d}
    (sel : (V : Type) → [Fintype V] → [DecidableEq V] → DirectedProblem V d →
      (𝔗 : PublicTable V d) → ℕ → ℚ → KEnum.SuppEnum 𝔗)
    (h : CompC.CompressSpecTAtS hd a CJ k₀ cp) :
    CompressSpecTAt hd a CJ k₀ (fun V _ _ P 𝔗 t m η => cp V P 𝔗 (sel V P 𝔗 t η) t m η) := by
  obtain ⟨C, hC⟩ := h
  exact ⟨C, fun V _ _ P 𝔗 t m η hη htc hm hg => hC V P 𝔗 (sel V P 𝔗 t η) t m η hη htc hm hg⟩

end ProofOnly

/-! ## 5. Node predicates -/

section Preds

variable {d : ℕ}

/-- **UA-DA-T for a computable table family at rational accuracies** (`UADATBodyV`,
`RQ1Defs.lean:186`, verbatim, with `s` replaced by a rational `q` and the tables by
`T tp V P Dp (card V) q t`). -/
def UADATBodyVQ (hd : 2 ≤ d) {r : ℕ} (tab : LocalTable d r) (Km C a CJ : ℝ) (T : TabFamE d)
    (tp : TabParams) : Prop :=
  1 ≤ Km ∧ 0 ≤ C ∧ 0 < a ∧ 0 ≤ CJ ∧
    (∀ (V : Type) [DecidableEq V] (P : DirectedProblem V d),
      MomentBound (P.toTree hd) Km (P.tableFactor tab)) ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (Dp : V → ℚ) (q : ℚ),
      0 < q → q < 1 / 2 → P.DampSandwich (fun v => (Dp v : ℝ)) (Fintype.card V) →
      (∀ t, TableRes C a CJ (Fintype.card V) (q : ℝ) (T tp V P Dp (Fintype.card V) q t).tab) ∧
      ∃ av vv : Fn d, av 0 (hroot d) = 1 ∧
        InGaugeL P (fun t => (T tp V P Dp (Fintype.card V) q t).tab)
          (gaugeExp C (Fintype.card V) (q : ℝ)) av ∧
        InGaugeL P (fun t => (T tp V P Dp (Fintype.card V) q t).tab)
          (gaugeExp C (Fintype.card V) (q : ℝ)) vv ∧
        LevelApprox (P.toTree hd) (P.tableFactor tab) av vv (q : ℝ)

/-- **Accuracy of the selector-wrapped run** (the conclusion of `algorithmT_accuracy_v3V`,
`RQ1Final.lean:522`, for the concrete procedures and the hybrid tables). -/
def AccK (T : TabFamE d) (K : MSAConsts d) : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (nbl : V → List V) (hnbl : ∀ v u, u ∈ nbl v ↔ G.Adj v u) (hnodup : ∀ v, (nbl v).Nodup)
    (hdeg : ∀ v, (nbl v).length ≤ d + 1) (order : List V), (∀ v, v ∈ order) → order.Nodup →
    ∀ ε : ℚ, 0 < ε → ε ≤ 1 →
    |((fptasEstT K.c (tabsH T K.tp) DampQ.dampQ (compressP T K) LOPerc.lmoPerc (contactP T K)
        G nbl hnbl hnodup hdeg order ε : ℚ) : ℝ) / Z G (lamc d) Finset.univ - 1| ≤ ε

/-- **The run bounds the time proofs may use** (RunPolyBoundT, `AlgTCost.lean:161`;
RunEndpointBoundT, `SpecV3Endpoint.lean:135`; the resources `TableRes` of the computable tables at
rational accuracies, `UADAT.lean:46`), with `1 ≤ Kop`, `1 ≤ Kb`. -/
def BoundsK (T : TabFamE d) (K : MSAConsts d) : Prop :=
  1 ≤ K.c.Kop ∧ 1 ≤ K.c.Kb ∧
    (∃ D : ℕ, RunPolyBoundT K.c (tabsH T K.tp) (compressP T K) LOPerc.lmoPerc (contactP T K) D) ∧
    (∃ D : ℕ,
      RunEndpointBoundT K.c (tabsH T K.tp) (compressP T K) LOPerc.lmoPerc (contactP T K) D) ∧
    ∃ C a CJ : ℝ, ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d)
      (Dp : V → ℚ) (q : ℚ), 0 < q → q < 1 / 2 →
      P.DampSandwich (fun v => (Dp v : ℝ)) (Fintype.card V) →
      ∀ t, TableRes C a CJ (Fintype.card V) (q : ℝ) (T K.tp V P Dp (Fintype.card V) q t).tab

/-- **The analytic inputs of the live capstone** (`proposition_accuracy_livePos`, `ShortShared4Live.lean`): some
quadrature with the primed (I2), (V9) and (V6) + readout, the readout asked on the nonempty paths only
(`ShortShared4.V6ReadoutHyp2OnqPos`; root patch V41-6, `reports/V41ROOT-design.md`, `reports/COMP2-V41-design.md`
§7). -/
def LiveIn (d : ℕ) (hd : 2 ≤ d) : Prop :=
  ∃ (m : ℕ) (Qd : AH.Quadrature d m), AH.I2Hypq d Qd ∧ AH.V9Hypq d hd ∧
    ShortShared4.V6ReadoutHyp2OnqPos d hd Qd AH.admCard

end Preds

/-! ## 6. The component interface (interface-first) -/

/-- Stored neighbour lists, adjacency bits and predecessor-deleted slot rows.
The sole constructor in the charged assembly is graphM. -/
abbrev GraphRows (x : FPTASInput) :=
  (Fin x.n → List (Fin x.n)) × (Fin x.n → Fin x.n → Bool × List (Fin x.n))

/-- Proof-side specification of the graph store. -/
def rowsOf (x : FPTASInput) : GraphRows x :=
  (nblOf x, fun v w => (decide (x.graph.Adj v w), (nblOf x v).erase w))

abbrev PaidGraph (x : FPTASInput) := { g : GraphRows x // g = rowsOf x }

def graphSpec (x : FPTASInput) : PaidGraph x := ⟨rowsOf x, rfl⟩

/-- **The components still to be written as fixed definitions**:
* `tabQ` — TABLE-CONSTRUCT: the computable HYP-M/readout level tables with enumerations;
* `zhatM` — RUN-M: the TimeM mirror of `repZhatE` on the input graph, from the raw atoms
  `(x, g, Tl, u)` (the graph store, the current set as a list, the root), at accuracy `ε`.
  It contains the mirrors of the four procedures (`dampQM`, `lmoPercM` exist; `contactQE`,
  `compressQS` mirrors over CITN-M are CONTACT-COMPUTABLE and COMPRESS-COMPUTABLE) and of the tables. -/
structure MSAKit (d : ℕ) where
  tabQ : TabFamE d
  zhatM : MSAConsts d → (x : FPTASInput) → PaidGraph x → List (Fin x.n) →
    Fin x.n → ℚ → TimeM ℚ

/-- **The interface the components must meet** (frozen; discharged by TABLE-CONSTRUCT and RUN-M
for the fixed `kitQ`). A time clause about an arbitrary field is vacuous by itself
(`AlgTVac.givenMirror_vacuous`): the content is in the fixed `kitQ` whose text is reviewed
(C0–C10); this structure only fixes what the assembly uses. -/
structure MSAKit.OK {d : ℕ} (kit : MSAKit d) : Prop where
  /-- TABLE-CONSTRUCT (accuracy side): from the live analytic inputs, UA-DA-T holds for the
  computable tables at some first-order parameters. The live inputs are stated for the
  `Finset.toList` port and ball order; TABLE-CONSTRUCT meets this clause by transfer on live
  contexts (TC-4, reports/MSA-design.md §3.2 and Review round 1), not by changing `LiveIn`. -/
  tab_uadat : ∀ hd : 2 ≤ d, LiveIn d hd →
    ∃ (r : ℕ) (tab : LocalTable d r) (Km C a CJ : ℝ) (tp : TabParams),
      UADATBodyVQ hd tab Km C a CJ kit.tabQ tp
  /-- RUN-M value: on the input graph, with the true neighbour lists, a duplicate-free current
  list and the root conditions of `zhatFamE`, at every accuracy `ε ∈ (0,1]` (the assembly calls
  it only at `epsRound (1/m)`, `m ≥ 1`), the mirror computes `repZhatE`. -/
  zhatM_val : ∀ (K : MSAConsts d) (x : FPTASInput) (hdeg : DegOK d x) (Tl : List (Fin x.n))
    (u : Fin x.n) (hu : u ∈ Tl.toFinset)
    (hdir : (Tl.toFinset.filter (x.graph.Adj u)).card ≤ d) (ε : ℚ), 0 < ε → ε ≤ 1 → Tl.Nodup →
    (kit.zhatM K x (graphSpec x) Tl u ε).val =
      repZhatE kit.tabQ K (Fin x.n)
        (DirectedProblem.ofLists x.graph (nblOf x) (nblOf_mem x) (nblOf_nodup x) hdeg
          Tl.toFinset u hu hdir) (Fintype.card (Fin x.n)) ε
  /-- RUN-M time and output size: under the run bounds, polynomial in the input length and `N`,
  at accuracy `1/N`, on every call the assembly makes (the size bound is needed because the
  assembly multiplies the answers: `mulQ` charges `(sizeQ a + sizeQ b + 1)²`). -/
  zhatM_time : ∀ K : MSAConsts d, BoundsK kit.tabQ K → ∃ C : ℕ, ∀ (x : FPTASInput)
    (Tl : List (Fin x.n)) (u : Fin x.n) (N : ℕ), DegOK d x → Tl.Nodup → u ∈ Tl → 1 ≤ N →
    (kit.zhatM K x (graphSpec x) Tl u (epsN N)).time ≤ ((inputEnc x).length + N + 2) ^ C ∧
      sizeQ (kit.zhatM K x (graphSpec x) Tl u (epsN N)).val ≤ ((inputEnc x).length + N + 2) ^ C

end CritFPTAS.MSA
