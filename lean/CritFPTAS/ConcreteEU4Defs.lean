import CritFPTAS.ConcreteCA1Defs
import CritFPTAS.SCStopsFinal
import CritFPTAS.SCB26Final
import CritFPTAS.SCLevelsFinal

/-!
# ConcreteD v4, F8 (`EUOkFam`): definitions, fixed `ℰ_U` family and node shapes (`ConcreteEU4Defs`, sorry-free)

Line `euok4` (owner decision: unowned input F8 `ConcreteC4.EUOkFam` goes to ConcreteD v4); design report
`reports/EUOK4-design.md`. Re-points the v3 stops route (`ConcreteBN_euOk_of_sys`, `ConcreteD.StopsRed`,
`ConcreteDN_*_sys`) to READOUT-ASM v4.1 (`ConcreteC4.EUOkFam` at `tS = 1`, `ConcreteCA1.famCA1`) and wires it
through the root SC-STOPS export `SCStops.u7m3` and the root SC-LEVELS theorems `SCLevels.lv_n5`, `lv_n9w`,
`lv_n17`. Sorry-free: definitions, `Prop`-valued statements and short glue lemmas only. Imports root modules only.

## Two-layer architecture
* **Layer 1 (direct stops reduction → `EUOkFam`, 0 open nodes):** from a constant package `c : StopsCst` with
  `c.Side d ∧ c.Thr d`, a rate `κU ∈ (0, κ₀Of d c hSide]`, caps `Cm Cp`, and a stop-source family `src`
  satisfying `StopsSrcFam` (the v3 pass-through bundles `ProjU6Side`, `ShortSide`, `WinSide`, `SrcLevels`),
  discharges the 7 structural/measurability facts (`stops_struct4`, reusing the 7 v3 `ConcreteDN_*_sys` proofs),
  applies root `SCStops.u7m3`, and applies v3 `ConcreteB.euOk_of_sys_proof` (`euOk_of_sys4`) to conclude:
  1. `ConcreteC4.EUOkFam F tS (euFam4 F c κU Cm Cp src)` (exact consumer of `ConcreteC4.concreteC4` at `tS = 1`
     and `ConcreteCA1.TgtKBD` at `famCA1 hd S CD`);
  2. full `U7M3Concl` (`(M3a)`, `(M3b)`, `(U7a)`, `(U7b)`) at every bare-live word (for ConcreteC stage 2 S2-ENV
     and S2-TIES);
  3. R4 finite-valuedness in `η` (`eu_finite_eta`, for ConcreteC stage 2 S2-INT).
* **Layer 2 (SC-LEVELS discharge of `SrcLevels`):** decomposes all 6 conjuncts of `SrcLevels` on
  `SCB26.jointLaw2` via 5 nodes (`kl_lift_jointLaw2`, `fcount_of_n5`, `rhocount_of_n5`, `n15_of_muC`,
  `n9p_of_lvn9w`, `n17_of_lvn17`) into primitive row/record properties on `SCCutsPre.muC P.GS d`. The 5 internal
  output constants `(C5, Crho, C9, c17, C17)` are updated via `withLevelsCst`, which preserves `c.Side`, `c.Thr`,
  all slot properties, and `euFam4` definitionally (`rfl`).

## Named slot properties left for CA-1 / upstream owners (LOCAL_WORKFLOW §2.6)
Since `ConcreteCA1.Slot` is still a parameter (CA-1's true slot is being defined now), every target at `famCA1`
is stated at a general slot `S` under explicit named slot properties (independent of ConcreteD's `CD`):
* `SrcRateOK S.D.Src cU CU` and `ZLe d Z_lv S.D.Src.Zfam` — constants coupling (`S.D.Src` set by CA-1/ConcreteC);
* `ConcreteD.ProjU6Side` (`U6In`, `K5Bd`, `JCard`) — CA-1 concrete `U, Ψ, J` + SC-PROJECTION `k4U`/`k5` + SC-STOPS
  owned `LipU6`;
* `ConcreteD.ShortSide` (`Z10Scal`, `Z2Iface`, `ExtraIface`) — CA-1 concrete `scal, bstar, extra` + SC-SHORTENING
  `z10`/`z2` + SC-LEVELS `(N3)`/`V₀`;
* `ConcreteD.WinSide` (`SpanLe`, `MultBd`, `OffCount`) — CA-1 D6 window keys;
* `StopRowsGeom` (`RowOK`, `y = []`, per-family pivot multiplicity `≤ m0`, `JInTree`, `SpanGe`) — CA-1 D6 stop rows;
* `StopEllOnS` (`P.S`-locality of clamped `ellRaw`, `ellRRaw`) — CA-1 (exact analogue of `ConcreteD4.EllOnS4`);
* `StopRowsN17` (`(N3)` second estimate, `(P1)` actual-cap completion, per-family `(N15)` on long rows) — CA-1
  rows + SC-LEVELS LV-N15;
* `StopPerLevelN15MuC` (per-level `(N15)` at `obs` and `presU5` on `muC P.GS d`) — SC-LEVELS LV-N15 at the D6 stop
  records.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.ConcreteEU4

open Finset Real MeasureTheory
open CritFPTAS.SC.Phi
open CritFPTAS.SCB25
open CritFPTAS.AH
open CritFPTAS.ReadoutAsm (Par Instc)
open CritFPTAS.ReadoutAsm4 (Fam4 InstOK4)
open CritFPTAS.ConcreteD (StopsSrc StopsDat datOf sysOf SyOf StopsCst StopsBundle StopsMeas
  ProjU6Side ShortSide WinSide SrcLevels bbOf bv)
open CritFPTAS.ConcreteC4 (EUFam4 EUFamF EUOkFam)
open CritFPTAS.ConcreteCA1 (Slot famCA1)

/-! ## 1. Fixed SC-STOPS output constants (constants first, from root `SCStops.u7m3`) -/

section ExportConsts

/-- Apply root `SCStops.u7m3` to a `StopsCst` satisfying `StopsCst.Side d c`. -/
theorem u7m3_at {d : ℕ} (c : StopsCst) (hSide : c.Side d) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κU : ℝ, 0 < κU → κU ≤ κ₀ →
      ∃ cU CU CM3 CU7 : ℝ, 0 < cU ∧ 0 < CU ∧ 0 ≤ CM3 ∧ 0 ≤ CU7 ∧
        ∀ {Ω ι Λ Y Ex P K : Type} [Fintype Ω] [Fintype ι] [Fintype Λ] [Fintype Ex] [Nonempty Ex]
          [Fintype P] [Fintype K] [DecidableEq Y] [DecidableEq P] [DecidableEq K]
          (μ : Ω → ℝ) (X : SCStops.Sys Ω ι Λ Y Ex P K) (Z Yb : ℝ),
          SCStops.IsProb μ → 0 ≤ Z → 0 ≤ Yb →
          X.U6In d c.A0 c.Ce c.eps c.lo c.hi →
          (∀ k, X.U3In c.CB c.M c.Nst c.Cobs c.Cg c.bp c.C5 c.C15 c.κN
            (univ.filter (fun i => X.win i = k)) μ Z) →
          (∀ k, X.U5In d c.A0 c.M c.Nst c.M1 c.CK c.α c.ω c.CJ c.b c.Crho c.C9 c.c1 c.c2 c.C15
            c.Cg c.κN (univ.filter (fun i => X.win i = k)) μ Z) →
          X.M3In d c.Cb c.Kmult c.c0 →
          X.U7In d μ c.ε' c.κ' c.c17 c.C17 c.CZ2 c.Cx c.ηx Z Yb →
          X.U7M3Concl d c.CB c.M c.Nst c.β c.κ c.κ₁ κU c.δ' c.ε' c.κ'' c.Kw c.Cb c.δW μ Z Yb
            cU CU CM3 CU7 := by
  obtain ⟨hM, hβ, hκ, hκκ, hκN, hCg, hMCg, hCobs, hbp, hC5, hC15, hd, hA0, hA0M, hM1, heps,
    hCK, hCKe, hω, hb, hbA, hbM, hbc, hc2, hεA, hCrho, hCJ, hC9, hKw, hCb, hδW, hδκ, hκ'',
    hδ'0, hδ', hc17, hC17, hCZ2, hCx, hηx, hηδ⟩ := hSide
  exact SCStops.u7m3 d c.CB c.M c.Nst c.A0 c.M1 c.Ce c.eps c.β c.κ c.κ₁ c.lo c.hi c.Cobs c.Cg
    c.bp c.C5 c.C15 c.κN c.CK c.α c.ω c.CJ c.b c.Crho c.C9 c.c1 c.c2 c.Kw c.Cb c.δW c.δ' c.ε'
    c.κ'' c.κ' c.c17 c.C17 c.CZ2 c.Cx c.ηx c.Kmult c.c0 hM hβ hκ hκκ hκN hCg hMCg hCobs hbp
    hC5 hC15 hd hA0 hA0M hM1 heps hCK hCKe hω hb hbA hbM hbc hc2 hεA hCrho hCJ hC9 hKw hCb hδW
    hδκ hκ'' hδ'0 hδ' hc17 hC17 hCZ2 hCx hηx hηδ

/-- The fixed (U5) rate threshold `κ₀ > 0` produced by `SCStops.u7m3` (depends only on `d, c`). -/
def κ₀Of (d : ℕ) (c : StopsCst) (hSide : c.Side d) : ℝ :=
  (u7m3_at c hSide).choose

theorem κ₀Of_pos (d : ℕ) (c : StopsCst) (hSide : c.Side d) : 0 < κ₀Of d c hSide :=
  (u7m3_at c hSide).choose_spec.1

/-- The fixed (U7b) rate `c_U > 0` produced by `SCStops.u7m3` at `κU ∈ (0, κ₀Of]`. -/
def cUOf (d : ℕ) (c : StopsCst) (hSide : c.Side d) (κU : ℝ) (hκ0 : 0 < κU)
    (hκ1 : κU ≤ κ₀Of d c hSide) : ℝ :=
  ((u7m3_at c hSide).choose_spec.2 κU hκ0 hκ1).choose

/-- The fixed (U7b) prefactor `C_U > 0` produced by `SCStops.u7m3` at `κU ∈ (0, κ₀Of]`. -/
def CUOf (d : ℕ) (c : StopsCst) (hSide : c.Side d) (κU : ℝ) (hκ0 : 0 < κU)
    (hκ1 : κU ≤ κ₀Of d c hSide) : ℝ :=
  ((u7m3_at c hSide).choose_spec.2 κU hκ0 hκ1).choose_spec.choose

/-- The fixed (M3b) constant `C_M3 ≥ 0` produced by `SCStops.u7m3`. -/
def CM3Of (d : ℕ) (c : StopsCst) (hSide : c.Side d) (κU : ℝ) (hκ0 : 0 < κU)
    (hκ1 : κU ≤ κ₀Of d c hSide) : ℝ :=
  ((u7m3_at c hSide).choose_spec.2 κU hκ0 hκ1).choose_spec.choose_spec.choose

/-- The fixed (U7a) constant `C_U7 ≥ 0` produced by `SCStops.u7m3`. -/
def CU7Of (d : ℕ) (c : StopsCst) (hSide : c.Side d) (κU : ℝ) (hκ0 : 0 < κU)
    (hκ1 : κU ≤ κ₀Of d c hSide) : ℝ :=
  ((u7m3_at c hSide).choose_spec.2 κU hκ0 hκ1).choose_spec.choose_spec.choose_spec.choose

theorem cUOf_pos (d : ℕ) (c : StopsCst) (hSide : c.Side d) (κU : ℝ) (hκ0 : 0 < κU)
    (hκ1 : κU ≤ κ₀Of d c hSide) : 0 < cUOf d c hSide κU hκ0 hκ1 :=
  ((u7m3_at c hSide).choose_spec.2 κU hκ0 hκ1).choose_spec.choose_spec.choose_spec.choose_spec.1

theorem CUOf_pos (d : ℕ) (c : StopsCst) (hSide : c.Side d) (κU : ℝ) (hκ0 : 0 < κU)
    (hκ1 : κU ≤ κ₀Of d c hSide) : 0 < CUOf d c hSide κU hκ0 hκ1 :=
  ((u7m3_at c hSide).choose_spec.2 κU hκ0 hκ1).choose_spec.choose_spec.choose_spec.choose_spec.2.1

theorem CM3Of_nonneg (d : ℕ) (c : StopsCst) (hSide : c.Side d) (κU : ℝ) (hκ0 : 0 < κU)
    (hκ1 : κU ≤ κ₀Of d c hSide) : 0 ≤ CM3Of d c hSide κU hκ0 hκ1 :=
  ((u7m3_at c hSide).choose_spec.2 κU hκ0 hκ1).choose_spec.choose_spec.choose_spec.choose_spec.2.2.1

theorem CU7Of_nonneg (d : ℕ) (c : StopsCst) (hSide : c.Side d) (κU : ℝ) (hκ0 : 0 < κU)
    (hκ1 : κU ≤ κ₀Of d c hSide) : 0 ≤ CU7Of d c hSide κU hκ0 hκ1 :=
  ((u7m3_at c hSide).choose_spec.2 κU hκ0 hκ1).choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.1

/-- Root `SCStops.u7m3` specialized to the fixed output constants `cUOf`, `CUOf`, `CM3Of`, `CU7Of`. -/
theorem u7m3Concl_of_bundle {d : ℕ} (c : StopsCst) (hSide : c.Side d) (κU : ℝ) (hκ0 : 0 < κU)
    (hκ1 : κU ≤ κ₀Of d c hSide)
    {Ω ι Λ Y Ex P K : Type} [Fintype Ω] [Fintype ι] [Fintype Λ] [Fintype Ex] [Nonempty Ex]
    [Fintype P] [Fintype K] [DecidableEq Y] [DecidableEq P] [DecidableEq K]
    (μ : Ω → ℝ) (X : SCStops.Sys Ω ι Λ Y Ex P K) (Z Yb : ℝ)
    (hμ : SCStops.IsProb μ) (hZ : 0 ≤ Z) (hY : 0 ≤ Yb)
    (hU6 : X.U6In d c.A0 c.Ce c.eps c.lo c.hi)
    (hU3 : ∀ k, X.U3In c.CB c.M c.Nst c.Cobs c.Cg c.bp c.C5 c.C15 c.κN
      (univ.filter (fun i => X.win i = k)) μ Z)
    (hU5 : ∀ k, X.U5In d c.A0 c.M c.Nst c.M1 c.CK c.α c.ω c.CJ c.b c.Crho c.C9 c.c1 c.c2 c.C15
      c.Cg c.κN (univ.filter (fun i => X.win i = k)) μ Z)
    (hM3 : X.M3In d c.Cb c.Kmult c.c0)
    (hU7 : X.U7In d μ c.ε' c.κ' c.c17 c.C17 c.CZ2 c.Cx c.ηx Z Yb) :
    X.U7M3Concl d c.CB c.M c.Nst c.β c.κ c.κ₁ κU c.δ' c.ε' c.κ'' c.Kw c.Cb c.δW μ Z Yb
      (cUOf d c hSide κU hκ0 hκ1) (CUOf d c hSide κU hκ0 hκ1)
      (CM3Of d c hSide κU hκ0 hκ1) (CU7Of d c hSide κU hκ0 hκ1) :=
  ((u7m3_at c hSide).choose_spec.2 κU hκ0 hκ1).choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2
    μ X Z Yb hμ hZ hY hU6 hU3 hU5 hM3 hU7

/-- **Rate coupling** between `KBDSrc` and the SC-STOPS export constants (`combination.md:23`; `stops.md:93`):
`Src.cU ≤ cU` and `CU ≤ Src.CU` (monotone direction; CA-1 can set equality). -/
def SrcRateOK (Src : KBDSrc) (cU CU : ℝ) : Prop :=
  Src.cU ≤ cU ∧ CU ≤ Src.CU

/-- Pointwise domination between two path-cost families on graphs of max degree `≤ d + 1`. -/
def ZLe (d : ℕ) (Z₁ Z₂ : SCTransport.PathFam) : Prop :=
  ∀ (V' : Type) [Fintype V'] [DecidableEq V'] (G : SimpleGraph V') [DecidableRel G.Adj],
    (∀ v, G.degree v ≤ d + 1) → ∀ L : List V', Z₁ V' G L ≤ Z₂ V' G L

/-- Domination of the (N5) path cost `SCB26.zN5Fam d` (matches `ConcreteD4.D7.ZDom`). -/
def ZDom (d : ℕ) (Z : SCTransport.PathFam) : Prop := ZLe d (SCB26.zN5Fam d) Z

theorem zDom_of_le {d : ℕ} {Z₁ Z₂ : SCTransport.PathFam} (h1 : ZDom d Z₁) (h12 : ZLe d Z₁ Z₂) :
    ZDom d Z₂ :=
  fun V' _ _ G _ hdeg L => (h1 V' G hdeg L).trans (h12 V' G hdeg L)

theorem zWord_le_of_zLe {d : ℕ} {Z₁ Z₂ : SCTransport.PathFam} (h : ZLe d Z₁ Z₂)
    {V : Type} [Fintype V] [DecidableEq V] (P : DirectedProblem V d) {t : ℕ} (w : Word d t) :
    Probe2A5.zWord P Z₁ w ≤ Probe2A5.zWord P Z₂ w :=
  h V P.GS P.GS_degree_le (SCGreen.barePath P w).reverse

/-- Replace only the 5 internal SC-LEVELS output constants `(C5, Crho, C9, c17, C17)` of a `StopsCst`.
Preserves `Side`, `Thr`, every slot property, and `euFam4` definitionally. -/
def withLevelsCst (c : StopsCst) (C5 Crho C9 c17 C17 : ℝ) : StopsCst :=
  { c with C5 := C5, Crho := Crho, C9 := C9, c17 := c17, C17 := C17 }

theorem withLevelsCst_side {d : ℕ} {c : StopsCst} (hSide : c.Side d) {C5 Crho C9 c17 C17 : ℝ}
    (hC5 : 0 ≤ C5) (hCrho : 0 ≤ Crho) (hC9 : 0 ≤ C9) (hc17 : 0 < c17) (hC17 : 0 ≤ C17) :
    (withLevelsCst c C5 Crho C9 c17 C17).Side d := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, _, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20,
    h21, h22, h23, h24, h25, _, h27, _, h29, h30, h31, h32, h33, h34, h35, _, _, h38, h39, h40,
    h41⟩ := hSide
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, hC5, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20,
    h21, h22, h23, h24, h25, hCrho, h27, hC9, h29, h30, h31, h32, h33, h34, h35, hc17, hC17, h38,
    h39, h40, h41⟩

theorem withLevelsCst_thr {d : ℕ} {c : StopsCst} (hThr : c.Thr d) (C5 Crho C9 c17 C17 : ℝ) :
    (withLevelsCst c C5 Crho C9 c17 C17).Thr d := hThr

end ExportConsts

/-! ## 2. Family-level and slot-level stop sources and the fixed `ℰ_U` definition -/

section FixedEU

variable {d m : ℕ} {Qd : Quadrature d m}

/-- The (A20) atom type at instance `(p, x)` of a v4 family `F` (at `F.K2`, as `ConcreteC4.EUFam4` reads it). -/
abbrev A20At4 (F : Fam4 d Qd) (p : Par) (x : Instc d) : Type :=
  (mkIn4Pi F.K2 x.P (F.inst p x).X (F.inst p x).Gn (F.inst p x).Vl (piBare x.P)).toIn2.A20H F.K2

/-- A stop-source family over a v4 family `F` (one `ConcreteD.StopsSrc` per instance, bare word, discrete
status datum and (A20) atom). -/
abbrev StopsSrcF (F : Fam4 d Qd) : Type 1 :=
  (p : Par) → (x : Instc d) → Word d x.t → StopsDat F.K2 (F.inst p x).X.toV2 → A20At4 F p x →
    StopsSrc x.V d

/-- The concrete SC-STOPS system of a family `F` at `(p, x, w, τ, a)`. -/
def SyF (F : Fam4 d Qd) (c : StopsCst) (Cm Cp : ℕ) (src : StopsSrcF F) (p : Par) (x : Instc d)
    (w : Word d x.t) (τ : SCB26.PhiEnv F.K2 (F.inst p x).X.toV2) (a : A20At4 F p x) :
    SCStops.Sys (Finset x.V × Finset x.V)
      (src p x w (datOf x.P F.K2 (F.inst p x).X.toV2 τ) a).ι
      (src p x w (datOf x.P F.K2 (F.inst p x).X.toV2 τ) a).Λ
      ((src p x w (datOf x.P F.K2 (F.inst p x).X.toV2 τ) a).ι × SCLevels.Wd d)
      (src p x w (datOf x.P F.K2 (F.inst p x).X.toV2 τ) a).Ex
      (src p x w (datOf x.P F.K2 (F.inst p x).X.toV2 τ) a).Pv
      (src p x w (datOf x.P F.K2 (F.inst p x).X.toV2 τ) a).Kw :=
  SyOf x.P F.K2 (F.inst p x).X.toV2 Cm Cp c.M c.Nst (src p x) w τ a

/-- **The fixed `ℰ_U` family of `F`** (`stops.md:91–96`; `ConcreteC4.EUFamF F`): independent of the
tolerance package `τ : KBDTol`, defined from the concrete stops system `SyF`. -/
def euFam4 (F : Fam4 d Qd) (c : StopsCst) (κU : ℝ) (Cm Cp : ℕ) (src : StopsSrcF F) : EUFamF F :=
  fun p x _ w σp τ a =>
    (SyF F c Cm Cp src p x w τ a).EU d c.CB c.M c.Nst c.β c.κ c.κ₁ κU c.δ' c.ε' c.κ''
      (Probe2A5.zWord x.P F.Src.Zfam w) (Probe2A5.biasBare x.P w) σp

/-- Updating the 5 internal SC-LEVELS constants does not change `euFam4` (`rfl`). -/
theorem euFam4_withLevelsCst (F : Fam4 d Qd) (c : StopsCst) (C5 Crho C9 c17 C17 κU : ℝ)
    (Cm Cp : ℕ) (src : StopsSrcF F) :
    euFam4 F (withLevelsCst c C5 Crho C9 c17 C17) κU Cm Cp src = euFam4 F c κU Cm Cp src := rfl

/-- The (A20) atom type at a CA-1 slot `S` (independent of ConcreteD's `CD`). -/
abbrev A20AtSlot (hd : 2 ≤ d) (S : Slot d m) (p : Par) (x : Instc d) : Type :=
  (mkIn4Pi S.C.K2N x.P (ConcreteA.nfX (S.raw p x).X)
    (ConcreteA4.RawObj4.Gn4 (ConcreteA4.hd0Of hd) S.C (S.raw p x))
    (ConcreteA4.RawObj4.Vln4 S.C (S.raw p x)) (piBare x.P)).toIn2.A20H S.C.K2N

/-- **A stop-source family at a CA-1 slot `S`** (independent of `CD`; definitionally equal to
`StopsSrcF (famCA1 hd S CD)`). -/
abbrev StopsSrcSlot (hd : 2 ≤ d) (S : Slot d m) : Type 1 :=
  (p : Par) → (x : Instc d) → Word d x.t → StopsDat S.C.K2N (ConcreteA.nfX (S.raw p x).X).toV2 →
    A20AtSlot hd S p x → StopsSrc x.V d

/-- `StopsSrcSlot hd S` is definitionally `StopsSrcF (famCA1 hd S CD)` for every `CD`. -/
theorem stopsSrcSlot_eq (hd : 2 ≤ d) (S : Slot d m) (CD : ConcreteD.CstD) :
    StopsSrcSlot hd S = StopsSrcF (famCA1 (Qd := Qd) hd S CD) := rfl

/-- **The fixed `ℰ_U` family at `famCA1 hd S CD`** (from a `CD`-independent slot stop source). -/
abbrev euFamCA1 (hd : 2 ≤ d) (S : Slot d m) (CD : ConcreteD.CstD) (c : StopsCst) (κU : ℝ)
    (Cm Cp : ℕ) (src : StopsSrcSlot hd S) : EUFamF (famCA1 (Qd := Qd) hd S CD) :=
  euFam4 (famCA1 (Qd := Qd) hd S CD) c κU Cm Cp src

/-- **Full `U7M3Concl` over a family** (all four clauses `(M3a)`, `(M3b)`, `(U7a)`, `(U7b)` at every
admissible instance and bare-live word; supplies ConcreteC stage 2 S2-ENV and S2-TIES alongside `EUOkFam`). -/
def U7M3Fam (F : Fam4 d Qd) (tS : ℕ) (c : StopsCst) (κU : ℝ) (Cm Cp : ℕ) (src : StopsSrcF F)
    (cU CU CM3 CU7 : ℝ) : Prop :=
  ∀ (p : Par) (x : Instc d), InstOK4 F tS p x →
    ∀ (w : Word d x.t), (x.P.bareRun w).isSome →
    ∀ (τ : SCB26.PhiEnv F.K2 (F.inst p x).X.toV2) (a : A20At4 F p x),
      (SyF F c Cm Cp src p x w τ a).U7M3Concl d c.CB c.M c.Nst c.β c.κ c.κ₁ κU c.δ' c.ε' c.κ''
        c.Kw c.Cb c.δW (SCB26.jointLaw2 F.K2 x.P (F.inst p x).X.toV2 τ)
        (Probe2A5.zWord x.P F.Src.Zfam w) (Probe2A5.biasBare x.P w) cU CU CM3 CU7

/-- **R4 finite-valuedness and boundedness in `η`** (`CONCRETEC4-design.md` §8 R4, needed by ConcreteC
stage 2 S2-INT for the `(B29)` integrability clause `∀ χ''`). -/
def EUFiniteFam (F : Fam4 d Qd) (c : StopsCst) (κU : ℝ) (Cm Cp : ℕ) (src : StopsSrcF F) : Prop :=
  ∀ (p : Par) (x : Instc d) (τ : KBDTol) (w : Word d x.t) (a : A20At4 F p x),
    Set.Finite (Set.range (fun η : Hid2.Hid F.K2 (F.inst p x).X.toV2 =>
      euFam4 F c κU Cm Cp src p x τ w (SCB26.spinPair F.K2 (F.inst p x).X.toV2 η)
        (SCB26.phiEnv F.K2 (F.inst p x).X.toV2 η) a)) ∧
    ∃ M : ℝ, ∀ η : Hid2.Hid F.K2 (F.inst p x).X.toV2,
      |euFam4 F c κU Cm Cp src p x τ w (SCB26.spinPair F.K2 (F.inst p x).X.toV2 η)
        (SCB26.phiEnv F.K2 (F.inst p x).X.toV2 η) a| ≤ M

end FixedEU

/-! ## 3. Named slot properties: Layer 1 (direct stops reduction) and Layer 2 (SC-LEVELS decomposition) -/

section SlotProps

/-- **Layer-1 per-instance stops hypothesis** (`ConcreteD.StopsRed` antecedent): `ProjU6Side`, `ShortSide`,
`WinSide` and `SrcLevels` at `SyOf`. -/
def StopsSrcAt (d : ℕ) (c : StopsCst) (Cm Cp : ℕ) (Zfam : SCTransport.PathFam)
    {V : Type} [Fintype V] [DecidableEq V] {t : ℕ} (P : DirectedProblem V d) (K : PhiConst2)
    (X : Hid2.HidIdx V d) {A20 : Type} (src : Word d t → StopsDat K X → A20 → StopsSrc V d) : Prop :=
  ∀ w : Word d t, (P.bareRun w).isSome → ∀ (τ : SCB26.PhiEnv K X) (a : A20),
    ProjU6Side (d := d) c (SyOf P K X Cm Cp c.M c.Nst src w τ a) ∧
    ShortSide (d := d) c (SyOf P K X Cm Cp c.M c.Nst src w τ a) (Probe2A5.zWord P Zfam w) ∧
    WinSide c (SyOf P K X Cm Cp c.M c.Nst src w τ a) ∧
    SrcLevels (d := d) c (SyOf P K X Cm Cp c.M c.Nst src w τ a) (SCB26.jointLaw2 K P X τ)
      (Probe2A5.zWord P Zfam w) (Probe2A5.biasBare P w)

/-- Layer-1 family hypothesis at admissible instances `InstOK4 F tS`. -/
def StopsSrcFam {d m : ℕ} {Qd : Quadrature d m} (F : Fam4 d Qd) (tS : ℕ) (c : StopsCst) (Cm Cp : ℕ)
    (src : StopsSrcF F) : Prop :=
  ∀ (p : Par) (x : Instc d), InstOK4 F tS p x →
    StopsSrcAt d c Cm Cp F.Src.Zfam x.P F.K2 (F.inst p x).X.toV2 (src p x)

/-- **Layer-1 slot property at `S : Slot d m`** (independent of ConcreteD's `CD`, at `InstOKR S.D 1`). -/
def StopsSrcSlotOK {d m : ℕ} (hd : 2 ≤ d) (S : Slot d m) (c : StopsCst) (Cm Cp : ℕ)
    (src : StopsSrcSlot hd S) : Prop :=
  ∀ (p : Par) (x : Instc d), ConcreteA.InstOKR S.D 1 p x →
    StopsSrcAt d c Cm Cp S.D.Src.Zfam x.P S.C.K2N (ConcreteA.nfX (S.raw p x).X).toV2 (src p x)

theorem stopsSrcFam_famCA1_of_slot {d m : ℕ} {Qd : Quadrature d m} (hd : 2 ≤ d) (S : Slot d m)
    (CD : ConcreteD.CstD) (c : StopsCst) (Cm Cp : ℕ) (src : StopsSrcSlot hd S)
    (h : StopsSrcSlotOK hd S c Cm Cp src) :
    StopsSrcFam (famCA1 (Qd := Qd) hd S CD) 1 c Cm Cp src :=
  fun p x hok => h p x (ConcreteD4.instOK4_famOf4 hok).1

/-- **Structural row constants for Layer 2** (fixed before the family/slot): cut balance `K`, admissibility
`Cadm`, per-family pivot multiplicity `m0`, (P1) completion constants `K₂, C₂`, the (N3) path cost `Z₃` and
constant function `C₃`, and the per-family unshifted (N15) prefactor and rate `C15r, κr`. -/
structure StopsRowCst where
  K : ℕ
  Cadm : ℕ
  m0 : ℕ
  K₂ : ℕ
  C₂ : ℕ
  Z₃ : SCTransport.PathFam
  C₃ : ℝ → ℝ
  C15r : ℝ
  κr : ℝ

/-- **Algebraic compatibility between `c : StopsCst`, caps `(Cm, Cp)`, row constants `rc`, and the (N9w)
slack `ε₉`** (constants-first; proved jointly satisfiable with `c.Side d ∧ c.Thr d` in `stops_nonvac`). -/
def StopsLevelsCstOK (d : ℕ) (c : StopsCst) (Cm Cp : ℕ) (rc : StopsRowCst) (ε₉ : ℝ) : Prop :=
  4 ≤ c.A0 ∧ c.CB < c.A0 ∧ 3 ≤ Cm ∧ 3 ≤ Cp ∧
  SCTransport.IsPathCost d rc.Z₃ ∧ (∀ η : ℝ, 0 < η → 0 ≤ rc.C₃ η) ∧ 0 < rc.C15r ∧ 0 < rc.κr ∧
  0 < c.κ' ∧ c.κ' < rc.κr ∧
  0 < ε₉ ∧ ε₉ ≤ SCLevels.epsN9 d (1 / 2 - 1 / (c.A0 : ℝ)) Cm (1 / (c.M1 : ℝ)) ∧
  3 * Real.log d / (Cp : ℝ) ≤ c.bp ∧
  3 * Real.log d / (Cm : ℝ) ≤ c.b ∧ 3 * Real.log d / (Cp : ℝ) ≤ c.b ∧
  c.c1 ≤ SCLevels.c1N9 d (1 / 2 - 1 / (c.A0 : ℝ)) ε₉ ∧
  c.c2 ≤ SCLevels.c2N9 d (1 / 2 - 1 / (c.A0 : ℝ)) Cm (1 / (c.M1 : ℝ)) ε₉

section PrimRow

variable {V : Type} [Fintype V] [DecidableEq V] {d t : ℕ}

/-- **Named slot property `StopRowsGeom`** (owner CA-1 D6 stop rows): every stop slot is a `(P1)`-admissible
unshifted levels row on the backbone (`RowOK` at `g = 1`, `y = []`), each window family has at most `rc.m0`
slots per pivot, every `y ∈ J i g` lies in slot `i`'s cut at depth `≤ g + C_B` (`JInTree`), and window length
is at least the family span (`SpanGe`, paired with `WinSide.SpanLe`: `h ≤ m_i ≤ h + c₀`). -/
def StopRowsGeom (c : StopsCst) (Cm Cp : ℕ) (rc : StopsRowCst) (P : DirectedProblem V d)
    (w : Word d t) (src : StopsSrc V d) : Prop :=
  (∀ i, SCLevels.RowOK P.GS d (bbOf P w) t rc.K rc.Cadm c.CB 1 src.rows i) ∧
  (∀ i, src.rows.y i = []) ∧
  (∀ k p, ((univ.filter fun i : src.ι => src.win i = k).filter fun i => src.rows.pos i = p).card ≤
    rc.m0) ∧
  (∀ i, ∀ g ∈ (sysOf P.GS (bbOf P w) t Cm Cp c.M c.Nst src).gaps i, ∀ y ∈ src.J i g,
    y.1 = i ∧ y.2 ∈ (src.rows.T i).S ∧ y.2.length ≤ g + c.CB) ∧
  (∀ i, src.spanK (src.win i) ≤ src.mW i)

/-- **Named slot property `StopEllOnS`** (owner CA-1; exact analogue of `ConcreteD4.EllOnS4`): the clamped
first retained levels `ellRaw` and `ellRRaw` read spins on `P.S` only. -/
def StopEllOnS (P : DirectedProblem V d) (src : StopsSrc V d) : Prop :=
  (∀ i g σ, min (src.ellRaw i g σ) (src.rows.R i) =
      min (src.ellRaw i g (ConcreteD4.restrictS4 P.S σ)) (src.rows.R i)) ∧
  (∀ i σ, min (src.ellRRaw i σ) (src.rows.R i) =
      min (src.ellRRaw i (ConcreteD4.restrictS4 P.S σ)) (src.rows.R i))

/-- **Named slot property `StopRowsN17`** (owners: CA-1 for `(N3)` and `(P1)` completion; SC-LEVELS LV-N15 for
per-family `(N15)` on long unshifted rows — exact analogue of `ConcreteD4.RepSpec4`): per-family `(N3)` second
estimate, `(P1)` actual-cap completion on non-pin rows, and per-family `(N15)` on `muC P.GS d`. -/
def StopRowsN17 (Cm Cp : ℕ) (rc : StopsRowCst) (P : DirectedProblem V d) (w : Word d t)
    (src : StopsSrc V d) : Prop :=
  (∀ k, ∀ η : ℝ, 0 < η →
    ∑ i ∈ univ.filter (fun i : src.ι => src.win i = k), src.rows.W i ≤
      rc.C₃ η * Real.exp (η * src.spanK k) * rc.Z₃ V P.GS (SCLevels.bbList (bbOf P w) t)) ∧
  (∀ i, ([] : SCLevels.Wd d) ∈ (SCLevels.treeP (src.rows.T i) (src.rows.y i) (src.rows.pm i)
      (Geo3.rhoN4 P.GS (bbOf P w) (src.rows.R i) Cm Cp t (src.rows.pos i))).S →
    ∃ Tc : SCCutsPre.Cut V d,
      SCCutsPre.IsAdmCut P.GS d P.GS rc.K₂ rc.C₂ (src.rows.x i) none
        (SCTransport.rIdx d (SCLevels.vAct P.GS (bbOf P w) t Cm Cp src.rows i))
        (SCLevels.vAct P.GS (bbOf P w) t Cm Cp src.rows i) Tc ∧
      SCCutsPre.CutEq d (SCCutsPre.fwdPart d Tc (bbOf P w (src.rows.pos i)))
        (SCLevels.treeP (src.rows.T i) (src.rows.y i) (src.rows.pm i)
          (Geo3.rhoN4 P.GS (bbOf P w) (src.rows.R i) Cm Cp t (src.rows.pos i)))) ∧
  (∀ k, ∀ ν : (V → Bool) → ℝ, (∀ σ, 0 ≤ ν σ) → ∑ σ, ν σ = 1 →
    (∀ σ, SCCutsPre.muC P.GS d σ = 0 → ν σ = 0) → ∀ r : ℕ,
    ∑ σ, ν σ * ∑ i ∈ univ.filter (fun i : src.ι => src.win i = k ∧ src.short i = false),
        (SCLevels.rowA P.GS (bbOf P w) Cm src.rows r
            (fun j σb => min (src.ellRRaw j σb) (src.rows.R j)) i σ ^ 2 +
          |SCLevels.rowE P.GS (bbOf P w) t Cm Cp src.rows r i σ|) ≤
      rc.C15r * Real.exp (-rc.κr * r) *
        (SCLevels.zN5 P.GS d (SCLevels.bbList (bbOf P w) t) + SCProb.kl ν (SCCutsPre.muC P.GS d)))

/-- **Named slot property `StopPerLevelN15MuC`** (owner SC-LEVELS LV-N15 at the D6 stop records): the
per-level `(N15)` bounds for `obs` and `presU5` directly on `SCCutsPre.muC P.GS d` with `zN5` (no `jointLaw2`
dependence; lifted to `jointLaw2` by the proved node `n15_of_muC`). -/
def StopPerLevelN15MuC (c : StopsCst) (Cm Cp : ℕ) (P : DirectedProblem V d) (w : Word d t)
    (src : StopsSrc V d) : Prop :=
  let S := sysOf P.GS (bbOf P w) t Cm Cp c.M c.Nst src
  (∀ k g r, 1 ≤ g → SCStops.Ng c.M c.Nst g ≤ r →
    ∀ ν : (V → Bool) → ℝ, SCStops.IsLaw ν (SCCutsPre.muC P.GS d) →
      ∑ σ, ν σ * ∑ i ∈ univ.filter (fun i : src.ι => src.win i = k), ∑ y ∈ S.obs i g,
          (S.Ay i g y r (∅, SCProb.occSet σ) ^ 2 + |S.Ey i y r (∅, SCProb.occSet σ)|) ≤
        c.C15 * Real.exp (c.Cg * g) * Real.exp (-(c.κN * r)) *
          (SCLevels.zN5 P.GS d (SCLevels.bbList (bbOf P w) t) + SCProb.kl ν (SCCutsPre.muC P.GS d))) ∧
  (∀ k g r, 1 ≤ g → SCStops.Ng c.M c.Nst g ≤ r →
    ∀ ν : (V → Bool) → ℝ, SCStops.IsLaw ν (SCCutsPre.muC P.GS d) →
      ∑ σ, ν σ * ∑ i ∈ univ.filter (fun i : src.ι => src.win i = k), ∑ y ∈ S.presU5 i g,
          (S.Ay i g y r (∅, SCProb.occSet σ) ^ 2 + |S.Ey i y r (∅, SCProb.occSet σ)|) ≤
        c.C15 * Real.exp (c.Cg * g) * Real.exp (-(c.κN * r)) *
          (SCLevels.zN5 P.GS d (SCLevels.bbList (bbOf P w) t) + SCProb.kl ν (SCCutsPre.muC P.GS d)))

end PrimRow

/-- **Layer-2 per-instance slot properties** (no raw `SrcLevels`; only `ProjU6Side`, `ShortSide`, `WinSide`,
and the four primitive row/record properties `StopRowsGeom`, `StopEllOnS`, `StopRowsN17`,
`StopPerLevelN15MuC`). -/
def StopsLevelsAt (d : ℕ) (c : StopsCst) (Cm Cp : ℕ) (rc : StopsRowCst) (Zfam : SCTransport.PathFam)
    {V : Type} [Fintype V] [DecidableEq V] {t : ℕ} (P : DirectedProblem V d) (K : PhiConst2)
    (X : Hid2.HidIdx V d) {A20 : Type} (src : Word d t → StopsDat K X → A20 → StopsSrc V d) : Prop :=
  ∀ w : Word d t, (P.bareRun w).isSome → ∀ (τ : SCB26.PhiEnv K X) (a : A20),
    let s := src w (datOf P K X τ) a
    ProjU6Side (d := d) c (SyOf P K X Cm Cp c.M c.Nst src w τ a) ∧
    ShortSide (d := d) c (SyOf P K X Cm Cp c.M c.Nst src w τ a) (Probe2A5.zWord P Zfam w) ∧
    WinSide c (SyOf P K X Cm Cp c.M c.Nst src w τ a) ∧
    StopRowsGeom c Cm Cp rc P w s ∧
    StopEllOnS P s ∧
    StopRowsN17 Cm Cp rc P w s ∧
    StopPerLevelN15MuC c Cm Cp P w s

/-- Layer-2 family hypothesis at admissible instances `InstOK4 F tS`. -/
def StopsLevelsFam {d m : ℕ} {Qd : Quadrature d m} (F : Fam4 d Qd) (tS : ℕ) (c : StopsCst)
    (Cm Cp : ℕ) (rc : StopsRowCst) (src : StopsSrcF F) : Prop :=
  ∀ (p : Par) (x : Instc d), InstOK4 F tS p x →
    StopsLevelsAt d c Cm Cp rc F.Src.Zfam x.P F.K2 (F.inst p x).X.toV2 (src p x)

/-- **Layer-2 slot property at `S : Slot d m`** (independent of ConcreteD's `CD`, at `InstOKR S.D 1`). -/
def StopsLevelsSlotOK {d m : ℕ} (hd : 2 ≤ d) (S : Slot d m) (c : StopsCst) (Cm Cp : ℕ)
    (rc : StopsRowCst) (src : StopsSrcSlot hd S) : Prop :=
  ∀ (p : Par) (x : Instc d), ConcreteA.InstOKR S.D 1 p x →
    StopsLevelsAt d c Cm Cp rc S.D.Src.Zfam x.P S.C.K2N (ConcreteA.nfX (S.raw p x).X).toV2 (src p x)

theorem stopsLevelsFam_famCA1_of_slot {d m : ℕ} {Qd : Quadrature d m} (hd : 2 ≤ d) (S : Slot d m)
    (CD : ConcreteD.CstD) (c : StopsCst) (Cm Cp : ℕ) (rc : StopsRowCst) (src : StopsSrcSlot hd S)
    (h : StopsLevelsSlotOK hd S c Cm Cp rc src) :
    StopsLevelsFam (famCA1 (Qd := Qd) hd S CD) 1 c Cm Cp rc src :=
  fun p x hok => h p x (ConcreteD4.instOK4_famOf4 hok).1

end SlotProps

/-! ## 4. Node statement shapes (constants first; proofs in `ConcreteEU4N_<node>.lean`) -/

section Nodes

/-- **Node `stops_struct4`** (`ConcreteD.StopsRed d`, reusing the 7 v3 `ConcreteDN_*_sys` proofs): discharges
`TUnit`, `TrUnit`, `ObsCard`, `EllOK`, `EllROK`, `GapsPos` and `StopsMeas` for `SyOf`. -/
abbrev StopsStruct4Stmt (d : ℕ) : Prop := ConcreteD.StopsRed d

/-- **Node `euOk_of_sys4`** (re-points v3 `ConcreteB.euOk_of_sys_proof` to v4 + rate monotonicity): `U7M3Concl`
at `(cU, CU)` with `SrcRateOK Src cU CU`, `IsPathCost d Src.Zfam` and `StopsMeas` yield `ConcreteB.EUOk` at
v4 types. -/
def EUOkOfSys4Stmt (d : ℕ) : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] {m t : ℕ} {Tag : Type} [Fintype Tag] [DecidableEq Tag]
    (K : PhiConst2) (P : DirectedProblem V d) (X : Hid3.HidIdx3 V d) (Gn : UnivGen d)
    (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V) (Src : KBDSrc),
    SCTransport.IsPathCost d Src.Zfam →
    ∀ (ι Λ Y Ex P' K' : Word d t → SCB26.PhiEnv K X.toV2 →
        (mkIn4Pi K P X Gn Vl (piBare P)).toIn2.A20H K → Type)
      [∀ w τ a, Fintype (ι w τ a)] [∀ w τ a, Fintype (Λ w τ a)] [∀ w τ a, Fintype (Ex w τ a)]
      [∀ w τ a, Nonempty (Ex w τ a)] [∀ w τ a, Fintype (P' w τ a)] [∀ w τ a, Fintype (K' w τ a)]
      [∀ w τ a, DecidableEq (P' w τ a)] [∀ w τ a, DecidableEq (K' w τ a)]
      (Sy : ∀ w τ a, SCStops.Sys (Finset V × Finset V) (ι w τ a) (Λ w τ a) (Y w τ a) (Ex w τ a)
        (P' w τ a) (K' w τ a))
      (CB M Nst : ℕ) (β κ κ₁ κU δ' ε' κ'' Kw Cb δW cU CU CM3 CU7 : ℝ),
      SrcRateOK Src cU CU →
      (∀ w : Word d t, (P.bareRun w).isSome → ∀ τ a,
        (Sy w τ a).U7M3Concl d CB M Nst β κ κ₁ κU δ' ε' κ'' Kw Cb δW (SCB26.jointLaw2 K P X.toV2 τ)
          (Probe2A5.zWord P Src.Zfam w) (Probe2A5.biasBare P w) cU CU CM3 CU7) →
      (∀ (w : Word d t) a, Measurable (fun η : Hid2.Hid K X.toV2 =>
        (Sy w (SCB26.phiEnv K X.toV2 η) a).EU d CB M Nst β κ κ₁ κU δ' ε' κ''
          (Probe2A5.zWord P Src.Zfam w) (Probe2A5.biasBare P w) (SCB26.spinPair K X.toV2 η))) →
      ConcreteB.EUOk K P X Gn Vl Src (fun w σp τ (a : (mkIn4Pi K P X Gn Vl (piBare P)).toIn2.A20H K) =>
        (Sy w τ a).EU d CB M Nst β κ κ₁ κU δ' ε' κ''
          (Probe2A5.zWord P Src.Zfam w) (Probe2A5.biasBare P w) σp)

/-- **Node `eu_finite_eta`** (R4, `CONCRETEC4-design.md` §8): for every stop source, `SyOf.EU` takes finitely
many values in `η` (hence is uniformly bounded in `η`), because it factors through `StopsDat × (Finset V × Finset V)`. -/
def EUFiniteEtaStmt (d : ℕ) : Prop :=
  ∀ (c : StopsCst) (κU : ℝ) (Cm Cp : ℕ) {V : Type} [Fintype V] [DecidableEq V]
    (P : DirectedProblem V d) {t : ℕ} (K : PhiConst2) (X : Hid2.HidIdx V d)
    (Zfam : SCTransport.PathFam) {A20 : Type} (src : Word d t → StopsDat K X → A20 → StopsSrc V d)
    (w : Word d t) (a : A20),
    Set.Finite (Set.range (fun η : Hid2.Hid K X =>
      (SyOf P K X Cm Cp c.M c.Nst src w (SCB26.phiEnv K X η) a).EU d c.CB c.M c.Nst c.β c.κ c.κ₁
        κU c.δ' c.ε' c.κ'' (Probe2A5.zWord P Zfam w) (Probe2A5.biasBare P w)
        (SCB26.spinPair K X η))) ∧
    ∃ M : ℝ, ∀ η : Hid2.Hid K X,
      |(SyOf P K X Cm Cp c.M c.Nst src w (SCB26.phiEnv K X η) a).EU d c.CB c.M c.Nst c.β c.κ c.κ₁
        κU c.δ' c.ε' c.κ'' (Probe2A5.zWord P Zfam w) (Probe2A5.biasBare P w)
        (SCB26.spinPair K X η)| ≤ M

/-- **Node `kl_lift_jointLaw2`**: (a) KL data processing + `P.S`-product lift from `SCB26.jointLaw2` on
`Finset V × Finset V` to `SCCutsPre.muC P.GS d` on `V → Bool`; (b) `P.S`-locality of `fcCut` on any promoted
or unpromoted subtree of a `RowOK` cut in `P.GS`. -/
def KLLiftJointLaw2Stmt (d : ℕ) : Prop :=
  (∀ {V : Type} [Fintype V] [DecidableEq V] (K : PhiConst2) (P : DirectedProblem V d)
      (X : Hid2.HidIdx V d) (τ : SCB26.PhiEnv K X) (ν : Finset V × Finset V → ℝ),
      SCStops.IsLaw ν (SCB26.jointLaw2 K P X τ) →
      ∃ νB : (V → Bool) → ℝ,
        SCStops.IsLaw νB (SCCutsPre.muC P.GS d) ∧
        SCProb.kl νB (SCCutsPre.muC P.GS d) ≤ SCProb.kl ν (SCB26.jointLaw2 K P X τ) ∧
        ∀ f : (V → Bool) → ℝ, (∀ σ, f σ = f (ConcreteD4.restrictS4 P.S σ)) →
          ∑ p, ν p * f (bv p.2) = ∑ σ, νB σ * f σ) ∧
  (∀ {V : Type} [Fintype V] [DecidableEq V] {t : ℕ} (P : DirectedProblem V d) (w : Word d t)
      {ι : Type} {K Cadm CB g : ℕ} (F : SCLevels.LvRows V d ι) (i : ι),
      SCLevels.RowOK P.GS d (bbOf P w) t K Cadm CB g F i →
      ∀ u ∈ (F.T i).S, ∀ r : ℕ, ∀ σ : V → Bool,
        SCLevels.fcCut P.GS d (ConcreteD.apreY (bbOf P w) F i u)
            (SCLevels.treeP (F.T i) u (F.pm i) r) σ =
          SCLevels.fcCut P.GS d (ConcreteD.apreY (bbOf P w) F i u)
            (SCLevels.treeP (F.T i) u (F.pm i) r) (ConcreteD4.restrictS4 P.S σ))

/-- **Node `fcount_of_n5`** (`stops.md:42`, `levels.md:55`): discharges `SCStops.Sys.FCount` from
`SCLevels.LVN5Stmt d` and bounded per-family pivot multiplicity. -/
def FCountOfN5Stmt (d : ℕ) : Prop :=
  SCLevels.LVN5Stmt d →
  ∀ (m0 Cp : ℕ), 1 ≤ Cp →
  ∃ C5 : ℝ, 0 ≤ C5 ∧
    ∀ {V : Type} [Fintype V] [DecidableEq V] {t : ℕ} (P : DirectedProblem V d) (w : Word d t),
      (P.bareRun w).isSome →
      ∀ (Cm M Nst : ℕ) (src : StopsSrc V d) (I : Finset src.ι) (Zfam : SCTransport.PathFam)
        (bp : ℝ),
        ZDom d Zfam → 3 * Real.log d / (Cp : ℝ) ≤ bp →
        (∀ i ∈ I, src.rows.pos i ≤ t) →
        (∀ p, (I.filter (fun i => src.rows.pos i = p)).card ≤ m0) →
        (sysOf P.GS (bbOf P w) t Cm Cp M Nst src).FCount I bp C5 (Probe2A5.zWord P Zfam w)

/-- **Node `rhocount_of_n5`** (`stops.md:75`, `levels.md:55`): discharges `SCStops.Sys.RhoCount` from
`SCLevels.LVN5Stmt d` and bounded per-family pivot multiplicity. -/
def RhoCountOfN5Stmt (d : ℕ) : Prop :=
  SCLevels.LVN5Stmt d →
  ∀ (m0 Cm Cp : ℕ), 1 ≤ Cm → 1 ≤ Cp →
  ∃ Crho : ℝ, 0 ≤ Crho ∧
    ∀ {V : Type} [Fintype V] [DecidableEq V] {t : ℕ} (P : DirectedProblem V d) (w : Word d t),
      (P.bareRun w).isSome →
      ∀ (M Nst : ℕ) (src : StopsSrc V d) (I : Finset src.ι) (Zfam : SCTransport.PathFam) (b : ℝ),
        ZDom d Zfam → 3 * Real.log d / (Cm : ℝ) ≤ b → 3 * Real.log d / (Cp : ℝ) ≤ b →
        (∀ i ∈ I, src.rows.pos i ≤ t) →
        (∀ p, (I.filter (fun i => src.rows.pos i = p)).card ≤ m0) →
        (sysOf P.GS (bbOf P w) t Cm Cp M Nst src).RhoCount I b Crho (Probe2A5.zWord P Zfam w)

/-- **Node `n15_of_muC`** (`stops.md:42, 75`; `levels.md:227–240`): lifts `StopPerLevelN15MuC` (on
`SCCutsPre.muC P.GS d` with `zN5`) to both `N15Iface(obs)` and `N15Iface(presU5)` on `SCB26.jointLaw2` with
`zWord P Zfam`, via `kl_lift_jointLaw2`, `StopRowsGeom` and `StopEllOnS`. -/
def N15OfMuCStmt (d : ℕ) : Prop :=
  KLLiftJointLaw2Stmt d →
  ∀ (c : StopsCst) (Cm Cp : ℕ) (rc : StopsRowCst) (Zfam : SCTransport.PathFam),
    0 ≤ c.C15 → ZDom d Zfam →
    ∀ {V : Type} [Fintype V] [DecidableEq V] {t : ℕ} (P : DirectedProblem V d) (w : Word d t),
      (P.bareRun w).isSome →
      ∀ (K : PhiConst2) (X : Hid2.HidIdx V d) (τ : SCB26.PhiEnv K X) (src : StopsSrc V d),
        StopRowsGeom c Cm Cp rc P w src → StopEllOnS P src → StopPerLevelN15MuC c Cm Cp P w src →
        let S := sysOf P.GS (bbOf P w) t Cm Cp c.M c.Nst src
        (∀ k, S.N15Iface c.M c.Nst (univ.filter fun i => S.win i = k) S.obs
            (SCB26.jointLaw2 K P X τ) c.C15 c.Cg c.κN (Probe2A5.zWord P Zfam w)) ∧
        (∀ k, S.N15Iface c.M c.Nst (univ.filter fun i => S.win i = k) S.presU5
            (SCB26.jointLaw2 K P X τ) c.C15 c.Cg c.κN (Probe2A5.zWord P Zfam w))

/-- **Node `n9p_of_lvn9w`** (`stops.md:77`; `levels.md:99–115`): discharges `SCStops.Sys.N9pIface` on
`SCB26.jointLaw2` from `SCLevels.LVN9WStmt d`, `SCLevels.N.win`, `kl_lift_jointLaw2`, `StopRowsGeom` and
`JCard` (summing over `(g, idx)` with `g ≤ r` and `idx < ⌈CJ(1+g)⌉`, producing the `(1+r)²` KL factor). -/
def N9pOfLVN9WStmt (d : ℕ) : Prop :=
  SCLevels.LVN9WStmt d → KLLiftJointLaw2Stmt d →
  ∀ (K Cadm A0 CB m0 Cm M1 : ℕ) (CJ ε₉ : ℝ),
    4 ≤ A0 → CB < A0 → 1 ≤ Cm → 1 ≤ M1 → 0 ≤ CJ →
    0 < ε₉ → ε₉ ≤ SCLevels.epsN9 d (1 / 2 - 1 / (A0 : ℝ)) Cm (1 / (M1 : ℝ)) →
  ∃ C9 : ℝ, 0 ≤ C9 ∧
    ∀ {V : Type} [Fintype V] [DecidableEq V] {t : ℕ} (P : DirectedProblem V d) (w : Word d t),
      (P.bareRun w).isSome →
      ∀ (K2 : PhiConst2) (X : Hid2.HidIdx V d) (τ : SCB26.PhiEnv K2 X)
        (M Nst Cp : ℕ) (src : StopsSrc V d) (I : Finset src.ι) (c1 c2 : ℝ),
        let S := sysOf P.GS (bbOf P w) t Cm Cp M Nst src
        c1 ≤ SCLevels.c1N9 d (1 / 2 - 1 / (A0 : ℝ)) ε₉ →
        c2 ≤ SCLevels.c2N9 d (1 / 2 - 1 / (A0 : ℝ)) Cm (1 / (M1 : ℝ)) ε₉ →
        (∀ i ∈ I, SCLevels.RowOK P.GS d (bbOf P w) t K Cadm CB 1 src.rows i) →
        (∀ p, (I.filter fun i => src.rows.pos i = p).card ≤ m0) →
        (∀ i ∈ I, ∀ g ∈ S.gaps i, ∀ y ∈ src.J i g,
          y.1 = i ∧ y.2 ∈ (src.rows.T i).S ∧ y.2.length ≤ g + CB) →
        S.JCard CJ →
        S.N9pIface d A0 M Nst M1 I (SCB26.jointLaw2 K2 P X τ) C9 c1 c2

/-- **Node `n17_of_lvn17`** (`levels.md:246–255`; `stops.md:93`): discharges `SCStops.Sys.N17Iface` on
`SCB26.jointLaw2` from `SCLevels.LVN17Stmt d`, `SCB26.jointLaw2_sum_snd`, `ConcreteD4.N17.sum_muC_eq_sum_spinLaw`,
`SCStops.fam_weight_le` and `SCStops.exp_wsum_le`, under `StopRowsGeom`, `StopEllOnS`, `StopRowsN17` and
`OffCount`. -/
def N17OfLVN17Stmt (d : ℕ) : Prop :=
  SCLevels.LVN17Stmt d →
  ∀ (K Cadm A0 CB c0 Cm Cp K₂ C₂ m0 : ℕ) (Z₃ : SCTransport.PathFam) (C₃ : ℝ → ℝ) (C15r κr : ℝ),
    4 ≤ A0 → 3 ≤ Cm → 3 ≤ Cp → SCTransport.IsPathCost d Z₃ → (∀ η : ℝ, 0 < η → 0 ≤ C₃ η) →
    0 < C15r → 0 < κr →
  ∃ Zlv : SCTransport.PathFam, SCTransport.IsPathCost d Zlv ∧ ZDom d Zlv ∧
    ∀ (ε' κ' : ℝ), 0 < ε' → 0 < κ' → κ' < κr →
    ∃ c17 C17 : ℝ, 0 < c17 ∧ 0 ≤ C17 ∧
      ∀ {V : Type} [Fintype V] [DecidableEq V] {t : ℕ} (P : DirectedProblem V d) (w : Word d t),
        (P.bareRun w).isSome →
        ∀ (K2 : PhiConst2) (X : Hid2.HidIdx V d) (τ : SCB26.PhiEnv K2 X)
          (M Nst : ℕ) (src : StopsSrc V d) (Zfam : SCTransport.PathFam),
          ZLe d Zlv Zfam →
          (∀ i, SCLevels.RowOK P.GS d (bbOf P w) t K Cadm CB 1 src.rows i) →
          (∀ i, src.rows.y i = []) →
          (∀ k p, ((univ.filter fun i : src.ι => src.win i = k).filter
              fun i => src.rows.pos i = p).card ≤ m0) →
          (∀ i, src.spanK (src.win i) ≤ src.mW i) →
          (∀ i σ, min (src.ellRRaw i σ) (src.rows.R i) =
            min (src.ellRRaw i (ConcreteD4.restrictS4 P.S σ)) (src.rows.R i)) →
          (sysOf P.GS (bbOf P w) t Cm Cp M Nst src).OffCount c0 →
          StopRowsN17 Cm Cp ⟨K, Cadm, m0, K₂, C₂, Z₃, C₃, C15r, κr⟩ P w src →
          (sysOf P.GS (bbOf P w) t Cm Cp M Nst src).N17Iface d (SCB26.jointLaw2 K2 P X τ) ε' κ'
            c17 C17 (Probe2A5.zWord P Zfam w) (Probe2A5.biasBare P w)

/-- The empty stops source (`ι = Empty, Λ = Empty, Ex = Unit, Pv = Empty, Kw = Unit`, `spanK () = 1`).
At this source `euFam4 = zWord + biasBare` (`ConcreteEU4Watch.euFam4_empty`): it is a consistency check of the
slot properties on the trivial source only, not evidence for them at a non-empty source (gate G-NV, OPEN). -/
def emptyStopsSrc (V : Type) (d : ℕ) : StopsSrc V d where
  ι := Empty
  Λ := Empty
  Ex := Unit
  Pv := Empty
  Kw := Unit
  rows := ⟨Empty.elim, Empty.elim, Empty.elim, Empty.elim, Empty.elim⟩
  ellRaw := Empty.elim
  ellRRaw := Empty.elim
  slot := Empty.elim
  m := Empty.elim
  A := Empty.elim
  Φ := Empty.elim
  gapsRaw := Empty.elim
  U := Empty.elim
  Ψ := Empty.elim
  J := Empty.elim
  mW := Empty.elim
  short := Empty.elim
  scal := Empty.elim
  bstar := Empty.elim
  extra := Empty.elim
  piv := Empty.elim
  win := Empty.elim
  spanK := fun _ => 1

/-- **Non-degeneracy of the constant package** (review round 1): positive loss `eps`; the K5/K4 exponents of
CA-1, `α = alphaK5T d εT = 1 - εT/(4 log d)` and `ω = omegaT d εT = min (1/8) (εT/(4 log d))`
(`ConcreteCA1L_K0.lean:25,28`), at `εT = log d / 1000`; CA-1's `C₋ = CmT = 97` (`ConcreteCA1L_K0.lean:31`);
non-zero multiplicity caps, padding, `C_J`, `C_B` and `C₃`. (The SC-LEVELS output constants `C5, C15, Crho,
C9, C17, CZ2, Cx` are not constrained here: Layer 2 overwrites the first five via `withLevelsCst`.) -/
def StopsCstNondeg (d : ℕ) (c : StopsCst) (Cm Cp : ℕ) (rc : StopsRowCst) : Prop :=
  0 < c.eps ∧ c.α < 1 ∧ 0 < c.ω ∧
  c.α = 1 - (Real.log d / 1000) / (4 * Real.log d) ∧
  c.ω = min (1 / 8) ((Real.log d / 1000) / (4 * Real.log d)) ∧
  Cm = 97 ∧ Cp = 97 ∧ 1 ≤ c.CB ∧ 0 < c.CJ ∧ 1 ≤ c.Kmult ∧ 1 ≤ c.c0 ∧ 1 ≤ rc.m0 ∧
  (∀ η : ℝ, 0 < η → 0 < rc.C₃ η)

/-- **Node `stops_nonvac`** (LOCAL_WORKFLOW §2.5; joint satisfiability of the constants, and consistency of the
slot properties on the EMPTY source only): for every `d ≥ 2`, there exist constants `(c, Cm, Cp, rc, ε₉)` jointly
satisfying `c.Side d`, `c.Thr d`, `StopsLevelsCstOK d c Cm Cp rc ε₉` and the non-degeneracy `StopsCstNondeg`,
together with `Src : KBDSrc` satisfying `Src.Ok d`, `ZDom d Src.Zfam` and `SrcRateOK Src (cUOf …) (CUOf …)`, and
`emptyStopsSrc` satisfies every Layer-1 and Layer-2 slot property. Joint satisfiability of the slot properties at a
NON-EMPTY source is not claimed (gate G-NV, OPEN). -/
def StopsNonVacStmt (d : ℕ) : Prop :=
  ∃ (c : StopsCst) (Cm Cp : ℕ) (rc : StopsRowCst) (ε₉ : ℝ),
    ∃ (hSide : c.Side d), c.Thr d ∧ StopsLevelsCstOK d c Cm Cp rc ε₉ ∧ StopsCstNondeg d c Cm Cp rc ∧
      ∃ (Src : KBDSrc), Src.Ok d ∧ ZDom d Src.Zfam ∧
        SrcRateOK Src (cUOf d c hSide (κ₀Of d c hSide) (κ₀Of_pos d c hSide) le_rfl)
          (CUOf d c hSide (κ₀Of d c hSide) (κ₀Of_pos d c hSide) le_rfl) ∧
        ∀ {V : Type} [Fintype V] [DecidableEq V] {t : ℕ} (P : DirectedProblem V d) (K : PhiConst2)
          (X : Hid2.HidIdx V d) {A20 : Type},
          StopsSrcAt d c Cm Cp Src.Zfam (t := t) (A20 := A20) P K X (fun _ _ _ => emptyStopsSrc V d) ∧
          StopsLevelsAt d c Cm Cp rc Src.Zfam (t := t) (A20 := A20) P K X (fun _ _ _ => emptyStopsSrc V d)

end Nodes

end CritFPTAS.ConcreteEU4
