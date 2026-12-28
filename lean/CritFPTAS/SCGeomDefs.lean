import CritFPTAS.SCGeomShape
import CritFPTAS.SCGeomRates
import CritFPTAS.SCPhi3Geom
import CritFPTAS.SCHrelDefs
import CritFPTAS.SCLevelsStmts

/-!
# SC-GEOMETRY: definitions and interface statements (`SCGeomDefs`, sorry-free)

Obligation `scgeom` (B-side cluster SC-GEOMETRY). Design log: `formalization/reports/SCGEOM-design.md`.
This module is **sorry-free**: fixed definitions on explicit objects, the interface statements of the
upstream workstreams as `Prop`s (LOCAL_WORKFLOW §4c), and a few proved one-line helpers.

## Sources

* `proof/geometry.md` (sha256 prefix e4437a26), all of it; the lines used here:
  - `:7–12` (G1): "Write `T'_r` for `T_r` in (N6) allowing just `H_i ≥ r−C`, with a fixed displacement
    `C`. Rows and columns sum to at most a constant and `max_z Σ_i T'_r(i,z) ≤ C d^{−γr}`,
    `T'_r(i,z) ≤ C d^{−r}` for some fixed `γ>0`, also for any set of prefixes of length `r` of longer
    eligible arms, counting each prefix once. Use the identity at depth zero. The total mass of
    extensions to a given depth of a fixed length-`s` prefix is at most `C d^{−s}`. Take `γ≤1`."
  - `:49–56` (G4), `:58` (determinant rows), `:60–85` (G5)–(G8), `:89–114` (G9)–(G11), `:116–124` (§5).
* `proof/levels.md:46–51` (`a_i^-`, the caps (N4)), `:53–63` ((N6)).
* `reports/simplify/probe3/LEVELS-VERDICT.md` §1.1 (LV-N6 strong form), §5.2 (D6-LV3);
  `PROBE3-SYNTHESIS.md` §2.3 ("(G1) is an instance of LEVELS's strong-form (N6)").
* `reports/simplify/probe3/GEOM-VERDICT.md` §6 (G-1 … G-7, D-NP, D-NORM).

## Objects (fixed definitions, P16)

* `armsTo X i r z`: the arms of `r` edges from the pivot `v_i` ending at `z` — simple paths whose first
  step is not the incoming backbone edge (the **strong form** of LV-N6: all simple paths, not only
  tree routes; this is schrel's `IsArm`, see `mem_armsTo`).
* `armT X d i r z = d^{−r} · #armsTo X i r z`: the arm matrix `T_r(i,z)` of (N6)/(G1).
* `Jcap X Cm Cdisp r`: the pivots `i ≤ N` with `H_i ≥ r − Cdisp` (`geometry.md:7`, `T'_r`), where
  `H_i = capHi = C₋(1 + a_i^-)` is the **D6** cap of `d6phi3` (`SC.Phi.Geo3.capHi`, frozen sha256
  `bbfec777…`).
* `hG1 Cm Cdisp r = ⌊r/(4C₋)⌋ − (Cdisp+2)`: the (N6) depth used for (G1) (`levels.md:53`,
  `h = ⌊R/(4C₋)⌋`); `gammaG1 Cm = 1/(4C₋)` (PARAMS-SC row 36 `B.gammaG1`, "γ ~ 1/(4C₋)");
  `CG1 d Cdisp CN6 = CN6 · d^{Cdisp+3}`.
* `c1G7 γ = γ²/256` (PARAMS-SC row 36a; only `c₁` is frozen, the (G3) rate stays internal to
  `g7_rate`, PROBE3-SYNTHESIS §2.6); `kappaGeo γ c₁ S = γc₁/(6S)` (row 42, the class-1 rate).

## Interface statements (LOCAL_WORKFLOW §4c)

* **INTERFACE** `LVN6 X d CN6` — the column part of SC-LEVELS's strong LV-N6
  (`levels.md:53–63`; LEVELS-VERDICT §1.1). The adapter `LVN6_of_sclevels` discharges it from
  `SCLevels.LVN6Stmt`; `armT_eq_sclevels` identifies the two arm-matrix normalizations.
* **INTERFACE (frozen)** `IfG3FirstActualUn`, `IfG3FirstActualSh`, `IfHrelUn` — the schrel targets
  `SC.Hrel.g3_first_actual_un`, `SC.Hrel.g3_first_actual_sh`, `SC.Hrel.hrel_un`, file
  `SCHrelNodes.lean`, frozen sha256 `00f6ae216166aba1c3a3bedf2fa650f8f58381a591d3e80b1991fc674088cb8c`
  (definitions `SCHrelDefs.lean`, frozen sha256
  `85a720fa828f9d21d13f0667b8928da1d3c52271d881f28a756ab1d0791c1dca`), copied **verbatim** (the
  binder list of the theorem as a `∀`). At integration: `@SC.Hrel.g3_first_actual_un` etc.
* Lemma E′ (SC-TIES) and HYP-G9 (slope form; SC35-11) are **hypotheses** of `h101_shape` (inline,
  `hE'`, `hG9`), not definitions here; an edge SC-GEOMETRY ← SC-TIES would be a cycle (GAPS).

Reused (exact names): `SC.Hrel.IsArm`, `SC.Hrel.NamedPrefix`, `SC.Hrel.ShiftRecv`, `SC.Hrel.HExt`,
`SC.Hrel.HPiv`, `SC.Hrel.g3C`, `SC.Hrel.bb`, `SC.Hrel.IsStrHit`, `SC.Hrel.relUnInd`, `SC.Hrel.pivOf`
(`SCHrelDefs`); `SC.Phi.Geo3.aMinus`, `SC.Phi.Geo3.capHi`, `SC.Phi.Geo3.geoMass` (`SCPhi3Geom`);
`Walks.pl`, `Walks.mem_pl` (root `WalksCycleA`); `SCPathCount.pcN1a` (root); `dneg` (`SCGeomShape`);
`G3Steps`, `G7Steps`, `c1G7_order` (`SCGeomRates`).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCGeom

open Finset
open CritFPTAS.SC.Phi.Filter (FGeom)

/-! ## 1. Arms, the arm matrix, the cap classes -/

section Arms

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **The arms of `r` edges from the pivot `v_i` ending at `z`** (`levels.md:53`: "Let `T_r(i,z)` count
arms of length `r` from a pivot ending at `z`, times `d^{−r}`, starting in any forward slot, always
omitting the incoming edge"; LEVELS-VERDICT §1.1: "An arm is any simple path from the pivot whose
first step is not the incoming edge"): simple paths `[v_i, …, z]` of `r` edges whose second vertex is
not `v_{i−1}`. -/
def armsTo (X : FGeom V) [DecidableRel X.G.Adj] (i r : ℕ) (z : V) : Finset (List V) :=
  (Walks.pl X.G (X.v i) z).filter
    (fun A => A.length = r + 1 ∧ (1 ≤ i → A[1]? ≠ some (X.v (i - 1))))

/-- **The arm matrix** `T_r(i,z) = d^{−r} · #arms` (`levels.md:53`, (N6); `geometry.md:7`, (G1)). -/
def armT (X : FGeom V) [DecidableRel X.G.Adj] (d i r : ℕ) (z : V) : ℝ :=
  ((d : ℝ)⁻¹) ^ r * ((armsTo X i r z).card : ℝ)

theorem armT_nonneg (X : FGeom V) [DecidableRel X.G.Adj] (d i r : ℕ) (z : V) :
    0 ≤ armT X d i r z := by
  unfold armT; positivity

/-- The arms are exactly schrel's eligible arms (`SC.Hrel.IsArm`) of `r` edges ending at `z`. -/
theorem mem_armsTo (X : FGeom V) [DecidableRel X.G.Adj] {i r : ℕ} {z : V} {A : List V} :
    A ∈ armsTo X i r z ↔
      SC.Hrel.IsArm X i A ∧ A.length = r + 1 ∧ A.getLast? = some z := by
  unfold armsTo SC.Hrel.IsArm
  rw [mem_filter, Walks.mem_pl]
  tauto

/-- The endpoint-filtered form agrees with SC-LEVELS's strong arms (`SCLevelsDefs.lean:118`). -/
theorem armsTo_eq_filter_arms (X : FGeom V) [DecidableRel X.G.Adj] (i r : ℕ) (z : V) :
    armsTo X i r z = (SCLevels.arms X.G X.v i r).filter (fun A => A.getLast? = some z) := by
  ext A
  rw [mem_armsTo, mem_filter, SCLevels.mem_arms]
  unfold SC.Hrel.IsArm SCLevels.IsLvArm
  tauto

/-- The two arm matrices agree (`SCLevelsDefs.lean:124`). -/
theorem armT_eq_sclevels (X : FGeom V) [DecidableRel X.G.Adj] (d i r : ℕ) (z : V) :
    armT X d i r z = SCLevels.armT X.G d X.v i r z := by
  unfold armT SCLevels.armT
  rw [armsTo_eq_filter_arms]
  ring

open Classical in
/-- **The cap class of `T'_r`** (`geometry.md:7`: "`T_r` in (N6) allowing just `H_i ≥ r−C`, with a
fixed displacement `C`"): the backbone positions `i ≤ N` whose D6 cap `H_i = C₋(1+a_i^-)`
(`SC.Phi.Geo3.capHi`) is at least `r − Cdisp`. -/
def Jcap (X : FGeom V) (Cm Cdisp r : ℕ) : Finset ℕ :=
  (range (X.N + 1)).filter
    (fun i => (((r - Cdisp : ℕ)) : ℕ∞) ≤ SC.Phi.Geo3.capHi X.G X.v Cm i)

/-- **INTERFACE: LV-N6, strong form, column part** (SC-LEVELS; `levels.md:53–63`).  Stated for sets `J`
of backbone positions (`m₀ = 1`), with the constant `CN6` fixed before the record. The norm part is
used by SC-LEVELS but is not needed here. -/
def LVN6 (X : FGeom V) [DecidableRel X.G.Adj] (d : ℕ) (CN6 : ℝ) : Prop :=
  ∀ (J : Finset ℕ) (h r : ℕ), h ≤ r →
    (∀ i ∈ J, i ≤ X.N ∧ ((2 * h + 1 : ℕ) : ℕ∞) ≤ SC.Phi.Geo3.aMinus X.G X.v i) →
    ∀ z : V, ∑ i ∈ J, armT X d i r z ≤ CN6 * ((d : ℝ)⁻¹) ^ h

/-- Discharge the geometry column interface from SC-LEVELS's strong `(N6)` (`SCLevelsStmts.lean:198`). -/
theorem LVN6_of_sclevels (X : FGeom V) [DecidableRel X.G.Adj] {d : ℕ}
    (hdeg : ∀ v, X.G.degree v ≤ d + 1) {Dc G0 β : ℕ} (hX : X.FFacts Dc G0 β)
    (hN6 : SCLevels.LVN6Stmt d) : LVN6 X d (((d : ℝ) + 1) / d) := by
  intro J h r hhr hJ z
  simp_rw [armT_eq_sclevels]
  exact (hN6 V X.G hdeg X.v X.N ⟨hX.path_adj, hX.path_inj⟩ h J hJ).2.1 r hhr z

end Arms

/-! ## 2. The constants (fixed definitions, constants before inputs) -/

/-- The (N6) depth used for (G1) at arm length `r`: `⌊r/(4C₋)⌋ − (Cdisp+2)` (truncated). -/
def hG1 (Cm Cdisp r : ℕ) : ℕ := r / (4 * Cm) - (Cdisp + 2)

/-- **`γ` of (G1)** (PARAMS-SC row 36 `B.gammaG1`: "γ ~ 1/(4 C₋) for (G1)"). -/
def gammaG1 (Cm : ℕ) : ℝ := 1 / (4 * (Cm : ℝ))

/-- The (G1) column constant `CN6 · d^{Cdisp+3}`. -/
def CG1 (d Cdisp : ℕ) (CN6 : ℝ) : ℝ := CN6 * (d : ℝ) ^ (Cdisp + 3)

/-- **`c₁` of (G7)** (PARAMS-SC row 36a: "c₁ of (G7) := γ²/256 … Only c₁ is frozen"). -/
def c1G7 (γ : ℝ) : ℝ := γ ^ 2 / 256

/-- **The class-1 rate** `κ = γc₁/(6S)` (PARAMS-SC row 42; GEOM-VERDICT §2.2 "κ = γc₁/(6S)"). -/
def kappaGeo (γ c₁ S : ℝ) : ℝ := γ * c₁ / (6 * S)

/-- `h101_shape`'s exponent `γc₁/(2S)/3` is `kappaGeo`. -/
theorem kappaGeo_eq (γ c₁ S : ℝ) : γ * c₁ / (2 * S) / 3 = kappaGeo γ c₁ S := by
  unfold kappaGeo; ring


/-- `d^{−n}` in the `dneg` form: `dneg (log d) n = (d⁻¹)^n` (the D-NORM normalization `geoMass`). -/
theorem dneg_log_nat {d : ℕ} (hd : 0 < d) (n : ℕ) :
    dneg (Real.log d) (n : ℝ) = ((d : ℝ)⁻¹) ^ n := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  unfold dneg
  rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log hd', inv_pow]

/-- `d^{−x}` in `rpow` form is `dneg (log d) x`. -/
theorem rpow_neg_eq_dneg {d : ℝ} (hd : 0 < d) (x : ℝ) : d ^ (-x) = dneg (Real.log d) x := by
  unfold dneg
  rw [Real.rpow_def_of_pos hd]
  congr 1
  ring

/-- `γ` of (G1) is positive and at most `1` ("Take `γ ≤ 1`", `geometry.md:12`). -/
theorem gammaG1_pos_le {Cm : ℕ} (hCm : 1 ≤ Cm) : 0 < gammaG1 Cm ∧ gammaG1 Cm ≤ 1 := by
  have h : (1 : ℝ) ≤ Cm := by exact_mod_cast hCm
  unfold gammaG1
  constructor
  · positivity
  · rw [div_le_one (by positivity)]; linarith

/-! ## 3. Interface statements of the frozen upstream line `schrel` (verbatim) -/

section SchrelInterface

open CritFPTAS.SC.Hrel

/-- **INTERFACE (frozen upstream)**: `SC.Hrel.g3_first_actual_un` (file `SCHrelNodes.lean`, frozen
sha256 `00f6ae216166aba1c3a3bedf2fa650f8f58381a591d3e80b1991fc674088cb8c`), "H-rel composed with the
(G3) first bound, test 1 (the `hP`/`hPuw` inputs of SC-GEOMETRY, `geometry.md:38, :106`)".  The
binder list is copied verbatim (as a `∀`, with the section variables `{V : Type} [DecidableEq V]`
first). -/
def IfG3FirstActualUn : Prop :=
  ∀ {V : Type} [DecidableEq V] {d : ℕ} (hd : 2 ≤ d) {Cext Csup : ℝ} (hCe : 0 ≤ Cext)
    (hCs : 0 ≤ Csup) [Fintype V] (X : FGeom V) [DecidableRel X.G.Adj] {Dc G0 β : ℕ}
    (hX : X.FFacts Dc G0 β) {Λ₁ Λ₂ : Type} [Fintype Λ₁] [Fintype Λ₂] (N₁ : NamedPrefix X Λ₁)
    (N₂ : NamedPrefix X Λ₂) (μ₁ : Λ₁ → ℝ) (μ₂ : Λ₂ → ℝ) (hμ₁ : ∀ x, 0 ≤ μ₁ x)
    (hμ₂ : ∀ y, 0 ≤ μ₂ y) (hext₁ : HExt d Cext N₁.pref μ₁) (hext₂ : HExt d Cext N₂.pref μ₂)
    (Aker : Λ₁ → Λ₂ → ℝ) (hsup : ∀ x y, Aker x y ≤ Csup)
    (hsupp : ∀ x y, Aker x y ≠ 0 →
      X.IsUnW Dc (N₁.row x) (N₂.row y) (N₁.pref x) (N₂.pref y)),
    ∑ x, ∑ y, μ₁ x * Aker x y * μ₂ y ≤
      Csup * (2 * g3C d Dc Cext Cext) * (1 + (N₁.t : ℝ) + N₂.t) ^ 4 *
        SCPathCount.pcN1a d V X.G (bb X)

/-- **INTERFACE (frozen upstream)**: `SC.Hrel.g3_first_actual_sh` (file `SCHrelNodes.lean`, frozen
sha256 `00f6ae21…8cb8c`), the shifted test (loops and shifted sites, `geometry.md:34, :42, :79`).
Verbatim binder list. -/
def IfG3FirstActualSh : Prop :=
  ∀ {V : Type} [DecidableEq V] {d : ℕ} (hd : 2 ≤ d) {Cext Cpiv Csup : ℝ} (hCe : 0 ≤ Cext)
    (hCp : 0 ≤ Cpiv) (hCs : 0 ≤ Csup) [Fintype V] (X : FGeom V) [DecidableRel X.G.Adj]
    {Dc G0 β : ℕ} (hX : X.FFacts Dc G0 β) {Λ₁ Λ₂ : Type} [Fintype Λ₁] [Fintype Λ₂]
    (N₁ : NamedPrefix X Λ₁) (R : ShiftRecv X Λ₂) (μ₁ : Λ₁ → ℝ) (μ₂ : Λ₂ → ℝ)
    (hμ₁ : ∀ x, 0 ≤ μ₁ x) (hμ₂ : ∀ y, 0 ≤ μ₂ y) (hext : HExt d Cext N₁.pref μ₁)
    (hpiv : HPiv Cpiv (fun y => X.pos (R.row y)) μ₂) (Aker : Λ₁ → Λ₂ → ℝ)
    (hsup : ∀ x y, Aker x y ≤ Csup)
    (hsupp : ∀ x y, Aker x y ≠ 0 → ∃ Ω : X.Own,
      (X.IsStarW (N₁.row x) (N₁.pref x) (R.kpos y) Ω ∧ R.kpos y ≤ X.N) ∨
        IsStrHit X Dc (N₁.row x) (N₁.pref x) (R.kpos y) Ω),
    ∑ x, ∑ y, μ₁ x * Aker x y * μ₂ y ≤
      Csup * g3C d Dc Cext Cpiv * (1 + (N₁.t : ℝ)) ^ 4 * SCPathCount.pcN1a d V X.G (bb X)

/-- **INTERFACE (frozen upstream)**: `SC.Hrel.hrel_un` (file `SCHrelNodes.lean`, frozen sha256
`00f6ae21…8cb8c`), H-rel in kernel form, the pointwise upper bound (`geometry.md:56`, `:101` "with its
first contact relaxed to the prefix test"; the `hÃ` input of `branchMass_le_relax`).  Verbatim
binder list. -/
def IfHrelUn : Prop :=
  ∀ {V : Type} [DecidableEq V] [Fintype V] (X : FGeom V) [DecidableRel X.G.Adj] {Dc G0 β : ℕ}
    (hX : X.FFacts Dc G0 β) {Λ₁ Λ₂ : Type} (N₁ : NamedPrefix X Λ₁) (N₂ : NamedPrefix X Λ₂)
    (Aker : Λ₁ → Λ₂ → ℝ) {Csup : ℝ} (hC : 0 ≤ Csup) (hsup : ∀ x y, Aker x y ≤ Csup)
    (hsupp : ∀ x y, Aker x y ≠ 0 →
      X.IsUnW Dc (N₁.row x) (N₂.row y) (N₁.pref x) (N₂.pref y)),
    ∀ x y, Aker x y ≤
      Csup * relUnInd X Dc (N₁.ipos x) (N₁.pref x) (pivOf X (N₂.pref y)) (N₂.pref y)

end SchrelInterface

end CritFPTAS.SCGeom
