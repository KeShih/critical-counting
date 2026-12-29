import CritFPTAS.SCB25KDefs

/-!
# ConcreteB PHI-EXPAND, block B-KBD (K-BD-VALS), stage 1: definitions and statement shapes (`ConcreteBDefs`, sorry-free)

Line ConcreteB (design log `formalization/reports/CONCRETEB-design.md`; owner table `reports/COMP-OWNERS.md` §2.2
rows B07–B15, §4.2). Sorry-free: definitions and `Prop`-valued statements only.

## What this layer does
The consumer hypothesis is `SCB25.KBDValsAt K P Qd n T X Gn Vl Src rad` (binder of the root theorem
`SCB25.target_kbd_phi3`, `SCB25Final.lean`; READOUT-ASM `ConcreteC`). It asks, at every tolerance package `τ`, for a pin
whose point data satisfy `SCB25.KBDPt.Ok` on the ball of radii `rad τ`. Stage 1 (this skeleton) proves `KBDValsAt` from
**source-level** pin data, by replacing each derived bound of `KBDPt.Ok` by the hypotheses of the root lemma that
proves it, and by choosing the radii "activity last" (`combination.md:101, 118`):
* the three optional load bounds of `CopyB30.Hyps` (`Σ q² ≤ (ξ₃₀/9)ℰ`) by the per-shape envelopes of
  `SCB25.b27_cyclic`, `b27_scalar`, `b27_b22_z10_enl` (`combination.md:54–58`) at an activity `ρa`;
* the atomic load bound of `B28Pt.Ok` (`Σ q² ≤ ξℰ`) by the same envelopes and `SCB25.b27_total` (`combination.md:78–80`);
* the `(M4)` count `M4CountIface` by a marked-list system with `SCTies.m4Weight` weights (`ties.md:66–70`,
  `SCB25.m4CountIface_of_stmt`);
* the `(W9)` activity `wt_D ≤ B0^{1+k} ρ^k` at the X3 tolerance `ρ` by the same bound at the activity `ρa ≤ ρ`;
* the radii `rad τ := r τ (ρa τ)`, where `ρa τ` is below every activity threshold of the lemmas above.
The envelope constants `k τ` may depend on the tolerance package (`C_α`, `combination.md:50, 58`).
The `ℰ_U` clauses come from ConcreteD's SC-STOPS family through `SCStops.Sys.U7M3Concl` (adapter node `euOk_of_sys`).

## Named hypotheses (LOCAL_WORKFLOW §2.6)
* `KBDSrcAt … k r EU` — **OPEN: this line's own undelivered stage-2 obligation** (rows B07–B15; the instance
  construction of the decorations, priority lists, copies, ties and loads of Φ v3), not an upstream interface. Nothing
  produces it yet; its satisfiability (with `EUOk`) is not established in Lean (design log §6). Its clauses are the
  clauses of `KBDPin.Ok` verbatim, except the reduced ones listed above, which are replaced by their source-level
  antecedents.
* `EUOk … EU` — the `ℰ_U` part (non-negativity, SC-B26 (R3), measurability) of `KBDPin.Ok`, owner ConcreteD (D20);
  produced from `U7M3Concl` by `euOk_of_sys`.
* Frozen upstream statements: `SCTies.M4CountStmt` (root `SCTiesDefs`), `SCB26.EUNonnegStmt` (root `SCB26V1Defs`).

Block B-KID (K-ID-EXPAND, `KIDHyps`) is **not** stated here: it is refuted on the frozen D6 v3 bundle
(`CompT14.model4_not_rdHyps2`, `kidHyps_fail_on_path`, `reports/COMP-T14.md` §2.1) and waits for the D6 v4 decision.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.ConcreteB

open Finset Real MeasureTheory
open CritFPTAS.SC.Phi
open CritFPTAS.SCB25
open CritFPTAS.SCCube
open CritFPTAS.SCProb (pathSum)

/-! ## 1. Source-level load envelopes at an activity `ρa` (`combination.md:54–58`) -/

section Envelopes

/-- **(B27) cyclic envelope** of a site load `q` at activity `ρa` (`combination.md:58`; the hypotheses of `SCB25.b27_cyclic`). -/
def CycEnv {S : Type} [Fintype S] (q : S → ℝ) (ρa ρ₀ C0 E : ℝ) : Prop :=
  ∃ (Shp : Type) (_ : Fintype Shp) (kσ : Shp → ℕ) (qσ : Shp → S → ℝ) (Bσ : Shp → ℝ) (Z : ℝ),
    (∀ σ, 1 ≤ kσ σ) ∧ (∀ i, 0 ≤ q i) ∧ (∀ σ i, 0 ≤ qσ σ i) ∧ (∀ σ, 0 ≤ Bσ σ) ∧ 0 ≤ Z ∧ Z ≤ E ∧
    (∀ i, q i ≤ ∑ σ, ρa ^ kσ σ * qσ σ i) ∧ (∀ σ, ∑ i, qσ σ i ^ 2 ≤ Bσ σ ^ 2 * Z) ∧
    ∑ σ, ρ₀ ^ kσ σ * Bσ σ ≤ C0

/-- **(B27) scalar envelope** of a site load at activity `ρa` (`combination.md:58`; the hypotheses of `SCB25.b27_scalar`). -/
def ScalEnv {S : Type} [Fintype S] (q : S → ℝ) (ρa ρ₀ C0 CU E : ℝ) : Prop :=
  ∃ (Shp : Type) (_ : Fintype Shp) (kσ : Shp → ℕ) (uσ : Shp → S → ℝ) (Bσ : Shp → ℝ),
    (∀ σ, 1 ≤ kσ σ) ∧ (∀ i, 0 ≤ q i) ∧ (∀ σ i, 0 ≤ uσ σ i) ∧ (∀ σ, 0 ≤ Bσ σ) ∧ 0 ≤ E ∧
    (∀ i, q i ≤ ∑ σ, ρa ^ kσ σ * uσ σ i) ∧ (∀ σ, ∑ i, uσ σ i ^ 2 ≤ Bσ σ ^ 2 * (CU * E)) ∧
    ∑ σ, ρ₀ ^ kσ σ * Bσ σ ≤ C0

/-- **(B24)/(B27) enlarged-support envelope** of a site load at activity `ρa`, sites placed injectively in `ℤ`
(`combination.md:58`; the hypotheses of `SCB25.b27_b22_z10_enl`). -/
def EnlEnv {S : Type} [Fintype S] (q : S → ℝ) (ρa ηE C0 E : ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (supp Pc : ι → Finset ℤ) (rd : ι → ℤ → ℝ) (v : ι → ℝ) (p : ℤ → ℝ)
    (pos : S → ℤ),
    Function.Injective pos ∧ (∀ C, 0 ≤ v C) ∧ (∀ j, 0 ≤ p j) ∧ (∀ i, 0 ≤ q i) ∧ 0 ≤ E ∧
    (∀ C, ∀ i ∈ supp C, ∃ j ∈ Pc C, |((i - j : ℤ) : ℝ)| ≤ rd C j) ∧
    (∀ j, ∑ C, (if j ∈ Pc C then v C * Real.exp (ηE * rd C j) else 0) ≤ ρa * p j) ∧
    (∑ j ∈ Finset.univ.biUnion Pc, p j ^ 2 ≤ C0 * E) ∧
    ∀ i, q i ≤ ∑ C, if pos i ∈ supp C then v C else 0

end Envelopes

/-! ## 2. Source constants of stage 1 (fixed before every instance) -/

/-- Constants of the envelopes and of the `(M4)` list weights, fixed before the instance (`combination.md:118`). -/
structure SrcConst where
  /-- reference activity at which the shape sums are bounded (`combination.md:58`) -/
  ρ₀ : ℝ
  Ccyc : ℝ
  Cscal : ℝ
  CUs : ℝ
  /-- the enlarged-support rate `η` of (B24) -/
  ηE : ℝ
  Cenl : ℝ
  /-- the `(M4)` rate, count constant and mark multiplicity (`ties.md:66–70`) -/
  εM4 : ℝ
  CεM4 : ℝ
  CmM4 : ℕ
  /-- the activity window on which stage 2 supplies the pin -/
  ρmax : ℝ

/-- Side conditions on the stage-1 constants (the constant hypotheses of `b27_*` and `M4CountStmt`). -/
def SrcConst.Ok (k : SrcConst) : Prop :=
  0 < k.ρ₀ ∧ 0 ≤ k.Ccyc ∧ 0 ≤ k.Cscal ∧ 0 ≤ k.CUs ∧ 0 < k.ηE ∧ 0 ≤ k.Cenl ∧ 0 < k.εM4 ∧
    1 ≤ k.CεM4 ∧ 1 ≤ k.CmM4 ∧ 0 < k.ρmax

/-- **The three-family load envelope** of the `(B28)` atomic load (`combination.md:80`: "exactly the
distinguished-position proof of (B27)"). -/
def LoadEnv {S : Type} [Fintype S] (q : S → ℝ) (ρa : ℝ) (k : SrcConst) (E : ℝ) : Prop :=
  ∃ q₁ q₂ q₃ : S → ℝ, (∀ i, q i ≤ q₁ i + q₂ i + q₃ i) ∧ CycEnv q₁ ρa k.ρ₀ k.Ccyc E ∧
    ScalEnv q₂ ρa k.ρ₀ k.Cscal k.CUs E ∧ EnlEnv q₃ ρa k.ηE k.Cenl E

/-! ## 3. Source-level point data -/

section PointSrc

variable {d m t : ℕ}

/-- **`(M4)` list system** of a decoration: the lists are the marked-list system `M` with the factorized weights
`m4Weight` (`ties.md:66–70`; the hypotheses of `SCB25.m4CountIface_of_stmt`). -/
def M4Env (MD : DecModel d m t) (k : SrcConst) : Prop :=
  ∃ (WordInst Desc : Type) (_ : DecidableEq Desc) (M : SCTies.MarkedListSys (Fin t) MD.Lst WordInst Desc),
    MD.T = M.T ∧
    MD.wL = (fun L => SCTies.m4Weight (SCTies.m4WeightBase k.εM4 k.CεM4 k.CmM4) k.εM4
      (M.totDeg L) (M.totLen L)) ∧
    (∀ L : MD.Lst, ∀ w ∈ M.items L,
      1 ≤ M.dDeg (M.wDesc w) ∧ (M.wMarks w).card ≤ k.CmM4 * M.dDeg (M.wDesc w)) ∧
    (∀ (kk l : ℕ) (F : Finset Desc),
      (∀ D ∈ F, (∃ L : MD.Lst, ∃ w ∈ M.items L, M.wDesc w = D) ∧ M.dDeg D = kk ∧ M.dLen D = l) →
        (F.card : ℝ) ≤ k.CεM4 ^ (1 + kk) * Real.exp (k.εM4 * (l : ℝ)))

/-- **`CopyB30.Hyps` at source level** (`copyHypsSrc`): the three load clauses replaced by the envelopes at activity `ρa`, all
other clauses verbatim (`SCB25KDefs.lean:257`; `combination.md:54–58, 94`). -/
def copyHypsSrc (c : CopyB30 d) (g Ddeg : ℕ) (Cpi Cmk η α ξL E : ℝ) (k : SrcConst) (ρa : ℝ) : Prop :=
  c.M.Ddeg ≤ Ddeg ∧ c.M.B21Hyps η α ∧ 0 ≤ E ∧ c.Z ≤ E ∧
  ((c.X.card : ℝ) ≤ ((g + 1 : ℕ) : ℝ) * (Cpi * E) + (c.enlSum : ℝ)) ∧
  (∀ i, 0 ≤ c.M.sys.load η c.M.wEnv Finset.univ i) ∧
  (∀ i, c.M.sys.load η c.M.wEnv Finset.univ i ≤ c.M.qCyc i + c.M.qScal i + c.M.qMod i) ∧
  CycEnv c.M.qCyc ρa k.ρ₀ k.Ccyc E ∧
  ScalEnv c.M.qScal ρa k.ρ₀ k.Cscal k.CUs E ∧
  EnlEnv c.M.qMod ρa k.ηE k.Cenl E ∧
  c.Iso ⊆ Finset.univ ∧
  (∀ C ∈ Finset.univ \ c.Iso, c.flip C ∈ Finset.univ \ c.Iso) ∧
  (∀ C ∈ Finset.univ \ c.Iso, c.flip (c.flip C) = C) ∧
  (∀ C ∈ Finset.univ \ c.Iso, c.flip C ≠ C) ∧
  (∀ C ∈ Finset.univ \ c.Iso, MvPolynomial.eval 0 (c.M.aPol (c.flip C)) =
    -MvPolynomial.eval 0 (c.M.aPol C)) ∧
  (∑ C ∈ c.Iso, MvPolynomial.eval 0 (c.M.aPol C) = c.linSum + c.remCyc + c.remTerm + c.remLink) ∧
  ‖c.remCyc‖ ≤ ξL * (c.Z + (c.nReq : ℝ)) ∧
  ‖c.remTerm‖ ≤ ξL * (E + (c.nReq : ℝ)) ∧
  ‖c.remLink‖ ≤ ∑ j, |c.cLink j| * |c.W j| ∧
  (∑ j, c.cLink j ^ 2 ≤ ξL ^ 2 * E) ∧
  (∑ j, c.W j ^ 2 ≤ E) ∧
  (∑ i, c.M.markScale i ^ 2 ≤ Cmk * E)

/-- **`B28Pt.Ok` at source level**: the atomic load bound replaced by the three-family envelope at activity `ρa`,
all other clauses verbatim (`SCB25KDefs.lean:331`; `combination.md:76–80`). -/
def b28OkSrc (b : B28Pt d) (w : Word d t) (lp : List (Letter d) → Fin d → ℂ) (k : SrcConst)
    (ρa E : ℝ) : Prop :=
  b.Rem ⊆ b.Its ∧ (∀ C ∈ b.Its, 0 ≤ b.venv C) ∧ (∀ C ∈ b.Rem, b.last C ∈ b.S C) ∧
  (∀ C, b.Trem C ⊆ b.Tm C) ∧
  (∀ C ∈ b.Rem, ∑ x : Fin d, ∑ τ ∈ b.Tm C, ‖b.τv τ x‖ ≤ b.venv C) ∧
  (∀ C ∈ b.Its, b.S C ⊆ b.Sites) ∧
  (∀ j < t, ∀ x, lp ((wordToList w).take j) x =
    lcoef b.Rem b.last (fun C x => ∑ τ ∈ b.Trem C, b.τv τ x) j x) ∧
  LoadEnv (fun i : b.Sites => load b.Its b.S b.venv i.1) ρa k E

variable {V : Type} [Fintype V] [DecidableEq V] {Tag : Type} [Fintype Tag] [DecidableEq Tag]

/-- **`KBDPt.Ok` at source level** (`SCB25KDefs.lean:439`; `combination.md:102–114`): the (W9) activity at `ρa`,
`(M4)` by `M4Env`, the copies by `copyHypsSrc`, the (B28) loads by `b28OkSrc`; every other clause verbatim. -/
def ptOkSrc (pd : KBDPt d m t) (K : PhiConst2) (P : DirectedProblem V d) (X : Hid3.HidIdx3 V d)
    (Gn : UnivGen d) (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V) (Qd : AH.Quadrature d m)
    (Src : KBDSrc) (τ : KBDTol) (w : Word d t) (η : Hid2.Hid K X.toV2)
    (a : (SC.KID.mkIn3Pi K P X Gn Vl (piBare P)).toIn2.A20H K) (u : Fin 3 → ℂ) (z v : ℂ)
    (lp : List (Letter d) → Fin d → ℂ) (E : ℝ) (k : SrcConst) (ρa : ℝ) : Prop :=
  -- W9 at activity `ρa` (`combination.md:110`)
  (∀ D, 0 ≤ pd.wtD D ∧ pd.wtD D ≤ Src.B0 ^ (1 + pd.kD D) * ρa ^ pd.kD D) ∧
  (∀ D, pd.rD D ≤ Src.cW * (1 + pd.kD D)) ∧
  (∀ D, pd.wcode D ∈ SC.Words.witnessLists K.g (permBare P w) (pd.rD D)) ∧
  (∀ D D', pd.kD D = pd.kD D' → pd.rD D = pd.rD D' → pd.wcode D = pd.wcode D' → D = D') ∧
  -- DEC, verbatim (`combination.md:103`)
  (∀ ρ D₀, ∑ R ∈ ((SC.KID.mkIn3Pi K P X Gn Vl (piBare P)).toIn2.pieceSet K t).powerset,
      ∑ D ∈ ((SC.KID.mkIn3Pi K P X Gn Vl (piBare P)).toIn2.nameSet K t).powerset,
        (if pd.decOf ρ R D = D₀ then termB25 K P X Gn Vl w ρ η a u z v R D else 0) =
      (pd.wtD D₀ : ℂ) * (pd.MD D₀).Zdec ρ) ∧
  -- P4 (`combination.md:102–103`); (M4) by the marked-list system
  (∀ D, (pd.MD D).reqSys.A.CopyEdge) ∧
  (∀ D, M4Env (pd.MD D) k) ∧
  (∀ D, ∀ L, ∀ j ∈ (pd.MD D).T L, ∑ r : Fin m, (Qd.post ((w j).2 : ℕ) r : ℂ) * (pd.MD D).f L j r = 0) ∧
  (∀ D L j r, ‖(pd.MD D).f L j r‖ ≤ 1) ∧
  (∀ D L, (pd.MD D).cL L = ∑ s, pd.Wsel D L s * (pd.copy D L s).M.Zopt τ.α (pd.copy D L s).Del) ∧
  (∀ D L s, copyHypsSrc (pd.copy D L s) K.g Src.Ddeg (cPiB25 d) Src.Cmk τ.η τ.α τ.ξL E k ρa ∧
    (pd.copy D L s).PredXLink K Gn t (permBare P w) ∧
    (pd.copy D L s).linSum.re ≤ pathSum (ReL rawSlot (fun _ => True) lp) (wordToList w)) ∧
  (∀ D L, Real.sqrt ((pd.MD D).wL L) * ∑ s, ‖pd.Wsel D L s‖ *
      Real.exp (τ.χ * ((pd.copy D L s).nReq : ℝ) + τ.η * ((pd.copy D L s).enlSum : ℝ)) ≤
        Xf (pd.MD D).reqSys.tieData (compCcp (pd.MD D).reqSys) (pd.MD D).reqSys.N.isP
          ((pd.MD D).listToP L) ∧
    Real.sqrt ((pd.MD D).wL L) * ∑ s, ‖pd.Wsel D L s‖ *
      Real.exp (τ.χ * ((pd.copy D L s).nReq : ℝ) + τ.η * ((pd.copy D L s).enlSum : ℝ)) ≤
        Xt (pd.MD D).reqSys.tieData (compCcp (pd.MD D).reqSys) (pd.MD D).reqSys.N.isP
          ((pd.MD D).listToP L)) ∧
  -- TIES, verbatim (`ties.md:50–64`)
  (∀ D, (pd.ties D).Ok τ.q Src.Nt Src.κt Src.εt (τ.χ' / 2) E Src.Cext ((permBare P w).card : ℝ)) ∧
  -- B28 at source level (`combination.md:78`)
  b28OkSrc pd.b28 w lp k ρa E

end PointSrc

/-! ## 4. The pin at source level, the `ℰ_U` part, and the stage-2 interface -/

section PinSrc

variable {V : Type} [Fintype V] [DecidableEq V] {d m t : ℕ} {Tag : Type} [Fintype Tag]
  [DecidableEq Tag]

/-- The type of the `ℰ_U` family of a pin (`SCB25KDefs.lean:420`). -/
abbrev EUFam (K : PhiConst2) (P : DirectedProblem V d) (X : Hid3.HidIdx3 V d) (Gn : UnivGen d)
    (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V) : Type :=
  Word d t → Finset V × Finset V → SCB26.PhiEnv K X.toV2 →
    (SC.KID.mkIn3Pi K P X Gn Vl (piBare P)).toIn2.A20H K → ℝ

/-- **The `ℰ_U` part of `KBDPin.Ok`** (owner ConcreteD, D20): `ℰ_U ≥ 0`, SC-B26 (R3) on bare-live words, and
measurability (`SCB25KDefs.lean:470`; `combination.md:23`). -/
def EUOk (K : PhiConst2) (P : DirectedProblem V d) (X : Hid3.HidIdx3 V d) (Gn : UnivGen d)
    (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V) (Src : KBDSrc) (EU : EUFam K P X Gn Vl) : Prop :=
  (∀ w p τ' a, 0 ≤ EU w p τ' a) ∧
  (∀ w, (P.bareRun w).isSome → ∀ τ' a,
    ∑ p, SCB26.jointLaw2 K P X.toV2 τ' p * Real.exp (Src.cU * EU w p τ' a) ≤
      Real.exp (Src.CU * (Probe2A5.zWord P Src.Zfam w + Probe2A5.biasBare P w))) ∧
  (∀ w a, Measurable (fun η : Hid2.Hid K X.toV2 =>
    EU w (SCB26.spinPair K X.toV2 η) (SCB26.phiEnv K X.toV2 η) a))

/-- **`KBDPin.Ok` at source level** (`SCB25KDefs.lean:466`): integrability verbatim and the point clauses at source
level at activity `ρa` (the `ℰ_U` clauses are `EUOk`). -/
def pinOkSrc {K : PhiConst2} {P : DirectedProblem V d} {X : Hid3.HidIdx3 V d} {Gn : UnivGen d}
    {Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V} (pin : KBDPin K P X Gn Vl)
    (Qd : AH.Quadrature d m) (n : ℕ) (T : ℝ) (Src : KBDSrc) (τ : KBDTol) (k : SrcConst) (ρa : ℝ)
    (ρu ν rv : ℝ) : Prop :=
  (∀ w ρ u z v,
    Integrable (fun η => ∑ a, ((SC.KID.mkIn3Pi K P X Gn Vl (piBare P)).toIn2.a20Law K a : ℂ) *
      zDirB25 K P X Gn Vl w ρ η a u z v) (X.muPhi3 K P) ∧
    Integrable (fun η => ∑ a, (SC.KID.mkIn3Pi K P X Gn Vl (piBare P)).toIn2.a20Law K a *
      ‖zDirB25 K P X Gn Vl w ρ η a u z v‖ ^ 2) (X.muPhi3 K P)) ∧
  (∀ u z v (χ'' : ℝ),
    Integrable (fun η => ∑ a, (SC.KID.mkIn3Pi K P X Gn Vl (piBare P)).toIn2.a20Law K a *
      AH.bareE P Qd n T t (fun w _ =>
        Real.exp (2 * pathSum (ReL rawSlot (fun _ => True) (pin.lpred η a u z v)) (wordToList w) +
          2 * χ'' * scoreB26 K P X pin.EU Src.C₀ w η a))) (X.muPhi3 K P)) ∧
  (∀ u : Fin 3 → ℂ, (∀ i, ‖u i‖ ≤ ρu) → ∀ z : ℂ, ‖z‖ ≤ Real.exp ν → ∀ v ∈ InterpLog.tube rv,
    ∀ w η a, (P.bareRun w).isSome = true → AH.maskBare P n T w ≠ 0 →
      ptOkSrc (pin.pt w η a u z v) K P X Gn Vl Qd Src τ w η a u z v (pin.lpred η a u z v)
        (scoreB26 K P X pin.EU Src.C₀ w η a) k ρa)

/-- **Stage-2 obligation (OPEN, this line's own, rows B07–B15)**: with the instance's `ℰ_U` family `EU τ`, at every
tolerance package `τ` and every activity `ρa ∈ (0, (k τ).ρmax]`, a pin with source-level data at the constants `k τ` on
the ball of radii `r τ ρa` (`combination.md:58, 97, 101, 118`). -/
def KBDSrcAt (K : PhiConst2) (P : DirectedProblem V d) (Qd : AH.Quadrature d m) (n : ℕ) (T : ℝ)
    (X : Hid3.HidIdx3 V d) (Gn : UnivGen d) (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V)
    (Src : KBDSrc) (k : KBDTol → SrcConst) (r : KBDTol → ℝ → ℝ × ℝ × ℝ)
    (EU : KBDTol → EUFam K P X Gn Vl) : Prop :=
  ∀ τ : KBDTol, τ.Pos → ∀ ρa : ℝ, 0 < ρa → ρa ≤ (k τ).ρmax →
    ∃ pin : KBDPin K P X Gn Vl, pin.EU = EU τ ∧
      pinOkSrc pin Qd n T Src τ (k τ) ρa (r τ ρa).1 (r τ ρa).2.1 (r τ ρa).2.2

end PinSrc

/-! ## 5. Admissible activities ("activity last", `combination.md:101, 118`) -/

/-- **An admissible activity `ρa` at tolerance `τ`**: positive, at most `ρmax` and the X3 activity `τ.ρ`, and below the
thresholds at which the envelopes give the copy loads `≤ (ξ₃₀/9)ℰ` and the (B28) atomic load `≤ ξℰ`
(the conclusions of `b27_cyclic`, `b27_scalar`, `b27_b22_z10_enl`, `b27_total`). -/
def ActGood (k : SrcConst) (τ : KBDTol) (ρa : ℝ) : Prop :=
  0 < ρa ∧ ρa ≤ k.ρmax ∧ ρa ≤ τ.ρ ∧
  (∀ {S : Type} [Fintype S] (q : S → ℝ) (ρ' E : ℝ), 0 ≤ ρ' → ρ' ≤ ρa →
    CycEnv q ρ' k.ρ₀ k.Ccyc E → ∑ i, q i ^ 2 ≤ (τ.ξ30 / 9) * E) ∧
  (∀ {S : Type} [Fintype S] (q : S → ℝ) (ρ' E : ℝ), 0 ≤ ρ' → ρ' ≤ ρa →
    ScalEnv q ρ' k.ρ₀ k.Cscal k.CUs E → ∑ i, q i ^ 2 ≤ (τ.ξ30 / 9) * E) ∧
  (∀ {S : Type} [Fintype S] (q : S → ℝ) (ρ' E : ℝ), 0 ≤ ρ' → ρ' ≤ ρa →
    EnlEnv q ρ' k.ηE k.Cenl E → ∑ i, q i ^ 2 ≤ (τ.ξ30 / 9) * E) ∧
  (∀ {S : Type} [Fintype S] (q : S → ℝ) (ρ' E : ℝ), 0 ≤ ρ' → ρ' ≤ ρa → (∀ i, 0 ≤ q i) →
    LoadEnv q ρ' k E → ∑ i, q i ^ 2 ≤ τ.ξ * E)

/-! ## 6. Statement shapes of the targets -/

/-- **Target shape (B-KBD, constants first)**: from the tolerance-dependent stage-1 constants `k` and a positive radii
map `r`, a radii map `rad` (a function of the tolerance only, uniform in `d, K, Src`) such that every instance with
`EUOk` and `KBDSrcAt` carries the consumer hypothesis `SCB25.KBDValsAt` verbatim (`SCB25KDefs.lean:502`; consumer
`SCB25.target_kbd_phi3`). -/
def KBDValsTargetStmt (k : KBDTol → SrcConst) (r : KBDTol → ℝ → ℝ × ℝ × ℝ) : Prop :=
  ∃ rad : KBDTol → ℝ × ℝ × ℝ,
    (∀ τ : KBDTol, τ.Pos → 0 < (rad τ).1 ∧ 0 < (rad τ).2.1 ∧ 0 < (rad τ).2.2) ∧
    ∀ {d : ℕ} (K : PhiConst2) (Src : KBDSrc), Src.Ok d →
    ∀ {V : Type} [Fintype V] [DecidableEq V] {m t : ℕ} (P : DirectedProblem V d)
      (Qd : AH.Quadrature d m) (n : ℕ) (T : ℝ) {Tag : Type} [Fintype Tag] [DecidableEq Tag]
      (X : Hid3.HidIdx3 V d) (Gn : UnivGen d) (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V)
      (EU : KBDTol → EUFam K P X Gn Vl),
      (∀ τ : KBDTol, τ.Pos → EUOk K P X Gn Vl Src (EU τ)) →
      KBDSrcAt K P Qd n T X Gn Vl Src k r EU →
      KBDValsAt K P Qd n T X Gn Vl Src rad

end CritFPTAS.ConcreteB
