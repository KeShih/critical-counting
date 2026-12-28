import CritFPTAS.SCPhi2Place
import CritFPTAS.SCPhi2Hid
import CritFPTAS.SCAnPoisson
import CritFPTAS.SCArmsN_geo_cnt

/-!
# SC-COVER: definitions and target statements (`SCCoverDefs`, sorry-free)

Obligation `sccover` = DAG node `SC-COVER` (`reports/simplify/phase0/CORRECTED-DAG.md:139`:
"(A20) exactness, declared sets, §5 measurability (R-G5)").  Design log: `reports/SCCOVER-design.md`.
Source: `proof/cover.md` §§1–5 (sha256 `4acd3213…`); `proof/projection.md` §4 (`:176–177`);
CORRECTIONS R-G5, R-F; `reports/simplify/probe2/A6A4-VERDICT.md` §2.4 (`C_tag`).

## Content

* **§1 The arrow scheme of cover §3.**  A `CoverInst` is the combinatorial skeleton of one term:
  scalar demands (each with its tag and its own declared set) and the declared sets (finite sets of
  tags).  `eligible x` = declared sets other than `own x` containing `tag x` (`cover.md:30`);
  `arrows` = all arrow choices; `demM τ` (`m`) and `othN τ` (`n`) are the (A20) exponents
  (`cover.md:43`).
* **§2 The (A20)-fin law** of the root (`SCAn.A20`, node A20-FIN) on a tag type: `lawT`, `facT`,
  `arrowSum`.  `PhiIn2.a20Law K` and `PhiIn2.a20Fac K` of the frozen Φ v2/v3 are these at
  `(K.ε0, K.M20)` (by `rfl`).
* **§3 Declared sets and same-word exclusion** (cover §2): `declBalls` (items 1–2, over root
  `SCArms.N.geo_cnt_ball`), `strSet` (item 4, no offshoot at `j`), `cTag` (PARAMS-SC row 58),
  `incTags` (`Q_z`) and `DisjointNonAdj` ((N2) interior separation, `cover.md:34`).
* **§4 Cover §§4–5 filter helpers**: `withPath` (path-prefix change for R-G5) and `IsUnG9W`
  (unshifted (G9) witness, discharging `SCPhi2Filter.lean:55` NIT (3)).
* **§5 Target statements** (Props, constants before inputs, P16): `A20ExactStmt`,
  `A20ExactPhiStmt`, `A20FilteredStmt`, `PricePhiStmt`, `PricePlaceStmt`, `DeclCardStmt`,
  `ImplTagStmt`, `SameWordExclStmt`, `ProjVanishStmt`, `PredictStmt`, `StrSetPredictStmt`,
  `FilterLocalStmt`, `NonVacStmt`.

## Named hypotheses of the targets (discharged by consumers K-ID / RD4 / RD12 / SC-PLACEMENT)

* `Wf` — own set contains the demand's tag (`cover.md:27`), distinct demands at one tag lie in
  distinct sets (`cover.md:43`).
* `hcov` — genuine arguments `reads S` lie in `C.mem S` (`cover.md:25`).
* `hproj` — projection §4 vanishing (`cover.md:30`; concrete discharge in `ProjVanishStmt`).
* `hfilt` — cover §4 filters hold on genuine nonzero summands (`cover.md:52`; concrete discharge in
  `A20FilteredStmt` via root `Filter.FGeom.filter_exact2` with the INTERFACE-PENDING `(I4)` input
  `I4At` of SC-SHORTENING.I4).
* `DisjointNonAdj` — (N2) interior separation (SC-LEVELS, INTERFACE-PENDING).
* multiplicities `≤ M` (A20-fin truncation, R-20).
-/

namespace CritFPTAS.SC.Cover

open Finset

/-! ## §1 The arrow scheme (cover §3) -/

/-- **The combinatorial skeleton of one term** (`cover.md:30–43`): scalar demands with a tag and an
own declared set, and declared sets as finite tag sets (`cover.md:25`). -/
structure CoverInst (Tag : Type) where
  Dm : Type
  [fDm : Fintype Dm]
  [dDm : DecidableEq Dm]
  St : Type
  [fSt : Fintype St]
  [dSt : DecidableEq St]
  tag : Dm → Tag
  own : Dm → St
  mem : St → Finset Tag

attribute [instance] CoverInst.fDm CoverInst.dDm CoverInst.fSt CoverInst.dSt

namespace CoverInst

variable {Tag : Type} [Fintype Tag] [DecidableEq Tag] (C : CoverInst Tag)

/-- Eligible destinations of a demand: declared sets other than its own containing its tag
(`cover.md:30`). -/
def eligible (x : C.Dm) : Finset C.St :=
  univ.filter fun S => C.tag x ∈ C.mem S ∧ S ≠ C.own x

/-- All arrow choices: one eligible destination per demand (`cover.md:30`). -/
def arrows : Finset (C.Dm → C.St) := Fintype.piFinset C.eligible

/-- `m`: number of demands at tag `τ` (`cover.md:43`). -/
def demM (τ : Tag) : ℕ := (univ.filter fun x : C.Dm => C.tag x = τ).card

/-- `n`: number of declared sets containing `τ` that carry no demand at `τ` (`cover.md:43`). -/
def othN (τ : Tag) : ℕ :=
  (univ.filter fun S : C.St => τ ∈ C.mem S ∧ ∀ x : C.Dm, C.tag x = τ → C.own x ≠ S).card

/-- Well-formedness: own set contains the demand's tag (`cover.md:27`), and distinct demands at one
tag lie in distinct sets (`cover.md:43`). -/
def Wf : Prop :=
  (∀ x, C.tag x ∈ C.mem (C.own x)) ∧ ∀ x y, C.tag x = C.tag y → C.own x = C.own y → x = y

/-- Every demand has an eligible destination (`cover.md:43`). -/
def Covered : Prop := ∀ x, (C.eligible x).Nonempty

end CoverInst

/-! ## §2 The (A20)-fin law on a tag type (root A20-FIN) -/

/-- One grid atom of the (A20)-fin law at truncation `M` (`SCAn.A20`). -/
abbrev Grid (M : ℕ) := Fin (2 * M + 1) × Fin (2 * M + 1)

variable {Tag : Type} [Fintype Tag] [DecidableEq Tag]

/-- Product (A20)-fin law over tags (`PhiIn2.a20Law` at `(ε, M)`). -/
noncomputable def lawT (ε : ℝ) (M : ℕ) (a : Tag → Grid M) : ℝ :=
  ∏ τ, SCAn.A20.a20Wt ε (SCAn.A20.a20C ε) M (a τ)

/-- Factor `∏_τ X_τ^{e₁ τ} Y_τ^{e₂ τ}` (`cover.md:43`; `PhiIn2.a20Fac` at `(ε, M)`). -/
noncomputable def facT (ε : ℝ) (M : ℕ) (e₁ e₂ : Tag → ℕ) (a : Tag → Grid M) : ℂ :=
  ∏ τ, SCAn.A20.a20X (SCAn.A20.a20C ε) M (a τ) ^ e₁ τ * SCAn.A20.a20Y ε M (a τ) ^ e₂ τ

open Classical in
/-- **The exact arrow sum** (`cover.md:30–43, 52`): sum over arrow choices of the (A20)-expectation
of the filtered true coefficient `T` times the (A20) factor. -/
noncomputable def arrowSum (C : CoverInst Tag) (ε : ℝ) (M : ℕ) (T : ℂ)
    (F : (C.Dm → C.St) → Prop) : ℂ :=
  ∑ f ∈ C.arrows, ∑ a : Tag → Grid M,
    (lawT ε M a : ℂ) * ((if F f then T else 0) * facT ε M C.demM C.othN a)

/-! ## §3 Declared sets and same-word separation (cover §2) -/

section decl

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Physical balls of radius `r` about a list of centres (`cover.md:27`, item 1; item 2 with
`r = 1`). -/
noncomputable def declBalls (H : SimpleGraph V) (r : ℕ) (cs : List V) : Finset V :=
  cs.toFinset.biUnion fun z => SCArms.N.geo_cnt_ball H z r

open Classical in
/-- **The preceding-stretch set** (`cover.md:30`, item 4): backbone `v i₁, …, v j` and endpoints of
simple side routes of length `≤ D₀` from `v k`, `i₁ ≤ k < j`, leaving along neither backbone edge
(no offshoot at `j`). -/
noncomputable def strSet (H : SimpleGraph V) (D₀ : ℕ) (v : ℕ → V) (i₁ j : ℕ) : Finset V :=
  ((List.range' i₁ (j + 1 - i₁)).map v).toFinset ∪
    (Finset.Ico i₁ j).biUnion fun k => univ.filter fun y =>
      ∃ p : H.Walk (v k) y, p.IsPath ∧ p.length ≤ D₀ ∧
        (0 < p.length → p.getVert 1 ≠ v (k + 1) ∧ (k = 0 ∨ p.getVert 1 ≠ v (k - 1)))

/-- The cover §2 implicit-interval tag constant `C_tag(d, D₀) = 3(d+2)d^{D₀+1}` (`PARAMS-SC` #58;
`A6A4-VERDICT.md` §2.4). -/
def cTag (d D₀ : ℕ) : ℕ := 3 * (d + 2) * d ^ (D₀ + 1)

/-- Ordered edges incident to `z` (`projection.md:107`, `Q_z = {(z, v), (v, z) : v ∼ z}`). -/
def incTags (H : SimpleGraph V) [DecidableRel H.Adj] (z : V) : Finset (V × V) :=
  univ.filter fun e => H.Adj e.1 e.2 ∧ (e.1 = z ∨ e.2 = z)

/-- (N2) separation of two interiors (`cover.md:34`: "distinct and nonadjacent"). -/
def DisjointNonAdj (H : SimpleGraph V) (I₁ I₂ : Finset V) : Prop :=
  ∀ u ∈ I₁, ∀ v ∈ I₂, u ≠ v ∧ ¬ H.Adj u v

end decl

/-! ## §4 Cover §§4–5 filter helpers -/

/-- Root filter geometry with its backbone replaced by `v'` (all records, legs and owners
unchanged; R-G5). -/
abbrev withPath {V : Type*} (X : SC.Phi.Filter.FGeom V) (v' : ℕ → V) : SC.Phi.Filter.FGeom V :=
  { X with v := v' }

/-- **Unshifted (G9) witness** (`cover.md:62`; `SCPhi2Filter.lean:55` NIT (3)): an unshifted
witness (in either position order) whose arriving row `ra` is ordinary with main leg `A`. -/
def IsUnG9W {V : Type*} [DecidableEq V] (X : SC.Phi.Filter.FGeom V) (Dc : ℕ)
    (ra : X.Row) (A : List V) (rr : X.Row) (L : List V) : Prop :=
  A ∈ X.main ra ∧ ¬ X.isD ra ∧ (X.IsUnW Dc ra rr A L ∨ X.IsUnW Dc rr ra L A)

/-! ## §5 Target statements (constants before inputs, P16) -/

/-- **(A20) exactness with filters** (`cover.md:30–43, 52`): constants `ε > 0, M` first; for every
well-formed term skeleton with multiplicities `≤ M`, under `hcov`, `hproj`, `hfilt`, the exact
arrow sum returns `T`. -/
def A20ExactStmt : Prop :=
  ∀ (ε : ℝ), 0 < ε → ∀ (M : ℕ) {Tag : Type} [Fintype Tag] [DecidableEq Tag] (C : CoverInst Tag)
    (reads : C.St → Finset Tag) (T : ℂ) (F : (C.Dm → C.St) → Prop),
    C.Wf → (∀ τ, C.demM τ ≤ M) → (∀ τ, C.othN τ ≤ M) →
    (∀ S, reads S ⊆ C.mem S) →
    ((∃ x, ∀ S, S ≠ C.own x → C.tag x ∉ reads S) → T = 0) →
    (T ≠ 0 → ∀ f ∈ C.arrows, F f) →
    arrowSum C ε M T F = T

open Classical in
/-- **(A20) exactness on frozen Φ v2/v3 objects** (`PhiIn2.a20Law`, `PhiIn2.a20Fac`; `cover.md:30–43`):
for records `R` whose per-record multiplicities sum to `C.demM, C.othN`, the filtered arrow sum of
`T · ∏_{I∈R} a20Fac I` against `a20Law` equals `T`. -/
def A20ExactPhiStmt : Prop :=
  ∀ {d : ℕ} {Pth : Type} (K : SC.Phi.PhiConst2), 0 < K.ε0 →
    ∀ (In : SC.Phi.PhiIn2 d Pth) (p : Pth) (η : In.Hid) (R : Finset (SC.Phi.IRec2 d))
      (C : CoverInst In.Tag) (reads : C.St → Finset In.Tag) (T : ℂ) (F : (C.Dm → C.St) → Prop),
      C.Wf →
      (∀ τ, ∑ I ∈ R, In.dem p η I τ = C.demM τ) → (∀ τ, ∑ I ∈ R, In.oth p η I τ = C.othN τ) →
      (∀ τ, C.demM τ ≤ K.M20) → (∀ τ, C.othN τ ≤ K.M20) →
      (∀ S, reads S ⊆ C.mem S) →
      ((∃ x, ∀ S, S ≠ C.own x → C.tag x ∉ reads S) → T = 0) →
      (T ≠ 0 → ∀ f ∈ C.arrows, F f) →
      ∑ f ∈ C.arrows, ∑ a : In.A20H K, (In.a20Law K a : ℂ) *
        ((if F f then T else 0) * ∏ I ∈ R, In.a20Fac K p I η a) = T

/-- **(A20) exactness composed with cover §4 FILTER v2** (`cover.md:52, 62`; R04 Lemma F(e)+(f)):
with the (I4) input `I4At` of SC-SHORTENING (INTERFACE-PENDING) and genuine unshifted, shifted and
unshifted-(G9) witnesses for every eligible arrow choice, inserting `filterInd2` preserves `T`. -/
def A20FilteredStmt : Prop :=
  ∀ (K : SC.Phi.PhiConst2), K.Ok →
    ∀ {V : Type} [DecidableEq V] (X : SC.Phi.Filter.FGeom V) {G0 β : ℕ},
      X.FFacts K.Dc G0 β →
      ∀ {Tag : Type} [Fintype Tag] [DecidableEq Tag] (C : CoverInst Tag)
        (reads : C.St → Finset Tag) (T : ℂ)
        (un : (C.Dm → C.St) → List (X.Row × X.Row × List V × List V))
        (sh : (C.Dm → C.St) → List (X.Row × List V × ℕ))
        (g9 : (C.Dm → C.St) → List (X.Row × List V × X.Row × List V)),
        C.Wf → (∀ τ, C.demM τ ≤ K.M20) → (∀ τ, C.othN τ ≤ K.M20) →
        (∀ S, reads S ⊆ C.mem S) →
        ((∃ x, ∀ S, S ≠ C.own x → C.tag x ∉ reads S) → T = 0) →
        (T ≠ 0 → ∀ f ∈ C.arrows,
          (∀ x ∈ un f, X.IsUnW K.Dc x.1 x.2.1 x.2.2.1 x.2.2.2 ∧ X.pos x.1 < X.pos x.2.1) ∧
          (∀ y ∈ sh f, ∃ Ω, X.IsStarW y.1 y.2.1 y.2.2 Ω ∨
            (X.IsStrW y.1 y.2.1 y.2.2 Ω ∧ Ω ≠ X.owner y.1) ∨
            (X.IsStrW y.1 y.2.1 y.2.2 Ω ∧ Ω = X.owner y.1)) ∧
          (∀ z ∈ g9 f, IsUnG9W X K.Dc z.1 z.2.1 z.2.2.1 z.2.2.2) ∧
          (∀ z ∈ g9 f, ∀ w, z.2.2.2.getLast? = some w →
            X.I4At K.deltaZ1 K.CZ (X.pos z.1) w (z.2.2.2.length - 1))) →
        ∑ f ∈ C.arrows, ∑ a : Tag → Grid K.M20,
          (lawT K.ε0 K.M20 a : ℂ) *
            (((X.filterInd2 K.Dc K.S9 K.K9 (un f) (sh f) (g9 f) : ℂ) * T) *
              facT K.ε0 K.M20 C.demM C.othN a) = T

/-- **Modulus of a record's (A20) factor** (`cover.md:45–49`; `combination.md:30`): exactly
`C_ε^{#demands} e^{ε·#other tags}` at every atom. -/
def PricePhiStmt : Prop :=
  ∀ {d : ℕ} {Pth : Type} (K : SC.Phi.PhiConst2), 0 < K.ε0 →
    ∀ (In : SC.Phi.PhiIn2 d Pth) (p : Pth) (η : In.Hid) (I : SC.Phi.IRec2 d) (a : In.A20H K),
      ‖In.a20Fac K p I η a‖ =
        SCAn.A20.a20C K.ε0 ^ (∑ τ, In.dem p η I τ) * Real.exp (K.ε0 * ∑ τ, In.oth p η I τ)

/-- **Price of a term's (A20) factors** (`cover.md:49`; `combination.md:30`): at most
`C_ε^{#demands} · e^{ε_0 · Σ_S |S|}`. -/
def PricePlaceStmt : Prop :=
  ∀ {d : ℕ} {Pth : Type} (K : SC.Phi.PhiConst2), 0 < K.ε0 →
    ∀ (In : SC.Phi.PhiIn2 d Pth) (p : Pth) (η : In.Hid) (R : Finset (SC.Phi.IRec2 d))
      (C : CoverInst In.Tag) (a : In.A20H K),
      (∀ τ, ∑ I ∈ R, In.dem p η I τ = C.demM τ) → (∀ τ, ∑ I ∈ R, In.oth p η I τ = C.othN τ) →
      ‖∏ I ∈ R, In.a20Fac K p I η a‖ ≤
        SCAn.A20.a20C K.ε0 ^ Fintype.card C.Dm * Real.exp (K.ε0 * ∑ S, ((C.mem S).card : ℝ))

/-- **Declared sets are linear in supplied lengths** (`cover.md:32`): in a graph of max degree
`d + 1`, `d ≥ 2`, balls about `cs` have `≤ |cs|·3d^r` vertices (and `≤ |cs|·(d+2)` for `r = 1`),
and a stretch set has `≤ (j+1−i₁)·3d^{D₀}` vertices. -/
def DeclCardStmt : Prop :=
  ∀ (d : ℕ), 2 ≤ d →
    ∀ {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj],
      (∀ v, H.degree v ≤ d + 1) →
      (∀ (r : ℕ) (cs : List V), (declBalls H r cs).card ≤ cs.length * (3 * d ^ r)) ∧
      (∀ (cs : List V), (declBalls H 1 cs).card ≤ cs.length * (d + 2)) ∧
      ∀ (D₀ : ℕ) (v : ℕ → V) (i₁ j : ℕ), (strSet H D₀ v i₁ j).card ≤ (j + 1 - i₁) * (3 * d ^ D₀)

/-- **Implicit-interval tag count** (`cover.md:32`; `A6A4-VERDICT.md` §2.4; `PARAMS-SC` #58, RD12):
stretch tags plus terminal star tags are at most `cTag d D₀ * m` for padded length `m ≥ 1`. -/
def ImplTagStmt : Prop :=
  ∀ (d D₀ : ℕ), 2 ≤ d →
    ∀ {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj],
      (∀ v, H.degree v ≤ d + 1) →
      ∀ (v : ℕ → V) (i₁ j m : ℕ) (cs : List V),
        1 ≤ m → j + 1 - i₁ ≤ m → cs.length ≤ m + 2 →
        (strSet H D₀ v i₁ j).card + (declBalls H 1 cs).card ≤ cTag d D₀ * m

/-- **Same-word exclusion from (N2) interior separation** (`cover.md:34`; `projection.md:177`; K-ID
C1/C2/C4): disjoint nonadjacent interiors have disjoint phase sets `Q_z` and no remote-derivative
match into the partner's `Q_{z'}`. -/
def SameWordExclStmt : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (I₁ I₂ : Finset V), DisjointNonAdj H I₁ I₂ →
    (∀ z₁ ∈ I₁, ∀ z₂ ∈ I₂, z₁ ≠ z₂ ∧ ¬ H.Adj z₁ z₂) ∧
    (∀ z₁ ∈ I₁, ∀ z₂ ∈ I₂, Disjoint (incTags H z₁) (incTags H z₂)) ∧
    (∀ p ∈ I₁, ∀ a : V, H.Adj p a → ∀ z₂ ∈ I₂,
      (p, a) ∉ incTags H z₂ ∧ (a, p) ∉ incTags H z₂)

/-- **Projection §4 vanishing test** (`cover.md:30`; `projection.md:176`): physical `D_z` integral
vanishes for functions omitting `σ_z`; auxiliary `(ρ_q − 1)` integral vanishes under `phaseLaw1`. -/
def ProjVanishStmt : Prop :=
  (∀ {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      {S : Finset V} {lam : V → ℝ}, (∀ v ∈ S, 0 < lam v) →
      ∀ {z : V}, z ∈ S → ∀ (F : Finset V → ℂ), (∀ J, F (insert z J) = F (J.erase z)) →
      ∑ I : SCAn.Poisson.hcΩ G S,
        (SCAn.Poisson.hcWt G S lam I : ℂ) * (SCAn.Poisson.hcD G lam z I.1 : ℂ) * F I.1 = 0) ∧
  ∀ c : ℂ, ∫ φ, (SC.Phi.Hid2.phaseVal φ - 1) * c ∂SC.Phi.Hid2.phaseLaw1 = 0

/-- **R-G5: filters are known by arrival at the last issuing position** (`cover.md:66`; CORRECTIONS
R-G5): if every named position is `≤ j`, `filterInd2` depends on the backbone only through
`v 0, …, v j`. -/
def PredictStmt : Prop :=
  ∀ {V : Type} [DecidableEq V] (X : SC.Phi.Filter.FGeom V) (v' : ℕ → V) (j Dc S K : ℕ)
    (un : List (X.Row × X.Row × List V × List V)) (sh : List (X.Row × List V × ℕ))
    (g9 : List (X.Row × List V × X.Row × List V)),
    (∀ k ≤ j, X.v k = v' k) → (∀ x ∈ un, X.pos x.2.1 ≤ j) → (∀ y ∈ sh, y.2.2 ≤ j) →
    (withPath X v').filterInd2 Dc S K un sh g9 = X.filterInd2 Dc S K un sh g9

/-- **Stretch-set predictability** (`cover.md:30`: "The stretch is determined before the departure
at `j`"): `strSet H D₀ v i₁ j` depends on the backbone only through `v 0, …, v j`. -/
def StrSetPredictStmt : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) (D₀ : ℕ) (v v' : ℕ → V)
    (i₁ j : ℕ), (∀ k ≤ j, v k = v' k) → strSet H D₀ v i₁ j = strSet H D₀ v' i₁ j

/-- **Local window implementation of cover §4 filters** (`cover.md:68`): `Fun` and `Fsh` read only
the bounded segment of length `|E|` / `|A|` after the issuer (and `pos r₂ − 1`), and are vacuous
when the named position lies outside that bounded window. -/
def FilterLocalStmt : Prop :=
  ∀ {V : Type} [DecidableEq V] (X : SC.Phi.Filter.FGeom V) (v' : ℕ → V) (Dc : ℕ),
    (∀ (r₁ r₂ : X.Row) (E L : List V),
      ((∀ k, X.pos r₁ < k → k < X.pos r₁ + E.length → X.v k = v' k) →
        X.v (X.pos r₂ - 1) = v' (X.pos r₂ - 1) →
        ((withPath X v').Fun Dc r₁ r₂ E L ↔ X.Fun Dc r₁ r₂ E L)) ∧
      ((E.length - 1) + Dc + 2 ≤ X.pos r₂ - X.pos r₁ →
        X.nrun r₁ E + Dc + 2 ≤ X.pos r₂ - X.pos r₁)) ∧
    (∀ (r : X.Row) (A : List V) (k : ℕ),
      ((∀ m, X.pos r < m → m < X.pos r + A.length → X.v m = v' m) →
        ((withPath X v').Fsh r A k ↔ X.Fsh r A k)) ∧
      ((k < X.pos r ∨ X.pos r + (A.length - 1) < k) → X.Fsh r A k))

/-- **Non-vacuity** (GAPS P16 rule 5): a covered multiplicity-2 skeleton, an uncovered well-formed
skeleton, and a nontrivial `DisjointNonAdj` pair in a graph with edges all exist. -/
def NonVacStmt : Prop :=
  (∃ C : CoverInst Unit, C.Wf ∧ C.Covered ∧ C.arrows.Nonempty ∧ C.demM () = 2) ∧
  (∃ C : CoverInst Unit, C.Wf ∧ ¬ C.Covered ∧ C.arrows = ∅ ∧ C.demM () = 1) ∧
  (∃ (H : SimpleGraph (Fin 4)) (_ : DecidableRel H.Adj) (I₁ I₂ : Finset (Fin 4)),
    I₁.Nonempty ∧ I₂.Nonempty ∧ DisjointNonAdj H I₁ I₂ ∧ ∃ u ∈ I₁, ∃ a, H.Adj u a)

end CritFPTAS.SC.Cover
