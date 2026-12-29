import CritFPTAS.SCGeomH95
import CritFPTAS.SCGeomClass

/-!
# Probe 3, track GEOM (Lean leg), part 8: composition, ADL shapes → `CompSys` class-1 hypotheses

**SC-GEOMETRY port (obligation `scgeom`, 2026-12-23).** Verbatim port of the probe-3 module
`Probe3GEOMCompose.lean` (sha256 `734be1ddc930f74dca892b816ed30b8312c4d2c1d9ba5e49b4531fab6d98042e`, GEOM-lean.md §1), proofs unchanged; namespace
`CritFPTAS.Probe3GEOM` → `CritFPTAS.SCGeom` (GEOM-VERDICT §6.1 G-4: the engine goes to the root ADL
namespace `SCGen`, the per-shape and class theorems to `SCGeom`), imports renamed. Design log:
`formalization/reports/SCGEOM-design.md`. The original probe report references below are kept.

Report: `reports/simplify/probe3/GEOM-lean.md`.  Outside the root.  **FORMAL-COND**.

`H101Data` (resp. `H95Data`) bundles one shape's ADL diagram with exactly the hypotheses of
`h101_shape` (resp. `h95_shape`) that depend on the shape; each field carries the source line of
the corresponding hypothesis (see `Probe3GEOMShape`).  The constants and `Z` are parameters,
shared by all shapes and quantified before them.

* `H101Data.mass_le`, `H95Data.mass_le` — the per-shape bounds.
* **`H101_of_adl`**, **`H95_of_adl`** — `mass1 shortOff ≤ b₁₀₁` (resp. `mass1 longCyc ≤ b₉₅`) for
  the A2 components, from: one `H101Data` per shape, the encoding "the components of shape `σ`
  total at most `act_σ` times the shape's diagram mass" (`geometry.md:95`; `act_σ` is the activity
  and price factor of the shape's words, `ties.md:44, 56`), and the §5 count
  `Σ_σ C_*^{k_σ} act_σ bound_σ ≤ b` (`Probe3GEOMCount.count_graded`).  These are the `H101`/`H95`
  hypotheses of `Probe2A2.CompSys.m1Hyp_of_types`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCGeom

open Finset CritFPTAS.SCGen CritFPTAS.SCCube CritFPTAS.Probe2A2

/-- One shape of geometry §4 case (b) (`geometry.md:101–106`) on the ADL, with the shape-dependent
hypotheses of `h101_shape`. -/
structure H101Data (γ c₁ S K₉ L Cf Cpc Csf Csg Clg Cext Cq7 Cb Cuw Z : ℝ) where
  ι : Type
  Λ : Type
  P : Type
  I : Type
  [fι : Fintype ι]
  [dι : DecidableEq ι]
  [fΛ : Fintype Λ]
  [dΛ : DecidableEq Λ]
  [fP : Fintype P]
  [dP : DecidableEq P]
  [fI : Fintype I]
  [dI : DecidableEq I]
  D : Diagram ι Λ
  hD : D.Pos
  ℓ₀ : Λ
  T : Finset ι
  C : Finset ι
  Br : Finset ι
  R : ι
  w : ι
  /-- `geometry.md:60`: a connected component, a cycle with trees -/
  hT : D.Closed T
  hC : D.Closed C
  hCT : C ⊆ T
  hper : ∀ v ∈ T, D.Periodic v → v ∈ C
  /-- `geometry.md:101`: `R` the attachment, `w` the head of the chosen branch -/
  hR : R ∈ C
  hBrT : Br ⊆ T
  hBrC : Disjoint C Br
  hw : w ∈ Br
  hπw : D.π w = R
  hBr : ∀ v ∈ Br, v ≠ w → D.π v ∈ Br
  m : ι → ℝ
  hm : ∀ v, 0 ≤ m v
  B : ℝ
  t : ℝ
  hBdef : B = ∑ v ∈ C.erase R, m v
  ht0 : 0 ≤ t
  ord : ι → Prop
  scal : ι → Prop
  sameWord : ι → ι → Prop
  /-- `geometry.md:101` "take a branch containing an ordinary row" -/
  hord : ∃ v ∈ Br, ord v
  /-- `geometry.md:60` "All other arrows are scalar demands" -/
  hscal : scal w
  aoff : ι → ℝ
  /-- (G4)₁, `geometry.md:51` -/
  haoff : ∀ v ∈ T \ C, D.FwdBd v (aoff v)
  haoffr : ∀ v ∈ T \ C, aoff v ≤ Cf * dneg L (γ * m v)
  /-- (G6) `L¹`, `geometry.md:73`, `:38` -/
  hL1 : D.massOn ℓ₀ C ≤ Cpc * Z
  /-- (G6) supremum, `geometry.md:69` -/
  hSF : ∀ ℓ, (D.pin R ℓ).massOn ℓ₀ C ≤ Csf * dneg L (γ / 2 * B)
  pref : Λ → P
  piv : P → I
  pivR : Λ → I
  /-- `geometry.md:81` "the prefix retaining its pivot" -/
  hpiv : ∀ ℓ, piv (pref ℓ) = pivR ℓ
  G : P → ℝ
  hG0 : ∀ p, 0 ≤ G p
  /-- `geometry.md:101`, `:56` (first contact relaxed to the prefix test) -/
  hrel : ∀ ℓ, branchMass D ℓ₀ R Br ℓ ≤ G (pref ℓ)
  /-- `geometry.md:102–105` -/
  hSG : ∀ p, G p ≤ Csg
  hLG : ∑ p, dneg L t * G p ≤ Clg * Z
  /-- `geometry.md:106` "The mass of extensions … is bounded relative to prefix mass" -/
  hext : ∀ p, ∑ ℓ ∈ univ.filter (fun ℓ => pref ℓ = p), D.μ R ℓ ≤ Cext * dneg L t
  /-- (G7), `geometry.md:77` -/
  hG7 : ∑ i, (∑ ℓ ∈ univ.filter (fun ℓ => pivR ℓ = i),
      D.μ R ℓ * (D.pin R ℓ).massOn ℓ₀ C) ^ 2 ≤ Cq7 * dneg L (c₁ * (m R + B)) * Z
  /-- (G4)₂ at `w → R`, `geometry.md:53` -/
  hbwd : ∀ y, ∑ ℓ, D.A w y ℓ * D.μ R ℓ ≤ Cb * dneg L (γ * t)
  /-- (G3)₁ at a child contact, `geometry.md:106`, `:38` -/
  hPuw : ∀ u ∈ Br, D.π u = w → ∑ x, ∑ y, D.μ u x * D.A u x y * D.μ w y ≤ Cuw * Z
  /-- (G9), slope form (round-1 R1), `geometry.md:89–91` -/
  hG9 : scal w → ord w → ¬ sameWord w R → t ≤ S * (m w + K₉)
  /-- Lemma E′, `geometry.md:93` -/
  hE' : sameWord w R → t = 0

attribute [instance] H101Data.fι H101Data.dι H101Data.fΛ H101Data.dΛ H101Data.fP H101Data.dP
  H101Data.fI H101Data.dI

variable {γ c₁ S K₉ L Cf Cpc Csf Csg Clg Cext Cq7 Cb Cuw Z : ℝ}

/-- The H101 bound of one shape. -/
def H101Data.bound (X : H101Data γ c₁ S K₉ L Cf Cpc Csf Csg Clg Cext Cq7 Cb Cuw Z) : ℝ :=
  (Cf ^ X.T.card * (Csf * Cext * Clg + Cpc + Real.sqrt (Cq7 * Csg * Clg) + Cuw * Cb * Csf)) *
    Real.exp (γ * K₉ * L) * Z * dneg L (γ * c₁ / (2 * S) / 3 * ∑ v ∈ X.T, X.m v)

theorem H101Data.mass_le (hγ : 0 < γ) (hc₁ : 0 < c₁) (hc₁1 : c₁ ≤ 1) (hS1 : 1 ≤ S)
    (hS : 2 * γ ≤ S) (hK₉ : 0 ≤ K₉) (hL : 0 ≤ L) (hCf : 1 ≤ Cf) (hCpc : 0 ≤ Cpc)
    (hCsf : 0 ≤ Csf) (hCsg : 0 ≤ Csg) (hClg : 0 ≤ Clg) (hCext : 0 ≤ Cext) (hCq7 : 0 ≤ Cq7)
    (hCb : 0 ≤ Cb) (hCuw : 0 ≤ Cuw) (hZ : 0 ≤ Z)
    (X : H101Data γ c₁ S K₉ L Cf Cpc Csf Csg Clg Cext Cq7 Cb Cuw Z) :
    X.D.massOn X.ℓ₀ X.T ≤ X.bound :=
  h101_shape hγ hc₁ hc₁1 hS1 hS hK₉ hL hCf hCpc hCsf hCsg hClg hCext hCq7 hCb hCuw X.D X.hD X.ℓ₀
    X.hT X.hC X.hCT X.hper X.hR X.hBrT X.hBrC X.hw X.hπw X.hBr X.m X.hm X.B X.t Z X.hBdef X.ht0
    hZ X.ord X.scal X.sameWord X.hord X.hscal X.aoff X.haoff X.haoffr X.hL1 X.hSF X.pref X.piv
    X.pivR X.hpiv X.G X.hG0 X.hrel X.hSG X.hLG X.hext X.hG7 X.hbwd X.hPuw X.hG9 X.hE'

/-- One shape of geometry §4 for cycles with `l ≥ 3` vertices (`geometry.md:95–99`). -/
structure H95Data (γ L Cf Cs Cpair Z : ℝ) where
  ι : Type
  Λ : Type
  [fι : Fintype ι]
  [dι : DecidableEq ι]
  [fΛ : Fintype Λ]
  [dΛ : DecidableEq Λ]
  D : Diagram ι Λ
  hD : D.Pos
  ℓ₀ : Λ
  T : Finset ι
  n : ℕ
  c : Fin (n + 3) ↪ ι
  /-- `geometry.md:60`: the cycle and its trees -/
  hc : ∀ k, D.π (c k) = c (finRotate (n + 3) k)
  hT : D.Closed T
  hcT : univ.map c ⊆ T
  hper : ∀ v ∈ T, D.Periodic v → v ∈ univ.map c
  m : ι → ℝ
  r : ι → ℝ
  s : ι → ℝ
  hm : ∀ v, 0 ≤ m v
  /-- `geometry.md:58`, `:73` -/
  hrs : ∀ v ∈ univ.map c, m v ≤ r v + s v
  aoff : ι → ℝ
  /-- (G4)₁, `geometry.md:51` -/
  haoff : ∀ v ∈ T \ univ.map c, D.FwdBd v (aoff v)
  haoffr : ∀ v ∈ T \ univ.map c, aoff v ≤ Cf * dneg L (γ * m v)
  /-- (G3)₁ for every cycle arrow, `geometry.md:38`, `:58` -/
  hP : ∀ v ∈ univ.map c, ∑ ℓ, ∑ ℓ', D.μ v ℓ * D.A v ℓ ℓ' * D.μ (D.π v) ℓ' ≤ Cpair * Z
  /-- `geometry.md:58` (fixed previous label) -/
  hb : ∀ v ∈ univ.map c, ∀ ℓ, ∑ ℓ', D.A v ℓ ℓ' * D.μ (D.π v) ℓ' ≤ Cf * dneg L (γ * r (D.π v))
  /-- `geometry.md:58` (reverse order), `:51` -/
  ha : ∀ v ∈ univ.map c, ∀ ℓ', ∑ ℓ, D.μ v ℓ * D.A v ℓ ℓ' ≤ Cf * dneg L (γ * s v)
  /-- `geometry.md:49` -/
  hsup : ∀ v ∈ univ.map c, ∀ ℓ ℓ', D.A v ℓ ℓ' ≤ Cs

attribute [instance] H95Data.fι H95Data.dι H95Data.fΛ H95Data.dΛ

variable {Cs Cpair : ℝ}

def H95Data.bound (X : H95Data γ L Cf Cs Cpair Z) : ℝ :=
  Cf ^ X.T.card * Cpair * Cs * Z * dneg L (γ / 6 * ∑ v ∈ X.T, X.m v)

theorem H95Data.mass_le (hγ : 0 ≤ γ) (hL : 0 ≤ L) (hCf : 1 ≤ Cf) (hCs : 0 ≤ Cs)
    (hCpair : 0 ≤ Cpair) (hZ : 0 ≤ Z) (X : H95Data γ L Cf Cs Cpair Z) :
    X.D.massOn X.ℓ₀ X.T ≤ X.bound :=
  h95_shape hγ hL hCf hCs hCpair X.D X.hD X.ℓ₀ X.c X.hc X.hT X.hcT X.hper X.m X.r X.s X.hm X.hrs Z
    hZ X.aoff X.haoff X.haoffr X.hP X.hb X.ha X.hsup

section Compose

variable {Name Row Word SetId Comp : Type*} [DecidableEq Name] [DecidableEq Row]
variable (Sys : CompSys Name Row Word SetId Comp)
variable [Fintype Name] [Fintype Comp] [DecidableEq Comp]

open Classical in
/-- **H101 of `m1Hyp_of_types` from ADL shapes** (`geometry.md:101–106` per shape; `:118–124`
the count). -/
theorem H101_of_adl (hγ : 0 < γ) (hc₁ : 0 < c₁) (hc₁1 : c₁ ≤ 1) (hS1 : 1 ≤ S)
    (hS : 2 * γ ≤ S) (hK₉ : 0 ≤ K₉) (hL : 0 ≤ L) (hCf : 1 ≤ Cf) (hCpc : 0 ≤ Cpc)
    (hCsf : 0 ≤ Csf) (hCsg : 0 ≤ Csg) (hClg : 0 ≤ Clg) (hCext : 0 ≤ Cext) (hCq7 : 0 ≤ Cq7)
    (hCb : 0 ≤ Cb) (hCuw : 0 ≤ Cuw) (hZ : 0 ≤ Z)
    {Shp : Type*} [Fintype Shp] [DecidableEq Shp] (shp : Comp → Shp) (kσ : Shp → ℕ)
    (hrows : ∀ c, (Sys.rows c).card ≤ kσ (shp c))
    (geo : Shp → H101Data γ c₁ S K₉ L Cf Cpc Csf Csg Clg Cext Cq7 Cb Cuw Z)
    (act : Shp → ℝ) (hact : ∀ σ, 0 ≤ act σ)
    (henc : ∀ σ, ∑ c ∈ univ.filter (fun c => Sys.ctype c = .shortOff ∧ shp c = σ), Sys.w c ≤
      act σ * (geo σ).D.massOn (geo σ).ℓ₀ (geo σ).T)
    (b101 : ℝ) (hcnt : ∑ σ, tieCstar ^ kσ σ * (act σ * (geo σ).bound) ≤ b101) :
    Sys.mass1 .shortOff ≤ b101 :=
  (mass1_le_shapes Sys shp kσ hrows .shortOff (fun σ => act σ * (geo σ).bound) fun σ =>
    (henc σ).trans (mul_le_mul_of_nonneg_left ((geo σ).mass_le hγ hc₁ hc₁1 hS1 hS hK₉ hL hCf hCpc
      hCsf hCsg hClg hCext hCq7 hCb hCuw hZ) (hact σ))).trans hcnt

open Classical in
/-- **H95 of `m1Hyp_of_types` from ADL shapes** (`geometry.md:95–99` per shape). -/
theorem H95_of_adl (hγ : 0 ≤ γ) (hL : 0 ≤ L) (hCf : 1 ≤ Cf) (hCs : 0 ≤ Cs)
    (hCpair : 0 ≤ Cpair) (hZ : 0 ≤ Z)
    {Shp : Type*} [Fintype Shp] [DecidableEq Shp] (shp : Comp → Shp) (kσ : Shp → ℕ)
    (hrows : ∀ c, (Sys.rows c).card ≤ kσ (shp c))
    (geo : Shp → H95Data γ L Cf Cs Cpair Z) (act : Shp → ℝ) (hact : ∀ σ, 0 ≤ act σ)
    (henc : ∀ σ, ∑ c ∈ univ.filter (fun c => Sys.ctype c = .longCyc ∧ shp c = σ), Sys.w c ≤
      act σ * (geo σ).D.massOn (geo σ).ℓ₀ (geo σ).T)
    (b95 : ℝ) (hcnt : ∑ σ, tieCstar ^ kσ σ * (act σ * (geo σ).bound) ≤ b95) :
    Sys.mass1 .longCyc ≤ b95 :=
  (mass1_le_shapes Sys shp kσ hrows .longCyc (fun σ => act σ * (geo σ).bound) fun σ =>
    (henc σ).trans (mul_le_mul_of_nonneg_left ((geo σ).mass_le hγ hL hCf hCs hCpair hZ)
      (hact σ))).trans hcnt

end Compose

end CritFPTAS.SCGeom
