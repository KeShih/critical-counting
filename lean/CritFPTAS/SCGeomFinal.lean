import CritFPTAS.SCGeomDefs
import CritFPTAS.SCGeomG11
import CritFPTAS.SCGeomN_g1
import CritFPTAS.SCGeomN_g5chain

/-!
# SC-GEOMETRY: assembly (`SCGeomFinal`) — all 18 frozen nodes proved

Obligation `scgeom`. Design log: `formalization/reports/SCGEOM-design.md` (§3 targets, §4 DAG,
§5 node statements). This module is sorry-free: the frozen node bodies are replaced by
`N.<node>` from `SCGeomN_*.lean`.

The already proved SC-GEOMETRY targets of the probe round-3 form are in the sorry-free ported
modules and are **not** restated here:
* G-1 **H101** := `SCGeom.h101_shape` (`SCGeomShape`); acceptance test `SCGeom.Accept.not_H101NoG9`
  and `h101_shape_is_H101WithG9` (`SCGeomAccept`);
* G-2 **H95** := `SCGeom.h95_shape` (`SCGeomH95`);
* G-3 **(G11)** := `g11_class2_shape`, `g11_class2_rate`, `g11_class3_shape`, `g11_schur_rate`
  (`SCGeomG11`), discharged into `M1Hyp.opnorm` only through `HG11op_of_shapes` (`SCGeomClass`);
  consumer forms `m1Hyp_geom`, `m2_geom` (`SCGeomClass`), `H101_of_adl`, `H95_of_adl`
  (`SCGeomCompose`);
* G-4 engine (`SCGeomEngine`, namespace `SCGen`), §5 count `count_graded`, `count_needs_gap`
  (`SCGeomCount`); (G8) is the root `SCGen.adl_group` and `fiber_regroup`/`caseA_core`; (G10) is the
  root `SCGen.adl_tree` (inside `h101_shape`);
* C1G7: `G3Steps`, `G7Steps`, `g3_rate`, `g7_rate`, `c1G7_order`, `poly_absorb` (`SCGeomRates`).

This file states the **producers of the per-shape hypotheses** of those targets from the named
inputs ((G1) from LV-N6; (G4), (G6), H-ext, (G7) at the frozen `c₁`) and **(G5)**.

## Named inputs (each one source sentence; none implies its conclusion)

| input | form | source |
|---|---|---|
| `LVN6` | INTERFACE (SC-LEVELS LV-N6 strong form, column part; `LVN6_of_sclevels`) | `levels.md:53–63`; LEVELS-VERDICT §1.1 |
| `harm`, `hcap`, `hmult`, `hμ` | labels are eligible arms of length `r` at pivots with `H_i ≥ r−C`, bounded copies, D-NORM mass `≤ C d^{−r}` | `geometry.md:7, :49`; `levels.md:53` "allowing a bounded number of copies"; GEOM-VERDICT D-NORM |
| `ball`, `hball`, `hsupp`, `hsup` | a contact test is bounded and supported on a bounded ball around its tested end | `geometry.md:33–34` (distance `≤ D₀`, offshoots `≤ D₀`), `:49` "bounded by a constant", `:51` "a bounded ball" |
| `hext` / `SC.Hrel.HExt` | H-ext: extension mass of a depth-`t` prefix `≤ C d^{−t}` | `geometry.md:12, :56, :58` |
| `hcolp` | (G1) for the distinct named prefixes ("counting each prefix once") | `geometry.md:7`, `verify.md:97` |
| pair bounds `hP` | (G3)₁ (from schrel `IfG3FirstActualUn`/`Sh`) | `geometry.md:38` |
| `G3Steps`, `G7Steps` | the case steps of (G3)₂ and (G7) | `geometry.md:44, :79` |
| `hpiv`, `Ã`, `hrel` | the named prefix retains its pivot; H-rel pointwise | `geometry.md:56, :81` |
| `hpivv` | H-piv: label mass at a fixed pivot `≤ C` | `geometry.md:7` (rows of (G1)) |
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCGeom

open Finset CritFPTAS.SCGen
open CritFPTAS.SC.Phi.Filter (FGeom)

/-! ## Nodes (frozen; proved in `SCGeomN_*.lean`) -/

section NodesG1

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **Node `g1_cap_arith`** (frozen). `geometry.md:7`: "Write `T'_r` for `T_r` in (N6) allowing just
`H_i ≥ r−C`"; `levels.md:53`: "For `J ⊂ {i : H_i ≥ R−O(1)}` and `h = ⌊R/(4C₋)⌋`"; LEVELS-VERDICT §1.1:
"`J` a set of rows whose pivots satisfy `a⁻ ≥ 2h+1`"; `levels.md:50`: `H_i = C₋(1+a_i^-)`.  A pivot of
the cap class `J'_r` has `a_i^- ≥ 2h+1` at the depth `h = hG1 C₋ Cdisp r`. -/
theorem g1_cap_arith (X : FGeom V) {Cm Cdisp r i : ℕ} (hCm : 1 ≤ Cm)
    (hi : i ∈ Jcap X Cm Cdisp r) :
    ((2 * hG1 Cm Cdisp r + 1 : ℕ) : ℕ∞) ≤ SC.Phi.Geo3.aMinus X.G X.v i :=
  N.g1_cap_arith X hCm hi

end NodesG1

/-- **Node `g1_dneg`** (frozen). `levels.md:63` "(N6) `≤ C d^{−h}`" at `h = ⌊r/(4C₋)⌋ − (C+2)` gives
`geometry.md:9` "`≤ C d^{−γr}`" with `γ = 1/(4C₋)` (PARAMS-SC row 36): `d^{−h} ≤ d^{C+3} d^{−γr}`. -/
theorem g1_dneg {d : ℕ} (hd : 2 ≤ d) {Cm : ℕ} (hCm : 1 ≤ Cm) (Cdisp r : ℕ) :
    ((d : ℝ)⁻¹) ^ hG1 Cm Cdisp r ≤
      (d : ℝ) ^ (Cdisp + 3) * dneg (Real.log d) (gammaG1 Cm * r) :=
  N.g1_dneg hd hCm Cdisp r

section NodesG1b

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **Node `g1_label_col`** (frozen). `geometry.md:7–12`: "(G1) … also for any set of prefixes of
length `r` of longer eligible arms, counting each prefix once"; `:49` "measure `dμ(λ)=d^{−m}` on the
labels including their locations"; `levels.md:53` "allowing a bounded number of copies".  A label
family whose labels are eligible arms of `r` edges (`harm`) issued at pivots of the cap class
(`hcap`), with at most `Km` labels per (pivot, arm) (`hmult`) and masses `≤ Cμ d^{−r}` (`hμ`,
D-NORM), has column sums at most `Cμ Km Σ_{i ∈ J'_r} T_r(i,z)`. -/
theorem g1_label_col (X : FGeom V) [DecidableRel X.G.Adj] {d Cm Cdisp r : ℕ} {Λ : Type}
    [Fintype Λ] (μ : Λ → ℝ) (ipos : Λ → ℕ) (arm : Λ → List V) {Cμ : ℝ} (hCμ : 0 ≤ Cμ) (Km : ℕ)
    (harm : ∀ ℓ, SC.Hrel.IsArm X (ipos ℓ) (arm ℓ) ∧ (arm ℓ).length = r + 1)
    (hcap : ∀ ℓ, ipos ℓ ∈ Jcap X Cm Cdisp r)
    (hμ0 : ∀ ℓ, 0 ≤ μ ℓ) (hμ : ∀ ℓ, μ ℓ ≤ Cμ * SC.Phi.Geo3.geoMass d r)
    (hmult : ∀ (i : ℕ) (a : List V), (univ.filter (fun ℓ => ipos ℓ = i ∧ arm ℓ = a)).card ≤ Km)
    (z : V) :
    ∑ ℓ ∈ univ.filter (fun ℓ => (arm ℓ).getLast? = some z), μ ℓ ≤
      Cμ * Km * ∑ i ∈ Jcap X Cm Cdisp r, armT X d i r z :=
  N.g1_label_col X μ ipos arm hCμ Km harm hcap hμ0 hμ hmult z

end NodesG1b

section NodesADL

variable {ι Λ : Type*} [Fintype ι] [DecidableEq ι] [Fintype Λ] [DecidableEq Λ]

/-- **Node `g4_fwd`** (frozen). `geometry.md:51`: "`sup_{λ'} ∫ A(λ,λ') dμ(λ) ≤ C d^{−γm}` … The first
bound uses (G1) and a bounded ball"; `:49` "let the nonnegative test be bounded by a constant".  A
test bounded by `Csup`, supported on `endp λ ∈ ball λ'` with `|ball λ'| ≤ Kb`, and the (G1) column
bound of the arriving labels give the forward bound (G4)₁. -/
theorem g4_fwd {W : Type*} [DecidableEq W] (D : Diagram ι Λ) (hD : D.Pos) (v : ι)
    (endp : Λ → W) (ball : Λ → Finset W) {Kb : ℕ} {Csup Ccol L γ m : ℝ} (hCsup : 0 ≤ Csup)
    (hCcol : 0 ≤ Ccol) (hball : ∀ ℓ', (ball ℓ').card ≤ Kb)
    (hsupp : ∀ ℓ ℓ', D.A v ℓ ℓ' ≠ 0 → endp ℓ ∈ ball ℓ')
    (hsup : ∀ ℓ ℓ', D.A v ℓ ℓ' ≤ Csup)
    (hcol : ∀ z, ∑ ℓ ∈ univ.filter (fun ℓ => endp ℓ = z), D.μ v ℓ ≤ Ccol * dneg L (γ * m)) :
    D.FwdBd v (Csup * Kb * Ccol * dneg L (γ * m)) :=
  N.g4_fwd D hD v endp ball hCsup hCcol hball hsupp hsup hcol

/-- **Node `g4_bwd`** (frozen). `geometry.md:53`: "`sup_λ ∫ A(λ,λ') dμ(λ') ≤ C d^{−γt}`"; `:56`: "the
second sums extensions and applies the same estimate"; `:12` (H-ext); `:7` "(G1) … for any set of
prefixes of length `r` of longer eligible arms, counting each prefix once".  A bounded test
supported on `pend (pref λ') ∈ ball (endp λ)`, H-ext for the receiving labels at depth `t` and the
(G1) column bound on the distinct prefixes (each of mass `d^{−t}`) give the backward bound (G4)₂. -/
theorem g4_bwd {W P : Type*} [DecidableEq W] [Fintype P] [DecidableEq P] (D : Diagram ι Λ)
    (hD : D.Pos) (w : ι) (endp : Λ → W) (ball : W → Finset W) (pref : Λ → P) (pend : P → W)
    {Kb : ℕ} {Csup Cext Ccolp L γ t : ℝ} (hCsup : 0 ≤ Csup) (hCext : 0 ≤ Cext)
    (hCcolp : 0 ≤ Ccolp) (hball : ∀ z, (ball z).card ≤ Kb)
    (hsupp : ∀ y ℓ, D.A w y ℓ ≠ 0 → pend (pref ℓ) ∈ ball (endp y))
    (hsup : ∀ y ℓ, D.A w y ℓ ≤ Csup)
    (hext : ∀ p, ∑ ℓ ∈ univ.filter (fun ℓ => pref ℓ = p), D.μ (D.π w) ℓ ≤ Cext * dneg L t)
    (hcolp : ∀ z, ∑ p ∈ univ.filter (fun p => pend p = z), dneg L t ≤ Ccolp * dneg L (γ * t)) :
    ∀ y, ∑ ℓ, D.A w y ℓ * D.μ (D.π w) ℓ ≤ Csup * Kb * Cext * Ccolp * dneg L (γ * t) :=
  N.g4_bwd D hD w endp ball pref pend hCsup hCext hCcolp hball hsupp hsup hext hcolp

/-- **Node `g6_loop_L1`** (frozen). `geometry.md:73`: "For a loop the shifted prefix test bounds the
`L¹` cost": the loop mass is its shifted-test pair mass. -/
theorem g6_loop_L1 (D : Diagram ι Λ) (ℓ₀ : Λ) {R : ι} (hR : D.π R = R) {P : ℝ}
    (hP : ∑ ℓ, D.μ R ℓ * D.A R ℓ ℓ ≤ P) : D.massOn ℓ₀ {R} ≤ P :=
  N.g6_loop_L1 D ℓ₀ hR hP

/-- **Node `g6_two_L1`** (frozen). `geometry.md:73`: "For the `L¹` estimate retain one genuine pair for
(G3) and sum all other labels at bounded cost": a two-cycle `R ⇄ Q` has mass `≤ s · P`, `P` the
(G3)₁ pair mass of `R → Q` and `s` the bound of the test `Q → R`. -/
theorem g6_two_L1 (D : Diagram ι Λ) (hD : D.Pos) (ℓ₀ : Λ) {R Q : ι} (hRQ : R ≠ Q)
    (hπR : D.π R = Q) (hπQ : D.π Q = R) {P s : ℝ} (hs0 : 0 ≤ s)
    (hP : ∑ x, ∑ y, D.μ R x * D.A R x y * D.μ Q y ≤ P) (hs : ∀ y x, D.A Q y x ≤ s) :
    D.massOn ℓ₀ {R, Q} ≤ s * P :=
  N.g6_two_L1 D hD ℓ₀ hRQ hπR hπQ hs0 hP hs

/-- **Node `g6_loop_sup`** (frozen). `geometry.md:73`: "For a loop … the supremum is bounded". -/
theorem g6_loop_sup (D : Diagram ι Λ) (ℓ₀ : Λ) {R : ι} (hR : D.π R = R) {s : ℝ}
    (hs : ∀ ℓ, D.A R ℓ ℓ ≤ s) (ℓ : Λ) : (D.pin R ℓ).massOn ℓ₀ {R} ≤ s :=
  N.g6_loop_sup D ℓ₀ hR hs ℓ

/-- **Node `g6_two_sup`** (frozen). `geometry.md:69`: "`‖F‖_∞ ≤ C^k d^{−γB/2}`"; `:73`: "For a scalar
cycle drop the outgoing test at `R` and sum by (G4). For a determinant cycle, go around the cycle from
`R`, prescribing the output at every next vertex, omitting just the final match. Repeat in reverse
order prescribing inputs. Take the geometric mean, using `r_w+s_w ≥ m_w`"; `:58` "For fixed previous
label the cost of summing the next label is `C d^{−γ r_next}`, and in reverse order the input bound
is `C d^{−γ s_previous}`".  For a two-cycle `R ⇄ Q` (`B = m_Q ≤ r_Q + s_Q`; a scalar `Q` is
`r_Q = 0`, `s_Q = m_Q`). -/
theorem g6_two_sup (D : Diagram ι Λ) (hD : D.Pos) (ℓ₀ : Λ) {R Q : ι} (hRQ : R ≠ Q)
    (hπR : D.π R = Q) (hπQ : D.π Q = R) {s s' Cf L γ rQ sQ B : ℝ} (hs0 : 0 ≤ s) (hs'0 : 0 ≤ s')
    (hCf : 0 ≤ Cf) (hL : 0 ≤ L) (hγ : 0 ≤ γ)
    (hs : ∀ y x, D.A Q y x ≤ s) (hs' : ∀ x y, D.A R x y ≤ s')
    (hb : ∀ x, ∑ y, D.A R x y * D.μ Q y ≤ Cf * dneg L (γ * rQ))
    (ha : ∀ x, ∑ y, D.μ Q y * D.A Q y x ≤ Cf * dneg L (γ * sQ)) (hrs : B ≤ rQ + sQ) (ℓ : Λ) :
    (D.pin R ℓ).massOn ℓ₀ {R, Q} ≤ Real.sqrt (s * s') * Cf * dneg L (γ / 2 * B) :=
  N.g6_two_sup D hD ℓ₀ hRQ hπR hπQ hs0 hs'0 hCf hL hγ hs hs' hb ha hrs ℓ

/-- **Node `schur_L2`** (frozen). `geometry.md:56`: "In particular the norm for propagation from parent
to child in `L²` is at most `C d^{−γ(m+t)/2}` by Schur's test" (the operator form of the root
`adl_schur`). -/
theorem schur_L2 {Λ' : Type*} [Fintype Λ'] (μ : Λ → ℝ) (μ' : Λ' → ℝ) (A : Λ → Λ' → ℝ)
    (hμ : ∀ ℓ, 0 ≤ μ ℓ) (hμ' : ∀ ℓ, 0 ≤ μ' ℓ) (hA : ∀ ℓ ℓ', 0 ≤ A ℓ ℓ') {a b : ℝ} (hb0 : 0 ≤ b)
    (ha : ∀ ℓ', ∑ ℓ, μ ℓ * A ℓ ℓ' ≤ a) (hb : ∀ ℓ, ∑ ℓ', A ℓ ℓ' * μ' ℓ' ≤ b) (G : Λ' → ℝ)
    (hG : ∀ ℓ', 0 ≤ G ℓ') :
    ∑ ℓ, μ ℓ * (∑ ℓ', A ℓ ℓ' * μ' ℓ' * G ℓ') ^ 2 ≤ a * b * ∑ ℓ', μ' ℓ' * G ℓ' ^ 2 :=
  N.schur_L2 μ μ' A hμ hμ' hA hb0 ha hb G hG

/-- **Node `pin_chain_step`** (frozen). `geometry.md:81`: "If `v≠R`, propagate toward `v` along the
chain": the label of `w` held fixed, with `w ∉ S`, `S` closed and `π w ∈ S`, the mass on
`insert w S` is the kernel of `w → π w` applied to the pinned mass at `π w`. -/
theorem pin_chain_step (D : Diagram ι Λ) (ℓ₀ : Λ) {S : Finset ι} {w : ι} (hS : D.Closed S)
    (hw : w ∉ S) (hπw : D.π w ∈ S) (x : Λ) :
    (D.pin w x).massOn ℓ₀ (insert w S) =
      ∑ ℓ, D.A w x ℓ * D.μ (D.π w) ℓ * (D.pin (D.π w) ℓ).massOn ℓ₀ S :=
  N.pin_chain_step D ℓ₀ hS hw hπw x

/-- **Node `g5_step`** (frozen). `geometry.md:85`: "Apply (G4) on all further chain edges"; `:56`
(Schur): one chain edge `w → π w` multiplies the squared `L²` norm of the pinned mass by `a·b`, the
two (G4) bounds of the edge. -/
theorem g5_step (D : Diagram ι Λ) (hD : D.Pos) (ℓ₀ : Λ) {S : Finset ι} {w : ι}
    (hS : D.Closed S) (hw : w ∉ S) (hπw : D.π w ∈ S) {a b : ℝ} (ha : D.FwdBd w a)
    (hb : ∀ y, ∑ ℓ, D.A w y ℓ * D.μ (D.π w) ℓ ≤ b) :
    ∑ x, D.μ w x * ((D.pin w x).massOn ℓ₀ (insert w S)) ^ 2 ≤
      a * b * ∑ ℓ, D.μ (D.π w) ℓ * ((D.pin (D.π w) ℓ).massOn ℓ₀ S) ^ 2 :=
  N.g5_step D hD ℓ₀ hS hw hπw ha hb

/-- **Node `g5_near`** (frozen). `geometry.md:81–85`: "For `t<c₁A/2`, group the extensions of each
named prefix with reference measure `d^{−t}` per distinct prefix, the prefix retaining its pivot. …
Take density `F̂` equal to `d^t` times the integral of `F` over that group. Then
`‖F̂‖₂² ≤ d^t Σ_i f(i)²` (G8). This follows since the nonnegative group integrals at a pivot sum to
`f(i)`. Apply (G4) with this reference measure to the relaxed prefix test."  Here `ν = d^{−t}`,
`Ã` the relaxed prefix test (H-rel, `hrel`), `a'`, `b'` its two (G4) bounds in the reference
measure. -/
theorem g5_near {P I : Type*} [Fintype P] [DecidableEq P] [Fintype I] [DecidableEq I]
    (D : Diagram ι Λ) (hD : D.Pos) (ℓ₀ : Λ) {C : Finset ι} {w R : ι} (hC : D.Closed C)
    (hR : R ∈ C) (hw : w ∉ C) (hπw : D.π w = R) (pref : Λ → P) (piv : P → I) (pivR : Λ → I)
    (hpiv : ∀ ℓ, piv (pref ℓ) = pivR ℓ) (Ã : Λ → P → ℝ) (hÃ0 : ∀ x p, 0 ≤ Ã x p)
    (hrel : ∀ x ℓ, D.A w x ℓ ≤ Ã x (pref ℓ)) {a' b' ν : ℝ} (hν : 0 < ν)
    (ha' : ∀ p, ∑ x, D.μ w x * Ã x p ≤ a') (hb' : ∀ x, ∑ p, Ã x p * ν ≤ b') :
    ∑ x, D.μ w x * ((D.pin w x).massOn ℓ₀ (insert w C)) ^ 2 ≤
      a' * b' * ν⁻¹ * ∑ i, (∑ ℓ ∈ univ.filter (fun ℓ => pivR ℓ = i),
        D.μ R ℓ * (D.pin R ℓ).massOn ℓ₀ C) ^ 2 :=
  N.g5_near D hD ℓ₀ hC hR hw hπw pref piv pivR hpiv Ã hÃ0 hrel hν ha' hb'

/-- **Node `g5_pivot`** (frozen). `geometry.md:85`: "The final integration at a fixed pivot has bounded
norm" (H-piv, `geometry.md:7`): `Σ_i f(i)² ≤ C_piv ‖F‖²_{L²(μ)}` for `f(i) = Σ_{λ at i} μ(λ)F(λ)`. -/
theorem g5_pivot {I : Type*} [Fintype I] [DecidableEq I] (μ F : Λ → ℝ) (hμ : ∀ x, 0 ≤ μ x)
    (piv : Λ → I) {Cpiv : ℝ} (hCpiv : 0 ≤ Cpiv)
    (hpiv : ∀ i, ∑ x ∈ univ.filter (fun x => piv x = i), μ x ≤ Cpiv) :
    ∑ i, (∑ x ∈ univ.filter (fun x => piv x = i), μ x * F x) ^ 2 ≤
      Cpiv * ∑ x, μ x * F x ^ 2 :=
  N.g5_pivot μ F hμ piv hCpiv hpiv

/-- **Node `g5_root`** (frozen). (G5) first estimate at `v = R` (`geometry.md:62`
"`‖F_v‖²_{L²(μ_v)} ≤ C^k(1+m_v)^C d^{−c(M−m_v)} Z`"; `:67` "Remove every tree disjoint from this chain
and cycle from its leaves upward using the first bound of (G4)"; `:69–73` (G6), "Multiplication by the
supremum proves (G6)"): with the per-shape constants `C_sf`, `C_pc` (which carry the source's
`(1+A+B)^C`), rate `γ/2` on `M − m_R`. -/
theorem g5_root {γ L Cf Csf Cpc : ℝ} (hγ : 0 ≤ γ) (hL : 0 ≤ L) (hCf : 1 ≤ Cf) (hCsf : 0 ≤ Csf)
    (hCpc : 0 ≤ Cpc) (D : Diagram ι Λ) (hD : D.Pos) (ℓ₀ : Λ) {T C : Finset ι} {R : ι}
    (hT : D.Closed T) (hC : D.Closed C) (hCT : C ⊆ T) (hper : ∀ x ∈ T, D.Periodic x → x ∈ C)
    (hR : R ∈ C) (m : ι → ℝ) (hm : ∀ x, 0 ≤ m x) (B Z : ℝ) (hBdef : B = ∑ x ∈ C.erase R, m x)
    (hZ : 0 ≤ Z) (aoff : ι → ℝ) (haoff : ∀ x ∈ T \ C, D.FwdBd x (aoff x))
    (haoffr : ∀ x ∈ T \ C, aoff x ≤ Cf * dneg L (γ * m x))
    (hL1 : D.massOn ℓ₀ C ≤ Cpc * Z)
    (hSF : ∀ ℓ, (D.pin R ℓ).massOn ℓ₀ C ≤ Csf * dneg L (γ / 2 * B)) :
    ∑ ℓ, D.μ R ℓ * ((D.pin R ℓ).massOn ℓ₀ T) ^ 2 ≤
      Cf ^ (2 * T.card) * Csf * Cpc * Z * dneg L (γ / 2 * (∑ x ∈ T, m x - m R)) :=
  N.g5_root hγ hL hCf hCsf hCpc D hD ℓ₀ hT hC hCT hper hR m hm B Z hBdef hZ aoff haoff haoffr hL1 hSF

end NodesADL

section NodesG5Chain

variable {ι Λ P I J : Type*} [Fintype ι] [DecidableEq ι] [Fintype Λ] [DecidableEq Λ]

/-- **Node `g5_chain`** (frozen; the main chain node). (G5) first estimate for `v ∉ C`
(`geometry.md:60–63`, `:67`, `:81–85`): "Follow the arrows from `v` to the first cycle vertex `R`.
Remove every tree disjoint from this chain and cycle from its leaves upward using the first bound of
(G4). … If `v≠R`, propagate toward `v` along the chain. At the first child `w`, for target depth
`t≥c₁A/2`, apply the Schur bound after (G4) to (G6). This gains `d^{−γ(t+m_w)}` in the squared norm.
For `t<c₁A/2`, group the extensions of each named prefix … (G8) … Apply (G4) with this reference
measure to the relaxed prefix test. Both cases give exponential decay in `A+B+m_w` in the squared
norm. Apply (G4) on all further chain edges."  The chain is `v = u 0 → ⋯ → u n → R`; the case split
`t ≥ c₁A/2` / `t < c₁A/2` is **inside** the proof.  Rate `γc₁/2` on the total length (for `v ≠ R` the
chain edge out of `v` also gains `m_v`; the source's `M − m_v` form is weaker), constants
`(C_f² C_b)^{|T|} (C_sf C_pc + C_q7)`. -/
theorem g5_chain [Fintype P] [DecidableEq P] [Fintype I] [DecidableEq I]
    {γ c₁ L Cf Cb Cpc Csf Cq7 : ℝ}
    (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hc₁ : 0 < c₁) (hc₁γ : c₁ ≤ γ / 2) (hL : 0 ≤ L)
    (hCf : 1 ≤ Cf) (hCb : 1 ≤ Cb) (hCpc : 0 ≤ Cpc) (hCsf : 0 ≤ Csf) (hCq7 : 0 ≤ Cq7)
    (D : Diagram ι Λ) (hD : D.Pos) (ℓ₀ : Λ) {T C : Finset ι} {R : ι}
    (hT : D.Closed T) (hC : D.Closed C) (hCT : C ⊆ T) (hper : ∀ x ∈ T, D.Periodic x → x ∈ C)
    (hR : R ∈ C) (m : ι → ℝ) (hm : ∀ x, 0 ≤ m x) (B Z : ℝ) (hBdef : B = ∑ x ∈ C.erase R, m x)
    (hZ : 0 ≤ Z)
    -- the chain `v = u 0 → u 1 → ⋯ → u n → R`
    (n : ℕ) (u : Fin (n + 1) → ι) (hu_inj : Function.Injective u) (huT : ∀ j, u j ∈ T)
    (huC : ∀ j, u j ∉ C) (hstep : ∀ j : Fin n, D.π (u j.castSucc) = u j.succ)
    (hlast : D.π (u (Fin.last n)) = R)
    -- receiving depths of the chain arrows
    (t : Fin (n + 1) → ℝ) (ht : ∀ j, 0 ≤ t j)
    -- (G4)₁ off the cycle, (G4)₂ on the chain arrows
    (aoff : ι → ℝ) (haoff : ∀ x ∈ T \ C, D.FwdBd x (aoff x))
    (haoffr : ∀ x ∈ T \ C, aoff x ≤ Cf * dneg L (γ * m x))
    (hbwd : ∀ j y, ∑ ℓ, D.A (u j) y ℓ * D.μ (D.π (u j)) ℓ ≤ Cb * dneg L (γ * t j))
    -- (G6) and (G7) at `R`
    (hL1 : D.massOn ℓ₀ C ≤ Cpc * Z)
    (hSF : ∀ ℓ, (D.pin R ℓ).massOn ℓ₀ C ≤ Csf * dneg L (γ / 2 * B))
    (pivR : Λ → I)
    (hG7 : ∑ i, (∑ ℓ ∈ univ.filter (fun ℓ => pivR ℓ = i),
        D.μ R ℓ * (D.pin R ℓ).massOn ℓ₀ C) ^ 2 ≤ Cq7 * dneg L (c₁ * (m R + B)) * Z)
    -- the named prefix at the first child `w = u n` and the relaxed test (H-rel)
    (pref : Λ → P) (piv : P → I) (hpiv : ∀ ℓ, piv (pref ℓ) = pivR ℓ)
    (Ã : Λ → P → ℝ) (hÃ0 : ∀ x p, 0 ≤ Ã x p)
    (hrel : ∀ x ℓ, D.A (u (Fin.last n)) x ℓ ≤ Ã x (pref ℓ))
    (hÃa : ∀ p, ∑ x, D.μ (u (Fin.last n)) x * Ã x p ≤ Cf * dneg L (γ * m (u (Fin.last n))))
    (hÃb : ∀ x, ∑ p, Ã x p * dneg L (t (Fin.last n)) ≤ Cb) :
    ∑ x, D.μ (u 0) x * ((D.pin (u 0) x).massOn ℓ₀ T) ^ 2 ≤
      (Cf ^ 2 * Cb) ^ T.card * (Csf * Cpc + Cq7) * Z * dneg L (γ * c₁ / 2 * ∑ x ∈ T, m x) :=
  N.g5_chain hγ hγ1 hc₁ hc₁γ hL hCf hCb hCpc hCsf hCq7 D hD ℓ₀ hT hC hCT hper hR m hm B Z
    hBdef hZ n u hu_inj huT huC hstep hlast t ht aoff haoff haoffr hbwd hL1 hSF pivR hG7 pref piv
    hpiv Ã hÃ0 hrel hÃa hÃb

end NodesG5Chain

/-- **Node `hext_of_HExt`** (frozen). `geometry.md:106`: "The mass of extensions into the cycle row is
bounded relative to prefix mass"; `:12` "The total mass of extensions to a given depth of a fixed
length-`s` prefix is at most `C d^{−s}`" (schrel's `HExt` on the full arms): the labels with a given
named prefix of depth `t` carry mass `≤ C_ext d^{−t}` (the `hext` input of `h101_shape`). -/
theorem hext_of_HExt {V : Type} [DecidableEq V] {Λ : Type} [Fintype Λ] {d : ℕ} (hd : 2 ≤ d)
    {Cext : ℝ} (hCext : 0 ≤ Cext) (arm pref : Λ → List V) (μ : Λ → ℝ) (t : ℕ)
    (hμ : ∀ ℓ, 0 ≤ μ ℓ) (hpre : ∀ ℓ, pref ℓ <+: arm ℓ) (hlen : ∀ ℓ, (pref ℓ).length = t + 1)
    (hext : SC.Hrel.HExt d Cext arm μ) :
    ∀ p : List V, ∑ ℓ ∈ univ.filter (fun ℓ => pref ℓ = p), μ ℓ ≤ Cext * dneg (Real.log d) t :=
  N.hext_of_HExt hd hCext arm pref μ t hμ hpre hlen hext

/-- **Node `g7_C1G7`** (frozen). `geometry.md:77`: "`Σ_i f(i)² ≤ C^k d^{−c₁(A+B)} Z`" (G7), at the frozen
`c₁ = γ²/256` (PARAMS-SC row 36a; PROBE3-SYNTHESIS §2.6: "reuse `g7_rate` at `c₁ = γ²/256`, the (G3)
rate internal"), uniformly in the later constants `θ` (`D₀`, blocks): from the step inputs
`G3Steps` (`geometry.md:44`) and `G7Steps` (`:79`), for a shape whose `Σ_i f(i)²` is at most
`F θ k A B · Z`. -/
theorem g7_C1G7 {d γ : ℝ} (hd : 1 < d) (hγ : 0 < γ) (hγ1 : γ ≤ 1) {Θ : Type*} {D0 : Θ → ℕ}
    {Q : Θ → ℕ → ℕ → ℝ} {F : Θ → ℕ → ℕ → ℕ → ℝ} (h3 : G3Steps D0 d γ Q)
    (h7 : G7Steps d γ Q F) :
    ∀ θ : Θ, ∃ C : ℝ, 0 < C ∧ ∀ (k A B : ℕ) (Z S : ℝ), 1 ≤ k → 0 ≤ Z →
      S ≤ F θ k A B * Z → S ≤ C ^ k * dneg (Real.log d) (c1G7 γ * (A + B)) * Z :=
  N.g7_C1G7 hd hγ hγ1 h3 h7

/-! ## Targets (proved from the nodes) -/

section TargetsG1

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **TARGET `g1_col` — (G1), column bound** (`geometry.md:7–12`: "`max_z Σ_i T'_r(i,z) ≤ C d^{−γr}` … for
some fixed `γ>0` … Take `γ≤1`"), from the INTERFACE-PENDING LV-N6 (PROBE3-SYNTHESIS §2.3: "(G1) is an
instance of LEVELS's strong-form (N6)").  Constants first (`d`, `C₋`, the displacement `Cdisp`,
`CN6`), then the record.  `γ = gammaG1 C₋ = 1/(4C₋) ∈ (0,1]` (`gammaG1_pos_le`). -/
theorem g1_col {d : ℕ} (hd : 2 ≤ d) {Cm : ℕ} (hCm : 1 ≤ Cm) (Cdisp : ℕ) {CN6 : ℝ}
    (hCN6 : 0 ≤ CN6) (X : FGeom V) [DecidableRel X.G.Adj] (hN6 : LVN6 X d CN6) (r : ℕ) (z : V) :
    ∑ i ∈ Jcap X Cm Cdisp r, armT X d i r z ≤
      CG1 d Cdisp CN6 * dneg (Real.log d) (gammaG1 Cm * r) := by
  have hle : hG1 Cm Cdisp r ≤ r := by
    unfold hG1
    exact le_trans (Nat.sub_le _ _) (Nat.div_le_self _ _)
  have hJ : ∀ i ∈ Jcap X Cm Cdisp r,
      i ≤ X.N ∧ ((2 * hG1 Cm Cdisp r + 1 : ℕ) : ℕ∞) ≤ SC.Phi.Geo3.aMinus X.G X.v i := by
    intro i hi
    refine ⟨?_, g1_cap_arith X hCm hi⟩
    unfold Jcap at hi
    rw [mem_filter, mem_range] at hi
    omega
  have h1 := hN6 (Jcap X Cm Cdisp r) (hG1 Cm Cdisp r) r hle hJ z
  have h2 := g1_dneg hd hCm Cdisp r
  calc ∑ i ∈ Jcap X Cm Cdisp r, armT X d i r z ≤ CN6 * ((d : ℝ)⁻¹) ^ hG1 Cm Cdisp r := h1
    _ ≤ CN6 * ((d : ℝ) ^ (Cdisp + 3) * dneg (Real.log d) (gammaG1 Cm * r)) :=
        mul_le_mul_of_nonneg_left h2 hCN6
    _ = CG1 d Cdisp CN6 * dneg (Real.log d) (gammaG1 Cm * r) := by unfold CG1; ring

/-- **TARGET `g1_family_col` — (G1) for a label family** (`geometry.md:7`: "also for any set of
prefixes of length `r` of longer eligible arms, counting each prefix once"): the column sums of an
eligible-arm label family are `≤ Cμ Km CG1 d^{−γr}`. This is the `hcol` input of `g4_fwd` and the
`hcolp` input of `g4_bwd`. -/
theorem g1_family_col {d : ℕ} (hd : 2 ≤ d) {Cm : ℕ} (hCm : 1 ≤ Cm) (Cdisp : ℕ) {CN6 : ℝ}
    (hCN6 : 0 ≤ CN6) (X : FGeom V) [DecidableRel X.G.Adj] (hN6 : LVN6 X d CN6) {r : ℕ}
    {Λ : Type} [Fintype Λ] (μ : Λ → ℝ) (ipos : Λ → ℕ) (arm : Λ → List V) {Cμ : ℝ}
    (hCμ : 0 ≤ Cμ) (Km : ℕ)
    (harm : ∀ ℓ, SC.Hrel.IsArm X (ipos ℓ) (arm ℓ) ∧ (arm ℓ).length = r + 1)
    (hcap : ∀ ℓ, ipos ℓ ∈ Jcap X Cm Cdisp r)
    (hμ0 : ∀ ℓ, 0 ≤ μ ℓ) (hμ : ∀ ℓ, μ ℓ ≤ Cμ * SC.Phi.Geo3.geoMass d r)
    (hmult : ∀ (i : ℕ) (a : List V), (univ.filter (fun ℓ => ipos ℓ = i ∧ arm ℓ = a)).card ≤ Km)
    (z : V) :
    ∑ ℓ ∈ univ.filter (fun ℓ => (arm ℓ).getLast? = some z), μ ℓ ≤
      Cμ * Km * CG1 d Cdisp CN6 * dneg (Real.log d) (gammaG1 Cm * r) := by
  have h1 := g1_label_col X μ ipos arm hCμ Km harm hcap hμ0 hμ hmult z
  have h2 := g1_col hd hCm Cdisp hCN6 X hN6 r z
  have hK : 0 ≤ Cμ * (Km : ℝ) := by positivity
  calc _ ≤ Cμ * Km * ∑ i ∈ Jcap X Cm Cdisp r, armT X d i r z := h1
    _ ≤ Cμ * Km * (CG1 d Cdisp CN6 * dneg (Real.log d) (gammaG1 Cm * r)) :=
        mul_le_mul_of_nonneg_left h2 hK
    _ = _ := by ring

end TargetsG1

section TargetsADL

variable {ι Λ P I J : Type*} [Fintype ι] [DecidableEq ι] [Fintype Λ] [DecidableEq Λ]

/-- **TARGET `g5_second_chain` — (G5) second estimate for `v ∉ C`** (`geometry.md:63`
"`Σ_i f_v(i)² ≤ C^k d^{−cM} Z`"; `:85` "The final integration at a fixed pivot has bounded norm. This
proves (G5), including the unintegrated version"), with H-piv at `v`, rate `γc₁/2`. -/
theorem g5_second_chain [Fintype P] [DecidableEq P] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] {γ c₁ L Cf Cb Cpc Csf Cq7 Cpiv : ℝ}
    (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hc₁ : 0 < c₁) (hc₁γ : c₁ ≤ γ / 2) (hL : 0 ≤ L)
    (hCf : 1 ≤ Cf) (hCb : 1 ≤ Cb) (hCpc : 0 ≤ Cpc) (hCsf : 0 ≤ Csf) (hCq7 : 0 ≤ Cq7)
    (hCpiv : 0 ≤ Cpiv)
    (D : Diagram ι Λ) (hD : D.Pos) (ℓ₀ : Λ) {T C : Finset ι} {R : ι}
    (hT : D.Closed T) (hC : D.Closed C) (hCT : C ⊆ T) (hper : ∀ x ∈ T, D.Periodic x → x ∈ C)
    (hR : R ∈ C) (m : ι → ℝ) (hm : ∀ x, 0 ≤ m x) (B Z : ℝ) (hBdef : B = ∑ x ∈ C.erase R, m x)
    (hZ : 0 ≤ Z)
    (n : ℕ) (u : Fin (n + 1) → ι) (hu_inj : Function.Injective u) (huT : ∀ j, u j ∈ T)
    (huC : ∀ j, u j ∉ C) (hstep : ∀ j : Fin n, D.π (u j.castSucc) = u j.succ)
    (hlast : D.π (u (Fin.last n)) = R)
    (t : Fin (n + 1) → ℝ) (ht : ∀ j, 0 ≤ t j)
    (aoff : ι → ℝ) (haoff : ∀ x ∈ T \ C, D.FwdBd x (aoff x))
    (haoffr : ∀ x ∈ T \ C, aoff x ≤ Cf * dneg L (γ * m x))
    (hbwd : ∀ j y, ∑ ℓ, D.A (u j) y ℓ * D.μ (D.π (u j)) ℓ ≤ Cb * dneg L (γ * t j))
    (hL1 : D.massOn ℓ₀ C ≤ Cpc * Z)
    (hSF : ∀ ℓ, (D.pin R ℓ).massOn ℓ₀ C ≤ Csf * dneg L (γ / 2 * B))
    (pivR : Λ → I)
    (hG7 : ∑ i, (∑ ℓ ∈ univ.filter (fun ℓ => pivR ℓ = i),
        D.μ R ℓ * (D.pin R ℓ).massOn ℓ₀ C) ^ 2 ≤ Cq7 * dneg L (c₁ * (m R + B)) * Z)
    (pref : Λ → P) (piv : P → I) (hpiv : ∀ ℓ, piv (pref ℓ) = pivR ℓ)
    (Ã : Λ → P → ℝ) (hÃ0 : ∀ x p, 0 ≤ Ã x p)
    (hrel : ∀ x ℓ, D.A (u (Fin.last n)) x ℓ ≤ Ã x (pref ℓ))
    (hÃa : ∀ p, ∑ x, D.μ (u (Fin.last n)) x * Ã x p ≤ Cf * dneg L (γ * m (u (Fin.last n))))
    (hÃb : ∀ x, ∑ p, Ã x p * dneg L (t (Fin.last n)) ≤ Cb)
    (pivv : Λ → J) (hpivv : ∀ i, ∑ x ∈ univ.filter (fun x => pivv x = i), D.μ (u 0) x ≤ Cpiv) :
    ∑ i, (∑ x ∈ univ.filter (fun x => pivv x = i),
        D.μ (u 0) x * (D.pin (u 0) x).massOn ℓ₀ T) ^ 2 ≤
      Cpiv * ((Cf ^ 2 * Cb) ^ T.card * (Csf * Cpc + Cq7) * Z *
        dneg L (γ * c₁ / 2 * ∑ x ∈ T, m x)) := by
  have h1 := g5_pivot (D.μ (u 0)) (fun x => (D.pin (u 0) x).massOn ℓ₀ T) (hD.1 (u 0)) pivv
    hCpiv hpivv
  have h2 := g5_chain hγ hγ1 hc₁ hc₁γ hL hCf hCb hCpc hCsf hCq7 D hD ℓ₀ hT hC hCT hper hR m hm
    B Z hBdef hZ n u hu_inj huT huC hstep hlast t ht aoff haoff haoffr hbwd hL1 hSF pivR hG7 pref
    piv hpiv Ã hÃ0 hrel hÃa hÃb
  exact h1.trans (mul_le_mul_of_nonneg_left h2 hCpiv)

end TargetsADL

end CritFPTAS.SCGeom
