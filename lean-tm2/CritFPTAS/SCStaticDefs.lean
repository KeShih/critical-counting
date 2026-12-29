import CritFPTAS.RQ1Defs
import CritFPTAS.SCPositiveDefs
import CritFPTAS.SCClkRowsDefs
import CritFPTAS.SCClkSibDefs

/-!
# SC-STATIC (obligation `scstatic`): definitions and statement propositions (sorry-free)

Design log: `formalization/reports/SCSTATIC-design.md`. Source: `proof/static.md` (all of it;
"We prove (V9) … The probability in this result is weighted by the rescaled partition ratio"),
consumer `proof/pivots.md:113` ((V9)), with the simplifications R-16 ((Y4) only for some `h₁ > 1`),
R-6 ((Y6) cites the linear (F3), i.e. `SCPositive.pos_lin_diag`), R-14 (HYP-M for the higher
actual moment) of `reports/simplify/SPINCORE-SIMPLIFIED.md`.

The final target is `AH.V9Hypq d hd` (`RQ1Defs.lean:261`), the (V9) input of
`CritFPTAS.proposition_accuracy_live`.

## Objects (all fixed definitions, P16)

Notation of `static.md:3–9`: `G = G[S]` (`P.GS`) at `λ_c`, `p₀ = 1/(d+1)`, `y(v) = E_G σ_v − p₀`
(`AH.biasAt`), `Y₀ = Σ_i y(v_i)²` (`Y0`), `𝒴 = Σ_i Σ_{v ∈ N[v_i]} y(v)²` (`AH.biasCharge`).
Departures are indexed chronologically as in `AHPivotData` (`k : Fin t`, pivot `AH.pivAt P w k`
= `v_{k+1}`, side slots `AH.sideSlots (AH.letterAt w k)`, addresses `AH.slotAt P w k s`), and the
priority of departure `k` is the quadrature node `priAt Qd ρ k = Qd.node (ρ (Fin.rev k))`
(the indexing of `AH.Hpoly`).

* **Ordinary sites** (`static.md:58`: "Use only the ordinary sites after the basic omissions in
  interpolation §2, including both ends and all exceptional attachments. Thus the ordinary addresses
  are distinct, different from the terminal and incident just once"; `interpolation.md:91`: "A
  departure is exceptional at the two ends, for a missing slot, an extra pivot adjacency, contact
  with the terminal, or a multiply attached exterior site … All other unselected slots have distinct
  exterior sites, called ordinary"): `excDep` (exceptional departure), `sideHit`, `ordSite`.
* **The law `H`** (`static.md:58`: "let `H` denote the law on `G−P` with the factor `ℓ_{ρ_{k(r)}}` at
  each ordinary exterior site `r`"; `interpolation.md:17`: `ℓ_a(σ_r) = 1 + aX_r`,
  `X_r = (1−σ_r)/q − 1`): the hard-core law `muH` on `G[S]` with activity `0` on the departed
  pivots, `λ_c · oddsF(ρ_{k(r)})` at an ordinary site `r` (`ℓ_a(1)/ℓ_a(0) = (1−a)/(1+a/(d−1))`,
  `static.md:186`: "its odds are divided by `(1−ρ)/(1+ρ/(d−1))`"), `λ_c` elsewhere in `S`.
  `muG` is the original law (`actG`: `λ_c` on `S`). Laws are `SCProb.hcMu` on `P.GS` (degree
  `≤ d+1`, `DirectedProblem.GS_degree_le`), so `SCPositive.pos_lin_diag` applies to `muG`.
* `D0` (`static.md:60`: "`D_0 = Σ_{r ordinary} (E_Hσ_r − (1−ρ_{k(r)})/d)²`"), `occH`, `occG`
  (`E_Hσ_z`, `E_Gσ_z`; `Δ_z = occH − occG`, "with deleted spins taken vacant").
* **Reports** (`static.md:58`: "At every site `z`, independently given its spin, issue a report with
  probability `t_z = ε y(z)²` if occupied and zero otherwise … denote the report distribution for a
  graph law by `π`"): `repRate`, the kernel `repK`, the law `repLaw`, and `Irep` = `I = KL(π_H‖π_G)`
  (`SCProb.kl`).
* (Y2) objects (`static.md:22–25`): `Tpow η` = `T(z) = sgn(z)|z|^{1−η/2}`, `y2Cost`.

## Statement propositions (frozen with this file)

`Y1Stmt` (Y1), `Y2Stmt` (Y2), `Y3Stmt` (Y3), `Y6Stmt` (Y6), `TransportStmt` (§4 (Y7)–(Y12) with the
first half of §5), `AbsorbStmt` (§5: "`𝒴 ≤ C(D_0+Z+(I−C_0ε𝒴)_+)`").
The only upstream input is `SCClkSib.C40CostStmt d` (frozen CLOCKS-SIB, imported unedited).
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace CritFPTAS
namespace SCStatic

open Finset

/-! ## §0. Generic report objects -/

section generic

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **The report kernel** (`static.md:58`): given the spins `σ`, independent reports with
probability `τ z` at occupied sites and `0` at vacant sites; the probability of the report set `B`. -/
def repK (τ : V → ℝ) (σ B : V → Bool) : ℝ :=
  ∏ z, if σ z then (if B z then τ z else 1 - τ z) else (if B z then 0 else 1)

/-- **The report law** `π_μ(B) = Σ_σ μ(σ) repK τ σ B` of a spin law `μ` (`static.md:58`: "denote
the report distribution for a graph law by `π` with the corresponding subscript"). -/
def repLaw (μ : (V → Bool) → ℝ) (τ : V → ℝ) (B : V → Bool) : ℝ := ∑ σ, μ σ * repK τ σ B

/-- `T(z) = sgn(z)|z|^{1−η/2}` (`static.md:22`, "For `0<η<1` put `T(z)=sgn(z)|z|^{1−η/2}`"). -/
def Tpow (η z : ℝ) : ℝ := if 0 ≤ z then z ^ (1 - η / 2) else -((-z) ^ (1 - η / 2))

/-- The odds factor of the label `ℓ_a` (`interpolation.md:17`): `ℓ_a(1)/ℓ_a(0) =
(1−a)/(1+a p/q)`, `p/q = 1/(d−1)` (`static.md:186`: "its odds are divided by
`(1−ρ)/(1+ρ/(d−1))`"). -/
def oddsF (d : ℕ) (a : ℝ) : ℝ := (1 - a) / (1 + a / ((d : ℝ) - 1))

/-- The priority of the chronological departure `k` (the indexing of `AH.Hpoly`). -/
def priAt {d m : ℕ} (Qd : AH.Quadrature d m) {t : ℕ} (ρ : Fin t → Fin m) (k : Fin t) : ℝ :=
  Qd.node (ρ (Fin.rev k))

end generic

/-! ## §1. Path objects: pivots, ordinary sites, `Y₀` -/

section path

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)

/-- The departed pivots `v_1, …, v_t` (`static.md:9`, "The departed pivots are `v_1,…,v_t`"). -/
def pivSet {t : ℕ} (w : Word d t) : Finset V := univ.image (AH.pivAt P w)

/-- The visited set of the bare path (the departed pivots and the terminal `v_{t+1}`); `∅` on a
bare-dead word. -/
def visitedB {t : ℕ} (w : Word d t) : Finset V :=
  match P.bareRun w with
  | some bs => bs.visited
  | none => ∅

/-- `r` is the address of an unselected (side) slot of the departure `k`. -/
def sideHit {t : ℕ} (w : Word d t) (k : Fin t) (r : V) : Prop :=
  ∃ s ∈ AH.sideSlots (AH.letterAt w k), AH.slotAt P w k s = some r

/-- **Exceptional departure** (`interpolation.md:91`: "A departure is exceptional at the two ends,
for a missing slot, an extra pivot adjacency, contact with the terminal, or a multiply attached
exterior site"): the first or the last departure, or a side slot that is missing (empty, or outside
`S`: "original missing slots", `bareStep`), points to a visited vertex (an earlier or later pivot,
i.e. an extra pivot adjacency, or the terminal), or points to a site that is also a side address of
another departure (multiply attached). -/
def excDep {t : ℕ} (w : Word d t) (k : Fin t) : Prop :=
  (k : ℕ) = 0 ∨ (k : ℕ) + 1 = t ∨
    ∃ s ∈ AH.sideSlots (AH.letterAt w k),
      match AH.slotAt P w k s with
      | none => True
      | some r => r ∉ P.S ∨ r ∈ visitedB P w ∨ ∃ j : Fin t, j ≠ k ∧ sideHit P w j r

/-- **Ordinary site** (`interpolation.md:91`: "All other unselected slots have distinct exterior
sites, called ordinary"): a side address of a non-exceptional departure. -/
def ordSite {t : ℕ} (w : Word d t) (r : V) : Prop :=
  ∃ k : Fin t, ¬ excDep P w k ∧ sideHit P w k r

/-- `Y₀ = Σ_{i=1}^t y(v_i)²` (`static.md:6`). -/
def Y0 {t : ℕ} (w : Word d t) : ℝ := ∑ k : Fin t, AH.biasAt P (AH.pivAt P w k) ^ 2

open Classical in
/-- The label factor at a site `z`: `oddsF(ρ_{k(z)})` if `z` is ordinary with owner `k(z)`, `1`
otherwise (ordinary addresses are distinct, so at most one factor differs from `1`). -/
def ordFac {m : ℕ} (Qd : AH.Quadrature d m) {t : ℕ} (w : Word d t) (ρ : Fin t → Fin m) (z : V) :
    ℝ :=
  ∏ k : Fin t, if excDep P w k then 1 else
    ∏ s ∈ AH.sideSlots (AH.letterAt w k),
      if AH.slotAt P w k s = some z then oddsF d (priAt Qd ρ k) else 1

end path

/-! ## §2. The laws `G`, `H`, their occupations, `D₀`, the reports and `I` -/

section laws

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)

open Classical in
/-- Activities of the original law `G = G[S]` at `λ_c` (`0` off `S`). -/
def actG (z : V) : ℝ := if z ∈ P.S then lamc d else 0

open Classical in
/-- Activities of `H` (`static.md:58`): `0` on the departed pivots ("with deleted spins taken
vacant") and off `S`; `λ_c · oddsF(ρ_{k(r)})` at an ordinary site `r`; `λ_c` elsewhere. -/
def actH {m : ℕ} (Qd : AH.Quadrature d m) {t : ℕ} (w : Word d t) (ρ : Fin t → Fin m) (z : V) : ℝ :=
  if z ∈ P.S ∧ z ∉ pivSet P w then lamc d * ordFac P Qd w ρ z else 0

/-- The original law `E_G` on spins (`static.md:3`). -/
def muG : (V → Bool) → ℝ := SCProb.hcMu P.GS (actG P)

/-- The law `H` on spins (`static.md:58`). -/
def muH {m : ℕ} (Qd : AH.Quadrature d m) {t : ℕ} (w : Word d t) (ρ : Fin t → Fin m) :
    (V → Bool) → ℝ :=
  SCProb.hcMu P.GS (actH P Qd w ρ)

/-- `E_G σ_z`. -/
def occG (z : V) : ℝ := SCPositive.hcMean P.GS (actG P) z

/-- `E_H σ_z`. -/
def occH {m : ℕ} (Qd : AH.Quadrature d m) {t : ℕ} (w : Word d t) (ρ : Fin t → Fin m) (z : V) : ℝ :=
  SCPositive.hcMean P.GS (actH P Qd w ρ) z

open Classical in
/-- **`D₀`** (`static.md:60`): `Σ_{r ordinary} (E_H σ_r − (1−ρ_{k(r)})/d)²`, summed over the side
slots of the non-exceptional departures (whose addresses are the ordinary sites, each once). -/
def D0 {m : ℕ} (Qd : AH.Quadrature d m) {t : ℕ} (w : Word d t) (ρ : Fin t → Fin m) : ℝ :=
  ∑ k : Fin t, if excDep P w k then 0 else
    ∑ s ∈ AH.sideSlots (AH.letterAt w k),
      match AH.slotAt P w k s with
      | some r => (occH P Qd w ρ r - (1 - priAt Qd ρ k) / (d : ℝ)) ^ 2
      | none => 0

/-- The report rates `t_z = ε y(z)²` (`static.md:58`). -/
def repRate (ε : ℝ) (z : V) : ℝ := ε * AH.biasAt P z ^ 2

/-- **`I = KL(π_H‖π_G)`** (`static.md:60`) at the report rates `t = ε y²`. -/
def Irep {m : ℕ} (Qd : AH.Quadrature d m) (ε : ℝ) {t : ℕ} (w : Word d t) (ρ : Fin t → Fin m) : ℝ :=
  SCProb.kl (repLaw (muH P Qd w ρ) (repRate P ε)) (repLaw (muG P) (repRate P ε))

/-- The summand of (Y2) at a vertex (`static.md:23–25`):
`|y(v)|³ + Σ_{w∼v} |T(y(w)) + T(y(v))|²`, neighbours in `G[S]`. -/
def y2Cost (η : ℝ) (v : V) : ℝ :=
  |AH.biasAt P v| ^ 3 +
    ∑ u ∈ P.GS.neighborFinset v, (Tpow η (AH.biasAt P u) + Tpow η (AH.biasAt P v)) ^ 2

end laws

/-! ## §3. Statement propositions (constants before all inputs, P16 rule 1) -/

open Classical in
/-- **(Y1)** (`static.md:13–20`): "For any fixed radius `l` and `0≤f≤1` deterministic,
`Σ_i Σ_{v:dist(v,v_i)≤l} f(v) ≤ C_l Σ_i f(v_i) + Z`. (Y1)" — "Each occurrence of `Z` denotes a
nonnegative path charge with a fixed positive exponential moment bounded by `(2n+2)^C`"
(`static.md:9`). Constants `C_l, c, C` before the problem; `f` deterministic (chosen with the
problem, before the path); the charge `Z` may depend on `f`; the moment is over live words, the
inequality on live words (live departures only, `static.md:105`). -/
def Y1Stmt (d : ℕ) : Prop :=
  ∀ l : ℕ, ∃ (Cl c C : ℝ), 0 ≤ Cl ∧ 0 < c ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (n : ℕ),
      P.S.card ≤ n → Fintype.card V ≤ n → ∀ f : V → ℝ, (∀ v, 0 ≤ f v ∧ f v ≤ 1) →
        ∃ Z : Fn d, (∀ t w, 0 ≤ Z t w) ∧
          (∀ t : ℕ, ∑ w : Word d t, (if P.live w then mass d t * Real.exp (c * Z t w) else 0) ≤
            (2 * (n : ℝ) + 2) ^ C) ∧
          ∀ (t : ℕ) (w : Word d t), P.live w →
            ∑ k : Fin t, SCClkRows.ballSum P.GS f l (AH.pivAt P w k) ≤
              Cl * ∑ k : Fin t, f (AH.pivAt P w k) + Z t w

/-- **(Y2)** (`static.md:22–25`): "For `0<η<1` put `T(z)=sgn(z)|z|^{1−η/2}`. We have a uniform
conditional remaining expectation bound on the bare path for
`Σ_i(|y(v_i)|³ + Σ_{w∼v_i}|T(y(w))+T(y(v_i))|²)`. (Y2)" — `UnifRem` on the bare walk, one constant
for all problems. -/
def Y2Stmt (d : ℕ) : Prop :=
  ∀ η : ℝ, 0 < η → η < 1 → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d),
      UnifRem P.bareLiveP (SCClkRows.curVal P (y2Cost P η)) C

/-- **(Y6)** (`static.md:157–161`): "For any weights `0≤L_z≤t_z`, even chosen from the entire path
and its priorities, one has `Σ_z L_zΔ_z² ≤ C(I+Σ_zL_z²)`. (Y6) … For the conditional mean apply
(F10) [R-6: (F3)] with fields `αL_zΔ_z`." Stated for every graph of maximum degree `≤ d+1`, every
pair of subcritical hard-core laws `G, H` with `supp λ_H ⊆ supp λ_G` (so `π_H ≪ π_G`), every rate
vector `τ ∈ [0,1]` and weights `0 ≤ L ≤ τ`; one constant `C`. -/
def Y6Stmt (d : ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ lamG lamH : V → ℝ, SCPositive.IsSubcrit d lamG →
        SCPositive.IsSubcrit d lamH → (∀ z, lamG z = 0 → lamH z = 0) →
        ∀ τ L : V → ℝ, (∀ z, 0 ≤ L z ∧ L z ≤ τ z ∧ τ z ≤ 1) →
          ∑ z, L z * (SCPositive.hcMean G lamH z - SCPositive.hcMean G lamG z) ^ 2 ≤
            C * (SCProb.kl (repLaw (SCProb.hcMu G lamH) τ) (repLaw (SCProb.hcMu G lamG) τ) +
              ∑ z, L z ^ 2)

/-- **(Y3)** (`static.md:65–71`): "We claim, for some fixed `C_0` independent of small `ε`,
`E_live(UA)² exp{c[D_0+(I−C_0ε𝒴)_+]} ≤ (2n+2)^C`. (Y3) The priority draw here and throughout is the
augmented one, before the conditional averaging of (V8)." Quantifiers: the quadrature first ("a
fixed positive quadrature", `interpolation.md:11`), then `C₀`, then the range of small `ε`, then for
each such `ε` the rate `c`, the constant `C` and the damping (`pivots.md:106`: "Take `U` large enough
in its damping exponent and radius"), all before the problem; the augmented live law
(`AH.augLiveSum`) at every level. -/
def Y3Stmt (d : ℕ) (hd : 2 ≤ d) : Prop :=
  ∀ (m : ℕ) (Qd : AH.Quadrature d m), ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∃ ε₁ : ℝ, 0 < ε₁ ∧
    ∀ ε : ℝ, 0 < ε → ε ≤ ε₁ → ∃ (c C : ℝ) (rb bexp : ℕ), 0 < c ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (Dp : V → ℚ) (n : ℕ),
        P.S.card ≤ n → Fintype.card V ≤ n → P.DampSandwich (fun v => (Dp v : ℝ)) n → ∀ t : ℕ,
          AH.augLiveSum P Qd (fun t w ρ =>
              ((P.toTree hd).exactA (P.dampStep (fun v => (Dp v : ℝ)) rb bexp) t w) ^ 2 *
                Real.exp (c * (D0 P Qd w ρ +
                  max 0 (Irep P Qd ε w ρ - C₀ * ε * AH.biasCharge P t w)))) t ≤
            (2 * (n : ℝ) + 2) ^ C

/-- **TRANSPORT** (`static.md` §4 (Y7)–(Y12) and the first half of §5): "Thus
`Y_0 ≤ C(D_0+Z+Σ_{i,z}a_iB_i(z)|Δ_z|)`. The constant outside the parentheses is independent of
`ε,a_0`" (`static.md:243–245`), together with the properties of the branch weights `B_i(z)` used in
§5: nonnegative "subprobabilities of endpoints … averaged over `l`" (mass `≤ 2`), supported on
`E_a = {a/4 ≤ |y(z)| ≤ 4a}` with `a ≤ |y(v_i)| < 2a` ("use the support `a_i≤4|y(z)|`"), and (Y7)
"`Σ_zB_*(z)² ≤ Z+CΣ_id^{−s_i}/s_i`" with the last term "`o(a²)`" ("Finally choose `a_0` small to
absorb the last term of (Y7), since `d^{−s}/s=o(a²)`"). Encoding: one constant `CT` (before `κ`)
bounds the mass, the support ratio and the `Y₀` constant; `κ > 0` stands for the choice of `a_0`
(the last term of (Y7) is `≤ κ Y₀`); the charge `Z` (one charge for all levels, on the augmented
live law) is chosen after `κ`; `a_i` is replaced by the larger `|y(v_i)|`. -/
def TransportStmt (d : ℕ) : Prop :=
  ∀ (m : ℕ) (Qd : AH.Quadrature d m), ∃ CT : ℝ, 0 ≤ CT ∧ ∀ κ : ℝ, 0 < κ → ∃ (c C : ℝ), 0 < c ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (Dp : V → ℚ) (n : ℕ),
      P.S.card ≤ n → Fintype.card V ≤ n → P.DampSandwich (fun v => (Dp v : ℝ)) n →
      ∃ Z : AH.AugFn d m, (∀ t w ρ, 0 ≤ Z t w ρ) ∧
        (∀ t : ℕ, AH.augLiveSum P Qd (fun t w ρ => Real.exp (c * Z t w ρ)) t ≤
          (2 * (n : ℝ) + 2) ^ C) ∧
        ∀ (t : ℕ) (w : Word d t) (ρ : Fin t → Fin m), P.live w →
          ∃ B : Fin t → V → ℝ,
            (∀ i z, 0 ≤ B i z) ∧ (∀ i, ∑ z, B i z ≤ CT) ∧
            (∀ i z, 0 < B i z → |AH.biasAt P (AH.pivAt P w i)| ≤ CT * |AH.biasAt P z|) ∧
            ∑ z, (∑ i, B i z) ^ 2 ≤ Z t w ρ + κ * Y0 P w ∧
            Y0 P w ≤ CT * (D0 P Qd w ρ + Z t w ρ +
              ∑ i, ∑ z, |AH.biasAt P (AH.pivAt P w i)| * B i z * |occH P Qd w ρ z - occG P z|)

/-- **ABSORB** (`static.md` §5, `:245–252`): "Choose `ξ` small first. Then choose `ε` small to
absorb `C_ξC_0ε𝒴` using (Y1). Finally choose `a_0` small to absorb the last term of (Y7) … We obtain
`𝒴 ≤ C(D_0+Z+(I−C_0ε𝒴)_+)`." For every `C₀ ≥ 0` (the constant of (Y3)) some range of small `ε`
works; for each such `ε`, constants before the problem, one charge `Z` for all levels on the
augmented live law, the inequality on live augmented histories. -/
def AbsorbStmt (d : ℕ) : Prop :=
  ∀ (m : ℕ) (Qd : AH.Quadrature d m) (C₀ : ℝ), 0 ≤ C₀ → ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∃ (CA c C : ℝ), 0 ≤ CA ∧ 0 < c ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (Dp : V → ℚ) (n : ℕ),
        P.S.card ≤ n → Fintype.card V ≤ n → P.DampSandwich (fun v => (Dp v : ℝ)) n →
        ∃ Z : AH.AugFn d m, (∀ t w ρ, 0 ≤ Z t w ρ) ∧
          (∀ t : ℕ, AH.augLiveSum P Qd (fun t w ρ => Real.exp (c * Z t w ρ)) t ≤
            (2 * (n : ℝ) + 2) ^ C) ∧
          ∀ (t : ℕ) (w : Word d t) (ρ : Fin t → Fin m), P.live w →
            AH.biasCharge P t w ≤ CA * (D0 P Qd w ρ + Z t w ρ +
              max 0 (Irep P Qd ε w ρ - C₀ * ε * AH.biasCharge P t w))

end SCStatic
end CritFPTAS
