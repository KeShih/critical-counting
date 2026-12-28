import CritFPTAS.SCPositiveBasic

/-!
# TRANSPORT-B (obligation `sclarge`, second head): definitions and Prop forms (sorry-free)

Design report: `formalization/reports/SCLARGE-design.md`. Source: `proof/transport.md` §4, (Q6) and
(Q7) (sha256 `ccfc4b56…54759`), the cluster split SC35-3 (POS-0 → TRANSPORT-A → POSITIVE →
TRANSPORT-B), the NB-word merge M-22 (`SCGen.nb_join_le`), the restriction to retained sources R-7
(`SCTransport.retSet`), `G2-transport-positive-large.md` §2.6–2.7 and its check.

This module holds **only fixed definitions and the `Prop` forms** of the targets and open nodes
(P16: constants before all inputs; every remaining hypothesis is a named source input stated on
concrete objects). The proved assemblies are in `SCTransportBBasic.lean`, the open nodes in
`SCTransportBNodes.lean`, the targets in `SCTransportB.lean`.

## Objects

* `q7Bd G d h z l = e(z) + d^{-l} + (1+l)^{12} V₀(z)²`: the right side of (Q7) up to the constant
  ("For a row at `z` of length `l`, its unweighted contribution to the trace is at most
  `C(e(z)+d^{-l}+(1+l)^{12}V(z)²)`"), stated with `V₀ = SCTransport.V0 G d h ≤ V` (stronger: the
  proof uses only `e ≤ CV₀` and `G_jV₀ ≤ C(1+j)^5V₀`).
* `attLen G d l z y`: "the same paths with the attenuated weights of `U_l`": the simple paths of
  `G_l(z,y)` weighted by `∏ r` (`SCPos0.posR`, the `τ = 0` edge weight of `U^0`).
* `trRow G d l z = Σ_{x,y} G_l(z,x) U^0(x,y) G_l(z,y)`: the unweighted trace contribution of a row
  with `|K(i,·)| ≤ G_l(z,·)`.
* `r0Idx`: the dyadic index of `R₀(z)` ("let `R₀(z)` be the small dyadic depth computed using
  `V₀`"); `hFix G d c₀ Cj h` the fixed charge of the `e` term of (Q6) case 2,
  `h(x) = Σ_z (e(z)/R₀(z)) Σ_{j ≤ C R₀(z)} G_j(x,z)` with `C = Cj`.
* Path costs (fixed definitions, P16): `zTB1 = 1 + Θ_dy + Σ_A V₀` (case 1) and
  `zTB2 = zTB1 + Σ_A hFix` (case 2), `A = setA G P`. Their path-cost property is proved in
  `SCTransportBBasic` from the root theorems `pc_theta`, `pc_V0`, `pc_charge`.
* `LenC1`, `LenC2`: the length windows of the two cases of (Q6).

## Prop forms

Interface (POSITIVE, frozen, imported verbatim from `SCPositiveStmts.lean` sha256
`e9a9e229…6e321`): `SCPositive.PosUStmt` (F1), `PosSqStmt` (F9), `PosF6C1Stmt`, `PosF6C2Stmt` (F6).
Targets: `TrBQ7Stmt` (Q7), `TrBQ6C1Stmt`, `TrBQ6C2Stmt` (Q6). Open nodes: `TrBAttStmt`,
`TrBRedStmt`, `TrBT1Stmt`, `TrBT2Stmt`, `TrBHFixStmt`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCTransportB

open Finset Walks Matrix

section defs

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)

/-- **The (Q7) bound** `e(z) + d^{-l} + (1+l)^{12} V₀(z)²` (transport.md (Q7)). -/
def q7Bd (h : V → ℝ) (z : V) (l : ℕ) : ℝ :=
  SCPos0.posE G d z + ((d : ℝ)⁻¹) ^ l + (1 + (l : ℝ)) ^ 12 * SCTransport.V0 G d h z ^ 2

/-- **Attenuated simple paths** (transport.md §4: "Replacing the simple paths in `G_l` by the same
paths with the attenuated weights of `U_l`"): `Σ_{π : z → y simple, |π| = l} ∏_{edges} r`. -/
def attLen (l : ℕ) (z y : V) : ℝ :=
  ∑ p ∈ (univ : Finset (G.Path z y)).filter (fun p => p.1.length = l),
    SCGen.wtW (SCPos0.posR G d) p.1.support

/-- **The unweighted trace contribution** of a row with kernel `G_l(z,·)`:
`Σ_{x,y} G_l(z,x) U^0(x,y) G_l(z,y)` (the diagonal entry of `G_l U G_l^⊤`). -/
def trRow (l : ℕ) (z : V) : ℝ :=
  ∑ x, ∑ y, greenLen G d l z x * SCPositive.posU G d 0 x y * greenLen G d l z y

/-- The dyadic index of `R₀(z)`, "the small dyadic depth computed using `V₀`" (transport.md §4):
`R₀(z) = 2^{r0Idx}` with the scale rounding `SCTransport.scIdx` of transport §2 applied to `V₀`. -/
def r0Idx (c₀ : ℝ) (h : V → ℝ) (z : V) : ℕ := SCTransport.scIdx d c₀ (SCTransport.V0 G d h z)

/-- **The fixed charge of the `e` term** (transport.md §4): "Its contribution is covered by summing
on `x ∈ A` the fixed charge `h(x)=Σ_z (e(z)/R₀(z)) Σ_{j≤CR₀(z)} G_j(x,z)`", with `C = Cj`. -/
def hFix (c₀ : ℝ) (Cj : ℕ) (h : V → ℝ) (x : V) : ℝ :=
  ∑ z, SCPos0.posE G d z / (2 : ℝ) ^ r0Idx G d c₀ h z *
    ∑ j ∈ range (Cj * 2 ^ r0Idx G d c₀ h z + 1), greenLen G d j x z

/-- **The path cost of (Q6) case 1**: `1 + Θ_dy(K, A) + Σ_{A} V₀`, `A = P ∪ N(P)`. -/
def zTB1 (K : ℝ) (h : V → ℝ) (P : List V) : ℝ :=
  1 + SCTransport.thetaDy G d K (SCTransport.setA G P) +
    ∑ v ∈ SCTransport.setA G P, SCTransport.V0 G d h v

/-- **The path cost of (Q6) case 2**: `zTB1 + Σ_A hFix` ("Thus the cost is independent of `W`"). -/
def zTB2 (K c₀ : ℝ) (Cj : ℕ) (h : V → ℝ) (P : List V) : ℝ :=
  zTB1 G d K h P + ∑ v ∈ SCTransport.setA G P, hFix G d c₀ Cj h v

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Length window of (Q6) case 1**: `r_z − O(1) ≤ l_i ≤ C(1 + r_z)`, `r_z = ⌈log_d 1/V(z)⌉` at the
weight origin `z`, `V = SCTransport.Vfun G d h W`. -/
def LenC1 (Cl CL : ℕ) (h W : V → ℝ) (R : SCPositive.PosRows ι V) : Prop :=
  ∀ i, SCTransport.rIdx d (SCTransport.Vfun G d h W (R.org i)) ≤ R.len i + Cl ∧
    R.len i ≤ CL * (1 + SCTransport.rIdx d (SCTransport.Vfun G d h W (R.org i)))

/-- **Length window of (Q6) case 2**: `2R/c₀ − O(1) ≤ l_i ≤ CR`, `R = 2^{sc i}`. -/
def LenC2 (c₀ : ℝ) (Cl CL : ℕ) (R : SCPositive.PosRows ι V) : Prop :=
  ∀ i, 2 * (2 : ℝ) ^ R.sc i / c₀ ≤ (R.len i : ℝ) + Cl ∧ R.len i ≤ CL * 2 ^ R.sc i

/-- The weights are nonnegative and the kernel origin is the weight origin or a neighbour ("Both
cases permit bounded shifts of lengths and a bounded number of neighbor roles"). -/
def RowsShift (R : SCPositive.PosRows ι V) : Prop :=
  ∀ i, 0 ≤ R.wt i ∧ (R.sorg i = R.org i ∨ G.Adj (R.org i) (R.sorg i))

end defs

/-! ## Prop forms: targets -/

/-- **(Q7)** (transport.md §4): "For a row at `z` of length `l`, its unweighted contribution to the
trace is at most `C(e(z)+d^{-l}+(1+l)^{12}V(z)²)`." Stated with `V₀ ≤ V` (stronger) for every
admissible extra charge `h` of `V₀` (`0 ≤ h ≤ C_h`, `Gh ≤ C_h`), on every graph of maximum degree
`≤ d+1`. -/
def TrBQ7Stmt (d : ℕ) : Prop :=
  ∀ Ch : ℝ, 0 ≤ Ch → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ h : V → ℝ, (∀ x, 0 ≤ h x ∧ h x ≤ Ch) →
        (∀ x, ∑ y, greenFn G d x y * h y ≤ Ch) → ∀ (z : V) (l : ℕ),
          trRow G d l z ≤ C * q7Bd G d h z l

/-- **(Q6), case 1** (transport.md §4): "`log E_μ exp(c Σ_i w_i|(Kδσ)_i|²) ≤ C(Z(P)+‖W‖₁)` for a
path cost independent of `W`. 1. The origins lie in `A` with bounded total weight per origin and
`r_z−O(1) ≤ l_i ≤ C(1+r_z)`." Rows `|K(i,y)| ≤ C_K G_{l_i}(z'_i,y)` (`RowsKernel`), laws `𝓜` of
positive comparison (`IsSubcrit`), path cost `zTB1` (fixed definition). -/
def TrBQ6C1Stmt (d : ℕ) : Prop :=
  ∀ (K C₁ CK Ch : ℝ) (Cl CL : ℕ), 1 ≤ K → 0 ≤ C₁ → 0 ≤ CK → 0 ≤ Ch →
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (∀ v, G.degree v ≤ d + 1) → ∀ h W : V → ℝ, (∀ x, 0 ≤ h x ∧ h x ≤ Ch) →
          (∀ x, ∑ y, greenFn G d x y * h y ≤ Ch) → (∀ x, 0 ≤ W x) →
          ∀ (P : List V) (ι : Type) [Fintype ι] [DecidableEq ι] (R : SCPositive.PosRows ι V),
            SCPositive.RowsKernel G d CK R →
            (∀ z, SCPositive.orgWt R z ≤ C₁ * SCTransport.ind (SCTransport.setA G P) z) →
            LenC1 G d Cl CL h W R →
            ∀ lam : V → ℝ, SCPositive.IsSubcrit d lam →
              Real.log (∑ σ, SCProb.hcMu G lam σ * Real.exp (c * ∑ i, R.wt i *
                (∑ y, R.coef i y * SCPositive.centSpin G lam σ y) ^ 2)) ≤
                C * (zTB1 G d K h P + ∑ x, W x)

/-- **(Q6), case 2** (transport.md §4): "2. The weights per origin and scale satisfy (Q4), with
`2R/c₀−O(1) ≤ l_i ≤ CR`." Retained sources (R-7, as in POSITIVE (F6) case 2). The fixed charge
constant `Cj` of `hFix` is chosen by the theorem before the graph (constants first); the path cost is
the fixed definition `zTB2 … Cj` ("for a path cost independent of `W`"). -/
def TrBQ6C2Stmt (d : ℕ) : Prop :=
  ∀ (K C₂ CK Ch c₀ : ℝ) (B Cl CL : ℕ), 0 < K → 0 ≤ C₂ → 0 ≤ CK → 0 ≤ Ch → 0 < c₀ →
    ∃ (Cj : ℕ) (c C : ℝ), 0 < c ∧ 0 ≤ C ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (∀ v, G.degree v ≤ d + 1) → ∀ h W : V → ℝ, (∀ x, 0 ≤ h x ∧ h x ≤ Ch) →
          (∀ x, ∑ y, greenFn G d x y * h y ≤ Ch) → (∀ x, 0 ≤ W x) →
          ∀ (P : List V) (S : Finset ℕ) (ι : Type) [Fintype ι] [DecidableEq ι]
            (R : SCPositive.PosRows ι V), SCPositive.RowsKernel G d CK R → (∀ i, R.sc i ∈ S) →
            (∀ k ∈ S, ∀ z, SCPositive.orgScWt R k z ≤ C₂ * SCTransport.q4Maj G d c₀ B h W
              (SCTransport.retSet G d K c₀ h W (SCTransport.setA G P) k) k z) →
            LenC2 c₀ Cl CL R →
            ∀ lam : V → ℝ, SCPositive.IsSubcrit d lam →
              Real.log (∑ σ, SCProb.hcMu G lam σ * Real.exp (c * ∑ i, R.wt i *
                (∑ y, R.coef i y * SCPositive.centSpin G lam σ y) ^ 2)) ≤
                C * (zTB2 G d K c₀ Cj h P + ∑ x, W x)

/-! ## Prop forms: open nodes -/

/-- **[Q7-ATT] Attenuation** (transport.md §4): "Replacing the simple paths in `G_l` by the same
paths with the attenuated weights of `U_l` loses a mass at most `CΣ_{j≤l}G_j e(z) ≤ C(1+l)^6V(z)`,
by telescoping." The attenuated kernel lies between `0` and both `G_l` and `U^0_l`, and the lost
row mass is at most `C(1+l)^6 V₀(z)`. -/
def TrBAttStmt (d : ℕ) : Prop :=
  ∀ Ch : ℝ, 0 ≤ Ch → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ h : V → ℝ, (∀ x, 0 ≤ h x ∧ h x ≤ Ch) →
        (∀ x, ∑ y, greenFn G d x y * h y ≤ Ch) → ∀ (z : V) (l : ℕ),
          (∀ y, 0 ≤ attLen G d l z y ∧ attLen G d l z y ≤ greenLen G d l z y ∧
            attLen G d l z y ≤ SCPositive.posUl G d 0 l z y) ∧
          ∑ y, (greenLen G d l z y - attLen G d l z y) ≤
            C * (1 + (l : ℝ)) ^ 6 * SCTransport.V0 G d h z

/-- **[Q7-RED] NB-word reduction** (transport.md §4, M-22): "The attenuated term is bounded by
`(U_lUU_l)_{zz}`. In this product reduce a closed concatenation of nonreversing words of lengths
`l,m,l` by immediate cancellations at the first joint and then the second. … The nonempty reduced
walks cost at most `U(z,z)−1 ≤ e(z)`, times the sum of the geometric factors. For the empty walk
`p=q, s=l−p`, with cost `CΣ_{0≤p≤l}d^{−l−p}`." Takes (F1) (`PosUStmt`) as the interface input. -/
def TrBRedStmt (d : ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ (z : V) (l : ℕ),
        ∑ x, ∑ y, SCPositive.posUl G d 0 l z x * SCPositive.posU G d 0 x y *
          SCPositive.posUl G d 0 l z y ≤ C * (SCPos0.posE G d z + ((d : ℝ)⁻¹) ^ l)

/-- **[Q6-T1] Trace sum, case 1** (transport.md §4): "In the first case (Q7) is at most `CV(z)`."
Summed with the weights: `Σ_i w_i q7Bd(z'_i, l_i) ≤ C(Σ_A V₀ + ‖W‖₁ + 1)`, using `Σ_A V ≤ Σ_A V₀ +
Σ 𝒮W ≤ Σ_A V₀ + C‖W‖₁`. Deterministic. -/
def TrBT1Stmt (d : ℕ) : Prop :=
  ∀ (K C₁ Ch : ℝ) (Cl CL : ℕ), 0 ≤ C₁ → 0 ≤ Ch → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ h W : V → ℝ, (∀ x, 0 ≤ h x ∧ h x ≤ Ch) →
        (∀ x, ∑ y, greenFn G d x y * h y ≤ Ch) → (∀ x, 0 ≤ W x) →
        ∀ (P : List V) (ι : Type) [Fintype ι] [DecidableEq ι] (R : SCPositive.PosRows ι V),
          RowsShift G R →
          (∀ z, SCPositive.orgWt R z ≤ C₁ * SCTransport.ind (SCTransport.setA G P) z) →
          LenC1 G d Cl CL h W R →
            ∑ i, R.wt i * q7Bd G d h (R.sorg i) (R.len i) ≤ C * (zTB1 G d K h P + ∑ x, W x)

/-- **[Q6-T2] Trace sum, case 2** (transport.md §4): "In the second, the `d^{-l}` term sums to at most
`CΣ_AV` using the mass per source in (Q4). The squared term has the same bound by taking out
`C(1+R)^{12}d^{-HR}` and using `G_jV ≤ C(1+j)^5V` for the other factor. For the `e` term … Where
`V>2V₀`, `e ≤ CV₀ ≤ C𝒮W` and the weights are bounded in total at each site. Else `R ≍ R₀(z)` whenever
`z` occurs. Its contribution is covered by summing on `x ∈ A` the fixed charge `h(x)`." The constant
`Cj` of the fixed charge is chosen before the graph. Deterministic. -/
def TrBT2Stmt (d : ℕ) : Prop :=
  ∀ (K C₂ Ch c₀ : ℝ) (B Cl CL : ℕ), 0 < K → 0 ≤ C₂ → 0 ≤ Ch → 0 < c₀ →
    ∃ (Cj : ℕ) (C : ℝ), 0 ≤ C ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (∀ v, G.degree v ≤ d + 1) → ∀ h W : V → ℝ, (∀ x, 0 ≤ h x ∧ h x ≤ Ch) →
          (∀ x, ∑ y, greenFn G d x y * h y ≤ Ch) → (∀ x, 0 ≤ W x) →
          ∀ (P : List V) (S : Finset ℕ) (ι : Type) [Fintype ι] [DecidableEq ι]
            (R : SCPositive.PosRows ι V), RowsShift G R → (∀ i, R.sc i ∈ S) →
            (∀ k ∈ S, ∀ z, SCPositive.orgScWt R k z ≤ C₂ * SCTransport.q4Maj G d c₀ B h W
              (SCTransport.retSet G d K c₀ h W (SCTransport.setA G P) k) k z) →
            LenC2 c₀ Cl CL R →
              ∑ i, R.wt i * q7Bd G d h (R.sorg i) (R.len i) ≤
                C * (zTB2 G d K c₀ Cj h P + ∑ x, W x)

/-- **[HFIX] The fixed charge has bounded Green potential** (transport.md §4): "Indeed `Gh ≤ CGe` by
splicing. With second path length **at most** `CR₀(z)`, the splice has at most `1+CR₀(z)` possible
locations from the end and the discarded pieces summed over all lengths cost one bubble." With
`Ge ≤ C` (POS-0) this gives `Gh ≤ M`, so `Σ_A hFix` is a path cost (`pc_charge`). -/
def TrBHFixStmt (d : ℕ) : Prop :=
  ∀ (Ch c₀ : ℝ) (Cj : ℕ), 0 ≤ Ch → 0 < c₀ → ∃ M : ℝ, 0 ≤ M ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ h : V → ℝ, (∀ x, 0 ≤ h x ∧ h x ≤ Ch) →
        (∀ x, ∑ y, greenFn G d x y * h y ≤ Ch) →
          ∀ x, ∑ y, greenFn G d x y * hFix G d c₀ Cj h y ≤ M

end CritFPTAS.SCTransportB
