import CritFPTAS.SCArmsDefs
import CritFPTAS.SCForestCharge
import CritFPTAS.SCObsBasic

/-!
# SC-ARMS (obligation `scarms`): node quantities and node statements (all sorry-free)

Design report: `formalization/reports/SCARMS-design.md` §§3–4. Every node statement is a `Prop`
here (sorry-free), so that node provers and the assembly import no `sorry` (`LOCAL_WORKFLOW.md`
§4c). The node theorems (with `sorry`) are in the template `SCArmsNodes.lean`; the assembly of the
target from the nodes is proved in `SCArmsAssembly.lean`.

## Node quantities (arms.md §§1–4)

* `a1Sum` — the left side of (A1) with `α_x` taken against all non-crowded chord endpoints (W-J §3.1
  step 1: "`α_x^I ≤ α_x` computed against all non-crowded chords"), `t(u) = d^{−b dist_H(u,D)}`.
* `a2Sum` — the left side of (A2), `U = 4`.
* `bStat` — `B_0(v)` ("`a^0(v)=p^0(v)/(1−p^0(v^−))`, `B_0(v)=|a^0(v)−1/d|`. For a root `v = i` take
  `B_0(v)=|p^0(v)−b_i^0|`"), with `p^0 = pOcc` (the exterior law on `H`).
* `s3Sum` — the left side of (A3) at `M = UJ = 24`, `J = 6`, `ξ = 0`, over the active trees.
* `w4` — `w_v = d^{−2r(v)} min{(1+r(v))^{4U}, d^{4b dist_H(v,D)}}` on the active trees ((A4) at
  `M = 4U = 16`), and `s4Sum` — `Σ_v w_v Δ(v)⁴` with `Δ(v) = |π[σ_v|σ_D] − π σ_v|` (`condOcc`,
  `pOcc` of SC-OBS): exactly the integrand of `SCObs.obsMoment`.
* `eRepSum` — `Σ_v d^{−2r(v)}(1+r(v))^{4U} e(v)` (the first-repeat term of (A4), repair R-A4).
* `descSq` — the left side of (A5).

## Node statements

`A1Stmt`, `A2Stmt` (geometric, deterministic from the forest bounds); `A3Stmt` (charged, static
errors); `A4GStmt` (`‖G^H w‖_∞ ≤ C₀`, deterministic); `A4EStmt` (charged, first-repeat term);
`A4L0Stmt` (the `L⁰` term, deterministic from the forest bounds); `PinJStmt` (the posterior is the
hard-core law on `J`); `A5Stmt` (squared products, deterministic); `A6Stmt` (the algebra of (A6));
`A7Stmt` (the pointwise assembly of §4: `s9Lhs ≤ C (M + s3Sum + s4Sum + #(X∖Y))`).
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CritFPTAS
namespace SCArms

open Finset Walks SimpleGraph SCGreen SCForest SCObs SCClock

section graph

variable {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) (X : Finset V)

/-- **The left side of (A1)** (arms.md:12–14):
`Σ_{x∈W} d^{−2r(x)}[exp(Aα_x + κΣ_{u⪯x} t(u)) − 1]`, `t(u) = d^{−b dist_H(u,D)} = e^{−(b log d) dist}`,
`D = crowdSet L`, with `α_x` against all non-crowded chord endpoints (an upper bound of the `α_x` of
(S9) for every observation, W-J §3.1 step 1). -/
def a1Sum (d : ℕ) (par : V → Option V) (L : ℕ) (A b δ κ : ℝ) : ℝ :=
  ∑ xy ∈ chordPairs H X par, ((d : ℝ)⁻¹) ^ (2 * depth H X xy.1) *
    (Real.exp (A * alphaArm H X par δ (ncEnds H X par L) xy.1 xy.2 +
        κ * ∑ v ∈ armSet H X par xy.1, expDistWt H (b * Real.log d) v (crowdSet H X par L)) - 1)

/-- **The left side of (A2)** (arms.md:22–24): `Σ_{x∈W} d^{−2r(x)}(1+r(x))^{1−U}`, `U = 4`. -/
def a2Sum (d : ℕ) (par : V → Option V) : ℝ :=
  ∑ xy ∈ chordPairs H X par,
    ((d : ℝ)⁻¹) ^ (2 * depth H X xy.1) * ((1 + (depth H X xy.1 : ℝ)) ^ (armsU - 1))⁻¹

open Classical in
/-- **The weight `w_v` of (A4)** (arms.md:58–60) at `M = 4U = 16`, on the active trees (rooted `v` with
root in `Y'`; zero elsewhere): `d^{−2r(v)} min{(1+r(v))^{16}, d^{4b dist_H(v,D)}}`, the minimum being the
first term when `D` is unreachable. -/
def w4 (d : ℕ) (par : V → Option V) (D Y' : Finset V) (b : ℝ) (v : V) : ℝ :=
  if Rooted H X v ∧ treeRoot H X par v ∈ Y' then
    ((d : ℝ)⁻¹) ^ (2 * depth H X v) *
      (if setEDist H v D = ⊤ then (1 + (depth H X v : ℝ)) ^ (4 * armsU)
        else min ((1 + (depth H X v : ℝ)) ^ (4 * armsU))
          ((d : ℝ) ^ (4 * b * ((setEDist H v D).toNat : ℝ))))
  else 0

/-- **The left side of (A5)** at `v` and offset `s` (arms.md:94–99):
`Σ_{x ⪰ v, r(x) = r(v)+s} (∏_{e' on [v,x]} k(e'))²` with occupancies `p` (a broken product is zero
because `p = 0` off `J`). -/
def descSq (par : V → Option V) (p : V → ℝ) (v : V) (s : ℕ) : ℝ :=
  haveI := Classical.decPred (fun x => depth H X x = depth H X v + s ∧ armAt H X par x s = v)
  ∑ x ∈ univ.filter (fun x => depth H X x = depth H X v + s ∧ armAt H X par x s = v),
    (∏ k ∈ range s, kEdge p (armAt H X par x k) (armAt H X par x (k + 1))) ^ 2

end graph

section hc

variable {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
  (X : Finset V)

/-- **`B_0(v)`** (arms.md:30–35): `|a^0(v) − 1/d|` with `a^0(v) = p^0(v)/(1−p^0(v^−))` for nonroots,
`|p^0(i) − b_i^0|` at roots; `p^0 = π σ_v` under the exterior law on `H` at the labels. -/
def bStat (d : ℕ) (par : V → Option V) (u : V → ℝ) (v : V) : ℝ :=
  if v ∈ X then |pOcc H (extAct d X u) v - bRef d (u v)|
  else |pOcc H (extAct d X u) v / (1 - pOcc H (extAct d X u) (parentOf par v)) - 1 / d|

open Classical in
/-- **The left side of (A3)** (arms.md:36–38) at `M = UJ = 24`, `J = 6`, `ξ = 0`, over the active
trees: `Σ_{v rooted, i(v) ∈ Y'} d^{−2r(v)}(1+r(v))^{24} B_0(v)^6`. -/
def s3Sum (d : ℕ) (par : V → Option V) (u : V → ℝ) (Y' : Finset V) : ℝ :=
  ∑ v ∈ univ.filter (fun v => Rooted H X v ∧ treeRoot H X par v ∈ Y'),
    ((d : ℝ)⁻¹) ^ (2 * depth H X v) * (1 + (depth H X v : ℝ)) ^ (armsU * armsJ) *
      bStat H X d par u v ^ armsJ

/-- **The posterior term of (A4)** (arms.md:56–62, with `Δ` in place of `B_1`, "It suffices to prove
this with `Δ(v)`"): `Σ_v w_v |π[σ_v|σ_D](I) − π σ_v|⁴`, exactly the integrand of
`SCObs.obsMoment H act D (w4 …)`. -/
def s4Sum (d : ℕ) (par : V → Option V) (u : V → ℝ) (D Y' : Finset V) (b : ℝ) (I : Finset V) : ℝ :=
  ∑ i, w4 H X d par D Y' b i *
    |condOcc H (extAct d X u) D i I - pOcc H (extAct d X u) i| ^ 4

open Classical in
/-- **The first-repeat term of (A4)** (arms.md:64, repair R-A4): `Σ_{v rooted} d^{−2r(v)}(1+r(v))^{16}
e(v)`, `e = SCObs.eRep` in `H`. -/
def eRepSum (d : ℕ) : ℝ :=
  ∑ v ∈ univ.filter (fun v => Rooted H X v),
    ((d : ℝ)⁻¹) ^ (2 * depth H X v) * (1 + (depth H X v : ℝ)) ^ (4 * armsU) * eRep H d v

end hc

/-! ## Node statements -/

/-- **[A1]** (arms.md (A1), deterministic): for `A, b, δ > 0` there are `κ > 0` and `L₀` such that for
`L ≥ L₀`, in every graph of maximum degree `d+1` with a breadth-first forest, the forest bound
`W_h ≤ h M` (all `h ≥ 1`) gives `a1Sum ≤ C M`. -/
def A1Stmt (d : ℕ) : Prop :=
  ∀ A b δ : ℝ, 0 < A → 0 < b → 0 < δ → ∃ κ : ℝ, 0 < κ ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
        (X : Finset V) (par : V → Option V),
        (∀ v, H.degree v ≤ d + 1) → IsBFSForest H X par → ∀ M : ℝ,
        (∀ h : ℕ, 1 ≤ h → crowdW H X d par h ≤ h * M) →
          a1Sum H X d par L A b δ κ ≤ C * M

/-- **[A2]** (arms.md (A2), deterministic): the low-chord bound `lowW h ≤ (h+1) M` (forest v2 bundle,
"all chords of depth at most `h+2` cost at most `C(h+3)Z`") gives `a2Sum ≤ C M`. -/
def A2Stmt (d : ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (H : SimpleGraph V) (X : Finset V)
      (par : V → Option V), IsBFSForest H X par → ∀ M : ℝ,
      (∀ h : ℕ, 1 ≤ h → lowW H X d par h ≤ ((h : ℝ) + 1) * M) →
        a2Sum H X d par ≤ C * M

/-- **[A3]** (arms.md (A3), charged; repair: (P7)-type comparison = TC, `critSSMGen_tc_full`): one
charge `Z` per problem and horizon bounds the static errors at every bare-live prefix, uniformly in
the forest, `Y' ⊆ Y` and the admissible labels: `s3Sum ≤ C (Z + #(X∖Y))`. -/
def A3Stmt (d : ℕ) : Prop :=
  ∀ a : ℝ, 0 < a → ∃ c C₁ C : ℝ, 0 < c ∧ 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (n : ℕ), P.S.card ≤ n →
      ∀ N : ℕ, ∃ Z : Word d N → ℝ, IsCharge d N n c C₁ Z ∧
        ∀ (w : Word d N) (t : ℕ) (ht : t ≤ N), P.bareLiveP t (wpre w t ht) →
          let l := barePath P (wpre w t ht)
          ∀ par : V → Option V, IsBFSForest (exH P l) (exX P l) par →
          ∀ Y' Y : Finset V, Y' ⊆ Y → Y ⊆ exX P l →
          ∀ u : V → ℝ, LabelsAdm a (exX P l) Y' Y u →
            s3Sum (exH P l) (exX P l) d par u Y' ≤ C * (Z w + ((exX P l \ Y).card : ℝ))

/-- **[A4-G]** (arms.md:63–64, deterministic): `‖G^H w‖_∞ ≤ C₀` for the weight of (A4), at every
path `l` of the problem (not only bare-live prefixes), every forest, every `D`, `Y'` and `b`
("`w_v ≤ C Σ_a θ^a (G^H_a 1_X)(v)` … `G^H 1_X ≤ C` by counting a first attempt to return to the pivot
set immediately after each root visit … Hence `‖G^H w‖_∞ ≤ C` by the splice bound"). -/
def A4GStmt (d : ℕ) : Prop :=
  ∃ C₀ : ℝ, ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (l : List V)
    (par : V → Option V), IsBFSForest (exH P l) (exX P l) par →
    ∀ (D Y' : Finset V) (b : ℝ) (x : V),
      ∑ y, greenFn (exH P l) d x y * w4 (exH P l) (exX P l) d par D Y' b y ≤ C₀

/-- **[A4-E]** (arms.md:64 with repair R-A4: "the discounted first-repeat forecast argument", W-J
§3.2): one charge bounds `Σ_v d^{−2r(v)}(1+r(v))^{16} e(v)` at every bare-live prefix. -/
def A4EStmt (d : ℕ) : Prop :=
  ∃ c C₁ C : ℝ, 0 < c ∧ 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (n : ℕ), P.S.card ≤ n →
      ∀ N : ℕ, ∃ Z : Word d N → ℝ, IsCharge d N n c C₁ Z ∧
        ∀ (w : Word d N) (t : ℕ) (ht : t ≤ N), P.bareLiveP t (wpre w t ht) →
          let l := barePath P (wpre w t ht)
          eRepSum (exH P l) (exX P l) d ≤ C * Z w

/-- **[A4-L]** (arms.md:66–89, deterministic): for `0 < 2b < η` and every spacing `L`, the forest bound
`W_h ≤ h M` gives `Σ_v w_v (L_v^0)^{1+η} ≤ C M` (`L^0 = SCObs.L0`, the canonical first-visit form). -/
def A4LStmt (d : ℕ) : Prop :=
  ∀ η b : ℝ, 0 < b → 2 * b < η → ∀ L : ℕ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
      (X : Finset V) (par : V → Option V),
      (∀ v, H.degree v ≤ d + 1) → IsBFSForest H X par → ∀ M : ℝ,
      (∀ h : ℕ, 1 ≤ h → crowdW H X d par h ≤ h * M) → ∀ Y' : Finset V,
        ∑ v, w4 H X d par (crowdSet H X par L) Y' b v * L0 H d (crowdSet H X par L) v ^ (1 + η) ≤
          C * M

/-- **[PIN-J]** (sparse.md:15, "Observed or forced spins have their fixed values"; arms.md:3
"`p(v)=π[σ_v∣ω]` including fixed spins"): at a configuration `I` of positive weight, the conditional
occupancy given `σ_D` at a vertex of `J` is the hard-core occupancy on `J`. -/
def PinJStmt : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (act : V → ℝ), (∀ v, 0 ≤ act v) → ∀ (D I : Finset V), I ∈ indepSets H univ →
    0 < ∏ v ∈ I, act v → ∀ v ∈ jSet H act D I,
      condOcc H act D v I = hcOcc H act (jSet H act D I) v

/-- **[A5]** (arms.md (A5), deterministic; repair R-A5: computation-tree agreement and the angles §4
modulus, `critSSMGen_agree`): there are `c > 0` and `L₀` such that for `L ≥ L₀`, for every graph of
maximum degree `d+1`, breadth-first forest, admissible labels and observation `ω ⊆ D`, every `v` on an
active ordinary arm and every `s`, `descSq ≤ C e^{−cs}` with the occupancies of `J`. -/
def A5Stmt (d : ℕ) : Prop :=
  ∀ a : ℝ, 0 < a → ∃ c : ℝ, 0 < c ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
      (X : Finset V) (par : V → Option V),
      (∀ v, H.degree v ≤ d + 1) → IsBFSForest H X par →
      ∀ Y' Y : Finset V, Y' ⊆ Y → Y ⊆ X → ∀ u : V → ℝ, LabelsAdm a X Y' Y u →
      ∀ ω : Finset V, ω ⊆ crowdSet H X par L →
      ∀ v : V, Rooted H X v → treeRoot H X par v ∈ Y' → ∀ s : ℕ,
        descSq H X par (hcOcc H (extAct d X u) (jSet H (extAct d X u) (crowdSet H X par L) ω)) v s ≤
          C * Real.exp (-c * s)

/-- **[A6]** (arms.md (A6), the algebra; indices `k = 0` at `x`, `k = r` at the root, `p (k+1)` the
parent of `p k`): (i) the exact product identity
`∏ k(·) = √(V(p_r)/V(p_0)) ∏ p_k/(1−p_{k+1})`; (ii) `|a − 1/d| ≤ |a^0 − 1/d| + C(|Δ| + |Δ^−|)` for
occupancies in `[0, P̄]`, `P̄ < 1`; (iii) `|p_0 − p_zero| ≤ d^{−r}|p_r − p_zero| + Σ_k d^{−k}|a_k − 1/d|`. -/
def A6Stmt (d : ℕ) : Prop :=
  (∀ (r : ℕ) (p : ℕ → ℝ), (∀ k ≤ r, 0 < p k ∧ p k < 1) →
    ∏ k ∈ range r, Real.sqrt (p k * p (k + 1) / ((1 - p k) * (1 - p (k + 1)))) =
      Real.sqrt (varB (p r) / varB (p 0)) * ∏ k ∈ range r, p k / (1 - p (k + 1))) ∧
  (∀ Pb : ℝ, Pb < 1 → ∃ C : ℝ, 0 ≤ C ∧ ∀ x y x0 y0 : ℝ, 0 ≤ x → x ≤ Pb → 0 ≤ y → y ≤ Pb →
    0 ≤ x0 → x0 ≤ Pb → 0 ≤ y0 → y0 ≤ Pb →
      |x / (1 - y) - 1 / d| ≤ |x0 / (1 - y0) - 1 / d| + C * (|x - x0| + |y - y0|)) ∧
  (∀ (r : ℕ) (p : ℕ → ℝ), (∀ k ≤ r, 0 ≤ p k ∧ p k < 1) →
    |p 0 - pZero d| ≤ ((d : ℝ)⁻¹) ^ r * |p r - pZero d| +
      ∑ k ∈ range r, ((d : ℝ)⁻¹) ^ k * |p k / (1 - p (k + 1)) - 1 / d|)

/-- **[A7]** (arms.md §4 after (A6): the test (A7), the first-violation split and the prefix
multipliers; deterministic, pointwise in the configuration): for `a, A, δ, b > 0` there is `L₀` such
that for `L ≥ L₀`, in every graph of maximum degree `d+1` with a breadth-first forest, the forest
bounds `W_h ≤ hM`, `lowW h ≤ (h+1)M` give, at every configuration `I` of positive weight,
`s9Lhs(I) ≤ C (M + s3Sum + s4Sum(I) + #(X∖Y))`. -/
def A7Stmt (d : ℕ) : Prop :=
  ∀ a A δ b : ℝ, 0 < a → 0 < A → 0 < δ → 0 < b → ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
        (X : Finset V) (par : V → Option V),
        (∀ v, H.degree v ≤ d + 1) → IsBFSForest H X par → ∀ M : ℝ,
        (∀ h : ℕ, 1 ≤ h → crowdW H X d par h ≤ h * M) →
        (∀ h : ℕ, 1 ≤ h → lowW H X d par h ≤ ((h : ℝ) + 1) * M) →
        ∀ Y' Y : Finset V, Y' ⊆ Y → Y ⊆ X → ∀ u : V → ℝ, LabelsAdm a X Y' Y u →
        ∀ I ∈ indepSets H univ, 0 < ∏ v ∈ I, extAct d X u v →
          s9Lhs H X d par u Y' Y (crowdSet H X par L) A δ I ≤
            C * (M + s3Sum H X d par u Y' + s4Sum H X d par u (crowdSet H X par L) Y' b I +
              ((X \ Y).card : ℝ))

end SCArms
end CritFPTAS
