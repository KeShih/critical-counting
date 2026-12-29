import CritFPTAS.SCClockAPI
import CritFPTAS.SCGreenDefs
import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# SC-OBS (obligation `scobs`): definitions (all sorry-free)

Design report: `formalization/reports/SCOBS-design.md`. Source: `proof/observations.md` (labels
(O1)–(O4)); consumer `proof/arms.md` (A4). Analyses: `reports/simplify/spincore/G4-*.md` §4.4
(R-11 trim: the partial-observation clause and the ambient `‖G^𝒢 e^𝒢‖` claim are dropped),
`reports/SCCLOCK-design.md` §§4.2, 9.6 (discrete transfer of observations §3).

Every object here is a fixed Lean definition; nothing is hidden. The only predicate used as a
hypothesis by later nodes is `O4Bounds` (the four bounds of (O4), discharged by the node `obs_O4`).

## Graph quantities (observations.md, preamble and §1)

`H` is a finite simple graph, `d` the branching (`Δ = d + 1`), weights `d^{-length}` on simple paths
(`Walks.greenFn`, `Walks.pl`, `Walks.wd`, `SCGreen.greenLe`).

* `eRep H d v = e(v)`: "Let `e(v)` sum `d^{-m-a}` over nonbacktracking walks from `v` whose first
  repeat occurs at step `m`, repeating the vertex at step `a`." A first-repeat walk
  `v_0 … v_m` is a simple path `l = [v_0, …, v_{m-1}]` (`Walks.pfrom`) followed by one step to
  `v_a`, `a ≤ m - 3` (nonbacktracking excludes `a = m - 2`; `a = m - 1` is a loop).
* `IsFirstVis H D v x`, `L0 H d D v = L_v^0`: "For each vertex `v` choose its own breadth-first
  tree, let `B_v` consist of the first visits to `D` along its branches, and put
  `L_v^0 = Σ_{x∈B_v} d^{-2 dist_H(v,x)}`. If `v ∈ D` use just `v`." Here `B_v` is the canonical
  superset of every tree's first visits: `x ∈ D` reached by **some** shortest path whose other
  vertices avoid `D` (judgment call J2 of the report: this makes `L^0` larger, so (O1) is weaker
  than the source for every tree choice, and the consumer's bound (arms (A4)) still applies).
* `dVis D l`, `Mk`, `Nk`, `Kobs`, `Jobs`: "`M_k(z)` the total nominal weight of simple paths from `v`
  to `z ∈ D` with the number of visits to `D`, including endpoints, in `[k,2k)`, dyadic `k ≥ 1`.
  `N_k(f) = (k^{-1} Σ_{z∈D} |f(z)|^{1+b})^{1/(1+b)}`, `K_v = Σ_k N_k(M_k)^{1+1/b}`,
  `J_v = sup_{z∈D} G(v,z)^{1+1/b}` with zero for an empty supremum." Dyadic `k = 2^j` with
  `j ≤ |V|` (all larger scales vanish: a path has at most `|V|` vertices).
* `remW`, `remLe`: "Write `R(z)` for the remaining path weight, and `R_{≤m}(z)` for its restriction
  to lengths at most `m`" — all simple paths minus one selected shortest path (every shortest path
  has weight `d^{-dist}`).
* `selPath`, `MkSel`, `MkRem`, `KSel`, `KRem`: the split of `M_k` into the selected route
  ("At each reachable site select the route") and the remaining paths, used in the proof of (O2).

## Hard-core quantities (observations.md, preamble and §2)

* `pOcc H lam i = p_i = π σ_i`, `condOcc H lam D i I = π[σ_i | σ_D]` at the configuration `I`
  (literal ratio of hard-core sums over configurations agreeing with `I` on `D`),
  `obsMoment H lam D w c = E_π exp(c Σ_i w_i |π[σ_i|σ_D] − p_i|^4)` (left side of (O1)).
* `actObs lam D t h`: "the activities are multiplied by `exp(−t 1_D)`. We may additionally multiply
  by `e^{h_i}`" (the tilted posterior activities on the available graph).
* `inflObs H b T z i = u_i^z`: "the change of the tilted spin mean at `i` on observing an occupation
  at `z`. Set all such changes to zero if the observation is impossible or already made."
* `qObs`: "Take `q_i` to be the square of the sum of the square roots of the right sides"
  (the scale-`k` right sides `C k N_k(M_k)^{1+1/b} e^{−ck min(t,1)−ct}`; the diagonal `Ce^{−t}` is
  "covered by scale one at `i ∈ D`").
* `O4Bounds`: the four bounds of (O4) at every available set `T`, time `t ≥ 0` and tilt in the box.

## The observation process (observations.md §3), discrete form

* `clockOf H lam D ε`: the CLOCK-DISCRETE experiment (`SCClock.ClockData`) with `S = V`, observed
  set `B = D`: "Run independent rate-one exponential clocks only at occupied sites in `D`,
  observing a site at its first ring", with Bernoulli-`ε` thinning per step (exact at the grid
  times `t_k = −k log(1−ε)`, `SCClock.actK_eq_exp`).
* `recMoment`: the record expectation of `exp(c Σ_i w_i |E_K σ_i − p_i|^4)` after `K` steps.
* Static realization (judgment call J1): `availU`, `actU`, `pmU`, `obsF`: the joint law of
  `(σ, A)` with each occupied `D`-site independently announced with probability `1 − u`
  (`u = (1−ε)^K = e^{−t}`), and the posterior means. `obsF … 0 = obsMoment` ("In the limit the
  information determines `σ_D`").
* `penB`, `phiO`, `phiStarO`, `suppW`, `inBox`, `tiltMom`, `LO`, `VO`: "`B_i(t)=A∫_t^∞ q_i`,
  `φ_i(x,t)=θw_i(x⁴/4+B_i(t)x²/2)`, `φ_i^*` the Fenchel conjugate in `x`, `L_t(h)=exp(−Σφ_i^*(h_i,t))
  E_t e^{⟨h,X⟩}`, `V_t=max_{|h_i|≤h_0w_i} L_t(h)`" with the discrete penalty
  `B_i(k) = A Σ_{k≤j<K} ε q_i(t_j)` (SCCLOCK-design §9.6 note (a): the penalty gain telescopes
  exactly) and coordinates restricted to `w_i > 0` ("Restrict the coordinates to positive `w_i`").
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CritFPTAS.SCObs

open Finset SimpleGraph Walks SCGreen SCClock

/-! ## Graph quantities -/

section paths

variable {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj] (d : ℕ)

/-- `e(v)` (observations.md, preamble): "sum `d^{-m-a}` over nonbacktracking walks from `v` whose
first repeat occurs at step `m`, repeating the vertex at step `a`." The walk is the simple path
`l = [v_0, …, v_{m-1}]` (`m = l.length`) followed by the step `v_{m-1} → v_a`, `a < m - 2`. -/
def eRep (v : V) : ℝ :=
  ∑ l ∈ pfrom H v, ∑ a ∈ range (l.length - 2),
    if H.Adj (l.getLast?.getD v) (l.getD a v) then ((d : ℝ)⁻¹) ^ (l.length + a) else 0

/-- `x ∈ B_v` (canonical form): `x ∈ D` and some shortest path from `v` to `x` meets `D` only at
`x` ("the first visits to `D` along its branches" of a breadth-first tree). -/
def IsFirstVis (D : Finset V) (v x : V) : Prop :=
  x ∈ D ∧ ∃ l ∈ pl H v x, l.length = H.dist v x + 1 ∧ ∀ y ∈ l, y ∈ D → y = x

open Classical in
/-- `L_v^0 = Σ_{x ∈ B_v} d^{-2 dist_H(v,x)}`; "If `v ∈ D` use just `v`" (value `1`). -/
def L0 (D : Finset V) (v : V) : ℝ :=
  if v ∈ D then 1 else
    ∑ x ∈ D.filter (fun x => IsFirstVis H D v x), ((d : ℝ)⁻¹) ^ (2 * H.dist v x)

/-- The number of visits of a path (vertex list) to `D`, endpoints included. -/
def dVis (D : Finset V) (l : List V) : ℕ := (l.filter (· ∈ D)).length

/-- `M_k(z)`: the nominal weight of simple paths from `v` to `z ∈ D` whose number of visits to `D`
lies in `[k, 2k)` (zero for `z ∉ D`). -/
def Mk (D : Finset V) (v : V) (k : ℕ) (z : V) : ℝ :=
  if z ∈ D then
    ∑ l ∈ (pl H v z).filter (fun l => k ≤ dVis D l ∧ dVis D l < 2 * k), wd d l
  else 0

/-- `N_k(f) = (k^{-1} Σ_{z∈D} |f(z)|^{1+b})^{1/(1+b)}`. -/
def Nk (D : Finset V) (b : ℝ) (k : ℕ) (f : V → ℝ) : ℝ :=
  ((k : ℝ)⁻¹ * ∑ z ∈ D, |f z| ^ (1 + b)) ^ (1 / (1 + b))

/-- `K_v = Σ_{k dyadic} N_k(M_k)^{1+1/b}` (scales `k = 2^j`, `j ≤ |V|`). -/
def Kobs (D : Finset V) (b : ℝ) (v : V) : ℝ :=
  ∑ j ∈ range (Fintype.card V + 1), Nk D b (2 ^ j) (Mk H d D v (2 ^ j)) ^ (1 + 1 / b)

/-- `J_v = sup_{z∈D} G(v,z)^{1+1/b}`, zero for an empty supremum. -/
def Jobs (D : Finset V) (b : ℝ) (v : V) : ℝ :=
  if h : D.Nonempty then D.sup' h (fun z => greenFn H d v z ^ (1 + 1 / b)) else 0

open Classical in
/-- `R(z)`: the weight of all simple paths from `v` to `z` except one selected shortest path
(weight `d^{-dist(v,z)}`, present iff `z` is reachable). -/
def remW (v z : V) : ℝ :=
  greenFn H d v z - if H.Reachable v z then ((d : ℝ)⁻¹) ^ H.dist v z else 0

open Classical in
/-- `R_{≤m}(z)`: the same with all paths restricted to lengths at most `m`. -/
def remLe (m : ℕ) (v z : V) : ℝ :=
  greenLe H d m v z -
    if H.Reachable v z ∧ H.dist v z ≤ m then ((d : ℝ)⁻¹) ^ H.dist v z else 0

open Classical in
/-- The selected route to `z`: a shortest simple path from `v` to `z` (`[]` if `z` is not
reachable). "At each reachable site select the route." -/
def selPath (v z : V) : List V :=
  if h : ∃ l ∈ pl H v z, l.length = H.dist v z + 1 then Classical.choose h else []

/-- The selected-route part of `M_k(z)`. -/
def MkSel (D : Finset V) (v : V) (k : ℕ) (z : V) : ℝ :=
  if z ∈ D ∧ selPath H v z ∈ pl H v z ∧ k ≤ dVis D (selPath H v z) ∧
      dVis D (selPath H v z) < 2 * k then wd d (selPath H v z) else 0

/-- The remaining-path part of `M_k(z)` (all simple paths except the selected route). -/
def MkRem (D : Finset V) (v : V) (k : ℕ) (z : V) : ℝ :=
  if z ∈ D then
    ∑ l ∈ (pl H v z).filter (fun l => l ≠ selPath H v z ∧ k ≤ dVis D l ∧ dVis D l < 2 * k),
      wd d l
  else 0

/-- `K_v` of the selected routes. -/
def KSel (D : Finset V) (b : ℝ) (v : V) : ℝ :=
  ∑ j ∈ range (Fintype.card V + 1), Nk D b (2 ^ j) (MkSel H d D v (2 ^ j)) ^ (1 + 1 / b)

/-- `K_v` of the remaining paths. -/
def KRem (D : Finset V) (b : ℝ) (v : V) : ℝ :=
  ∑ j ∈ range (Fintype.card V + 1), Nk D b (2 ^ j) (MkRem H d D v (2 ^ j)) ^ (1 + 1 / b)

end paths

/-! ## Hard-core quantities -/

section hc

variable {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]

/-- `p_i = π σ_i` (hard-core law on `H` at activities `lam`). -/
def pOcc (lam : V → ℝ) (i : V) : ℝ := hcOcc H lam univ i

/-- `π[σ_i | σ_D]` evaluated at the configuration `I`: the hard-core probability that `i` is
occupied among the configurations `J` that agree with `I` on `D`. -/
def condOcc (lam : V → ℝ) (D : Finset V) (i : V) (I : Finset V) : ℝ :=
  (∑ J ∈ (indepSets H univ).filter (fun J => J ∩ D = I ∩ D), (∏ v ∈ J, lam v) * occ i J) /
    ∑ J ∈ (indepSets H univ).filter (fun J => J ∩ D = I ∩ D), ∏ v ∈ J, lam v

/-- The left side of (O1): `E_π exp(c Σ_i w_i |π[σ_i|σ_D] − p_i|^4)`. -/
def obsMoment (lam : V → ℝ) (D : Finset V) (w : V → ℝ) (c : ℝ) : ℝ :=
  hcE H lam univ (fun I => Real.exp (c * ∑ i, w i * |condOcc H lam D i I - pOcc H lam i| ^ 4))

/-- Tilted posterior activities `λ_v e^{-t 1_D(v)} e^{h_v}` (observations.md §2). -/
def actObs (lam : V → ℝ) (D : Finset V) (t : ℝ) (h : V → ℝ) (v : V) : ℝ :=
  lam v * Real.exp (h v - if v ∈ D then t else 0)

/-- `u_i^z`: the change of the spin mean at `i` (hard-core law on `H[T]` at activities `b`) on
observing an occupation at `z`; zero if `z` is not available (`z ∉ T`). -/
def inflObs (b : V → ℝ) (T : Finset V) (z i : V) : ℝ :=
  if z ∈ T then (if i = z then 1 else hcOcc H b (delN H T z) i) - hcOcc H b T i else 0

/-- The deterministic function `q_i(t)` of (O4) with constants `C, c`:
`(Σ_{k dyadic} √(C k N_k(M_k)^{1+1/b} e^{−c k min(t,1) − c t}))²`. -/
def qObs (d : ℕ) (D : Finset V) (b C c : ℝ) (i : V) (t : ℝ) : ℝ :=
  (∑ j ∈ range (Fintype.card V + 1),
    Real.sqrt (C * 2 ^ j * Nk D b (2 ^ j) (Mk H d D i (2 ^ j)) ^ (1 + 1 / b) *
      Real.exp (-(c * 2 ^ j * min t 1 + c * t)))) ^ 2

/-- The tilt box `|h_i| ≤ h₀ w_i` (forces `h_i = 0` where `w_i = 0`). -/
def inBox (h₀ : ℝ) (w h : V → ℝ) : Prop := ∀ i, |h i| ≤ h₀ * w i

/-- **The four bounds of (O4)** (observations.md §2), at every available set `T`, time `t ≥ 0`
and tilt `h` in the box, for the hard-core law on `H[T]` at the tilted activities
`actObs lam D t h`:
1. `sup_{z∈D} Σ_i w_i |u_i^z| ≤ C₁`;
2. `‖diag(√w) C_{t,h} diag(√w)‖_op ≤ C₁` (quadratic-form form; `C_{t,h}` is positive semidefinite);
3. `|u_i^z|² ≤ C₁ J_i` for `z ∈ D`;
4. `Σ_{z∈D} p_z |u_i^z|² ≤ q_i(t)`. -/
def O4Bounds (lam : V → ℝ) (D : Finset V) (w : V → ℝ) (h₀ C₁ : ℝ) (J : V → ℝ)
    (q : V → ℝ → ℝ) : Prop :=
  ∀ (T : Finset V) (t : ℝ) (h : V → ℝ), 0 ≤ t → inBox h₀ w h →
    (∀ z ∈ D, ∑ i, w i * |inflObs H (actObs lam D t h) T z i| ≤ C₁) ∧
    (∀ x : V → ℝ, ∑ i, ∑ j, (Real.sqrt (w i) * x i) * (Real.sqrt (w j) * x j) *
        hcCov H (actObs lam D t h) T (occ i) (occ j) ≤ C₁ * ∑ i, x i ^ 2) ∧
    (∀ z ∈ D, ∀ i, inflObs H (actObs lam D t h) T z i ^ 2 ≤ C₁ * J i) ∧
    (∀ i, ∑ z ∈ D, hcOcc H (actObs lam D t h) T z * inflObs H (actObs lam D t h) T z i ^ 2 ≤
      q i t)

end hc

/-! ## The observation process -/

section process

variable {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]

/-- The discrete observation experiment: `S = V`, observed (clocked) set `B = D`, activities `lam`,
announcement probability `ε` per step. -/
def clockOf (lam : V → ℝ) (D : Finset V) (ε : ℝ) : ClockData V where
  G := H
  decAdj := inferInstance
  S := univ
  B := D
  a := lam
  ε := ε

/-- `E[exp(c Σ_i w_i |E_K σ_i − p_i|^4)]` over the records of the first `K` steps. -/
def recMoment (lam : V → ℝ) (D : Finset V) (w : V → ℝ) (c ε : ℝ) (K : ℕ) : ℝ :=
  ∑ r ∈ (clockOf H lam D ε).recs K, (clockOf H lam D ε).recordProb r *
    Real.exp (c * ∑ i, w i * |(clockOf H lam D ε).postMean (annSet r) K i - pOcc H lam i| ^ 4)

/-- The available set `V − N[A]`. -/
def availU (A : Finset V) : Finset V := univ.filter (fun u => u ∉ A ∧ ∀ a ∈ A, ¬ H.Adj a u)

/-- Activities with the observed set discounted by `u`: `lam u` on `D`, `lam` elsewhere. -/
def actU (lam : V → ℝ) (D : Finset V) (u : ℝ) (v : V) : ℝ := if v ∈ D then lam v * u else lam v

/-- The posterior mean of `σ_i` given the announced set `A` at discount `u`: `A` occupied, the rest
hard-core on `V − N[A]` at activities `actU lam D u`. -/
def pmU (lam : V → ℝ) (D : Finset V) (u : ℝ) (A : Finset V) (i : V) : ℝ :=
  if i ∈ A then 1 else hcOcc H (actU lam D u) (availU H A) i

/-- **Static realization** of the observation process at discount `u` (`u = e^{-t}`): `σ ~ π`, each
occupied site of `D` independently announced with probability `1 − u`; the expectation of
`exp(c Σ_i w_i |E[σ_i | announcements] − p_i|^4)`. -/
def obsF (lam : V → ℝ) (D : Finset V) (w : V → ℝ) (c u : ℝ) : ℝ :=
  hcE H lam univ (fun I => ∑ A ∈ (I ∩ D).powerset,
    (1 - u) ^ A.card * u ^ ((I ∩ D) \ A).card *
      Real.exp (c * ∑ i, w i * |pmU H lam D u A i - pOcc H lam i| ^ 4))

end process

/-! ## The optimized likelihood ratio (discrete form) -/

section lr

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The discrete penalty `B_i(k) = A Σ_{k ≤ j < K} ε q_i(t_j)` at horizon `K`. -/
def penB (A ε : ℝ) (q : V → ℝ → ℝ) (K k : ℕ) (i : V) : ℝ :=
  A * ∑ j ∈ Ico k K, ε * q i (gridT ε j)

/-- `φ(x) = θ w (x⁴/4 + B x²/2)`. -/
def phiO (θ wi B x : ℝ) : ℝ := θ * wi * (x ^ 4 / 4 + B * x ^ 2 / 2)

/-- The Fenchel conjugate `φ^*(h) = sup_x (h x − φ(x))` (an optimum, as a definition). -/
def phiStarO (θ wi B h : ℝ) : ℝ := sSup (Set.range fun x : ℝ => h * x - phiO θ wi B x)

/-- The coordinates with positive weight. -/
def suppW (w : V → ℝ) : Finset V := univ.filter (fun i => 0 < w i)

/-- `E_k e^{⟨h, X⟩}` with `X_i = σ_i − p_i`, under the posterior `π_{A,k}` of the experiment `M`. -/
def tiltMom (M : ClockData V) (p h : V → ℝ) (A : Finset V) (k : ℕ) : ℝ :=
  M.postE A k (fun I => Real.exp (∑ i, h i * (occ i I - p i)))

/-- `L_k(h) = exp(−Σ_{i: w_i>0} φ_i^*(h_i, k)) E_k e^{⟨h, X⟩}` (horizon `K`, constants `θ, A`). -/
def LO (M : ClockData V) (p w : V → ℝ) (θ A : ℝ) (q : V → ℝ → ℝ) (K : ℕ) (S : Finset V)
    (k : ℕ) (h : V → ℝ) : ℝ :=
  Real.exp (-∑ i ∈ suppW w, phiStarO θ (w i) (penB A M.ε q K k i) (h i)) * tiltMom M p h S k

/-- `V_k = sup_{|h_i| ≤ h₀ w_i} L_k(h)` (an optimum, as a definition). -/
def VO (M : ClockData V) (p w : V → ℝ) (θ A h₀ : ℝ) (q : V → ℝ → ℝ) (K : ℕ) (S : Finset V)
    (k : ℕ) : ℝ :=
  sSup ((fun h => LO M p w θ A q K S k h) '' {h | inBox h₀ w h})

/-- `Q_i = Σ_{k<K} ε q_i(t_k)`, the Riemann sum of `∫ q_i` on the grid (`∫_0^∞ q_i ≤ C K_i`). -/
def Qsum (ε : ℝ) (q : V → ℝ → ℝ) (K : ℕ) (i : V) : ℝ := ∑ k ∈ range K, ε * q i (gridT ε k)

/-- The exponent of the one-step bound at step `k`: the drift bound of observations §3,
`C θ Σ_i w_i q_i(t)(B_i(t) + J_i)` integrated over one step of length `ε`, plus a remainder
`C' ε^{4/3}` (constants `θ Cs`, `C'`). -/
def stepExp (A ε θ Cs C' : ℝ) (w J : V → ℝ) (q : V → ℝ → ℝ) (K k : ℕ) : ℝ :=
  ε * θ * Cs * ∑ i, w i * q i (gridT ε k) * (penB A ε q K (k + 1) i + J i) +
    C' * ε ^ ((4 : ℝ) / 3)

end lr

end CritFPTAS.SCObs
