import CritFPTAS.SCObsDefs
import CritFPTAS.SCGenOrdPath
import CritFPTAS.SCAngTree

/-!
# SC-OBS (obligation `scobs`): definitions and statement propositions of the round-1 sub-nodes

Round-1 parallel plan, report `formalization/reports/SCOBS-design.md` §11. Sorry-free. This module
adds **no** change to any frozen v0 statement or definition: it holds the auxiliary definitions
used by the new sub-node statements and the statements themselves as closed propositions
`<Name>Stmt : Prop` (frozen template: `SCObsSubNodes.lean`, `theorem <name> : <Name>Stmt`). A node
proof file takes the sub-nodes it may assume as explicit hypotheses `(H_<name> : <Name>Stmt)`.

The two heavy v0 nodes are split (report §4.3, §4.4):
* `lr_step` (observations.md §3, discrete form) into `lr_conj` (one-dimensional conjugate facts),
  `lr_taylor` (the covariance bound of (O4) as a second-order bound on the tilted log moment),
  `lr_foc` (an interior maximizer with the first-order condition), `lr_jump` (the jump bound
  "`log(V_t^+/L_t^+(h)) ≤ ½Σ_i(φ_i(x_i+2u_i)−φ_i(x_i)−2u_ih_i)`") and `lr_means` (one-step
  perturbation of the tilted posterior and the tilted transition). `lr_V0` uses `lr_conj`,
  `lr_taylor`.
* `obs_O4` (observations.md §2) into `o4_pin` (pinning identity and the ordered-path formula for
  `u_i^z`), `o4_schur` (the covariance bound from the first bound, "symmetry and the Schur test"),
  `o4_khas` (Khas'minskii on the `d`-ary tree, "the restart argument"), `o4_inj` (descents of the
  ordered-deletion tree are simple paths), `o4_slots` (ordered paths = slot words), `o4_core`
  (the maximal and the stopped `a`-moments of the actual angular products, with the `D`-visit
  loss), and the three bounds `o4_first` (for every `z`), `o4_sq`, `o4_q`.

Reused definitions: `SCGen.opState`, `SCGen.opZ`, `SCGen.opaths`, `SCGen.opathW`,
`SCGen.IsSlotOrder` (ORDERED-PATH, sorry-free `SCGenOrdPath`), `SCAng.pathW`, `SCAng.maxW`,
`SCAng.PrefixFree` (root `SCAngTree`), `Walks.pfrom`, `Walks.wd`, `Walks.greenFn`, and the
`SCObsDefs`/`SCClock` objects.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CritFPTAS.SCObs

open Finset SimpleGraph Walks SCGreen SCClock

/-! ## Auxiliary definitions -/

section lrdefs

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The tilted posterior mean `x_i(A,k,h) = E_{k,h} X_i` of `X_i = σ_i − p_i`: the mean under the
posterior `π_{A,k}` reweighted by `e^{⟨h,X⟩}` (observations.md §3, "`x_i=𝔼_{t,h}X_i`"). -/
def tiltMean (M : ClockData V) (p h : V → ℝ) (A : Finset V) (k : ℕ) (i : V) : ℝ :=
  M.postE A k (fun I => (occ i I - p i) * Real.exp (∑ j, h j * (occ j I - p j))) /
    tiltMom M p h A k

end lrdefs

section opdefs

variable {V : Type*} [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj] {d : ℕ}

/-- The occupancy `p^{T_γ}(v_γ) = 1 − vac` at the node `γ` of the ordered-deletion tree from
`(T, u)` at activities `b` (`0` at a missing slot, where `SCGen.opZ = 1`). -/
def opOcc (b : V → ℝ) (ord : Finset V → V → List V) (T : Finset V) (u : V)
    (γ : List (Fin d)) : ℝ :=
  1 - SCGen.opZ H b ord T u γ

/-- The actual angular factor `d √(p_γ p_{γk})` of the descent step `γ → γk` (observations.md §2:
"let `W_γ` denote the product of the factors `d√(pp')` along it, where `p,p'` are parent and child
occupancies in the descent. For a failed descent set `W_γ=0`"). -/
def opW (b : V → ℝ) (ord : Finset V → V → List V) (T : Finset V) (u : V)
    (γ : List (Fin d)) (k : Fin d) : ℝ :=
  (d : ℝ) * Real.sqrt (opOcc H b ord T u γ * opOcc H b ord T u (γ ++ [k]))

variable {H}

/-- The value `g(v_γ)` of a vertex function at the node `γ` (`0` at a missing slot). -/
def opVal (g : V → ℝ) (ord : Finset V → V → List V) (T : Finset V) (u : V)
    (γ : List (Fin d)) : ℝ :=
  match SCGen.opState ord (T, u) γ with
  | some p => g p.2
  | none => 0

/-- The node `γ` is live and its vertex is `j`. -/
def opHit (ord : Finset V → V → List V) (T : Finset V) (u : V) (γ : List (Fin d)) (j : V) :
    Prop :=
  ∃ p, SCGen.opState ord (T, u) γ = some p ∧ p.2 = j

/-- The vertex sequence `[v_0 = u, v_1, …, v_n]` of the descent `γ` (`n = |γ|`; a missing prefix
contributes the default `u`, only live descents are used). -/
def opPath (ord : Finset V → V → List V) (T : Finset V) (u : V) (γ : List (Fin d)) : List V :=
  (List.range (γ.length + 1)).map
    (fun m => ((SCGen.opState ord (T, u) (γ.take m)).map Prod.snd).getD u)

open Classical in
/-- The number of parent nodes of the descent `σ` (the prefixes `σ.take m`, `m < |σ|`, the root
included, the endpoint excluded) whose vertex lies in `D` ("the loss at each preceding visit"). -/
def opDPar (D : Finset V) (ord : Finset V → V → List V) (T : Finset V) (u : V)
    (σ : List (Fin d)) : ℕ :=
  ((range σ.length).filter (fun m => ∃ p, SCGen.opState ord (T, u) (σ.take m) = some p ∧
    p.2 ∈ D)).card

end opdefs

/-! ## Sub-node statements: the optimized likelihood ratio (split of `lr_step`) -/

/-- **LR-CONJ** (report §4.4 items 2, 5, 6; observations.md §3: "On the box the conjugate at `i`
has strong convexity at least `2C/w_i` … Its derivative is the inverse of `x↦θw_i(x³+B_ix)`, whose
slope on the inverse image is at most `w_i(3θ^{1/3}h_0^{2/3}+θB_i)`"). One-dimensional facts on
`φ(x) = θw(x⁴/4 + Bx²/2)` and its conjugate `φ^* = phiStarO`: (1) `φ'` is onto; (2) Fenchel–Young;
(3) equality at `h = φ'(y)`; (4) `(φ^*)' = (φ')^{-1}`; (5) strong convexity on the box
`|h| ≤ h₀w` with modulus `1/(w(3θ^{1/3}h₀^{2/3}+θB))`; (6) the quartic expansion
(`φ(x+2a) − φ(x) − 2aφ'(x) = θw(6x²a² + 8xa³ + 4a⁴ + 2Ba²)`). -/
def LrConjStmt : Prop :=
  ∀ θ wi B : ℝ, 0 < θ → 0 < wi → 0 ≤ B →
    (∀ h : ℝ, ∃ y : ℝ, θ * wi * (y ^ 3 + B * y) = h) ∧
    (∀ h x : ℝ, h * x - phiO θ wi B x ≤ phiStarO θ wi B h) ∧
    (∀ y : ℝ, phiStarO θ wi B (θ * wi * (y ^ 3 + B * y)) =
        y * (θ * wi * (y ^ 3 + B * y)) - phiO θ wi B y) ∧
    (∀ y : ℝ, HasDerivAt (phiStarO θ wi B) y (θ * wi * (y ^ 3 + B * y))) ∧
    (∀ h₀ : ℝ, 0 < h₀ → ∀ h h' y : ℝ, |h| ≤ h₀ * wi → |h'| ≤ h₀ * wi →
        θ * wi * (y ^ 3 + B * y) = h →
        (h' - h) ^ 2 / (2 * wi * (3 * θ ^ ((1 : ℝ) / 3) * h₀ ^ ((2 : ℝ) / 3) + θ * B)) ≤
          phiStarO θ wi B h' - phiStarO θ wi B h - y * (h' - h)) ∧
    (∀ x a : ℝ, phiO θ wi B (x + 2 * a) - phiO θ wi B x - 2 * a * (θ * wi * (x ^ 3 + B * x)) ≤
        10 * θ * wi * ((x ^ 2 + B) * a ^ 2 + a ^ 4))

/-- **LR-TAYLOR** (report §4.4 item 3; observations.md §3: "For any `h'` in the box the covariance
estimate bounds the log moment above its tangent"): the covariance bound (ii) of `O4Bounds`, along
the segment `[h, h']` (inside the box), bounds the tilted log moment of the clock posterior by its
tangent plus `(C₁/2)Σ_{w_i>0}(h'_i−h_i)²/w_i`. The posterior at `(S, k)` tilted by `h` is the
hard-core law on `V − N[S]` at `actObs lam D (gridT ε k) h` (`postE_eq_hcE`, `actK_eq_exp`). -/
def LrTaylorStmt : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (lam : V → ℝ) (D : Finset V) (w J : V → ℝ) (q : V → ℝ → ℝ) (h₀ C₁ : ℝ),
    (∀ v, 0 ≤ lam v) → (∀ i, 0 ≤ w i) → O4Bounds H lam D w h₀ C₁ J q →
    ∀ ε : ℝ, 0 ≤ ε → ε < 1 → ∀ (p : V → ℝ) (S : Finset V), S ∈ indepSets H univ →
    ∀ (k : ℕ) (h h' : V → ℝ), inBox h₀ w h → inBox h₀ w h' →
      Real.log (tiltMom (clockOf H lam D ε) p h' S k) ≤
        Real.log (tiltMom (clockOf H lam D ε) p h S k) +
          ∑ i, tiltMean (clockOf H lam D ε) p h S k i * (h' i - h i) +
          C₁ / 2 * ∑ i ∈ suppW w, (h' i - h i) ^ 2 / w i

/-- **LR-FOC** (report §4.4 item 4; observations.md §3: "The derivatives at the right and left
endpoints are strictly above one and below minus one respectively … the maximizing field is …
interior. It satisfies `h_i=θw_i(x_i³+B_ix_i)`, `x_i=𝔼_{t,h}X_i`"): when `θ(1+B_i(k)) < h₀`, the
supremum `V_k` over the box is attained at a field satisfying the first-order condition on the
coordinates with `w_i > 0` (uniqueness is not claimed). -/
def LrFocStmt : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (lam : V → ℝ) (D : Finset V) (w : V → ℝ) (q : V → ℝ → ℝ) (θ A h₀ ε : ℝ) (K k : ℕ)
    (S : Finset V),
    0 < θ → 0 < h₀ → (∀ v, 0 ≤ lam v) → (∀ i, 0 ≤ w i) → 0 ≤ ε → ε < 1 →
    S ∈ indepSets H univ →
    (∀ i, 0 ≤ penB A ε q K k i ∧ θ * (1 + penB A ε q K k i) < h₀) →
    ∃ h : V → ℝ, inBox h₀ w h ∧
      LO (clockOf H lam D ε) (pOcc H lam) w θ A q K S k h =
        VO (clockOf H lam D ε) (pOcc H lam) w θ A h₀ q K S k ∧
      ∀ i ∈ suppW w, h i = θ * w i *
        (tiltMean (clockOf H lam D ε) (pOcc H lam) h S k i ^ 3 +
          penB A ε q K k i * tiltMean (clockOf H lam D ε) (pOcc H lam) h S k i)

/-- **LR-JUMP** (report §4.4 item 5; observations.md §3: "Maximizing the right side over
unrestricted `h'` gives `log(V_t^+/L_t^+(h)) ≤ ½Σ_i(φ_i(x_i+2u_i)−φ_i(x_i)−2u_ih_i)`"): at any state
`(S, k)`, for any field `h` in the box with `h_i = φ'_{i,k}(y_i)` on `w_i > 0`, the supremum `V_k`
exceeds `L_k(h)` by at most `exp(½Σ_i(φ_{i,k}(y_i+2a_i) − φ_{i,k}(y_i) − 2a_ih_i))`,
`a_i = x_i(S,k,h) − y_i`, provided the strong convexity of LR-CONJ beats `C₁`
(`2C₁(3θ^{1/3}h₀^{2/3}+θB_i(k)) ≤ 1`). -/
def LrJumpStmt : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (lam : V → ℝ) (D : Finset V) (w J : V → ℝ) (q : V → ℝ → ℝ) (θ A h₀ C₁ ε : ℝ) (K k : ℕ)
    (S : Finset V) (h y : V → ℝ),
    0 < θ → 0 < h₀ → (∀ v, 0 ≤ lam v) → (∀ i, 0 ≤ w i) → O4Bounds H lam D w h₀ C₁ J q →
    0 ≤ ε → ε < 1 → S ∈ indepSets H univ →
    (∀ i, 0 ≤ penB A ε q K k i ∧
      2 * C₁ * (3 * θ ^ ((1 : ℝ) / 3) * h₀ ^ ((2 : ℝ) / 3) + θ * penB A ε q K k i) ≤ 1) →
    inBox h₀ w h → (∀ i ∈ suppW w, θ * w i * (y i ^ 3 + penB A ε q K k i * y i) = h i) →
    VO (clockOf H lam D ε) (pOcc H lam) w θ A h₀ q K S k ≤
      LO (clockOf H lam D ε) (pOcc H lam) w θ A q K S k h *
        Real.exp (∑ i ∈ suppW w,
          (phiO θ (w i) (penB A ε q K k i)
              (y i + 2 * (tiltMean (clockOf H lam D ε) (pOcc H lam) h S k i - y i)) -
            phiO θ (w i) (penB A ε q K k i) (y i) -
            2 * (tiltMean (clockOf H lam D ε) (pOcc H lam) h S k i - y i) * h i) / 2)

/-- **LR-MEANS** (report §4.4 item 7; observations.md §3: "For a fixed `h` the conditional
exponential moment in `L_t(h)` is a martingale … For the remaining jump increments use
`p_z(t,0)L_t^+(h)=p_z(t,h)V_t`"): one step of the clock experiment seen through the tilt `h`
(`p` with values in `[0,1]`): (1) without announcement the tilted means move by at most `2ε|V|`
(DISC0); (2) an announcement at an available `z` moves them by the tilted influence `u_i^z(t_k,h)`
up to `2ε|V|`; (3) the tilted transition to `{z}` is at most `ε p_z(t_k,h)`; (4) the martingale
identity; (5) two or more announcements cost `O(ε²)`. -/
def LrMeansStmt : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (lam : V → ℝ) (D : Finset V) (ε : ℝ) (p h : V → ℝ) (S : Finset V) (k : ℕ),
    (∀ v, 0 ≤ lam v) → (∀ i, 0 ≤ p i ∧ p i ≤ 1) → 0 ≤ ε → ε < 1 →
    2 * (Fintype.card V : ℝ) * ε ≤ 1 → S ∈ indepSets H univ →
    (∀ i, |tiltMean (clockOf H lam D ε) p h S (k + 1) i - tiltMean (clockOf H lam D ε) p h S k i|
        ≤ 2 * ε * Fintype.card V) ∧
    (∀ z ∈ D, z ∈ availU H S → ∀ i,
      |tiltMean (clockOf H lam D ε) p h (S ∪ {z}) (k + 1) i -
          tiltMean (clockOf H lam D ε) p h S k i -
          inflObs H (actObs lam D (gridT ε k) h) (availU H S) z i| ≤ 2 * ε * Fintype.card V) ∧
    (∀ z, (clockOf H lam D ε).transProb S k {z} *
          tiltMom (clockOf H lam D ε) p h (S ∪ {z}) (k + 1) ≤
        ε * hcOcc H (actObs lam D (gridT ε k) h) (availU H S) z *
          tiltMom (clockOf H lam D ε) p h S k) ∧
    (∑ N ∈ D.powerset, (clockOf H lam D ε).transProb S k N *
        tiltMom (clockOf H lam D ε) p h (S ∪ N) (k + 1) = tiltMom (clockOf H lam D ε) p h S k) ∧
    (∑ N ∈ D.powerset, (if 2 ≤ N.card then (clockOf H lam D ε).transProb S k N *
        tiltMom (clockOf H lam D ε) p h (S ∪ N) (k + 1) else 0) ≤
      ε ^ 2 * (Fintype.card V : ℝ) ^ 2 * Real.exp (2 * ∑ i, |h i|) *
        tiltMom (clockOf H lam D ε) p h S k)

/-! ## Sub-node statements: the influence bounds (split of `obs_O4`) -/

/-- **O4-PIN** (report §4.3 O4-PATH; observations.md §2: "`u_i^z(t,h)` for the change of the tilted
spin mean at `i` on observing an occupation at `z`"; `clocks.md` §2: "The ordered path formula gives
each contribution at length `l>0` as the parent variance times the signed product of the successive
child occupancies"): at activities `b ≥ 0`, `p_z u_i^z = Cov(σ_i, σ_z)`, and for `z ∈ T` and any slot
order `u_i^z = (1 − p_z) Σ_{Γ: z→i} (−1)^{|Γ|} ∏_h p^{T_h}(v_h)` (valid also when `p_z = 0`). -/
def O4PinStmt : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (b : V → ℝ), (∀ v, 0 ≤ b v) → ∀ (T : Finset V) (z i : V),
      hcOcc H b T z * inflObs H b T z i = hcCov H b T (occ i) (occ z) ∧
      (∀ ord : Finset V → V → List V, SCGen.IsSlotOrder H ord → z ∈ T →
        inflObs H b T z i =
          (1 - hcOcc H b T z) * ((SCGen.opaths ord T z i).map (SCGen.opathW H b)).sum)

/-- **O4-SCHUR** (observations.md §2: "The covariance bound now follows from symmetry and the Schur
test with test vector `√w` on the positive coordinates"): if every row sum
`Σ_i w_i|u_i^z|` is at most `C₁` (every `z`, at fixed activities `b ≥ 0` and set `T`), then
`‖diag(√w) C diag(√w)‖ ≤ C₁` in the quadratic-form sense of `O4Bounds` (ii). -/
def O4SchurStmt : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (b : V → ℝ) (T : Finset V) (w : V → ℝ) (C₁ : ℝ), (∀ v, 0 ≤ b v) → (∀ i, 0 ≤ w i) →
    (∀ z, ∑ i, w i * |inflObs H b T z i| ≤ C₁) →
    ∀ x : V → ℝ, ∑ i, ∑ j, (Real.sqrt (w i) * x i) * (Real.sqrt (w j) * x j) *
      hcCov H b T (occ i) (occ j) ≤ C₁ * ∑ i, x i ^ 2

/-- **O4-KHAS** (report §4.3 O4-KHAS; observations.md §2: "Under the stopped bare walk the sum of
`w` has a bounded small exponential moment by the restart argument and the hypothesis on `Gw`"):
Khas'minskii's lemma for the uniform walk on the `d`-ary tree of words: if from every node the
expected remaining charge (the node included) is at most `C₀` at every horizon, then
`E exp(s Σ_{m<L} g(X_m)) ≤ 2e` whenever `2esC₀ ≤ 1` (the constants of
`CriticalCounting.Walks.Prop31.Geom.expMoment_le`). -/
def O4KhasStmt : Prop :=
  ∀ (d : ℕ), 1 ≤ d → ∀ (g : List (Fin d) → ℝ) (C₀ s : ℝ), (∀ γ, 0 ≤ g γ) → 0 ≤ s →
    2 * Real.exp 1 * s * C₀ ≤ 1 →
    (∀ (γ : List (Fin d)) (L : ℕ), ∑ n ∈ range L, ∑ f : Fin n → Fin d,
        ((d : ℝ)⁻¹) ^ n * g (γ ++ List.ofFn f) ≤ C₀) →
    ∀ L : ℕ, ∑ f : Fin L → Fin d, ((d : ℝ)⁻¹) ^ L *
        Real.exp (s * ∑ m ∈ range L, g ((List.ofFn f).take m)) ≤ 2 * Real.exp 1

open Classical in
/-- **O4-INJ** (report §4.3 O4-KHAS: "its node set injects into simple paths"): the vertex
sequences of the live descents of the ordered-deletion tree from `(T, u)` are distinct simple paths
from `u` in `H`, with nominal weight `d^{-n}` at length `n`; so for every `F ≥ 0` on vertex lists,
the descent sum is at most the simple-path sum (`F = g ∘ last` gives `≤ (Gg)(u)`; `F` = indicator of
the endpoint `z` and the `D`-visit scale gives `≤ M_k(z)`). -/
def O4InjStmt : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj] (d : ℕ)
    (ord : Finset V → V → List V), SCGen.IsSlotOrder H ord → ∀ (T : Finset V) (u : V)
    (F : List V → ℝ), (∀ l, 0 ≤ F l) → ∀ L : ℕ,
      ∑ n ∈ range L, ∑ f : Fin n → Fin d,
          (if (SCGen.opState ord (T, u) (List.ofFn f)).isSome then
            ((d : ℝ)⁻¹) ^ n * F (opPath ord T u (List.ofFn f)) else 0) ≤
        ∑ l ∈ pfrom H u, wd d l * F l

open Classical in
/-- **O4-SLOTS** (report §4.3 O4-PATH): at a node `(R, u)` with at most `d` slots (hence every
descendant has at most `d` slots, `SCGen.opState_len_le`), the ordered paths `u → j` of
`SCGen.opaths` are exactly the live slot words whose node vertex is `j`, and the product of the
node occupancies along `Γ` is the product of `opOcc` over the nonempty prefixes of the word. -/
def O4SlotsStmt : Prop :=
  ∀ {d : ℕ} {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj],
    (∀ v, H.degree v ≤ d + 1) → ∀ (b : V → ℝ), (∀ v, 0 ≤ b v) →
    ∀ (ord : Finset V → V → List V), SCGen.IsSlotOrder H ord →
    ∀ (R : Finset V) (u : V), u ∈ R → (ord R u).length ≤ d → ∀ j : V,
      ((SCGen.opaths ord R u j).map (fun Γ => (Γ.map (fun p => hcOcc H b p.1 p.2)).prod)).sum =
        ∑ n ∈ range (R.card + 1), ∑ f : Fin n → Fin d,
          (if opHit ord R u (List.ofFn f) j then
            ∏ m ∈ range n, opOcc H b ord R u ((List.ofFn f).take (m + 1)) else 0)

/-- **O4-CORE** (report §4.3 O4-ANG, O4-KHAS, O4-HOLDER; observations.md §2: "Cap the parent
activity at `λ_ce^{-t1_D}` in each factor, always using the same child inputs even in computing the
capped parent. By (C5), for some `a>2` the `a`-powers of the capped factors, divided by `d`, form a
substochastic transition from every noninitial row. In particular the total outgoing mass there is
at most `e^{-c min(t,1)}` when the parent is in `D` … The product of the actual factors is at most
the capped product times `exp((h_0/2)Σ_γ w)` … The maximum of the capped products has a bounded
moment of any order less than `a` … Hölder gives a bounded moment of the maximum actual product at
some order `a'>2` for small enough `h_0`"): one `h₀`, one order `a > 2`, one decay rate `c` and one
bound `Cm` (from `d, C₀`) such that, on the ordered-deletion tree from any `(T, u)` with at most `d`
slots, at the tilted activities `actObs lam D t h` (`|h| ≤ h₀w`): (1) the maximal actual product has
`a`-th moment `≤ Cm` at every length; (2) on every stopping set, the stopped `a`-th moment weighted
by `e^{ct·#(D-parents)}` is `≤ Cm` (the `D`-visit loss; the source's `e^{-c min(t,1)}` per visit is
implied). -/
def O4CoreStmt : Prop :=
  ∀ {d : ℕ}, 2 ≤ d → ∀ C₀ : ℝ, ∃ h₀ a c Cm : ℝ, 0 < h₀ ∧ 2 < a ∧ 0 < c ∧ 0 ≤ Cm ∧
    ∀ {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj],
      (∀ v, H.degree v ≤ d + 1) → ∀ (lam : V → ℝ), (∀ v, 0 ≤ lam v ∧ lam v ≤ lamc d) →
      ∀ (D : Finset V) (w : V → ℝ), (∀ i, 0 ≤ w i) → (∀ x, ∑ y, greenFn H d x y * w y ≤ C₀) →
      ∀ (ord : Finset V → V → List V), SCGen.IsSlotOrder H ord →
      ∀ (T : Finset V) (t : ℝ) (h : V → ℝ), 0 ≤ t → inBox h₀ w h →
      ∀ u ∈ T, (ord T u).length ≤ d →
        (∀ L : ℕ, ∑ f : Fin L → Fin d, ((d : ℝ)⁻¹) ^ L *
            SCAng.maxW (opW H (actObs lam D t h) ord T u) (List.ofFn f) ^ a ≤ Cm) ∧
        (∀ S : Finset (List (Fin d)), SCAng.PrefixFree S →
            ∑ σ ∈ S, ((d : ℝ)⁻¹) ^ σ.length *
              SCAng.pathW (opW H (actObs lam D t h) ord T u) σ ^ a *
              Real.exp (c * t * (opDPar D ord T u σ : ℝ)) ≤ Cm)

/-- **O4-FIRST** (observations.md §2: "For the first bound of (O4) expand the influence starting at
`z`. The initial variance divided by `p_z` is at most one … Thus one can omit the first angular
factor and pay a constant. Integrate the maximal remaining product times the sum of `w` along the
bare walk, bounded by Hölder"): the first bound of (O4), `sup_z Σ_i w_i|u_i^z| ≤ C₁`, for **every**
vertex `z` (the source's `sup_z`; `O4Bounds` (i) only needs `z ∈ D`, and `o4_schur` needs all `z`). -/
def O4FirstStmt : Prop :=
  ∀ {d : ℕ}, 2 ≤ d → ∀ C₀ : ℝ, ∃ h₀ C₁ : ℝ, 0 < h₀ ∧ 0 ≤ C₁ ∧
    ∀ {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj],
      (∀ v, H.degree v ≤ d + 1) → ∀ (lam : V → ℝ), (∀ v, 0 ≤ lam v ∧ lam v ≤ lamc d) →
      ∀ (D : Finset V) (w : V → ℝ), (∀ i, 0 ≤ w i) → (∀ x, ∑ y, greenFn H d x y * w y ≤ C₀) →
      ∀ (T : Finset V) (t : ℝ) (h : V → ℝ), 0 ≤ t → inBox h₀ w h →
        ∀ z, ∑ i, w i * |inflObs H (actObs lam D t h) T z i| ≤ C₁

/-- **O4-SQ** (observations.md §2: "For the second bound instead expand from `i` and omit the last
angular factor, using comparability of the final occupancy to `p_z(t,h)` and telescoping square
roots … Stop at each possible predecessor of `z`, visited at most once, to obtain a bounded sum of
`p_*`-powers of the products through the predecessor, against nominal path weights. Hölder against
the nominal mass to `z` gives the square bound, since `2(1−1/p_*)=1+1/b`"): the third bound of
(O4), `|u_i^z|² ≤ C₁J_i` (`z ∈ D`), for every `b` above a threshold `b₀ > 2` (`b₀ = a/(a−2)`,
i.e. `p_* = 2b/(b−1) < a`). -/
def O4SqStmt : Prop :=
  ∀ {d : ℕ}, 2 ≤ d → ∀ C₀ : ℝ, ∃ h₀ b₀ : ℝ, 0 < h₀ ∧ 2 < b₀ ∧ ∀ b : ℝ, b₀ < b →
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧
    ∀ {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj],
      (∀ v, H.degree v ≤ d + 1) → ∀ (lam : V → ℝ), (∀ v, 0 ≤ lam v ∧ lam v ≤ lamc d) →
      ∀ (D : Finset V) (w : V → ℝ), (∀ i, 0 ≤ w i) → (∀ x, ∑ y, greenFn H d x y * w y ≤ C₀) →
      ∀ (T : Finset V) (t : ℝ) (h : V → ℝ), 0 ≤ t → inBox h₀ w h →
        ∀ z ∈ D, ∀ i, inflObs H (actObs lam D t h) T z i ^ 2 ≤ C₁ * Jobs H d D b i

/-- **O4-Q** (observations.md §2: "To prove the last bound, the conditional covariance divided by
`√p_z(t,h)` has a positive majorant `C Σ_{γ:i→z} d^{-|γ|}W_γ` on positive lengths. For paths
stopped on the `j`-th visit to `D`, the sum with `W_γ^{p_*}` is at most `Ce^{-cj min(t,1)-ct}` …
On scale `k`, by Cauchy–Schwarz and then Hölder, the squared norm of the endpoint vector of these
positive majorants is at most … `C k N_k(M_k)^{1+1/b} e^{-ck min(t,1)-ct}` … The diagonal
contribution is at most `Ce^{-t}`, covered by scale one at `i∈D`. Take `q_i` to be the square of the
sum of the square roots of the right sides"): the fourth bound of (O4) with the explicit
`q_i = qObs`, for every `b` above a threshold `b₀ > 2`. -/
def O4QStmt : Prop :=
  ∀ {d : ℕ}, 2 ≤ d → ∀ C₀ : ℝ, ∃ h₀ b₀ : ℝ, 0 < h₀ ∧ 2 < b₀ ∧ ∀ b : ℝ, b₀ < b →
    ∃ c C₂ : ℝ, 0 < c ∧ 0 ≤ C₂ ∧
    ∀ {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj],
      (∀ v, H.degree v ≤ d + 1) → ∀ (lam : V → ℝ), (∀ v, 0 ≤ lam v ∧ lam v ≤ lamc d) →
      ∀ (D : Finset V) (w : V → ℝ), (∀ i, 0 ≤ w i) → (∀ x, ∑ y, greenFn H d x y * w y ≤ C₀) →
      ∀ (T : Finset V) (t : ℝ) (h : V → ℝ), 0 ≤ t → inBox h₀ w h →
        ∀ i, ∑ z ∈ D, hcOcc H (actObs lam D t h) T z * inflObs H (actObs lam D t h) T z i ^ 2 ≤
          qObs H d D b C₂ c i t

end CritFPTAS.SCObs
