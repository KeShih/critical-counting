import CritFPTAS.SCPositiveStmts

/-!
# SC-POSITIVE: round-1 node splits (sorry-free; definitions and Prop forms only)

Design report: `formalization/reports/SCPOSITIVE-design.md` §13 (statement review and changes) and
§14 (the parallel proving plan). Source: `proof/positive.md`. AI work, not human-reviewed.

This module adds, **without changing any round-0 statement or definition**, the sub-statements into
which the long round-0 nodes are cut for parallel proving. Every round-0 Prop form of
`SCPositiveStmts.lean` keeps its text; the new statements are additional frozen nodes whose
`may_assume` edges are listed in the report (§14.1). Each node `X` is proved in its own file
`SCPositiveN_<x>.lean` as `theorem <x>_proof … : XStmt …`.

## New definitions (fixed; P16)

* `recProd`, `IsRecFam`: an abstract **ordered recursion family** on the subproblems `T ⊆ S`
  (positive.md §2 "Compare the two angle recursions `artanh √p` on the same deletion tree" and §5
  "Each directed update under `ν` has the usual child factors, with the parent activity multiplied
  by a factor between `e^{−h_x}` and `e^{h_x}`"): the children of `(T, v)` are the ordered-deletion
  children `SCGen.kids (T − v) (ord T v)` of ORDERED-PATH, and
  `P(T,v) = λ_v e^{θ_T(v)} Π_k (1 − P(T_k,u_k)) / (1 + λ_v e^{θ_T(v)} Π_k (1 − P(T_k,u_k)))`
  (the vacancy form of `SCGen.op_rec`). The hard-core occupancies `SCGen.occf G λ` are the case
  `θ = 0`; the tilt `λ e^{h}` is the case `θ = h`; the law `ν = e^Bμ/Z` conditioned on fixed
  spins is the case `θ_T(v) = log E[e^{B(v=1)−B(v=0)} | …]`.
* `unrollSum`: the path sum `Σ_{π simple from v, x ∉ π} d^{−|π|} e^{−Σ_{z∈π}τ_z} B(end π) Σ_{z∈π} B(z)`
  (positive.md §2 "`u_a² ≤ C E(Σ_{j live} B(X_j) e^{−Σ_{l≤j} τ_{X_l}})²`" and §5
  "`a_t(x)² ≤ C Σ_{π simple in J_t} d^{−k} h_{x_k} Σ_j h_{x_j}`").
* `fiberOff`, `condKL`, `condKLE`: conditional relative entropies given the spins off `J`
  (positive.md §5 "By the entropy chain rule for the random reveal order").

## New frozen nodes (Prop forms)

| node | Prop form | parent | source |
|---|---|---|---|
| [EXT-DOM-GEN] | `PosExtDomGenStmt` | [EXT-DOM], [ROOT-GEN] | §2 "dominate the angle changes on every deletion tree upon arrival on the same dart" |
| [ROOT-GEN] | `PosRootGenStmt` | [QUERY], [NL-STEP] | §2 "At a vertex query the last update has bounded derivatives" |
| [UNROLL] | `PosUnrollStmt` | [CYCLE], [NL-LATE] | §2 cycle estimate; §5 "unroll the extension tree … By the same maximal bound" |
| [LATE-KER] | `PosLateKerStmt` | [NL-LATE] | §5 "`Sρ ≤ C/t` … the norm of `√ρS√ρ` by the Schur test" |
| [MM-SION] | `PosMMSionStmt` | [MINIMAX] | §3 "Apply bilinear minimax … a common `η` with `T^⊤T ≼ C(L+η)`" |
| [F8-BAR] | `PosF8BarStmt` | [F8] | §4 "attains its minimum in the interior … There `u_a(Au)_a=1`" |
| [F8-UP] | `PosF8UpStmt` | [F8] | §4 "Bound each square by `Cu_a^{-2}exp(u_a|X_{i_a}|)` … applying (F7)" |
| [F8-GAUSS] | `PosF8GaussStmt` | [F8] | §4 "Tilt the Gaussian … `log EΠ_a g_{i_a}² ≥ −Ck−2Σ_a log u_a`" |
| [F9-GAUSS] | `PosF9GaussStmt` | [F9-EXP] | §4 "Expanding the exponential … the bounded norm of `J`" |
| [NL-CSTEP] | `PosNLCStepStmt` | [NL-CHAIN] | §5 entropy chain rule, one revealed site |
| [CLOCK] | `PosClockStmt` | [NL-CHAIN] | §5 "independent exponential reveal times with rates `ρ_x`" |
| [NL-ZERO] | `PosNLZeroStmt` | [NL-CHAIN] | §5 "The spins of rate zero need not be revealed, since the remaining restrictions of `B` are constant by connectivity of feasible flips" |

Quantifier conventions as in `SCPositiveStmts.lean`: constants (`q, c, C₄`, the consumer constants,
then `∃ C`) before the graph and all data; `V`, `ι`, `Ω` in `Type`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCPositive

open Finset Walks Matrix MeasureTheory

/-! ## New definitions -/

section recfam

variable {V : Type*} [DecidableEq V]

/-- The vacancy product `Π_k (1 − P(T_k, u_k))` over the ordered-deletion children
`SCGen.kids (T − v) (ord T v) = [(T − v, u₀), (T − v − u₀, u₁), …]` of `(T, v)`. -/
def recProd (ord : Finset V → V → List V) (P : Finset V → V → ℝ) (T : Finset V) (v : V) : ℝ :=
  ((SCGen.kids (T.erase v) (ord T v)).map (fun p => 1 - P p.1 p.2)).prod

/-- **Abstract ordered recursion family** on the subproblems `T ⊆ S` (positive.md §2: "Compare the
two angle recursions `artanh √p` on the same deletion tree"; §5: "Each directed update under `ν` has
the usual child factors, with the parent activity multiplied by a factor between `e^{−h_x}` and
`e^{h_x}`. Indeed, with the parent `x` vacant, first factor the probability of all neighbors vacant in
the tilted law by the ordered rule. On that restricted law one must additionally multiply by the
expectation of `exp(B(x=1)−B(x=0))`."). The value at `(T, v)`, `v ∈ T`, is the occupancy
`λ_v e^{θ_T(v)} R / (1 + λ_v e^{θ_T(v)} R)` with `R = recProd ord P T v` (the vacancy form of
`SCGen.op_rec`: `1/vac = 1 + b_v Π_k vac_k`). -/
def IsRecFam (ord : Finset V → V → List V) (S : Finset V) (lam : V → ℝ)
    (θ : Finset V → V → ℝ) (P : Finset V → V → ℝ) : Prop :=
  ∀ T ⊆ S, ∀ v ∈ T,
    P T v = lam v * Real.exp (θ T v) * recProd ord P T v /
      (1 + lam v * Real.exp (θ T v) * recProd ord P T v)

end recfam

section unroll

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)

/-- The unrolled path sum of the dart `x → v` (positive.md §2: "Iterate and use Cauchy–Schwarz to
get `u_a² ≤ C E(Σ_{j live} B(X_j) e^{−Σ_{l=0}^j τ_{X_l}})²`"; §5: "`a_t(x)² ≤ C Σ_{π=(x=x_0,…,x_k)
simple in J_t} d^{−k} h_{x_k} Σ_{j=0}^k h_{x_j}`"):
`Σ_y Σ_{π : v → y simple, x ∉ π} d^{−|π|} e^{−Σ_{z∈π} τ_z} B(y) Σ_{z∈π} B(z)`. -/
def unrollSum (τ B : V → ℝ) (x v : V) : ℝ :=
  ∑ y, ∑ p : G.Path v y, if x ∈ p.1.support then 0 else
    ((d : ℝ)⁻¹) ^ p.1.length * Real.exp (-(p.1.support.map τ).sum) * B y * (p.1.support.map B).sum

end unroll

section condkl

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The configurations that agree with `σ` off `J` (the conditioning event of `condOcc`). -/
def fiberOff (J : Finset V) (σ : V → Bool) : Finset (V → Bool) :=
  univ.filter (fun σ' => ∀ y, y ∉ J → σ' y = σ y)

/-- `KL(μ(·|σ_{Jᶜ}) ‖ ν(·|σ_{Jᶜ}))`: the relative entropy of the two conditional laws on the fiber
of `σ` off `J`. -/
def condKL (μ ν : (V → Bool) → ℝ) (J : Finset V) (σ : V → Bool) : ℝ :=
  ∑ σ' ∈ fiberOff J σ, (μ σ' / ∑ ω ∈ fiberOff J σ, μ ω) *
    Real.log ((μ σ' / ∑ ω ∈ fiberOff J σ, μ ω) / (ν σ' / ∑ ω ∈ fiberOff J σ, ν ω))

/-- `E_μ KL(μ(·|σ_{Jᶜ}) ‖ ν(·|σ_{Jᶜ}))` (at `J = univ` this is `KL(μ‖ν)` for probability vectors;
at `J = ∅` it is `0`). -/
def condKLE (μ ν : (V → Bool) → ℝ) (J : Finset V) : ℝ := ∑ σ, μ σ * condKL μ ν J σ

end condkl

/-! ## [EXT-DOM-GEN] and [ROOT-GEN]: domination for abstract recursion families -/

/-- **[EXT-DOM-GEN]** (positive.md §2: "These numbers are uniformly bounded by the constant
supersolution, and dominate the angle changes on every deletion tree upon arrival on the same dart.
This follows by monotonicity and forgetting previous exclusions."; §5: "Thus (F4) applies
throughout"). The generic form of `PosExtDomStmt` (statement review, DESIGN item): two recursion
families on the subproblems `T ⊆ S` with the same activities `λ ∈ [0, λ_c]`, the second with parent
log-factors `|θ_T(v)| ≤ b_v ≤ 1`; upon arrival at `v ∈ T` on the dart `x → v` (`x` and the earlier
history deleted) the angle change is at most the simple-extension value `extU (v :: x :: rest)`.
[EXT-DOM] is the instance `P = occf G λ`, `P' = occf G (λe^h)`, `θ = h`; [NL-STEP] uses the
instance of the conditional laws of `ν = e^Bμ/Z` (through [ROOT-GEN]). -/
def PosExtDomGenStmt (d : ℕ) : Prop :=
  ∀ q c C₄ : ℝ, 1 < q → q < 2 → 0 < c → 0 ≤ C₄ → IsF4 d (pbarPos d) q c C₄ →
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ lam : V → ℝ, IsSubcrit d lam →
        ∀ b : V → ℝ, (∀ x, 0 ≤ b x ∧ b x ≤ 1) →
        ∀ ord : Finset V → V → List V, SCGen.IsSlotOrder G ord →
        ∀ (S : Finset V) (θ P P' : Finset V → V → ℝ), (∀ T ⊆ S, ∀ v ∈ T, |θ T v| ≤ b v) →
          IsRecFam ord S lam (fun _ _ => 0) P → IsRecFam ord S lam θ P' →
            ∀ T ⊆ S, ∀ (v x : V) (rest : List V), v ∈ T → G.Adj x v →
              (∀ y ∈ x :: rest, y ∉ T) → (v :: x :: rest).Nodup →
                |angY (P' T v) - angY (P T v)| ≤ extU G d q c C₄ b (v :: x :: rest)

/-- **[ROOT-GEN]** (positive.md §2: "At a vertex query the last update has bounded derivatives, so
the spin mean changes by at most `C(b(v)+Σ_{y∼v}f(y))`"; §5: "For a remaining vertex `x` the angle
change is bounded by `a_t(x)=C(h_x+Σ_{y∼x, y∈J_t}u^{J_t}_{x→y})`"). The root update of two
recursion families (any number `≤ d+1` of children): the angle change at the root `v ∈ S` is at most
`C(b_v + Σ_{y∼v} u_{v→y})`. -/
def PosRootGenStmt (d : ℕ) : Prop :=
  ∀ q c C₄ : ℝ, 1 < q → q < 2 → 0 < c → 0 ≤ C₄ → IsF4 d (pbarPos d) q c C₄ →
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (∀ v, G.degree v ≤ d + 1) → ∀ lam : V → ℝ, IsSubcrit d lam →
          ∀ b : V → ℝ, (∀ x, 0 ≤ b x ∧ b x ≤ 1) →
          ∀ ord : Finset V → V → List V, SCGen.IsSlotOrder G ord →
          ∀ (S : Finset V) (θ P P' : Finset V → V → ℝ), (∀ T ⊆ S, ∀ v ∈ T, |θ T v| ≤ b v) →
            IsRecFam ord S lam (fun _ _ => 0) P → IsRecFam ord S lam θ P' →
              ∀ v ∈ S, |angY (P' S v) - angY (P S v)| ≤
                C * (b v + ∑ y ∈ G.neighborFinset v, extDart G d q c C₄ b v y)

/-! ## [UNROLL] and [LATE-KER] -/

/-- **[UNROLL]** (positive.md §2, cycle estimate: "At a live head choose dual weights `w_i≥0`
attaining the normalized `q`-norm, zero on failed slots, `d^{-1}Σw_i^{p'}≤1`. With `B=C(b+τf)` and
sufficiently large `C`, the local value satisfies `u≤e^{−τ_v}(B(v)+d^{-1}Σ_iw_iu_i)`. This uses
`u≤f(v)` to pay the additional discount. Under the nominal walk the products `W_j` of these weights up
to arrival have `p'`-th powers that are nonnegative supermartingales starting at one. Hence
`E max W_j² ≤ C`. Iterate and use Cauchy–Schwarz to get
`u_a² ≤ C E(Σ_{j live} B(X_j)e^{−Σ_{l=0}^jτ_{X_l}})²`"; §5: "For `t≥1`, unroll the extension tree at
zero discount as in §2, keeping the predecessor in the first step. By the same maximal bound and
ordering two visits on a path, `a_t(x)² ≤ C Σ_π d^{-k}h_{x_k}Σ_{j=0}^k h_{x_j}`"). The pointwise
bound for the dart `x → v`, with `B = b + τ f` (`f = fPos`), expanded over ordered pairs of visits. -/
def PosUnrollStmt (d : ℕ) : Prop :=
  ∀ q c C₄ : ℝ, 1 < q → q < 2 → 0 < c → 0 ≤ C₄ → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ τ : V → ℝ, (∀ x, 0 ≤ τ x ∧ τ x ≤ 1) →
        ∀ b : V → ℝ, (∀ x, 0 ≤ b x ∧ b x ≤ 1) → ∀ x v : V, G.Adj x v →
          extDart G d q c C₄ b x v ^ 2 ≤
            C * unrollSum G d τ (fun z => b z + τ z * fPos G d q c C₄ b z) x v

/-- **[LATE-KER]** (positive.md §5: "With `S=G^{tρ/2}` in the simple path notation … In fact
`Sρ ≤ C/t` by summing the per-step discount decrements, using `ue^{−u} ≤ 1−e^{−u}`. The same bound
holds for the norm of `√ρS√ρ` by the Schur test."). Both kernel bounds for `S = greenTau (tρ/2)`,
uniformly in `t > 0`. -/
def PosLateKerStmt (d : ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ ρ : V → ℝ, (∀ x, 0 ≤ ρ x) → ∀ t : ℝ, 0 < t →
        (∀ y : V, ∑ x, greenTau G d (fun z => t * ρ z / 2) y x * ρ x ≤ C / t) ∧
        (∀ h : V → ℝ, (∀ x, ρ x = 0 → h x = 0) →
          ∑ y, ∑ z, h y * greenTau G d (fun w => t * ρ w / 2) y z * h z ≤
            C / t * ∑ x, (if ρ x = 0 then 0 else h x ^ 2 / ρ x))

/-! ## [MM-SION] -/

/-- **[MM-SION]** (positive.md §3: "For any positive semidefinite matrix `B` of trace one put
`u_x=√B_{xx}`. Then `Tr(BT^⊤T) ≤ ‖Tu‖² ≤ C(Tr(BL)+max_{η≥0,‖η‖_2≤√Θ}Tr(Bη))` by `|B_{xy}|≤u_xu_y`
and the signs of the entries. Apply bilinear minimax on the two compact convex sets to obtain a
common `η` with `T^⊤T≼C(L+η)`."). The uncapped potential `η`; [MINIMAX] caps it at one. -/
def PosMMSionStmt (d : ℕ) : Prop :=
  ∀ CT : ℝ, 0 ≤ CT → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ Θ : ℝ, 0 ≤ Θ →
        ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (T : ι → V → ℝ), IsF6 G d CT Θ T →
          ∃ η : V → ℝ, (∀ x, 0 ≤ η x) ∧ ∑ x, η x ^ 2 ≤ Θ ∧
            ∀ g : V → ℝ, ∑ i, rowAp T g i ^ 2 ≤ C * (SCGen.energyP0 G d g + ∑ x, η x * g x ^ 2)

/-! ## [F8-BAR], [F8-UP], [F8-GAUSS], [F9-GAUSS] -/

/-- **[F8-BAR]** (positive.md §4: "Otherwise `A` is entrywise nonnegative with positive diagonal.
The function `½u^⊤Au−Σ_a log u_a` on the positive orthant attains its minimum in the interior by
coercivity and the logarithmic barrier. There `u_a(Au)_a=1` and `u^⊤Au=k`."). -/
def PosF8BarStmt : Prop :=
  ∀ (k : ℕ) (A : Matrix (Fin k) (Fin k) ℝ), A.PosSemidef → (∀ a b, 0 ≤ A a b) → (∀ a, 0 < A a a) →
    ∃ u : Fin k → ℝ, (∀ a, 0 < u a) ∧ ∀ a, u a * ∑ b, A a b * u b = 1

/-- **[F8-UP]** (positive.md §4: "Bound each square by `Cu_a^{-2}exp(u_a|X_{i_a}|)`. Summing over
signs and applying (F7) gives an upper bound `e^{CΘ+Ck}Π_au_a^{-2}`, since collecting repeated
indices can only decrease the absolute quadratic estimate relative to all positive signs."). Generic
in the law, the vector and the entrywise nonnegative `J`; `u` solves the barrier equations of
[F8-BAR] for the tuple matrix `A = (J_{i_a i_b})`. -/
def PosF8UpStmt : Prop :=
  ∀ C₀ : ℝ, 0 ≤ C₀ → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (Ω : Type) [Fintype Ω] (μ : Ω → ℝ), (∀ ω, 0 ≤ μ ω) → ∑ ω, μ ω = 1 →
      ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (X : Ω → ι → ℝ) (J : Matrix ι ι ℝ),
        (∀ i j, 0 ≤ J i j) → ∀ A : ℝ, 0 ≤ A →
        (∀ s : ι → ℝ, Real.log (∑ ω, μ ω * Real.exp (∑ i, s i * X ω i)) ≤
          A + C₀ * ∑ i, ∑ j, |s i| * J i j * |s j|) →
        ∀ (k : ℕ) (I : Fin k → ι) (u : Fin k → ℝ), (∀ a, 0 < u a) →
          (∀ a, u a * ∑ b, J (I a) (I b) * u b = 1) →
            ∑ ω, μ ω * ∏ a, X ω (I a) ^ 2 ≤ Real.exp (A + C * k) * ∏ a, (u a ^ 2)⁻¹

/-- **[F8-GAUSS]** (positive.md §4: "Tilt the Gaussian on the tuple by the linear functional with
coefficients `u`. Its entropy relative to the original is `k/2` and its means are `1/u_a`, with
variances `A_{aa}≤1/u_a²`. These statements follow by the Gaussian moment formula without
invertibility. For a standard normal `Z_0`, `inf_{0≤h≤1}E log|1+hZ_0|>−∞` by the uniform density
bound on `[−1/2,1/2]` when `h>0`. Jensen after the change of measure therefore gives
`log EΠ_ag_{i_a}² ≥ −Ck−2Σ_a log u_a`"). -/
def PosF8GaussStmt : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (J : Matrix ι ι ℝ), J.PosSemidef →
      (∀ i j, 0 ≤ J i j) → ∀ (k : ℕ) (I : Fin k → ι) (u : Fin k → ℝ), (∀ a, 0 < u a) →
        (∀ a, u a * ∑ b, J (I a) (I b) * u b = 1) →
          Real.exp (-(C * k)) * ∏ a, (u a ^ 2)⁻¹ ≤ gaussMom J I

/-- **[F9-GAUSS]** (positive.md §4: "Expanding the exponential with nonnegative terms and using the
bounded norm of `J` now gives, for a small enough absolute `c>0`, `log E_μ exp(c‖X‖²) ≤ C(Θ+Tr J)`"):
the Gaussian side, `E exp(c‖g‖²) ≤ exp(C Tr J)` for `g ∼ N(0,J)`, `‖J‖ ≤ C_J`. Stated as a lower
Lebesgue integral (no integrability side condition, no vacuity from a non-integrable integrand). -/
def PosF9GaussStmt : Prop :=
  ∀ CJ : ℝ, 0 ≤ CJ → ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (J : Matrix ι ι ℝ), J.PosSemidef →
      (∀ s : ι → ℝ, ∑ i, ∑ j, s i * J i j * s j ≤ CJ * ∑ i, s i ^ 2) →
        ∫⁻ x, ENNReal.ofReal (Real.exp (c * ∑ i, (x i) ^ 2))
            ∂(ProbabilityTheory.multivariateGaussian 0 J) ≤
          ENNReal.ofReal (Real.exp (C * Matrix.trace J))

/-! ## [NL-CSTEP], [CLOCK], [NL-ZERO]: the entropy chain rule for the random reveal order -/

/-- **[NL-CSTEP]** (positive.md §5: "By the entropy chain rule for the random reveal order"): one
step of the chain rule. Revealing one more site `x ∈ J` splits the expected conditional relative
entropy on `J` into the conditional Bernoulli relative entropy at `x` and the expected conditional
relative entropy on `J − x`. Generic in the two nonnegative laws, with `μ ≪ ν`. -/
def PosNLCStepStmt : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (μ ν : (V → Bool) → ℝ),
    (∀ σ, 0 ≤ μ σ) → (∀ σ, 0 ≤ ν σ) → (∀ σ, ν σ = 0 → μ σ = 0) →
      ∀ (J : Finset V) (x : V), x ∈ J →
        condKLE μ ν J =
          ∑ σ, μ σ * bernKL (condOcc μ J x σ) (condOcc ν J x σ) + condKLE μ ν (J.erase x)

/-- **[CLOCK]** (positive.md §5: "use independent exponential reveal times with rates `ρ_x` … They
are independent of all spins."): the reveal-clock calculus. For a set function `F` that increases
along the unrevealed set, the total decrease from `J_0 = V` to the limit set `{ρ = 0}` is the time
integral of the reveal rate times the one-site increments under the law `revealP` of `J_t`. -/
def PosClockStmt : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (ρ : V → ℝ), (∀ x, 0 ≤ ρ x) →
    ∀ F : Finset V → ℝ, (∀ (J : Finset V) (x : V), x ∈ J → F (J.erase x) ≤ F J) →
      ENNReal.ofReal (F univ - F (univ.filter (fun x => ρ x = 0))) ≤
        ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal
          (∑ x, ρ x * ∑ J ∈ univ.filter (fun J : Finset V => x ∈ J),
            revealP ρ t J * (F J - F (J.erase x)))

/-- **[NL-ZERO]** (positive.md §5: "The spins of rate zero need not be revealed, since the remaining
restrictions of `B` are constant by connectivity of feasible flips."): on sites where every feasible
flip leaves `B` unchanged, the conditional laws of `μ` and `ν = e^Bμ/Z` agree. -/
def PosNLZeroStmt : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    ∀ lam : V → ℝ, (∀ x, 0 ≤ lam x) → ∀ (B : (V → Bool) → ℝ) (h : V → ℝ),
      IsFlipBound G lam B h → ∀ Z : Finset V, (∀ x ∈ Z, h x = 0) →
        condKLE (SCProb.hcMu G lam) (SCProb.tilt (SCProb.hcMu G lam) B) Z = 0

end CritFPTAS.SCPositive
