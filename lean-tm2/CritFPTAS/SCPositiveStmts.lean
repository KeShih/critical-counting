import CritFPTAS.SCPositiveDefs

/-!
# SC-POSITIVE: Prop forms (sorry-free; definitions only)

Design report: `formalization/reports/SCPOSITIVE-design.md`. Every statement of the obligation is
written **once** here as a `def …Stmt : Prop`; the frozen open nodes (`SCPositiveNodes.lean`) and the
node-proof files (`SCPositiveN_*.lean`) have exactly these types, and the targets
(`SCPositive.lean`) are checked against their Prop forms by `theorem …_stmt : …Stmt d := …`.
Downstream workstreams (SC-LARGE, CUTS-UL, CUTS-SPARSE, SC-OVERLAP, TRANSPORT-B, SC-STATIC,
SC-LEVELS) can take the targets as hypotheses `h : Pos…Stmt d` (LOCAL_WORKFLOW §4c).

## Contents

1. **Interface (TRANSPORT-A, frozen round 1).** `TrQ5Stmt`, `TrQ2UnitStmt`, `TrQ2Q4Stmt`,
   `TrQ4BStmt`: the statements of `SCTransport.q5`, `q2_unit`, `q2_q4`, `q4_bounded`
   (`lean/CritFPTAS/SCTransport.lean`, frozen copy `frozen/sctransport/SCTransport.lean`, sha256
   `b779c39c0a801dceb4d9eee3451fddf1e25b8630335ebc3cf20a62f5903c86f8`), verbatim after their leading
   `{d : ℕ} (hd : 2 ≤ d)`, explicit parameters turned into `∀` binders (`StmtCheck.lean` proves each
   equal to `type_of%` of the upstream theorem by `rfl`).
2. **Targets** (`Pos…Stmt`): `PosUStmt` (F1), `PosUDiagStmt`, `PosLinStmt` (F3),
   `PosLinDiagStmt`, `PosF6C1Stmt`, `PosF6C2Stmt` (F6), `PosPotStmt` (F7), `PosSqStmt` (F9),
   `PosNLStmt` ((F10)(II)).
3. **Level-1 nodes** (inputs of the targets): `PosUExcStmt`, `PosUInvStmt`, `PosUFormStmt`,
   `PosF3CoreStmt`, `PosMinimaxStmt`, `PosF8Stmt`, `PosF9ExpStmt`, `PosNLRedStmt`, `PosNLCoreStmt`.
4. **Level-2 nodes** (inputs of `PosF3CoreStmt` and `PosNLCoreStmt`): `PosG2Stmt` (F2),
   `PosF4Stmt` (F4), `PosExtSupStmt`, `PosExtDomStmt`, `PosQueryStmt`, `PosF5Stmt` (F5),
   `PosCycleStmt` (the cycle estimate), `PosNLChainStmt`, `PosNLStepStmt`, `PosNLEarlyStmt`,
   `PosNLLateStmt`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCPositive

open Finset Walks Matrix

/-! ## 1. Interface: TRANSPORT-A targets (verbatim; `SCTransport.lean` sha256 `b779c39c…`) -/

/-- `SCTransport.q5` ((Q5), five clauses), verbatim after `{d : ℕ} (hd : 2 ≤ d)`. -/
def TrQ5Stmt (d : ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ f : V → ℝ, (∀ x, 0 ≤ f x) →
        (∀ (j : ℕ) (x : V), ∑ y, greenLen G d j x y * f y ≤
          C * (SCTransport.maxFn G d f x + SCTransport.errFn G d f x)) ∧
        (∑ x, SCTransport.errFn G d f x ^ 2 ≤ C * SCGen.energyP0 G d f) ∧
        (SCGen.energyP0 G d (SCTransport.maxFn G d f) ≤ C * SCGen.energyP0 G d f) ∧
        (∑ x, SCTransport.maxFn G d f x ^ 4 ≤ C * ∑ x, f x ^ 4) ∧
        (∑ x, SCTransport.maxFn G d f x ^ 2 ≤ C * ∑ x, f x ^ 2)

/-- `SCTransport.q2_unit` ((Q2) for `w ≤ C₁ 1_A`), verbatim after `{d : ℕ} (hd : 2 ≤ d)`. -/
def TrQ2UnitStmt (d : ℕ) : Prop :=
  ∀ (K C₁ : ℝ) (hK : 1 ≤ K) (hC₁ : 0 ≤ C₁),
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj], (∀ v, G.degree v ≤ d + 1) →
      ∀ (A : Finset V) (w : V → ℝ), (∀ z, 0 ≤ w z ∧ w z ≤ C₁ * SCTransport.ind A z) →
        ∀ f : V → ℝ, ∑ z, w z * f z ^ 2 ≤
          C * (SCTransport.thetaDy G d K A + SCGen.energyP0 G d f + ∑ z, f z ^ 4)

/-- `SCTransport.q2_q4` ((Q2) for (Q4) weights from retained sources), verbatim after
`{d : ℕ} (hd : 2 ≤ d)`. -/
def TrQ2Q4Stmt (d : ℕ) : Prop :=
  ∀ (K C₂ : ℝ) (B : ℕ) (hK : 0 < K) (hC₂ : 0 ≤ C₂),
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj], (∀ v, G.degree v ≤ d + 1) →
      ∀ (c₀ : ℝ) (h W : V → ℝ) (A : Finset V) (S : Finset ℕ) (w : ℕ → V → ℝ),
        (∀ k ∈ S, ∀ z, 0 ≤ w k z ∧
          w k z ≤ C₂ * SCTransport.q4Maj G d c₀ B h W (SCTransport.retSet G d K c₀ h W A k) k z) →
        ∀ f : V → ℝ, ∑ z, (∑ k ∈ S, w k z) * f z ^ 2 ≤
          C * (SCTransport.thetaDy G d K A + SCGen.energyP0 G d f + ∑ z, f z ^ 4)

/-- `SCTransport.q4_bounded` (retained (Q4) weights are `≤ C K/R`), verbatim after
`{d : ℕ} (hd : 2 ≤ d)`. -/
def TrQ4BStmt (d : ℕ) : Prop :=
  ∀ (B : ℕ), ∃ C : ℝ, 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ (K c₀ : ℝ) (h W : V → ℝ) (A : Finset V) (k : ℕ) (z : V),
        0 ≤ K → SCTransport.q4Maj G d c₀ B h W (SCTransport.retSet G d K c₀ h W A k) k z ≤
          C * K * (1 / 2 : ℝ) ^ k

/-! ## 2. Targets -/

/-- **POS-U = (F1)** (positive.md §1): "Then `0 ≤ U^τ ≤ U^0 ≤ CG`, `U^0(x,x) ≤ 1+e(x)`,
`f^⊤(U^τ)^{-1}f ≍ 𝓔(f)+Σ_x(m+e'+τ)(x)f(x)²`. The first line is entrywise." The inverse is the
explicit `posM` ("the sum of walk matrices is the inverse of the symmetric matrix …"); the walk
series converges ("Absolute convergence holds by the preceding bound"). -/
def PosUStmt (d : ℕ) : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ τ : V → ℝ, (∀ x, 0 ≤ τ x ∧ τ x ≤ 1) →
        (∀ x y : V, Summable (fun l : ℕ => posUl G d τ l x y)) ∧
        (∀ x y : V, 0 ≤ posU G d τ x y ∧ posU G d τ x y ≤ posU G d 0 x y ∧
          posU G d 0 x y ≤ C * greenFn G d x y) ∧
        (∀ x : V, posU G d 0 x x ≤ 1 + SCPos0.posE G d x) ∧
        (∀ x y : V, posU G d τ x y = posU G d τ y x) ∧
        posM G d τ * posU G d τ = 1 ∧ posU G d τ * posM G d τ = 1 ∧
        (∀ f : V → ℝ, posQ G d τ f ≤ C * dotProduct f (posM G d τ *ᵥ f) ∧
          dotProduct f (posM G d τ *ᵥ f) ≤ C * posQ G d τ f)

/-- **POS-U, diagonal form** (used by (F10) Route B and SC-STATIC (Y6)): `diag τ ≼ C(U^τ)^{-1}`
gives `h^⊤U^τh ≤ C Σ_{τ_x>0} h_x²/τ_x` for `h` supported where `τ > 0` (G2 §3.4: "via
`|h|^⊤U^τ|h| ≤ C Σ h²/τ`"; G2-check §1: "This last step follows from `(U^τ)^{-1} ≽ c·diag τ` by the
variational formula"). -/
def PosUDiagStmt (d : ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ τ : V → ℝ, (∀ x, 0 ≤ τ x ∧ τ x ≤ 1) →
        ∀ h : V → ℝ, (∀ x, τ x = 0 → h x = 0) →
          ∑ x, ∑ y, h x * posU G d τ x y * h y ≤
            C * ∑ x, (if τ x = 0 then 0 else h x ^ 2 / τ x)

/-- **POS-LIN = (F3)** (positive.md §2): "For real `h`, uniformly in `τ`, we claim
`log E_μ e^{h^⊤(σ−E_μσ)} ≤ C(‖τ‖_2²+|h|^⊤U^τ|h|)`." Laws: hard-core on `G` with activities in
`[0, λ_c]` (zero = outside the induced subgraph), `τ ∈ [0,1]^V`. -/
def PosLinStmt (d : ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ lam : V → ℝ, IsSubcrit d lam →
        ∀ τ : V → ℝ, (∀ x, 0 ≤ τ x ∧ τ x ≤ 1) → ∀ h : V → ℝ,
          logMGF (SCProb.hcMu G lam) (linStat G lam h) ≤
            C * (∑ x, τ x ^ 2 + ∑ x, ∑ y, |h x| * posU G d τ x y * |h y|)

/-- **POS-LIN, diagonal form** (SC-STATIC (Y6), R-6: "(F3) at `τ_z = L_z` gives exactly the cost
`C Σ(α²L_zΔ_z² + L_z²)`, via `|h|^⊤U^τ|h| ≤ C Σ h²/τ`"). -/
def PosLinDiagStmt (d : ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ lam : V → ℝ, IsSubcrit d lam →
        ∀ τ : V → ℝ, (∀ x, 0 ≤ τ x ∧ τ x ≤ 1) → ∀ h : V → ℝ, (∀ x, τ x = 0 → h x = 0) →
          logMGF (SCProb.hcMu G lam) (linStat G lam h) ≤
            C * ∑ x, (τ x ^ 2 + (if τ x = 0 then 0 else h x ^ 2 / τ x))

/-- **(F6), case 1** (positive.md (F6) with transport.md (Q6) case 1: "The origins lie in `A` with
bounded total weight per origin"). Rows with `|K(i,y)| ≤ C_K G_{l_i}(z'_i,y)` at the origin or a
neighbour, any lengths, weights with `Σ_{i : z_i = z} w_i ≤ C₁ 1_A(z)`: the row matrix
`T = |K'|` satisfies (F6) with `Θ = Θ_dy(K, A)`. -/
def PosF6C1Stmt (d : ℕ) : Prop :=
  ∀ (K C₁ CK : ℝ), 1 ≤ K → 0 ≤ C₁ → 0 ≤ CK →
    ∃ CT : ℝ, 0 ≤ CT ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (∀ v, G.degree v ≤ d + 1) → ∀ (A : Finset V) (ι : Type) [Fintype ι] [DecidableEq ι]
          (R : PosRows ι V), RowsKernel G d CK R →
          (∀ z, orgWt R z ≤ C₁ * SCTransport.ind A z) →
            IsF6 G d CT (SCTransport.thetaDy G d K A) (absMat R.mat)

/-- **(F6), case 2** (positive.md (F6) with transport.md (Q6) case 2: "The weights per origin and
scale satisfy (Q4)", retained sources, R-7). -/
def PosF6C2Stmt (d : ℕ) : Prop :=
  ∀ (K C₂ CK : ℝ) (B : ℕ), 0 < K → 0 ≤ C₂ → 0 ≤ CK →
    ∃ CT : ℝ, 0 ≤ CT ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (∀ v, G.degree v ≤ d + 1) → ∀ (c₀ : ℝ) (h W : V → ℝ) (A : Finset V) (S : Finset ℕ)
          (ι : Type) [Fintype ι] [DecidableEq ι] (R : PosRows ι V), RowsKernel G d CK R →
          (∀ i, R.sc i ∈ S) →
          (∀ k ∈ S, ∀ z, orgScWt R k z ≤
            C₂ * SCTransport.q4Maj G d c₀ B h W (SCTransport.retSet G d K c₀ h W A k) k z) →
            IsF6 G d CT (SCTransport.thetaDy G d K A) (absMat R.mat)

/-- **POS-POT = (F7)** (positive.md §3): "Apply bilinear minimax … to obtain a common `η` with
`T^⊤T ≼ C(L+η)`. Use `τ = min(1,η)` … Hence `T^⊤T ≼ C(L+τ)`. Write `X=K'(σ−E_μσ)`,
`J=TU^τT^⊤`. By (F1), `J` has bounded norm, and by (F3) `log E_μ e^{s^⊤X} ≤ C(Θ+|s|^⊤J|s|)`,
`‖E_νX‖² ≤ C(Θ+KL(ν‖μ))`." Stated for every row matrix `K'` whose `|K'|` satisfies (F6)
(`IsF6`; discharged for the (Q6) row classes by `PosF6C1Stmt`, `PosF6C2Stmt`). One `τ` (chosen
from `T` and `Θ` only) serves every law of `𝓜`. -/
def PosPotStmt (d : ℕ) : Prop :=
  ∀ CT : ℝ, 0 ≤ CT → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ Θ : ℝ, 0 ≤ Θ →
        ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (K : ι → V → ℝ), IsF6 G d CT Θ (absMat K) →
          ∃ τ : V → ℝ, (∀ x, 0 ≤ τ x ∧ τ x ≤ 1) ∧ ∑ x, τ x ^ 2 ≤ Θ ∧
            (∀ g : V → ℝ, ∑ i, rowAp (absMat K) g i ^ 2 ≤
              C * (SCGen.energyP0 G d g + ∑ x, τ x * g x ^ 2)) ∧
            (∀ i j, 0 ≤ jMat G d τ (absMat K) i j) ∧
            (∀ s : ι → ℝ, 0 ≤ ∑ i, ∑ j, s i * jMat G d τ (absMat K) i j * s j ∧
              ∑ i, ∑ j, s i * jMat G d τ (absMat K) i j * s j ≤ C * ∑ i, s i ^ 2) ∧
            ∀ lam : V → ℝ, IsSubcrit d lam →
              (∀ s : ι → ℝ, logMGF (SCProb.hcMu G lam) (fun σ => ∑ i, s i * rowX G lam K σ i) ≤
                C * (Θ + ∑ i, ∑ j, |s i| * jMat G d τ (absMat K) i j * |s j|)) ∧
              (∀ ν : (V → Bool) → ℝ, (∀ σ, 0 ≤ ν σ) → ∑ σ, ν σ = 1 →
                (∀ σ, SCProb.hcMu G lam σ = 0 → ν σ = 0) →
                  ∑ i, rowExpect G ν lam K i ^ 2 ≤ C * (Θ + SCProb.kl ν (SCProb.hcMu G lam)))

/-- **POS-SQ = (F9)** (positive.md §4): "for a small enough absolute `c>0`,
`log E_μ exp(c‖X‖²) ≤ C(Θ+Tr J)`" (with `J = TU^τT^⊤` at the potential `τ` of (F7); TRANSPORT-B
then uses `U^τ ≤ U^0` of (F1)). -/
def PosSqStmt (d : ℕ) : Prop :=
  ∀ CT : ℝ, 0 ≤ CT → ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ Θ : ℝ, 0 ≤ Θ →
        ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (K : ι → V → ℝ), IsF6 G d CT Θ (absMat K) →
          ∃ τ : V → ℝ, (∀ x, 0 ≤ τ x ∧ τ x ≤ 1) ∧ ∑ x, τ x ^ 2 ≤ Θ ∧
            ∀ lam : V → ℝ, IsSubcrit d lam →
              Real.log (∑ σ, SCProb.hcMu G lam σ * Real.exp (c * ∑ i, rowX G lam K σ i ^ 2)) ≤
                C * (Θ + Matrix.trace (jMat G d τ (absMat K)))

/-- **POS-NL = (F10)(II)** (positive.md §5, Route B, R-5): "For a real function `B` on feasible
configurations let `h_x` bound its absolute change on every feasible flip at `x`. Uniformly over
the same laws as above, even without a lower bound on positive activities, …
`log E_μ e^{B−E_μB} ≤ C Σ_x h_x^{4/3}`." -/
def PosNLStmt (d : ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ lam : V → ℝ, IsSubcrit d lam →
        ∀ (B : (V → Bool) → ℝ) (h : V → ℝ), (∀ x, 0 ≤ h x) → IsFlipBound G lam B h →
          centLogMGF (SCProb.hcMu G lam) B ≤ C * ∑ x, h x ^ ((4 : ℝ) / 3)

/-! ## 3. Level-1 nodes -/

/-- **[U-EXC]** (F1) first line at `τ = 0` ("It suffices to prove it at `τ=0`"; the excursion
deletion of positive §1): summability, `U^0 ≤ CG`, `U^0(x,x) ≤ 1+e(x)`. -/
def PosUExcStmt (d : ℕ) : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) →
        (∀ x y : V, Summable (fun l : ℕ => posUl G d 0 l x y)) ∧
        (∀ x y : V, posU G d 0 x y ≤ C * greenFn G d x y) ∧
        (∀ x : V, posU G d 0 x x ≤ 1 + SCPos0.posE G d x)

/-- **[U-INV]** (positive.md §1): "the sum of walk matrices is the inverse of the symmetric matrix
with off-diagonals `−s_{xy}/(1−s_{xy}²)` on edges and diagonal `1+Σ_{y∼x}s_{xy}²/(1−s_{xy}²)`. To
check this for a vector of sources, write `u_x` for the total and `u_{xy}` for the total from `y`
with predecessor `x`. Solve `u_{xy}=u_y−s_{xy}u_{yx}` and substitute into
`u_x=f_x+Σ_y s_{xy}u_{xy}`. Absolute convergence holds by the preceding bound." -/
def PosUInvStmt (d : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ v, G.degree v ≤ d + 1) → ∀ τ : V → ℝ, (∀ x, 0 ≤ τ x) →
      (∀ x y : V, Summable (fun l : ℕ => posUl G d τ l x y)) →
        posM G d τ * posU G d τ = 1

/-- **[U-FORM]** (positive.md §1): "Thus the exact edge coefficient on `(f(x)−f(y))²` is
`s_{xy}/(1−s_{xy}²) ≍ 1`. The remaining diagonal at `x` is
`m(x)+Σ_{y∼x}(1/(d+1) − s_{xy}/(1+s_{xy}))`. Each summand is comparable to
`e(x)+e(y)+τ_x+τ_y`. For the upper bound use `τ_y f(x)² ≤ 2τ_y f(y)²+2(f(x)−f(y))²`, and for an
isolated vertex use `m=1`." -/
def PosUFormStmt (d : ℕ) : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ τ : V → ℝ, (∀ x, 0 ≤ τ x ∧ τ x ≤ 1) → ∀ f : V → ℝ,
        posQ G d τ f ≤ C * dotProduct f (posM G d τ *ᵥ f) ∧
          dotProduct f (posM G d τ *ᵥ f) ≤ C * posQ G d τ f

/-- **[F3-CORE]** the bounded case of (F3) at the endpoint of the tilt (positive.md §2: "First
suppose `b=|h|≤1` entrywise … At a vertex query the last update has bounded derivatives, so the
spin mean changes by at most `C(b(v)+Σ_{y∼v}f(y))`. Pairing with `b` costs `CM` … `M ≤
C(b^⊤U^τb+‖τ‖_2²)`"). The tilted law `ν = e^{h^⊤σ}μ/E_μe^{h^⊤σ}` is `hcMu G (λe^h)`. -/
def PosF3CoreStmt (d : ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ lam : V → ℝ, IsSubcrit d lam →
        ∀ τ : V → ℝ, (∀ x, 0 ≤ τ x ∧ τ x ≤ 1) → ∀ h : V → ℝ, (∀ x, |h x| ≤ 1) →
          ∑ v, h v * (hcMean G (tiltAct lam h) v - hcMean G lam v) ≤
            C * (∑ x, τ x ^ 2 + ∑ x, ∑ y, |h x| * posU G d τ x y * |h y|)

/-- **[MINIMAX]** (positive.md §3): "For any positive semidefinite matrix `B` of trace one put
`u_x=√B_{xx}`. Then `Tr(BT^⊤T) ≤ ‖Tu‖² ≤ C(Tr(BL)+max_{η≥0,‖η‖_2≤√Θ}Tr(Bη))` … Apply bilinear
minimax on the two compact convex sets to obtain a common `η` with `T^⊤T ≼ C(L+η)`. Use
`τ=min(1,η)` … Hence `T^⊤T ≼ C(L+τ)`." (Mathlib `Sion.exists_isSaddlePointOn`, G2 S8.) -/
def PosMinimaxStmt (d : ℕ) : Prop :=
  ∀ CT : ℝ, 0 ≤ CT → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ Θ : ℝ, 0 ≤ Θ →
        ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (T : ι → V → ℝ), IsF6 G d CT Θ T →
          ∃ τ : V → ℝ, (∀ x, 0 ≤ τ x ∧ τ x ≤ 1) ∧ ∑ x, τ x ^ 2 ≤ Θ ∧
            ∀ g : V → ℝ, ∑ i, rowAp T g i ^ 2 ≤ C * (SCGen.energyP0 G d g + ∑ x, τ x * g x ^ 2)

/-- **[F8]** (positive.md (F8)), in the generic form used by its proof: a random vector `X` with
`log E e^{s·X} ≤ A + C₀|s|^⊤J|s|` for an entrywise nonnegative positive semidefinite `J` satisfies
`E Π_a X_{i_a}² ≤ e^{A+Ck} E Π_a g_{i_a}²`, `g ∼ N(0,J)`. Source: "For any tuple `I=(i_1,…,i_k)`
with repetitions permitted, we have `E_μ Π_a X_{i_a}² ≤ e^{CΘ+Ck} E Π_a g_{i_a}²`. … Bound each square
by `Cu_a^{-2}exp(u_a|X_{i_a}|)`. Summing over signs and applying (F7) … Tilt the Gaussian … Jensen
after the change of measure". -/
def PosF8Stmt : Prop :=
  ∀ C₀ : ℝ, 0 ≤ C₀ → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (Ω : Type) [Fintype Ω] (μ : Ω → ℝ), (∀ ω, 0 ≤ μ ω) → ∑ ω, μ ω = 1 →
      ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (X : Ω → ι → ℝ) (J : Matrix ι ι ℝ),
        J.PosSemidef → (∀ i j, 0 ≤ J i j) → ∀ A : ℝ, 0 ≤ A →
        (∀ s : ι → ℝ, Real.log (∑ ω, μ ω * Real.exp (∑ i, s i * X ω i)) ≤
          A + C₀ * ∑ i, ∑ j, |s i| * J i j * |s j|) →
        ∀ (k : ℕ) (I : Fin k → ι),
          ∑ ω, μ ω * ∏ a, X ω (I a) ^ 2 ≤ Real.exp (A + C * k) * gaussMom J I

/-- **[F9-EXP]** (positive.md (F9)): "Expanding the exponential with nonnegative terms and using
the bounded norm of `J` now gives, for a small enough absolute `c>0`,
`log E_μ exp(c‖X‖²) ≤ C(Θ+Tr J)`." Generic form: from the product bounds of (F8) and `‖J‖ ≤ C_J`. -/
def PosF9ExpStmt : Prop :=
  ∀ C₈ CJ : ℝ, 0 ≤ C₈ → 0 ≤ CJ → ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
    ∀ (Ω : Type) [Fintype Ω] (μ : Ω → ℝ), (∀ ω, 0 ≤ μ ω) → ∑ ω, μ ω = 1 →
      ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (X : Ω → ι → ℝ) (J : Matrix ι ι ℝ),
        J.PosSemidef → (∀ s : ι → ℝ, ∑ i, ∑ j, s i * J i j * s j ≤ CJ * ∑ i, s i ^ 2) →
        ∀ A : ℝ, 0 ≤ A →
        (∀ (k : ℕ) (I : Fin k → ι),
          ∑ ω, μ ω * ∏ a, X ω (I a) ^ 2 ≤ Real.exp (A + C₈ * k) * gaussMom J I) →
          Real.log (∑ ω, μ ω * Real.exp (c * ∑ i, X ω i ^ 2)) ≤ A + C * Matrix.trace J

/-- `B` with the coordinates of flip bound `> 1` set to zero (positive.md §5: "For `h_x>1` set
those coordinates to zero in `B`"). -/
def truncB {V : Type*} (h : V → ℝ) (B : (V → Bool) → ℝ) : (V → Bool) → ℝ :=
  fun σ => B (fun x => σ x && decide (h x ≤ 1))

/-- The flip bounds of `truncB`: `h_x` where `h_x ≤ 1`, zero elsewhere. -/
def truncH {V : Type*} (h : V → ℝ) : V → ℝ := fun x => if h x ≤ 1 then h x else 0

/-- **[NL-RED]** (positive.md §5, last sentences): "For `h_x>1` set those coordinates to zero in
`B`, at cost at most `2Σ_{h_x>1}h_x` in the centered log moment." -/
def PosNLRedStmt (d : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    ∀ lam : V → ℝ, (∀ x, 0 ≤ lam x) → ∀ (B : (V → Bool) → ℝ) (h : V → ℝ), (∀ x, 0 ≤ h x) →
      IsFlipBound G lam B h →
        IsFlipBound G lam (truncB h B) (truncH h) ∧
        centLogMGF (SCProb.hcMu G lam) B ≤
          centLogMGF (SCProb.hcMu G lam) (truncB h B) + 2 * ∑ x ∈ univ.filter (fun x => 1 < h x), h x

/-- **[NL-CORE]** (F10)(II) for flip bounds `h ≤ 1` (positive.md §5: "First suppose `h≤1` … Choose
`τ_x=h_x^{2/3}` and use (F1) to obtain the second"; Route B: `ρ = τ = h^{2/3}`). -/
def PosNLCoreStmt (d : ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ lam : V → ℝ, IsSubcrit d lam →
        ∀ (B : (V → Bool) → ℝ) (h : V → ℝ), (∀ x, 0 ≤ h x ∧ h x ≤ 1) → IsFlipBound G lam B h →
          centLogMGF (SCProb.hcMu G lam) B ≤ C * ∑ x, h x ^ ((4 : ℝ) / 3)

/-! ## 4. Level-2 nodes (inputs of [F3-CORE] and [NL-CORE]) -/

/-- **[F2]** (positive.md (F2)): "Write `G^τ` for the simple-path kernel with weight
`d^{-l}Π_{x∈π}e^{-τ_x}` … For `f≥0`, `f^⊤G^τf ≤ C f^⊤U^τf`." -/
def PosG2Stmt (d : ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ τ : V → ℝ, (∀ x, 0 ≤ τ x ∧ τ x ≤ 1) →
        ∀ f : V → ℝ, (∀ x, 0 ≤ f x) →
          ∑ x, ∑ y, f x * greenTau G d τ x y * f y ≤ C * ∑ x, ∑ y, f x * posU G d τ x y * f y

/-- **[F4]** (positive.md (F4); relocated to C5T in CORRECTED-DAG (NEW-3) but not covered by the
snang targets, SCANG-design §7 item 5 "Segment/secant forms ((F4) of positive.md …) are not
covered"): on every compact child range `[0,p̄]`, `p̄ < 1`, there are `1<q<2`, `c>0`, `C₄` with the
update inequality. Source: "Indeed keep the old parent activity first. By (C5) and its squared
deficit, interpolating the row norm to a power `p'` strictly between `2` and `p_*` gives a deficit
at least a constant times squared distance to the neutral angles. … The integrated squared distance
is at least `Σ_i z_i²/12`. Hölder with `q=p'/(p'−1)` gives (F4) without the source in this first
step. Changing the parent activity costs at most `b(v)/2`, and the cubic map is Lipschitz on this
compact interval." -/
def PosF4Stmt (d : ℕ) : Prop :=
  ∀ pbar : ℝ, 0 ≤ pbar → pbar < 1 →
    ∃ q c C₄ : ℝ, 1 < q ∧ q < 2 ∧ 0 < c ∧ 0 ≤ C₄ ∧ IsF4 d pbar q c C₄

/-- **[EXT-SUP]** (positive.md §2): "These numbers are uniformly bounded by the constant
supersolution … Then `u+cu³ ≤ C b_head+(Nu^q)^{1/q}` by forgetting the exclusions of the first
step." (`SCGen.IsDartSuper`, the DART-ENERGY hypothesis.) -/
def PosExtSupStmt (d : ℕ) : Prop :=
  ∀ q c C₄ : ℝ, 1 < q → q < 2 → 0 < c → 0 ≤ C₄ → ∃ U₀ : ℝ, 0 ≤ U₀ ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ b : V → ℝ, (∀ x, 0 ≤ b x ∧ b x ≤ 1) →
        (∀ x y : V, G.Adj x y → 0 ≤ extDart G d q c C₄ b x y ∧ extDart G d q c C₄ b x y ≤ U₀) ∧
        SCGen.IsDartSuper G d q c (fun v => C₄ * b v) (extDart G d q c C₄ b)

/-- **[EXT-DOM]** (positive.md §2): "These numbers … dominate the angle changes on every deletion
tree upon arrival on the same dart. This follows by monotonicity and forgetting previous
exclusions." Deletion tree = the ordered-deletion recursion of ORDERED-PATH (`SCGen.occf` on induced
subproblems `T`; the arrival dart is `x → v` with `x` deleted, and every earlier vertex of the
history is deleted). -/
def PosExtDomStmt (d : ℕ) : Prop :=
  ∀ q c C₄ : ℝ, 1 < q → q < 2 → 0 < c → 0 ≤ C₄ → IsF4 d (pbarPos d) q c C₄ →
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ lam : V → ℝ, IsSubcrit d lam →
        ∀ h b : V → ℝ, (∀ x, |h x| ≤ b x ∧ b x ≤ 1) →
          ∀ (T : Finset V) (v x : V) (rest : List V), v ∈ T → G.Adj x v →
            (∀ y ∈ x :: rest, y ∉ T) → (v :: x :: rest).Nodup →
              |angY (SCGen.occf G (tiltAct lam h) T v) - angY (SCGen.occf G lam T v)| ≤
                extU G d q c C₄ b (v :: x :: rest)

/-- **[QUERY]** (positive.md §2): "At a vertex query the last update has bounded derivatives, so
the spin mean changes by at most `C(b(v)+Σ_{y∼v}f(y))`." (Here with the dart values `u_{v→y}`,
which are at most `f(y)`.) -/
def PosQueryStmt (d : ℕ) : Prop :=
  ∀ q c C₄ : ℝ, 1 < q → q < 2 → 0 < c → 0 ≤ C₄ → IsF4 d (pbarPos d) q c C₄ →
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (∀ v, G.degree v ≤ d + 1) → ∀ lam : V → ℝ, IsSubcrit d lam →
          ∀ h b : V → ℝ, (∀ x, |h x| ≤ b x ∧ b x ≤ 1) → ∀ v : V,
            |hcMean G (tiltAct lam h) v - hcMean G lam v| ≤
              C * (b v + ∑ y ∈ G.neighborFinset v, extDart G d q c C₄ b v y)

/-- **[F5]** (positive.md (F5)): "Consequently `𝓔(f)+Σmf²+Σf⁴ ≤ CM`. … This proves (F5) for the
maximum. Adding `b` costs `CΣb² ≤ CM`." (From DART-ENERGY `SCGen.dart_energy` and [EXT-SUP].) -/
def PosF5Stmt (d : ℕ) : Prop :=
  ∀ q c C₄ : ℝ, 1 < q → q < 2 → 0 < c → 0 ≤ C₄ → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ b : V → ℝ, (∀ x, 0 ≤ b x ∧ b x ≤ 1) →
        SCGen.energyP0 G d (fPos G d q c C₄ b) +
            ∑ v, SCGen.degDefect G d v * fPos G d q c C₄ b v ^ 2 +
            ∑ v, fPos G d q c C₄ b v ^ 4 ≤ C * mPos G d q c C₄ b

/-- **[CYCLE]** the cycle estimate after (F5) (positive.md §2): "To pay the cycle term in (F1), use
the simple-extension trees before forgetting exclusions. … Thus
`Σe'f² ≤ C(‖b‖²+B^⊤G^τB) ≤ C(b^⊤U^τb+‖τ‖_2√M)`." -/
def PosCycleStmt (d : ℕ) : Prop :=
  ∀ q c C₄ : ℝ, 1 < q → q < 2 → 0 < c → 0 ≤ C₄ → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ τ : V → ℝ, (∀ x, 0 ≤ τ x ∧ τ x ≤ 1) →
        ∀ b : V → ℝ, (∀ x, 0 ≤ b x ∧ b x ≤ 1) →
          ∑ x, SCPos0.posE' G d x * fPos G d q c C₄ b x ^ 2 ≤
            C * (∑ x, ∑ y, b x * posU G d τ x y * b y +
              Real.sqrt (∑ x, τ x ^ 2) * Real.sqrt (mPos G d q c C₄ b))

/-- **[NL-CHAIN]** (positive.md §5): "Put `v=U^τh`, and use independent exponential reveal times
with rates `ρ_x` … They are independent of all spins. … The spins of rate zero need not be revealed,
since the remaining restrictions of `B` are constant by connectivity of feasible flips. … By the
entropy chain rule for the random reveal order,
`log E_μe^{B−E_μB}=KL(μ‖ν) ≤ C∫_0^∞Σ_xρ_xEa_t(x)²dt`" (here the chain rule itself, with the
conditional Bernoulli entropies; `[NL-STEP]` bounds them by `a_t(x)²`). -/
def PosNLChainStmt (d : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    ∀ lam : V → ℝ, (∀ x, 0 ≤ lam x) → ∀ (B : (V → Bool) → ℝ) (h ρ : V → ℝ), (∀ x, 0 ≤ h x) →
      IsFlipBound G lam B h → (∀ x, 0 ≤ ρ x) → (∀ x, 0 < h x → 0 < ρ x) →
        ENNReal.ofReal (SCProb.kl (SCProb.hcMu G lam) (SCProb.tilt (SCProb.hcMu G lam) B)) ≤
          ∫⁻ t in Set.Ioi (0 : ℝ),
            ENNReal.ofReal (klCondInt (SCProb.hcMu G lam) (SCProb.tilt (SCProb.hcMu G lam) B) ρ t)

/-- **[NL-STEP]** (positive.md §5): "Under any further feasible conditioning on fixed spins, compare
the available-site probabilities in these two laws. Each directed update under `ν` has the usual
child factors, with the parent activity multiplied by a factor between `e^{−h_x}` and `e^{h_x}`. …
Thus (F4) applies throughout. … the conditional Bernoulli relative entropy in either direction is
at most `C` times the squared angle change … For a remaining vertex `x` the angle change is bounded
by `a_t(x)=C(h_x+Σ_{y∼x, y∈J_t}u^{J_t}_{x→y})`." -/
def PosNLStepStmt (d : ℕ) : Prop :=
  ∀ q c C₄ : ℝ, 1 < q → q < 2 → 0 < c → 0 ≤ C₄ → IsF4 d (pbarPos d) q c C₄ →
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (∀ v, G.degree v ≤ d + 1) → ∀ lam : V → ℝ, IsSubcrit d lam →
          ∀ (B : (V → Bool) → ℝ) (h : V → ℝ), (∀ x, 0 ≤ h x ∧ h x ≤ 1) → IsFlipBound G lam B h →
            ∀ (J : Finset V) (x : V) (σ : V → Bool), x ∈ J → 0 < SCProb.hcMu G lam σ →
              bernKL (condOcc (SCProb.hcMu G lam) J x σ)
                  (condOcc (SCProb.tilt (SCProb.hcMu G lam) B) J x σ) ≤
                C * aBound G d q c C₄ h J x ^ 2

/-- **[NL-EARLY]** (positive.md §5): "Through time one, replace the graph in these upper bounds by
the entire graph. Using (F5), the comparison of `ρ` above and the cycle estimate after (F5), the
cost is at most `C(Σ_xρ_xf(x)²+𝓔(f)) ≤ C(‖τ‖_2²+h^⊤U^τh)`" (Route B: `ρ = τ`). -/
def PosNLEarlyStmt (d : ℕ) : Prop :=
  ∀ q c C₄ : ℝ, 1 < q → q < 2 → 0 < c → 0 ≤ C₄ → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ h τ : V → ℝ, (∀ x, 0 ≤ h x ∧ h x ≤ 1) →
        (∀ x, 0 ≤ τ x ∧ τ x ≤ 1) →
          ∫⁻ t in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (aInt G d q c C₄ h τ t) ≤
            ENNReal.ofReal (C * (∑ x, τ x ^ 2 + ∑ x, ∑ y, h x * posU G d τ x y * h y))

/-- **[NL-LATE]** (positive.md §5): "For `t≥1`, unroll the extension tree at zero discount as in
§2, keeping the predecessor in the first step. … The survival probability is
`exp(−tΣ_{y∈π}ρ_y)`. … `Σ_xρ_xEa_t(x)² ≤ CΣ_y(Sρ)(y)h_y(Sh)(y) ≤ Ct^{-2}Σ_{ρ_y>0}h_y²/ρ_y`." -/
def PosNLLateStmt (d : ℕ) : Prop :=
  ∀ q c C₄ : ℝ, 1 < q → q < 2 → 0 < c → 0 ≤ C₄ → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ h ρ : V → ℝ, (∀ x, 0 ≤ h x ∧ h x ≤ 1) →
        (∀ x, 0 ≤ ρ x ∧ ρ x ≤ 1) → (∀ x, ρ x = 0 → h x = 0) →
          ∫⁻ t in Set.Ioi (1 : ℝ), ENNReal.ofReal (aInt G d q c C₄ h ρ t) ≤
            ENNReal.ofReal (C * ∑ x, (if ρ x = 0 then 0 else h x ^ 2 / ρ x))

end CritFPTAS.SCPositive
