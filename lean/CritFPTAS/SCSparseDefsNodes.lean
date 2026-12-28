import CritFPTAS.SCSparseDefs

/-!
# SPARSE-CORE (obligation `scsparse`): node statements as propositions (sorry-free)

Design report: `formalization/reports/SCSPARSE-design.md` §§3–4. Each `<Node>Stmt` is the frozen
statement of one node of the DAG; the template `SCSparseNodes.lean` states the node theorems with these
types (docstrings quote the source), node proof files import only this module and prove
`<node>_proof : <Node>Stmt`.

* generic analytic nodes (no graph): `BilinStmt` (§6 "`F∂_ijF − ∂_iF∂_jF` is independent of both"),
  `LogSegStmt` (G4 L7), `TaylorStmt` ((S4) ⇒ (S5)), `RestoreStmt` (§6: (S13) and the one-site bounds ⇒
  (S4));
* algebraic nodes on the labelled function: `FwAffStmt` (`F_ω` multiaffine, `F_ω(u) = 1`), `FwZfStmt`
  (`F_ω` as a complex-activity partition function), `HessCovStmt` (§5 "the off-diagonal derivative is the
  spin covariance times the differences of `X_h/ℓ_{u_h}`");
* geometric nodes: `KFarStmt` (chords far from the test roots are deep);
* analytic nodes on the sparse graph: `OneSiteStmt` (§2 end), `PERefStmt` (PE(b)), `PEVarStmt` (PE(a)),
  `PERowStmt` (the row estimate of (S13));
* the glue `CoreDetStmt` (the deterministic conclusions `CoreAt` from the error budget).
The export-level nodes (`S6Stmt`, `KRowStmt`, `S7Stmt`, `RPCStmt`, `ZFStmt`, `S8Stmt`, `ShortStmt`,
`S10Stmt`, `FwCondStmt`) are in `SCSparseDefs.lean`.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CritFPTAS
namespace SCSparse

open Finset Walks SimpleGraph SCGreen SCForest SCObs SCClock SCArms

/-! ## Generic analytic nodes -/

/-- **[BILIN]** (sparse.md §6: "At fixed other labels the function `F_ω` is bilinear in `y_i, y_j` with
constant term understood. Thus `F_ω∂_{ij}F_ω − ∂_iF_ω∂_jF_ω` is independent of both"). -/
def BilinStmt : Prop :=
  ∀ {V : Type} [DecidableEq V] (Y' : Finset V) (F : (V → ℂ) → ℂ), IsMultiAffine Y' F →
    ∀ i ∈ Y', ∀ j ∈ Y', i ≠ j → ∀ y y' : V → ℂ, (∀ v, v ≠ i → v ≠ j → y' v = y v) →
      F y * d2Part F i j y - dPart F i y * dPart F j y =
        F y' * d2Part F i j y' - dPart F i y' * dPart F j y'

/-- **[LOG-SEG]** (G4 L7 [RIGOROUS]: "`F_ω` is a polynomial, multiaffine in finitely many variables, and
nonzero on the convex domain. Define `f(y) := ∫₀¹⟨∇F/F(u+θ(y−u)), y−u⟩dθ`. Then `e^f = F` by uniqueness for
the linear ODE along the segment"; sparse.md:96 "The convex label domain therefore admits the specified
logarithm"). -/
def LogSegStmt : Prop :=
  ∀ {V : Type} [DecidableEq V] (Y' : Finset V) (F : (V → ℂ) → ℂ) (u : V → ℝ) (τ : ℝ),
    IsMultiAffine Y' F → F (cl u) = 1 → (∀ i ∈ Y', 0 ≤ u i ∧ u i ≤ 1) →
    (∀ y, InDom τ Y' y → F y ≠ 0) →
    ∀ y, InDom τ Y' y → Complex.exp (logSeg F Y' (cl u) y) = F y

/-- **[TAYLOR]** (sparse.md:60–66: "Consequently on the same domain `f_ω(y)=⟨μ,y−u⟩+½(y−u)ᵀN(y−u)+R_ω(y)`,
`|R_ω(y)| ≤ CA_ω‖y−u‖²_∞`, `‖∇R_ω(y)‖₁ ≤ CA_ω‖y−u‖_∞`. All these pairings are bilinear. The bounds in
(S5) follow by integration on straight segments"): the shape (S4) implies the shape (S5). -/
def TaylorStmt : Prop :=
  ∀ (τ C₀ : ℝ), 0 < τ → 0 ≤ C₀ → ∃ C : ℝ, 0 ≤ C ∧
    ∀ {V : Type} [DecidableEq V] (Y' : Finset V) (F : (V → ℂ) → ℂ) (u : V → ℝ)
      (N K : V → V → ℝ) (Bω : ℝ) (E : V → V → ℝ) (s : V → ℝ),
      IsMultiAffine Y' F → F (cl u) = 1 → (∀ i ∈ Y', 0 ≤ u i ∧ u i ≤ 1) →
      (∀ y, InDom τ Y' y → F y ≠ 0) →
      S4Shape Y' F (cl u) N K τ C₀ Bω E s →
        S5Shape Y' F (cl u) N τ C (Bω + ∑ i ∈ Y', ‖gradLog F i (cl u)‖ ^ 2)

/-- **[RESTORE]** (sparse.md §6: "Using the one-site ratio bounds of §2 gives `|∂_ijf_ω(y)| ≤
C(K_ij+E'_ij)`, `b_i' = Σ_{j≠i}(K_ij+E'_ij)`. By (S6), (S13) the `b_i'` are bounded and `Σ_i(b_i')² ≤
CB_ω`. Vary the coordinates other than `i` along a straight segment and then vary `i` by the affine
formula. This gives `|∂_if_ω| ≤ s_i = C(|μ_i|+b_i')`. The log ratio incurred in varying just `i,j` is at
most `C(s_i+s_j)`. Hence one can take `E_ij = E'_ij + C(s_i+s_j)(K_ij+E'_ij)` (`i≠j`), `E_ii = s_i²` … The
additional sum is at most `C Σ_i s_ib_i' + Σ_is_i² ≤ CA_ω`, and every row is still bounded. This proves
(S4)"), together with the separated form used by chain.md (R1) ("The remaining row sums of `E` are
uniformly small and their total is `O(A)` by (S4), including the diagonal `E_ii = s_i²`"): if all rows
of `K + E'` are at most `ε` and `Σ_i(Σ_jK_ij)² ≤ εB_ω` then `b_i ≤ Cε`, `s_i ≤ C(|μ_i|+ε)`,
`Σ b_i² ≤ CεA_ω`. -/
def RestoreStmt : Prop :=
  ∀ (τ C₀ : ℝ), 0 < τ → 0 ≤ C₀ → ∃ C : ℝ, 0 ≤ C ∧
    ∀ {V : Type} [DecidableEq V] (Y' : Finset V) (F : (V → ℂ) → ℂ) (u : V → ℝ)
      (N K E' : V → V → ℝ) (Bω : ℝ),
      IsMultiAffine Y' F → F (cl u) = 1 → (∀ i ∈ Y', 0 ≤ u i ∧ u i ≤ 1) →
      (∀ y, InDom τ Y' y → F y ≠ 0) →
      (∀ y y' : V → ℂ, InDom τ Y' y → InDom τ Y' y' → ∀ i ∈ Y', (∀ v ∈ Y', v ≠ i → y' v = y v) →
        ‖F y'‖ ≤ C₀ * ‖F y‖) →
      (∀ y, InDom τ Y' y → ∀ i ∈ Y', ‖gradLog F i y‖ ≤ C₀) →
      (∀ i j, 0 ≤ K i j) → (∀ i j, K i j = K j i) → (∀ i j, |N i j| ≤ K i j) → (∀ i, N i i = 0) →
      (∀ i j, 0 ≤ E' i j) → (∀ i j, E' i j = E' j i) →
      (∀ i ∈ Y', ∀ j ∈ Y', i ≠ j → ∀ y, InDom τ Y' y → y i = cl u i → y j = cl u j →
        ‖hessLog F i j y - (N i j : ℂ)‖ ≤ E' i j) →
      (∀ i ∈ Y', ∑ j ∈ Y'.erase i, (K i j + E' i j) ≤ C₀) →
      0 ≤ Bω → ∑ i ∈ Y', ∑ j ∈ Y'.erase i, E' i j ≤ C₀ * Bω →
      ∑ i ∈ Y', (∑ j ∈ Y'.erase i, K i j) ^ 2 ≤ C₀ * Bω →
      ∃ (E : V → V → ℝ) (s : V → ℝ), S4Shape Y' F (cl u) N K τ C Bω E s ∧
        ∀ ε : ℝ, 0 ≤ ε → (∀ i ∈ Y', ∑ j ∈ Y'.erase i, (K i j + E' i j) ≤ ε) →
          ∑ i ∈ Y', (∑ j ∈ Y'.erase i, K i j) ^ 2 ≤ ε * Bω →
          (∀ i ∈ Y', ∑ j ∈ Y'.erase i, (K i j + E i j) ≤ C * ε) ∧
          (∀ i ∈ Y', s i ≤ C * (‖gradLog F i (cl u)‖ + ε)) ∧
          ∑ i ∈ Y', (∑ j ∈ Y'.erase i, (K i j + E i j)) ^ 2 ≤
            C * ε * (Bω + ∑ i ∈ Y', ‖gradLog F i (cl u)‖ ^ 2)

/-! ## Algebraic nodes on the labelled function -/

/-- **[FW-AFF]** (sparse.md:19 "Thus `f_ω(u)=0` and `∂_if_ω(u)=μ_i`"; G4 L7 "`F_ω` is a polynomial,
multiaffine in finitely many variables"): `F_ω` depends only on the test labels, is affine in each of
them, and `F_ω(u) = 1` for nonnegative activities and reference labels in `[0,1)`. -/
def FwAffStmt (d : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj] (X : Finset V)
    (u : V → ℝ) (Y' D ω : Finset V),
    IsMultiAffine Y' (Fw H X d u Y' D ω) ∧
      ((∀ v, 0 ≤ extAct d X u v) → (∀ i ∈ Y', 0 ≤ u i ∧ u i < 1) → Fw H X d u Y' D ω (cl u) = 1)

/-- **[FW-ZF]** (sparse.md:13 "root factors `ℓ_{u_i}`, that is, root activities
`λ_c(1−u_i)/(1+u_i/(d−1))`"; :91 "Choose a square root of each activity close to that at a nearest real
label"): the numerator of `F_ω` is the vacancy prefactor `∏ ℓ_{y_i}(0)/ℓ_{u_i}(0)` times the hard-core
partition function of `J` at the complex root activities `rootActC(y_i)`. -/
def FwZfStmt (d : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj] (X : Finset V)
    (u : V → ℝ) (Y' D ω : Finset V),
    (∀ i ∈ Y', i ∈ X ∧ u i ≠ 1 ∧ ellC d (u i : ℂ) false ≠ 0) →
    ∀ y : V → ℂ, (∀ i ∈ Y', ellC d (y i) false ≠ 0) →
      fNum H X d u Y' D ω y =
        (∏ i ∈ Y', ellC d (y i) false / ellC d (u i : ℂ) false) *
          SCGen.Zf H (actLab X d u Y' y) (jSet H (extAct d X u) D ω)

/-- **[HESS-COV]** (sparse.md:206: "The off-diagonal derivative `∂_ijf_ω` is the spin covariance times the
differences of `X_h/ℓ_{u_h}` at the two spin values for `h=i,j` … This computation is valid algebraically
at complex values of the other labels"): `∂_ijf_ω(y) = κ(y_i)κ(y_j) Cov_{J,y}(σ_i,σ_j)` at the complex
activities `actLab y`. -/
def HessCovStmt (d : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj] (X : Finset V)
    (u : V → ℝ) (Y' D ω : Finset V),
    (∀ i ∈ Y', i ∈ X ∧ 0 ≤ u i ∧ u i < 1) → (∀ v, 0 ≤ extAct d X u v) →
    (∀ i ∈ Y', i ∈ jSet H (extAct d X u) D ω) →
    ∀ y : V → ℂ, (∀ i ∈ Y', ellC d (y i) false ≠ 0) →
      SCGen.Zf H (actLab X d u Y' y) (jSet H (extAct d X u) D ω) ≠ 0 →
      ∀ i ∈ Y', ∀ j ∈ Y', i ≠ j → y i ≠ 1 → y j ≠ 1 →
        hessLog (Fw H X d u Y' D ω) i j y =
          kappaC d (y i) * kappaC d (y j) *
            SCGen.covf H (actLab X d u Y' y) (jSet H (extAct d X u) D ω) i j

/-! ## Geometric node -/

/-- **[K-FAR]** (chain.md:25 "The nominal `K` has exponentially small maximum row sum and sum of squared
rows at most `o_m(1)Z'` by summing the depth estimates of (S6) from `m` onwards"): if every walk from a
test root to a chord endpoint has length `≥ m`, the chords counted by `K_ij` (`i,j` test roots) have
edge depth `≥ m`. -/
def KFarStmt (d : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (H : SimpleGraph V) (X : Finset V) (par : V → Option V),
    IsBFSForest H X par → ∀ Y' : Finset V, Y' ⊆ X → ∀ m : ℕ, ChordFar H X par Y' m →
      ∀ i ∈ Y', ∀ j ∈ Y', KMat H X d par 0 i j = KMat H X d par m i j

/-! ## Analytic nodes on the sparse graph -/

/-- **[ONE-SITE]** (sparse.md:100: "Also, altering one root label arbitrarily within the domain changes
`F_ω` by a ratio of modulus between two positive constants. To see this, isolate this site in the
partition sum. Apart from a common prefactor it contributes the sum of `1+y_i/(d−1)` and `λ_c(1−y_i)`
times a product of child vacancies. Each of the latter is uniformly close to a real vacancy by the same
recursion. This also bounds every score `|∂_if_ω|` by a constant"; :96 "the partition function is nonzero
by deletion"). -/
def OneSiteStmt (d : ℕ) : Prop :=
  ∀ a : ℝ, 0 < a → ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∃ τ C : ℝ, 0 < τ ∧ 0 ≤ C ∧
  ∀ (V : Type) [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj] (X : Finset V)
    (par : V → Option V), (∀ v, H.degree v ≤ d + 1) → IsBFSForest H X par →
    ∀ Y' Y : Finset V, Y' ⊆ Y → Y ⊆ X → FarFromD H (crowdSet H X par L) Y' →
    ∀ u : V → ℝ, LabelsAdm a X Y' Y u → ∀ ω : Finset V,
      (∀ y, InDom τ Y' y → Fw H X d u Y' (crowdSet H X par L) ω y ≠ 0) ∧
      (∀ y y' : V → ℂ, InDom τ Y' y → InDom τ Y' y' → ∀ i ∈ Y', (∀ v ∈ Y', v ≠ i → y' v = y v) →
        ‖Fw H X d u Y' (crowdSet H X par L) ω y'‖ ≤ C * ‖Fw H X d u Y' (crowdSet H X par L) ω y‖) ∧
      (∀ y, InDom τ Y' y → ∀ i ∈ Y', ‖gradLog (Fw H X d u Y' (crowdSet H X par L) ω) i y‖ ≤ C)

/-- **[PE-REF]** = PE(b) (G4 L1 "(b) Reference. `Σ_{i≠j}|∂_ijf(u) − N_ij| ≤ CB_ω`"; sparse.md §5: "the
error from using (S10) at reference occupancies is at most `Cg_xg_y(e^{C'(α_x+α_y)}−1)`. When an arm is
unusable, a zero term costs only the corresponding nominal weight … Keeping the parity sign of the path
gives exactly (S1)"; multiple crossings "`C Σ_{t≥1} e^{c_*t/2}⟨h_t,M_th_t⟩ ≤ CB_ω`"), deterministic: the
error budget is the left side of (S9) at `(A, δ)` plus `Σ_t e^{−κt}W_t` ("The constants in (S9) can
therefore be prescribed before increasing `L` for the last time": `A ≥ A₀`, `δ ≤ δ₀` first, then `L`). -/
def PERefStmt (d : ℕ) : Prop :=
  ∀ a : ℝ, 0 < a → ∃ A₀ δ₀ : ℝ, 0 < A₀ ∧ 0 < δ₀ ∧ ∀ A δ : ℝ, A₀ ≤ A → 0 < δ → δ ≤ δ₀ →
  ∃ κ : ℝ, 0 < κ ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∃ C : ℝ, 0 ≤ C ∧
  ∀ (V : Type) [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj] (X : Finset V)
    (par : V → Option V), (∀ v, H.degree v ≤ d + 1) → IsBFSForest H X par →
    ∀ Y' Y : Finset V, Y' ⊆ Y → Y ⊆ X → FarFromD H (crowdSet H X par L) Y' →
    ∀ u : V → ℝ, LabelsAdm a X Y' Y u → ∀ ω : Finset V,
      ∑ i ∈ Y', ∑ j ∈ Y'.erase i,
          ‖hessLog (Fw H X d u Y' (crowdSet H X par L) ω) i j (cl u) - (NMat H X d par i j : ℂ)‖ ≤
        C * peBudget H X d par u Y' Y (crowdSet H X par L) A δ κ ω

/-- **[PE-VAR]** = PE(a) (G4 L1 "(a) Variation. `Σ_{i≠j} sup_{y: y_i=u_i, y_j=u_j}|∂_ijf(y) − ∂_ijf(u)|
≤ CΣ_{single crossings}κ g_xg_y(e^{C'(α_x+α_y)}−1) + (multi-crossing tail). Here `κ = 1` in general, and
`κ = e^{−cm}` when every changed root lies beyond `W_*∖e` at distance `≥ m`"; sparse.md (S13)
"`E'_ij = sup_{y: y_i=u_i, y_j=u_j}|∂_ijf_ω(y)−N_ij|`, `Σ_{i≠j}E'_ij ≤ CB_ω`"; chain.md (R1) "By (S8) the
change in the logarithms of the factors of the path … costs at most `Ce^{−cm}(α_x+α_y)` … For `l ≥ m/2`
the tail of that proof already costs `o_m(1)B_ω`"): under `ChordFar m`, a variation matrix with total
`≤ Ce^{−cm}` times the budget. -/
def PEVarStmt (d : ℕ) : Prop :=
  ∀ a : ℝ, 0 < a → ∃ A₀ δ₀ : ℝ, 0 < A₀ ∧ 0 < δ₀ ∧ ∀ A δ : ℝ, A₀ ≤ A → 0 < δ → δ ≤ δ₀ →
  ∃ κ : ℝ, 0 < κ ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∃ τ c C : ℝ, 0 < τ ∧ 0 < c ∧ 0 ≤ C ∧
  ∀ (V : Type) [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj] (X : Finset V)
    (par : V → Option V), (∀ v, H.degree v ≤ d + 1) → IsBFSForest H X par →
    ∀ Y' Y : Finset V, Y' ⊆ Y → Y ⊆ X → FarFromD H (crowdSet H X par L) Y' →
    ∀ u : V → ℝ, LabelsAdm a X Y' Y u → ∀ ω : Finset V, ∀ m : ℕ, ChordFar H X par Y' m →
      ∃ Ev : V → V → ℝ, (∀ i j, 0 ≤ Ev i j) ∧
        (∀ i ∈ Y', ∀ j ∈ Y', i ≠ j → ∀ y, InDom τ Y' y → y i = cl u i → y j = cl u j →
          ‖hessLog (Fw H X d u Y' (crowdSet H X par L) ω) i j y -
              hessLog (Fw H X d u Y' (crowdSet H X par L) ω) i j (cl u)‖ ≤ Ev i j) ∧
        ∑ i ∈ Y', ∑ j ∈ Y'.erase i, Ev i j ≤
          C * Real.exp (-(c * m)) * peBudget H X d par u Y' Y (crowdSet H X par L) A δ κ ω

/-- **[PE-ROW]** (sparse.md §5, last paragraph: "For the row estimate of (S13) one can avoid all arm
comparisons. For any number of crossings the reference product contributes at most `Ce^{−cl}` to the row
at a fixed path length `l`, by Cauchy–Schwarz with (C5) and the root-path count of §2 … The complex
product is bounded pointwise by `Ce^{Cl/L}` times the same reference product … Thus there is a common
bounded row sum"; chain.md (R1) "All routes between two retained roots have length at least `m`. The last
row estimate of (S13) therefore has an exponentially small tail"). -/
def PERowStmt (d : ℕ) : Prop :=
  ∀ a : ℝ, 0 < a → ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∃ τ c C : ℝ, 0 < τ ∧ 0 < c ∧ 0 ≤ C ∧
  ∀ (V : Type) [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj] (X : Finset V)
    (par : V → Option V), (∀ v, H.degree v ≤ d + 1) → IsBFSForest H X par →
    ∀ Y' Y : Finset V, Y' ⊆ Y → Y ⊆ X → FarFromD H (crowdSet H X par L) Y' →
    ∀ u : V → ℝ, LabelsAdm a X Y' Y u → ∀ ω : Finset V, ∀ m : ℕ, ChordFar H X par Y' m →
      ∃ Rw : V → V → ℝ, (∀ i j, 0 ≤ Rw i j) ∧
        (∀ i ∈ Y', ∀ j ∈ Y', i ≠ j → ∀ y, InDom τ Y' y → y i = cl u i → y j = cl u j →
          ‖hessLog (Fw H X d u Y' (crowdSet H X par L) ω) i j y‖ ≤ Rw i j) ∧
        ∀ i ∈ Y', ∑ j ∈ Y'.erase i, Rw i j ≤ C * Real.exp (-(c * m))

/-! ## The deterministic glue -/

/-- **[CORE-DET]** (sparse.md §§1–6 assembled at one observation; glue): the arm constants `A, δ` and the
budget rate `κ` first, then the spacing, then for every multiplier `M` the constants `τ, C, c`; on every
graph of maximum degree `d+1` with a breadth-first forest, at every observation `ω` and every error
`B_ω ≥ 1` that dominates the budget (`peBudget ≤ MB_ω`, i.e. (S9) and (S2)) and the depth-resolved square
sums of (S6) (`Σ_i (k_i^{(≥m)})² ≤ M(1+m)²d^{−m}B_ω`), the conclusions `CoreAt` hold. -/
def CoreDetStmt (d : ℕ) : Prop :=
  ∀ a : ℝ, 0 < a → ∃ A δ κ : ℝ, 0 < A ∧ 0 < δ ∧ 0 < κ ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
    ∀ M : ℝ, 0 ≤ M → ∃ τ C c : ℝ, 0 < τ ∧ 0 ≤ C ∧ 0 < c ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
        (X : Finset V) (par : V → Option V), (∀ v, H.degree v ≤ d + 1) → IsBFSForest H X par →
        ∀ Y' Y : Finset V, Y' ⊆ Y → Y ⊆ X → FarFromD H (crowdSet H X par L) Y' →
        ∀ u : V → ℝ, LabelsAdm a X Y' Y u → ∀ (ω : Finset V) (Bω : ℝ), 1 ≤ Bω →
          peBudget H X d par u Y' Y (crowdSet H X par L) A δ κ ω ≤ M * Bω →
          (∀ m : ℕ, ∑ i ∈ X, kStar H X d par m i ^ 2 ≤
            M * ((m : ℝ) + 1) ^ 2 * ((d : ℝ)⁻¹) ^ m * Bω) →
          CoreAt H X d par u Y' (crowdSet H X par L) ω τ C c Bω

end SCSparse
end CritFPTAS
