import CritFPTAS.SCSparseDefsNodes

/-!
# SPARSE-CORE (obligation `scsparse`): round-1 plan sub-node statements (sorry-free)

Design report: `formalization/reports/SCSPARSE-design.md` §12 (parallel proving plan, round 1). This
module contains **only definitions and propositions** (no theorem, no `sorry`): the six sub-nodes split
off by the round-1 planner so that the open nodes can be proved in parallel.

* `KPathStmt d` (**[K-PATH]**, split off [S6]): every directed chord counted by `K_ij` gives a simple
  exterior path from `i` to `j` of the same weight (sparse.md:72 "A directed chord in (S1) gives a
  simple exterior path of length `2r+O(1)` between roots at weight within a constant factor of the
  indicated one. The path identifies the chord since it contains just one"). The charged node [S6]
  then needs only (C4), [K-ROW] and this deterministic comparison.
* `MADerivStmt` (**[MA-DERIV]**, shared by [LOG-SEG], [TAYLOR], [RESTORE]): for a function multiaffine
  in the test labels, the finite differences `dPart` are again multiaffine and are the partial
  derivatives along straight lines (G4 L7: "`F_ω` is a polynomial, multiaffine in finitely many
  variables"; sparse.md:66 "The bounds in (S5) follow by integration on straight segments").

* `PESingleStmt d`, `PEMultiStmt d` (**[PE-SINGLE]**, **[PE-MULTI]**, split off [PE-REF] = PE(b)) and
  `PVSingleStmt d`, `PVMultiStmt d` (**[PV-SINGLE]**, **[PV-MULTI]**, split off [PE-VAR] = PE(a)): the
  ordered-path expansion of `∂_ij f_ω = κ(y_i)κ(y_j)Cov(σ_i,σ_j)` ([HESS-COV]) with
  `Cov = V(p_i) Σ_Γ (−1)^{|Γ|}∏_h p_h^{ord}` (root `SCGen.op_cov`) is split by the number of chord
  traversals of the path: exactly one (sparse.md §5 "For one crossing `e=xy` … the only candidate path
  concatenates the two arms and the chord") and not exactly one (§5 "For two or more crossings";
  paths with no chord do not join two different roots). The objects are the fixed definitions
  `opVerts`, `nChords`, `covSingle`, `covMulti`; the slot order `ord` is universally quantified
  (sparse.md:132 "Fix orders at each subproblem of a descent from `i`, the same for all targets":
  the estimates do not depend on the order). [PE-REF] and [PE-VAR] become glue nodes.

All statements are AI-checked for truth against the source (report §12.3: proof sketches); none implies
a target.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CritFPTAS
namespace SCSparse

open Finset Walks SimpleGraph SCGreen SCForest SCObs SCClock SCArms

/-- **[K-PATH]** (sparse.md:72: "A directed chord in (S1) gives a simple exterior path of length
`2r+O(1)` between roots at weight within a constant factor of the indicated one. The path identifies the
chord since it contains just one"): on every graph with a breadth-first forest, for roots `i ≠ j`, the
absolute chord weight `K_ij` is at most `C` times the simple-path Green function `G^H(i,j)`, and its part
from chords of edge depth exactly `m` (`K^{(≥m)} − K^{(≥m+1)}`) is at most `C` times `G^H_{≤2m+2}(i,j)`
(the path `i → x → y → j` has length `r(x)+r(y)+1 ≤ 2m+2` and weight `d^{−(r(x)+r(y)+1)}`). -/
def KPathStmt (d : ℕ) : Prop := ∃ C : ℝ, 0 ≤ C ∧
  ∀ (V : Type) [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj] (X : Finset V)
    (par : V → Option V), IsBFSForest H X par → ∀ i j : V, i ≠ j →
      KMat H X d par 0 i j ≤ C * greenFn H d i j ∧
      ∀ m : ℕ, KMat H X d par m i j - KMat H X d par (m + 1) i j ≤ C * greenLe H d (2 * m + 2) i j

/-- **[MA-DERIV]** (G4 L7 [RIGOROUS]: "`F_ω` is a polynomial, multiaffine in finitely many variables";
sparse.md:66 "The bounds in (S5) follow by integration on straight segments"; §6 "Vary the coordinates
other than `i` along a straight segment"): if `F` is multiaffine in the labels `Y'`, then each finite
difference `∂_iF = dPart F i` (`i ∈ Y'`) is multiaffine in `Y'`, and along every straight line
`t ↦ a + t h` (real `t`, complex `a, h`) the derivative of `F` is `Σ_{i∈Y'} ∂_iF · h_i`. -/
def MADerivStmt : Prop :=
  ∀ {V : Type} [DecidableEq V] (Y' : Finset V) (F : (V → ℂ) → ℂ), IsMultiAffine Y' F →
    (∀ i ∈ Y', IsMultiAffine Y' (dPart F i)) ∧
    ∀ (a h : V → ℂ) (θ : ℝ),
      HasDerivAt (fun t : ℝ => F (fun v => a v + (t : ℂ) * h v))
        (∑ i ∈ Y', dPart F i (fun v => a v + (θ : ℂ) * h v) * h i) θ

/-! ## The ordered-path expansion split by crossings (sparse.md §§4–5) -/

section crossings

variable {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
  (X : Finset V)

/-- The vertices `v_0 = i, v_1, …, v_m` of an ordered path `Γ` from `i` (`SCGen.opaths` lists the nodes
`(T_h, v_h)`, `h = 1, …, m`; the root is not listed). -/
def opVerts (i : V) (Γ : List (Finset V × V)) : List V := i :: Γ.map Prod.snd

/-- The number of chord traversals ("crossings", sparse.md:144 "If the path has one crossing `e`
between distinct trees") of the ordered path `Γ` from `i`: consecutive vertices `v_h v_{h+1}` forming a
chord of the forest `par`. -/
def nChords (par : V → Option V) (i : V) (Γ : List (Finset V × V)) : ℕ :=
  ((opVerts i Γ).zip (Γ.map Prod.snd)).countP (fun e => decide (s(e.1, e.2) ∈ chords H X par))

/-- **The single-crossing part** of `∂_ij f_ω`: `κ(y_i)κ(y_j)V_J(i) Σ_{Γ : i → j, one chord}
(−1)^{|Γ|}∏_h p_h^{ord}` at the activities `b` on `J` (sparse.md:132–137 "A contribution of an ordered
simple path `Γ=(v_0=i,…,v_m=j)` to the spin covariance is `(−1)^mV(p_i)∏_{h=1}^m p_h^{ord}`"; :206 "the
spin covariance times the differences of `X_h/ℓ_{u_h}`"). -/
def covSingle (d : ℕ) (par : V → Option V) (b : V → ℂ) (ord : Finset V → V → List V)
    (J : Finset V) (y : V → ℂ) (i j : V) : ℂ :=
  kappaC d (y i) * kappaC d (y j) * SCGen.varf H b J i *
    (((SCGen.opaths ord J i j).filter (fun Γ => nChords H X par i Γ = 1)).map
      (SCGen.opathW H b)).sum

/-- **The remaining part** of `∂_ij f_ω` (paths with a number of chord traversals other than one; for
two roots `i ≠ j` these are the multiple crossings of sparse.md §5). -/
def covMulti (d : ℕ) (par : V → Option V) (b : V → ℂ) (ord : Finset V → V → List V)
    (J : Finset V) (y : V → ℂ) (i j : V) : ℂ :=
  kappaC d (y i) * kappaC d (y j) * SCGen.varf H b J i *
    (((SCGen.opaths ord J i j).filter (fun Γ => nChords H X par i Γ ≠ 1)).map
      (SCGen.opathW H b)).sum

end crossings

/-- **[PE-SINGLE]** (sparse.md §5: "For one crossing `e=xy`, with `i=i(x),j=i(y)`, the only candidate path
concatenates the two arms and the chord … The reference comparison in §4 has exactly the same bound. If
the candidate survives in `J` but is killed by an earlier sibling deletion, there is another chord joining
nonconsecutive vertices of the path … Hence `α_x+α_y ≥ 1` in that case. Altogether the error from using
(S10) at reference occupancies is at most `Cg_xg_y(e^{C'(α_x+α_y)}−1)`. When an arm is unusable, a zero
term costs only the corresponding nominal weight. To sum these errors and replace `g_x,g_y` by
`c_id^{−r(x)},c_jd^{−r(y)}`, use `|uv−ab| ≤ C(|u²−a²|+|v²−b²|)` … Keeping the parity sign of the path gives
exactly (S1)"; (S11) at one crossing, (S12)): at the reference labels, for every slot order, the
single-crossing part of `∂_ij f_ω(u)` differs from `N_ij` by at most `C` times the error budget, in
total over `i ≠ j`; the constants of (S9) first (`A ≥ A₀`, `δ ≤ δ₀`), then `κ`, then the spacing. -/
def PESingleStmt (d : ℕ) : Prop :=
  ∀ a : ℝ, 0 < a → ∃ A₀ δ₀ : ℝ, 0 < A₀ ∧ 0 < δ₀ ∧ ∀ A δ : ℝ, A₀ ≤ A → 0 < δ → δ ≤ δ₀ →
  ∃ κ : ℝ, 0 < κ ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∃ C : ℝ, 0 ≤ C ∧
  ∀ (V : Type) [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj] (X : Finset V)
    (par : V → Option V), (∀ v, H.degree v ≤ d + 1) → IsBFSForest H X par →
    ∀ Y' Y : Finset V, Y' ⊆ Y → Y ⊆ X → FarFromD H (crowdSet H X par L) Y' →
    ∀ u : V → ℝ, LabelsAdm a X Y' Y u → ∀ ω : Finset V,
    ∀ ord : Finset V → V → List V, SCGen.IsSlotOrder H ord →
      ∑ i ∈ Y', ∑ j ∈ Y'.erase i,
          ‖covSingle H X d par (actLab X d u Y' (cl u)) ord
              (jSet H (extAct d X u) (crowdSet H X par L) ω) (cl u) i j -
            (NMat H X d par i j : ℂ)‖ ≤
        C * peBudget H X d par u Y' Y (crowdSet H X par L) A δ κ ω

/-- **[PE-MULTI]** (sparse.md §5: "For two or more crossings let `x` be the first tail, `y` the last
head, `t` the length of the portion between them … `‖M_t‖_{2→2} ≤ Ce^{−c_*t}` (S14) … The total cost of
the two external products and all changes is bounded by `Ce^{c_*t/2}g_xg_ye^{C_1(α_x+α_y)}`. Both chord
endpoints are on chords with another chord within `t`. The vector `h_t(x)=g_xe^{C_1α_x}` restricted to
these usable endpoints has squared norm at most `C(B_ω+tZ)` by (S9) and (S2) … Thus the absolute sum over
all multiple crossings … is at most `CΣ_{t≥1}e^{c_*t/2}⟨h_t,M_th_t⟩ ≤ CB_ω`"; (S11), (S12), (S14)): at the
reference labels, for every slot order, the part of `∂_ij f_ω(u)` from paths with a number of chord
traversals other than one is at most `C` times the error budget, in total over `i ≠ j`. -/
def PEMultiStmt (d : ℕ) : Prop :=
  ∀ a : ℝ, 0 < a → ∃ A₀ δ₀ : ℝ, 0 < A₀ ∧ 0 < δ₀ ∧ ∀ A δ : ℝ, A₀ ≤ A → 0 < δ → δ ≤ δ₀ →
  ∃ κ : ℝ, 0 < κ ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∃ C : ℝ, 0 ≤ C ∧
  ∀ (V : Type) [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj] (X : Finset V)
    (par : V → Option V), (∀ v, H.degree v ≤ d + 1) → IsBFSForest H X par →
    ∀ Y' Y : Finset V, Y' ⊆ Y → Y ⊆ X → FarFromD H (crowdSet H X par L) Y' →
    ∀ u : V → ℝ, LabelsAdm a X Y' Y u → ∀ ω : Finset V,
    ∀ ord : Finset V → V → List V, SCGen.IsSlotOrder H ord →
      ∑ i ∈ Y', ∑ j ∈ Y'.erase i,
          ‖covMulti H X d par (actLab X d u Y' (cl u)) ord
              (jSet H (extAct d X u) (crowdSet H X par L) ω) (cl u) i j‖ ≤
        C * peBudget H X d par u Y' Y (crowdSet H X par L) A δ κ ω

/-- **[PV-SINGLE]** (sparse.md §5: "On such a path any route to a changed root touches an endpoint of a
different chord, since deleting all chords but `e` leaves this component with only the roots `i,j`. The
same necessity holds after earlier ordered deletions. Thus (S8) controls the changes in the logarithms of
the initial variance and all the path occupancies by `C(α_x+α_y)` in sum"; G4 L1 "(a) Variation … `κ =
e^{−cm}` when every changed root lies beyond `W_*∖e` at distance `≥ m`"; chain.md (R1) "By (S8) the change in
the logarithms of the factors of the path … costs at most `Ce^{−cm}(α_x+α_y)`"): under `ChordFar m`, for
every slot order, the change of the single-crossing part between `y` (with `y_i = u_i, y_j = u_j`) and `u`
is dominated by a matrix of total `≤ Ce^{−cm}` times the budget. -/
def PVSingleStmt (d : ℕ) : Prop :=
  ∀ a : ℝ, 0 < a → ∃ A₀ δ₀ : ℝ, 0 < A₀ ∧ 0 < δ₀ ∧ ∀ A δ : ℝ, A₀ ≤ A → 0 < δ → δ ≤ δ₀ →
  ∃ κ : ℝ, 0 < κ ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∃ τ c C : ℝ, 0 < τ ∧ 0 < c ∧ 0 ≤ C ∧
  ∀ (V : Type) [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj] (X : Finset V)
    (par : V → Option V), (∀ v, H.degree v ≤ d + 1) → IsBFSForest H X par →
    ∀ Y' Y : Finset V, Y' ⊆ Y → Y ⊆ X → FarFromD H (crowdSet H X par L) Y' →
    ∀ u : V → ℝ, LabelsAdm a X Y' Y u → ∀ ω : Finset V,
    ∀ ord : Finset V → V → List V, SCGen.IsSlotOrder H ord →
    ∀ m : ℕ, ChordFar H X par Y' m →
      ∃ Ev : V → V → ℝ, (∀ i j, 0 ≤ Ev i j) ∧
        (∀ i ∈ Y', ∀ j ∈ Y', i ≠ j → ∀ y, InDom τ Y' y → y i = cl u i → y j = cl u j →
          ‖covSingle H X d par (actLab X d u Y' y) ord
              (jSet H (extAct d X u) (crowdSet H X par L) ω) y i j -
            covSingle H X d par (actLab X d u Y' (cl u)) ord
              (jSet H (extAct d X u) (crowdSet H X par L) ω) (cl u) i j‖ ≤ Ev i j) ∧
        ∑ i ∈ Y', ∑ j ∈ Y'.erase i, Ev i j ≤
          C * Real.exp (-(c * m)) * peBudget H X d par u Y' Y (crowdSet H X par L) A δ κ ω

/-- **[PV-MULTI]** (sparse.md §5: "On any forest segment the depth takes each value at most twice. By (S8)
at unchanged nonroots, and the one-sided bound at changed roots, each segment costs at most a constant in
multiplying the reference absolute path weight to dominate the complex one, including all possible zero
occupancies. Consequently all changes together cost at most `Ce^{Ct/L}` since `k_* ≤ 1+t/L`"; chain.md (R1)
"For `l ≥ m/2` the tail of that proof already costs `o_m(1)B_ω`"): under `ChordFar m`, for every slot
order, the change of the remaining part between `y` (with `y_i = u_i, y_j = u_j`) and `u` is dominated by
a matrix of total `≤ Ce^{−cm}` times the budget. -/
def PVMultiStmt (d : ℕ) : Prop :=
  ∀ a : ℝ, 0 < a → ∃ A₀ δ₀ : ℝ, 0 < A₀ ∧ 0 < δ₀ ∧ ∀ A δ : ℝ, A₀ ≤ A → 0 < δ → δ ≤ δ₀ →
  ∃ κ : ℝ, 0 < κ ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∃ τ c C : ℝ, 0 < τ ∧ 0 < c ∧ 0 ≤ C ∧
  ∀ (V : Type) [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj] (X : Finset V)
    (par : V → Option V), (∀ v, H.degree v ≤ d + 1) → IsBFSForest H X par →
    ∀ Y' Y : Finset V, Y' ⊆ Y → Y ⊆ X → FarFromD H (crowdSet H X par L) Y' →
    ∀ u : V → ℝ, LabelsAdm a X Y' Y u → ∀ ω : Finset V,
    ∀ ord : Finset V → V → List V, SCGen.IsSlotOrder H ord →
    ∀ m : ℕ, ChordFar H X par Y' m →
      ∃ Ev : V → V → ℝ, (∀ i j, 0 ≤ Ev i j) ∧
        (∀ i ∈ Y', ∀ j ∈ Y', i ≠ j → ∀ y, InDom τ Y' y → y i = cl u i → y j = cl u j →
          ‖covMulti H X d par (actLab X d u Y' y) ord
              (jSet H (extAct d X u) (crowdSet H X par L) ω) y i j -
            covMulti H X d par (actLab X d u Y' (cl u)) ord
              (jSet H (extAct d X u) (crowdSet H X par L) ω) (cl u) i j‖ ≤ Ev i j) ∧
        ∑ i ∈ Y', ∑ j ∈ Y'.erase i, Ev i j ≤
          C * Real.exp (-(c * m)) * peBudget H X d par u Y' Y (crowdSet H X par L) A δ κ ω

end SCSparse
end CritFPTAS
