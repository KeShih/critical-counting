import CritFPTAS.SCScoresDefs

/-!
# SC-SCORES (obligation `scclkhard`): round-1 shared sub-node statements (sorry-free)

Design report: `formalization/reports/SCCLKHARD-design.md` §11 (round 1). No round-0 statement or
definition changes. Two **shared** sub-nodes are added so that parallel provers do not each re-derive
the same analytic facts (they are `may_assume` inputs of several nodes):

* `MATaylorStmt` (generic multiaffine core): under `MABounds X c C₀`, the second-order Taylor bound of
  `f = log F` on the cube and the Lipschitz bound of the score `z = ∇f` (scores.md: "The required
  analytic input on the entire real cube is `‖z‖_∞+‖H₂‖_op ≤ C`"; "Here we used the Lipschitz bound
  on `z`"). Consumers: `s_max`, `s_compare`, `q_sq`, `b10`.
* `LabReprStmt d` (hard-core instance): the activity representation of `F` and of the score
  (scores.md: "the logarithm is the log partition at activities `a_i` on `X` plus `Σ_i log b_i` up to
  a constant. The activity score is the vacancy probability on the closed neighborhood"; clocks.md
  §10 `f_i`, "In particular `Ef_i = z_i(u)`"). Consumers: `lab_score`, `lab_hess_eq`, `c36`.

The sub-node theorems (with `sorry`) are frozen in `SCScoresSubNodes.lean`.
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace CritFPTAS
namespace SCScores

open Finset

/-- Sub-node `ma_taylor` (generic): for `MABounds X c C₀` and `u, v` in the cube,
`|f(v) − f(u) − ⟨z(u), v−u⟩| ≤ (C₀/2)‖v−u‖²` and `‖z(v) − z(u)‖² ≤ C₀²‖v−u‖²`, `f = log F`
(norms over the coordinates in `X`). Route: `f` is smooth on a neighbourhood of the cube
(`F > 0`), `∂_i f = z_i` and `∂_i∂_j f = (H₂)_{ij}` (`hasDerivAt_maDer`), `H₂` is symmetric with
absolute row sums `≤ C₀`, hence `|wᵀH₂w| ≤ C₀‖w‖²` and `‖H₂w‖ ≤ C₀‖w‖` (Schur test); integrate
along the segment `[u, v]` (convex cube). -/
def MATaylorStmt : Prop :=
  ∀ C₀ : ℝ, 0 ≤ C₀ →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (X : Finset ι) (c : Finset ι → ℝ), MABounds X c C₀ →
      ∀ u ∈ cube X, ∀ v ∈ cube X,
        |Real.log (maEval X c v) - Real.log (maEval X c u) -
            ∑ i ∈ X, maZ X c u i * (v i - u i)| ≤ C₀ / 2 * ∑ i ∈ X, (v i - u i) ^ 2 ∧
          ∑ i ∈ X, (maZ X c v i - maZ X c u i) ^ 2 ≤ C₀ ^ 2 * ∑ i ∈ X, (v i - u i) ^ 2

/-- Sub-node `lab_repr` (hard-core instance): on the cube,
`F(u) = ∏_{i∈X} b_i · Z_H(a(u)) / Z_H(λ_c)` and
`z_i(u) = (c−1)/b_i + a_i′(u_i) · Z_H(a(u); V(H) − N[i]) / Z_H(a(u))` (`c − 1 = 1/(d−1)`,
`a_i′ = labActD`), i.e. the score is `(c−1)/b_i + a_i′` times the vacancy probability of `N[i]`
under the label activities. -/
def LabReprStmt (d : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (l : List V),
    ∀ u ∈ cube (SCForest.exX P l),
      maEval (SCForest.exX P l) (labCoef P l) u =
          (∏ i ∈ SCForest.exX P l, labB d (u i)) *
              SCClock.Zw P.GS (labAct P l u) (SCClkRows.extV P l) /
            SCClock.Zw P.GS (fun _ => lamc d) (SCClkRows.extV P l) ∧
        ∀ i ∈ SCForest.exX P l,
          maZ (SCForest.exX P l) (labCoef P l) u i =
            1 / ((d : ℝ) - 1) / labB d (u i) +
              labActD d (u i) *
                (SCClock.Zw P.GS (labAct P l u) (delN P.GS (SCClkRows.extV P l) i) /
                  SCClock.Zw P.GS (labAct P l u) (SCClkRows.extV P l))

end SCScores
end CritFPTAS
