import CritFPTAS.WalksT1

/-!
# Core of (T1): squared visitation probabilities of the stopped walk are bounded

Source: `proof/walks.md` §1 (from "Let h(v) be the visit probability…" to the end of §1) and
`paper/parts/green.tex` §§`sec:portuse`, `sec:greenrows` (Lemmas `goodrows`, `lowerflow`,
`upperflow` and the final combination `B ≤ C_d + C_d √B log(B+2)`).

`visit_square_bound` is the statement `B = max_a Σ_v h_a(v)² ≤ C_d` used at the end of
green.tex §`sec:greenrows`. It is proved here from `lowerflow` and `upperflow`
(`WalksT1.lean`), which are the two remaining open lemmas (`sorry`). Proved ingredients:
* (T3) `lem:even`: `even_nb_lower` (abstract), `graph_even_nb_lower` (ports of a graph);
* `eq:meanflow`: `mean_flow` (`WalksPorts.lean`), for the stopped walk from a vertex start;
* (T4): `t4_graph`, `gvec_sq_le`, `gvec_sq_ge` (`WalksT4.lean`), with `h_a ≤ 1`
  (`visit_le_one`, Kraft-type bound for the stopped walk);
* the final combination `bound_of_flux`, `max_visit_bound` (`WalksT1.lean`).

Remaining obligations (green.tex labels):
* `lem:goodrows`  — `Σ_{v not good} h(v)² ≤ C_{d,D₀}` and `Σ_w W_R(v,w)² ≤ C_d` for good `v`;
* `eq:lostflow`   — the retention loss;
* `lem:lowerflow` — `c_d B - C_{d,D₀} ≤ Φ` (uses (T3) = `even_nb_lower`, (T4), the two above);
* `lem:upperflow` — `Φ ≤ C_d √B log(B+2)`;
* the final combination.
-/

namespace CritFPTAS
namespace Walks

universe u

/-- **Core of (T1)** (green.tex §`sec:greenrows`, last paragraph): for every `d ≥ 2` the squared
visitation probabilities of the stopped walk from any vertex start are bounded by a constant
depending only on `d`, uniformly over finite simple graphs of maximum degree at most `d+1`. -/
theorem visit_square_bound (d : ℕ) (hd : 2 ≤ d) :
    ∃ C : ℝ, ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ a : V, ∑ v, visit G d a v ^ 2 ≤ C :=
  max_visit_bound.{u} d hd

end Walks
end CritFPTAS
