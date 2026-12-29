import CritFPTAS.SCObsDefsPlan
import CritFPTAS.Walks

/-!
# SC-OBS (obligation `scobs`): node `L0_le` (node file, sorry-free)

Round-1 parallel proving plan (report `formalization/reports/SCOBS-design.md` §11, §12.L0_le).
Frozen statement: `SCObsNodes.lean:46` (`CritFPTAS.SCObs.L0_le`), may assume: none.

Proof (the planner's hint, no sphere counting): for `x ∈ B_v` (`IsFirstVis H D v x`) the shortest
path `l ∈ pl H v x` of the definition has `wd d l = d^{-dist(v,x)}`, and it is one term of
`G(v,x) = Σ_{l ∈ pl H v x} wd d l` (`Walks.greenFn_eq_pl`), so `d^{-2 dist(v,x)} ≤ G(v,x)²`.
Hence `L^0_v ≤ max(1, Σ_y G(v,y)²) ≤ max(1, B)` with `B` the constant of (C1),
`Walks.green_square_sum` (Walks.lean:36).

Main theorem `CritFPTAS.SCObs.N.L0_le` (§11.2 convention); `N.L0_le_proof` is the same theorem
under the name requested by the prover task. Both have the frozen type verbatim.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CritFPTAS.SCObs.N

open Finset SimpleGraph Walks SCGreen SCClock

/-- One term of `L^0_v`: for a first visit `x ∈ B_v`, `d^{-2 dist(v,x)} ≤ G(v,x)²`, since the
shortest path of `IsFirstVis` is one simple path of weight `d^{-dist(v,x)}`. -/
theorem L0_le_term {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (d : ℕ) (D : Finset V) (v x : V) (hx : IsFirstVis H D v x) :
    ((d : ℝ)⁻¹) ^ (2 * H.dist v x) ≤ greenFn H d v x ^ 2 := by
  obtain ⟨-, l, hl, hlen, -⟩ := hx
  have hw : wd d l = ((d : ℝ)⁻¹) ^ H.dist v x := by
    unfold wd; rw [hlen, Nat.add_sub_cancel]
  have hle : wd d l ≤ greenFn H d v x := by
    rw [greenFn_eq_pl]
    exact single_le_sum (f := fun l => wd d l) (fun l _ => wd_nonneg d l) hl
  rw [pow_mul', ← hw]
  exact pow_le_pow_left₀ (wd_nonneg d l) hle 2

/-- **Boundedness of `L^0`** (observations.md preamble, `L_v^0 = Σ_{x∈B_v} d^{-2 dist_H(v,x)}`: at
most `(d+1)d^{l-1}` vertices at distance `l`). May assume: none. -/
theorem L0_le {d : ℕ} (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
      [DecidableRel H.Adj], (∀ v, H.degree v ≤ d + 1) → ∀ (D : Finset V) (v : V),
        L0 H d D v ≤ C := by
  obtain ⟨B, hB⟩ := Walks.green_square_sum.{0} d hd
  refine ⟨max 1 B, le_trans zero_le_one (le_max_left _ _), ?_⟩
  intro V _ _ H _ hdeg D v
  unfold L0
  split_ifs with hv
  · exact le_max_left _ _
  · classical
    refine le_trans ?_ (le_max_right _ _)
    refine le_trans (sum_le_sum fun x hx => L0_le_term H d D v x (mem_filter.mp hx).2) ?_
    refine le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ _)
      fun _ _ _ => sq_nonneg _) ?_
    exact hB V H hdeg v

/-- `L0_le` under the name requested by the prover task (type verbatim the frozen statement). -/
theorem L0_le_proof {d : ℕ} (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
      [DecidableRel H.Adj], (∀ v, H.degree v ≤ d + 1) → ∀ (D : Finset V) (v : V),
        L0 H d D v ≤ C :=
  L0_le hd

end CritFPTAS.SCObs.N
