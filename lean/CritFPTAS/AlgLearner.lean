import CritFPTAS.AlgRep
import CritFPTAS.Learner

/-!
# Milestone A, layer 3a: the Frank–Wolfe learner along a trajectory, on any convex feasible set

`CritFPTAS.Learner.learner_near_minimizer` is stated for oracle **functions** `lin, comp` on the
all-radius feasible set `feasK P R`.  Two things prevent the procedure layer from using it directly:

1. **Radius.**  A radius-`ρ` linear oracle can only be specified against the radius-`ρ` ball: for
   linear objectives the all-radius optimum can exceed every radius-`ρ` value by a constant
   (`CritFPTAS.AlgVac.optAt_lt_optAll`), so `LinSpec` over the all-radius `feasK` does not follow
   from any radius-`ρ` oracle spec.  The learner therefore runs on the radius-`ρ` ball
   `feasKAt P ρ R`.
2. **Representations.**  A procedure acts on representations, and a representation is not
   determined by the function it evaluates to; turning a representation-level run into oracle
   *functions* on `LState d` needs a classical choice of representation and a classical fallback
   off the representable states (the previous `linW`/`compW`).  The learner's proof, however, only
   uses per-step facts along the iterates.

This file therefore proves the learner theorem **along a trajectory** (`traj_near_minimizer`): for
any sequences `xs, ys` in a set `S` such that at each step `ys j` is a `δ/8`-near minimizer of the
linear objective (A5) at `xs j` over `S`, and `xs (j+1)` is within `ξ = fwXi δ K B` of the mixture
`(1-γ) xs j + γ ys j` (which lies in `S`), the iterate `xs k` (for `k ≥ γ⁻¹ log(8B²/(5δ))`) has
fitting loss within `δ` of every point of `S`.  The proof is that of `learner_near_minimizer`
(`fw_gap_bound` + `fw_iterations` through the Euclidean model of LearnerAlg), with the per-step
hypotheses in place of `LinSpec`/`CompSpec`.  `feasKAt_fwBound`: the §4.2 bounds hold on the
radius-`ρ` ball with `B = fwBound n R K` (it is a subset of `feasK`).

No new hypotheses: every statement here is proved.
-/

namespace CritFPTAS

open Finset
open scoped RealInnerProductSpace

section Traj

variable {V : Type*} [DecidableEq V] {d : ℕ}

/-- One linear-oracle step on a set `S`: `y ∈ S` is a `δ/8`-near minimizer over `S` of the (A5)
objective at `x`. -/
def LinStep (P : DirectedProblem V d) (hd : 2 ≤ d) (b : Factor d) (S : Set (LState d)) (δ : ℝ)
    (x y : LState d) : Prop :=
  y ∈ S ∧ ∀ z ∈ S, 2 * (P.toTree hd).lossInner b (pinRoot x) (freeLin y) ≤
    2 * (P.toTree hd).lossInner b (pinRoot x) (freeLin z) + δ / 8

/-- One compression step on a set `S`: `x' ∈ S` is within live second-norm distance `ξ` of `x`. -/
def CompStep (P : DirectedProblem V d) (hd : 2 ≤ d) (S : Set (LState d)) (ξ : ℝ)
    (x x' : LState d) : Prop :=
  x' ∈ S ∧ (P.toTree hd).liveNormSq (x - x') ≤ ξ ^ 2

/-- **Learner correctness along a trajectory** (algorithm.md §4.2), on any set `S` with the §4.2
bounds.  `xs 0 ∈ S`; at each step `ys j` is a `LinStep` at `xs j`, the mixture lies in `S`, and
`xs (j+1)` is a `CompStep` of the mixture with accuracy `fwXi δ K B`.  Then for
`k ≥ γ⁻¹ log(8B²/(5δ))`, `fitLoss (xs k) ≤ fitLoss z + δ` for every `z ∈ S`. -/
theorem traj_near_minimizer (hd : 2 ≤ d) (P : DirectedProblem V d) (b : Factor d)
    {K B δ : ℝ} (hK : 1 ≤ K) (hB : 1 ≤ B) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hop : ∀ x : LState d, (P.toTree hd).loss b x.1 x.2 ≤ K ^ 2 * (P.toTree hd).liveNormSq x)
    (S : Set (LState d))
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, (P.toTree hd).liveNormSq (y - x) ≤ B ^ 2)
    (hbd : ∀ x ∈ S, (P.toTree hd).fitLoss b x ≤ B ^ 2)
    (xs ys : ℕ → LState d) (hx0 : xs 0 ∈ S)
    (hlin : ∀ j, LinStep P hd b S δ (xs j) (ys j))
    (hmixS : ∀ j, (1 - fwGamma δ K B) • xs j + fwGamma δ K B • ys j ∈ S)
    (hcomp : ∀ j, CompStep P hd S (fwXi δ K B)
      ((1 - fwGamma δ K B) • xs j + fwGamma δ K B • ys j) (xs (j + 1)))
    (k : ℕ) (hk : Real.log (8 * B ^ 2 / (5 * δ)) / fwGamma δ K B ≤ k) :
    ∀ z ∈ S, (P.toTree hd).fitLoss b (xs k) ≤ (P.toTree hd).fitLoss b z + δ := by
  intro z hz
  have hd0 : 0 < d := by omega
  have hK0 : 0 < K := by linarith
  have hB0 : 0 < B := by linarith
  have hγeq : fwGamma δ K B = δ / (8 * K ^ 2 * B ^ 2) := rfl
  have hγ0 : 0 < fwGamma δ K B := by rw [hγeq]; positivity
  have hγ1 : fwGamma δ K B ≤ 1 := by
    rw [hγeq, div_le_one (by positivity)]
    have h1 : 1 ≤ K ^ 2 := one_le_pow₀ hK
    have h2 : 1 ≤ B ^ 2 := one_le_pow₀ hB
    nlinarith
  have hξ0 : 0 ≤ fwXi δ K B := by unfold fwXi; positivity
  set γ := fwGamma δ K B with hγ
  have hfeas : ∀ j, xs j ∈ S := by
    intro j
    cases j with
    | zero => exact hx0
    | succ j => exact (hcomp j).1
  set T := P.toTree hd with hT
  set c := T.resLin b (rootPair d) with hc
  have hLe : ∀ x, T.resCLM b (T.embed x) = T.resLin b x := T.resCLM_embed b hop hd0
  have hLn : ‖T.resCLM b‖ ≤ K := T.norm_resCLM_le b hop hK0.le
  have hpin : ∀ x, T.resCLM b (T.embed (freeLin x)) + c = T.resLin b (pinRoot x) := by
    intro x
    rw [hLe, hc, ← map_add, ← pinRoot_eq]
  have hsq : ∀ x, sqLoss (T.resCLM b) c (T.embed (freeLin x)) = T.fitLoss b x := by
    intro x
    rw [sqLoss, hpin, T.norm_resLin_sq]
    rfl
  have hmix : ∀ j, (1 - γ) • T.embed (freeLin (xs j)) + γ • T.embed (freeLin (ys j)) =
      T.embed (freeLin ((1 - γ) • xs j + γ • ys j)) := by
    intro j
    rw [map_add, map_smul, map_smul, map_add, map_smul, map_smul]
  have hfree : ∀ {u : LState d} {M : ℝ}, T.liveNormSq u ≤ M ^ 2 →
      T.liveNormSq (freeLin u) ≤ M ^ 2 := fun h => (T.liveNormSq_freeLin_le _).trans h
  have hgap := fw_gap_bound (T.resCLM b) c (fun j => T.embed (freeLin (xs j)))
    (fun j => T.embed (freeLin (ys j))) (T.embed (freeLin z)) hδ hK0 hB0 hLn hγ1
    ?horacle ?hdiam ?hcomp ?hbd
  case horacle =>
    intro j
    simp only [hpin]
    simp only [hLe, T.inner_resLin]
    exact (hlin j).2 z hz
  case hdiam =>
    intro j
    rw [← map_sub, ← map_sub, hLe]
    exact T.norm_resLin_le b hop hK0.le hB0.le
      (hfree (hdiam _ (hfeas j) _ (hlin j).1))
  case hcomp =>
    intro j
    rw [← hγeq, hmix j, ← map_sub, ← map_sub]
    exact T.norm_embed_le hξ0 (hfree (hcomp j).2)
  case hbd =>
    intro j
    rw [← hγeq, hmix j, hpin, hpin]
    exact ⟨T.norm_resLin_le_of_loss b hB0.le (hbd _ (hfeas (j + 1))),
      T.norm_resLin_le_of_loss b hB0.le (hbd _ (hmixS j))⟩
  have hgap' : ∀ j, T.fitLoss b (xs j) - T.fitLoss b z ≤
      (1 - γ) ^ j * (T.fitLoss b (xs 0) - T.fitLoss b z) + 3 * δ / 8 := by
    intro j
    have h := hgap j
    rw [← hγeq] at h
    simpa only [hsq] using h
  have h0 : T.fitLoss b (xs 0) - T.fitLoss b z ≤ B ^ 2 := by
    have h1 := hbd _ (hfeas 0)
    have h2 := T.fitLoss_nonneg b z
    linarith
  have hbound : ∀ j, T.fitLoss b (xs j) - T.fitLoss b z ≤ (1 - γ) ^ j * B ^ 2 + 3 * δ / 8 := by
    intro j
    have hp : 0 ≤ (1 - γ) ^ j := pow_nonneg (by linarith) j
    linarith [hgap' j, mul_le_mul_of_nonneg_left h0 hp]
  have hfin := fw_iterations (fun j => T.fitLoss b (xs j) - T.fitLoss b z) hγ0 hγ1 hδ
    (sq_nonneg B) hbound k hk
  linarith

/-- **The §4.2 bounds on the radius-`ρ` ball**, with `B = fwBound n R K`: the radius-`ρ` ball lies
in `feasK P R`, where `fwBound_bounds` applies. -/
theorem feasKAt_fwBound (hd : 2 ≤ d) (P : DirectedProblem V d) (b : Factor d) (ρ : ℕ) {n : ℕ}
    {R K : ℝ} (hR : 1 ≤ R) (hK : 1 ≤ K) (hn : P.S.card ≤ n)
    (hop : ∀ x : LState d, (P.toTree hd).loss b x.1 x.2 ≤ K ^ 2 * (P.toTree hd).liveNormSq x) :
    (∀ x ∈ feasKAt P ρ R, ∀ y ∈ feasKAt P ρ R,
        (P.toTree hd).liveNormSq (y - x) ≤ fwBound n R K ^ 2) ∧
      ∀ x ∈ feasKAt P ρ R, (P.toTree hd).fitLoss b x ≤ fwBound n R K ^ 2 := by
  obtain ⟨h1, h2⟩ := fwBound_bounds hd P b hR hK hn hop
  exact ⟨fun x hx y hy => h1 x (feasKAt_subset P ρ R hx) y (feasKAt_subset P ρ R hy),
    fun x hx => h2 x (feasKAt_subset P ρ R hx)⟩

end Traj

end CritFPTAS
