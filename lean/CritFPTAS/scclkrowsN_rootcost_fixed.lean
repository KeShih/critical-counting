import CritFPTAS.SCClkRowsDefsStmt
import CritFPTAS.SCForestCharge

/-!
# scclkrows node `rootcost_fixed` ([C4-FIXED], glue): proof

Frozen statement: `SCClkRowsNodes.lean` v1, line 147 (`N.rootcost_fixed`), signature copied verbatim
from `frozen/scclkrows/plan/PlanSigs.lean` (node-file convention, design report §11.2), with the one
`may_assume` hypothesis `(H_charge_union : ChargeUnionStmt d)` appended.

Source (clocks.md (C4): "For fixed exteriors a single `Z` works for all lengths, by the cost norm
bound and a union bound over integer horizons up to the graph size"; exterior.tex proof of Lemma
`rootcost`: "Read from the later pivot … Finally all length thresholds and differences may be capped
at `n+1` since simple paths are finite. This gives a common `Z` for all the bounds").

## Proof

Fix a bare-live prefix `L = [v_t, …, v_0]` (newest first; nodup, length `t+1`, inside `S`) and an
assignment `asg` of the roots `X = N(L) ∖ L` to incident pivots (for (rootlag) the given one, for the
other two `SCForest.exists_assignment`). For a root `r` let `k(r)` be the chronological index of
`asg r`. At the departure `j = k(r)` the prefix path is `L_j = L.drop (t - j)`
(`SCGreen.barePath_wpre`), whose head is `asg r`, so `r` is a **current root** at time `k(r)`; every
root `y` with `k(y) ≤ k(r)` is a root of `L_j`, and `pivAt L_j (k y) = asg y`
(`rootcost_fixed_piv_list`). Since `L_j ⊆ L`, the exterior at time `t` is a subgraph of the exterior
at time `j` (`rootcost_fixed_exH_le`), so `G^{H_t} ≤ G^{H_j}` (`SCGreen.greenLe_mono_graph`,
`SCGreen.greenFn_mono_graph`). Hence (finset bookkeeping in `rootcost_fixed_single_dom`,
`rootcost_fixed_pair_dom`, `rootcost_fixed_contact_generic`, `rootcost_fixed_lag_generic`):

* `rootFail(L, a, h) ≤ Σ_{j ≤ t} rootFailCur(a, h)(P_j)`;
* `rootContact(L, a, h) ≤ Σ_{j ≤ t} (rootContactCur(a, h) + rootContactCur(h, a))(P_j)`: each
  ordered pair `(i, y)` is read from the later of the two pivots; when `y` is later the pair is
  reversed with `G_{≤a}(i,·)G_{≤h}(·,y)` summed `= G_{≤h}(y,·)G_{≤a}(·,i)` summed
  (`SCGreen.greenLe_symm`);
* `rootLag(L, asg, h) ≤ 2 Σ_{j ≤ t} lagCur(h)(P_j)` (pairs with `|k(i) − k(y)| = h`, read from the
  later pivot, `Walks.greenFn_symm`).

The lengths are capped at `n + 1` (`rootcost_fixed_rootFail_cap`, `rootcost_fixed_rootContact_cap`:
a simple path of `G[S]` or of `H ≤ G[S]` has length `≤ |S| ≤ n`, a live display has at most
`max(1,|S|)` vertices), and `rootLag(h) = 0`-bounded for `h > n + 1 > t`. The normalised costs
`rootFailCur(a,h)/((a+1)(h+1))`, `rootContactCur(a,h)/(a+h+2)²` and `lagCur(a)`, `a, h ≤ n + 1`,
form a family indexed by `Fin 3 × Fin (n+2) × Fin (n+2)` (at most `(2n+2)^4` members) with uniform
cost norm `M = C_a + C_b + C_c + 1` (`h4a`, `h4b`, `h4c`, `s1_remSum_smul`); `H_charge_union` gives
one charge `Z ≥ 1 + cumSum` for all of them. Finally `Σ_{j ≤ t} a(P_j) ≤ cumSum_N a + M` (the row
`j = N`, absent from `cumSum`, is bounded by the `k = 1` case of `UnifRem`) `≤ M Z`
(`rootcost_fixed_prefix_bound`). Constants: `c = 1/(2M)`, `C₁ = 4 + (1 + 1/(2M log 2))`,
`C₂ = 2M`.

## Reused

`SCForest.exists_assignment`, `SCForest.IsAssignment`, `SCForest.IsCharge`, `SCForest.exX`/`exH`/
`extRoots`/`extG`, `SCForest.pivIdx`, `SCForest.pivAt` (SCForestDefs/SCForestCharge);
`SCGreen.barePath_wpre`, `SCGreen.barePath_wpre_self`, `SCGreen.barePath_wpre_tail`,
`SCGreen.barePath_wpre_tail_live`, `SCGreen.bare_path_mass_spec`, `SCGreen.greenLe_nonneg`,
`SCGreen.greenLe_symm`, `SCGreen.greenLe_mono_graph`, `SCGreen.greenFn_mono_graph`,
`SCGreen.preVal`, `SCGreen.wpre` (root, sngreen); `DirectedProblem.bdc_inv`,
`DirectedProblem.GS_degree_le` (ScaleDampCycle, ScaleLocal); `Walks.disp_nonneg`,
`Walks.mem_liveSet`, `Walks.greenFn_nonneg`, `Walks.greenFn_symm` (Walks*); `s1_remSum_smul`
(ScaleLemma1); `remSum`, `cumSum`, `UnifRem` (ScaleDefs). Adapted (copied with a new name, since
the SCForest node files are not in the root): `same_charged_wpre_wpre`, `live_wpre`,
`cumSum_eq_sum` (SCForestN_same_charged / SCForestN_core_of_f10). Mathlib/core:
`Finset.sum_fiberwise_of_maps_to`, `Finset.sum_comm'`, `Finset.sum_filter`,
`Finset.sum_filter_add_sum_filter_not`, `Finset.filter_filter`, `List.head?_drop`,
`List.getElem?_drop`, `List.getElem?_reverse`, `List.getElem_idxOf`, `List.idxOf_lt_length_of_mem`,
`SimpleGraph.Walk.length_support`, `Real.rpow_natCast`.
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace CritFPTAS
namespace SCClkRows
namespace NP

open Finset SimpleGraph

/-! ## §1. Letter-model plumbing -/

section plumb

variable {d : ℕ}

/-- Prefixes of prefixes (adapted from the SC-FOREST node lemma `same_charged_wpre_wpre`). -/
theorem rootcost_fixed_wpre_wpre {N t j : ℕ} (w : Word d N) (ht : t ≤ N) (hj : j ≤ t) :
    SCGreen.wpre (SCGreen.wpre w t ht) j hj = SCGreen.wpre w j (hj.trans ht) := by
  funext i
  simp only [SCGreen.wpre]
  congr 1
  apply Fin.ext
  simp only
  omega

/-- Prefixes of bare-live words are bare-live (adapted from `SCForest` node lemma `live_wpre`). -/
theorem rootcost_fixed_live_wpre {V : Type*} [DecidableEq V] (P : DirectedProblem V d) :
    ∀ {t : ℕ} (u : Word d t), P.bareLiveP t u → ∀ j (hj : j ≤ t),
      P.bareLiveP j (SCGreen.wpre u j hj)
  | 0, u, hu, j, hj => by
    obtain rfl : j = 0 := by omega
    rw [SCGreen.barePath_wpre_self]; exact hu
  | t + 1, u, hu, j, hj => by
    rcases Nat.lt_or_ge j (t + 1) with hlt | hge
    · rw [SCGreen.barePath_wpre_tail u j hj (by omega)]
      exact rootcost_fixed_live_wpre P (Fin.tail u) (SCGreen.barePath_wpre_tail_live P u hu) j
        (by omega)
    · obtain rfl : j = t + 1 := by omega
      rw [SCGreen.barePath_wpre_self]; exact hu

open Classical in
/-- `cumSum` as a sum over the strict prefixes (adapted from `SCForest` node lemma
`cumSum_eq_sum`). -/
theorem rootcost_fixed_cumSum_eq (live : LiveP d) (a : Fn d) : ∀ (N : ℕ) (w : Word d N),
    cumSum live a N w =
      ∑ s ∈ range N, SCGreen.preVal (fun s u => if live s u then a s u else 0) w s
  | 0, w => by simp [cumSum]
  | N + 1, w => by
    rw [Finset.sum_range_succ]
    have ih := rootcost_fixed_cumSum_eq live a N (Fin.tail w)
    have e1 : ∀ s ∈ range N, SCGreen.preVal (fun s u => if live s u then a s u else 0) w s =
        SCGreen.preVal (fun s u => if live s u then a s u else 0) (Fin.tail w) s := fun s hs => by
      have hs' : s ≤ N := le_of_lt (mem_range.1 hs)
      unfold SCGreen.preVal
      rw [dif_pos (show s ≤ N + 1 by omega), dif_pos hs', SCGreen.barePath_wpre_tail w s _ hs']
    have e2 : SCGreen.preVal (fun s u => if live s u then a s u else 0) w N =
        if live N (Fin.tail w) then a N (Fin.tail w) else 0 := by
      unfold SCGreen.preVal
      rw [dif_pos (show N ≤ N + 1 by omega), SCGreen.barePath_wpre_tail w N _ le_rfl,
        SCGreen.barePath_wpre_self]
    rw [Finset.sum_congr rfl e1, ← ih, e2]
    rfl

/-- The `k = 1` case of `UnifRem`: the current row of a live history is at most the norm. -/
theorem rootcost_fixed_pt (live : LiveP d) {a : Fn d} {M : ℝ} (hM : UnifRem live a M) {t : ℕ}
    (w : Word d t) (hw : live t w) : a t w ≤ M := by
  have h := hM 1 t w
  simp only [remSum, if_pos hw] at h
  unfold DeletionTree.avgL at h
  simpa using h

/-- A cost norm is nonnegative (the `k = 0` remaining sum vanishes). -/
theorem rootcost_fixed_norm_nonneg (live : LiveP d) {a : Fn d} {M : ℝ} (hM : UnifRem live a M) :
    0 ≤ M := by
  have h := hM 0 0 (hroot d)
  simpa [remSum] using h

open Classical in
/-- **The row `j = N`.** At a live prefix `P_t`, `t ≤ N`, the sum of a nonnegative cost over the
prefixes `j ≤ t` is at most `cumSum` (strict prefixes `j < N`) plus the cost norm (the row `j = N`
by the `k = 1` case of `UnifRem`). -/
theorem rootcost_fixed_sum_le (live : LiveP d) {a : Fn d} (ha : ∀ t w, 0 ≤ a t w) {M : ℝ}
    (hM : UnifRem live a M) {N : ℕ} (w : Word d N) (t : ℕ) (ht : t ≤ N)
    (hlive : ∀ j (hj : j ≤ N), j ≤ t → live j (SCGreen.wpre w j hj)) :
    ∑ j ∈ range (t + 1), SCGreen.preVal a w j ≤ cumSum live a N w + M := by
  have hM0 := rootcost_fixed_norm_nonneg live hM
  rw [rootcost_fixed_cumSum_eq live a N w]
  have hterm : ∀ j ∈ range (t + 1), SCGreen.preVal a w j =
      SCGreen.preVal (fun s u => if live s u then a s u else 0) w j := by
    intro j hj
    have hjt : j ≤ t := Nat.lt_succ_iff.1 (mem_range.1 hj)
    unfold SCGreen.preVal
    rw [dif_pos (hjt.trans ht), dif_pos (hjt.trans ht)]
    dsimp only
    rw [if_pos (hlive j _ hjt)]
  have hnn : ∀ s, 0 ≤ SCGreen.preVal (fun s u => if live s u then a s u else 0) w s := by
    intro s
    unfold SCGreen.preVal
    by_cases h1 : s ≤ N
    · rw [dif_pos h1]
      dsimp only
      split_ifs
      · exact ha _ _
      · exact le_rfl
    · rw [dif_neg h1]
  rcases Nat.lt_or_ge t N with hlt | hge
  · rw [sum_congr rfl hterm]
    have : ∑ j ∈ range (t + 1), SCGreen.preVal (fun s u => if live s u then a s u else 0) w j ≤
        ∑ j ∈ range N, SCGreen.preVal (fun s u => if live s u then a s u else 0) w j :=
      sum_le_sum_of_subset_of_nonneg (fun s hs => by
        have := mem_range.1 hs; exact mem_range.2 (by omega)) (fun s _ _ => hnn s)
    linarith
  · obtain rfl : t = N := le_antisymm ht hge
    rw [sum_range_succ, sum_congr rfl (fun j hj => hterm j (mem_range.2 (by
      have := mem_range.1 hj; omega)))]
    have hN : SCGreen.preVal a w t ≤ M := by
      unfold SCGreen.preVal
      rw [dif_pos le_rfl]
      exact rootcost_fixed_pt live hM _ (hlive t le_rfl le_rfl)
    linarith

/-- Values on prefixes of a prefix. -/
theorem rootcost_fixed_preVal_wpre (F : Fn d) {N t : ℕ} (w : Word d N) (ht : t ≤ N) {j : ℕ}
    (hj : j ≤ t) : SCGreen.preVal F (SCGreen.wpre w t ht) j = SCGreen.preVal F w j := by
  unfold SCGreen.preVal
  rw [dif_pos hj, dif_pos (hj.trans ht), rootcost_fixed_wpre_wpre w ht hj]

/-- `preVal` of a scalar multiple. -/
theorem rootcost_fixed_preVal_smul (c : ℝ) (F : Fn d) {N : ℕ} (w : Word d N) (j : ℕ) :
    SCGreen.preVal (fun t u => c * F t u) w j = c * SCGreen.preVal F w j := by
  unfold SCGreen.preVal
  split_ifs <;> simp

/-- Scaling a cost scales its cost norm. -/
theorem rootcost_fixed_unifRem_smul (live : LiveP d) {F : Fn d} {B c : ℝ} (hc : 0 ≤ c)
    (hF : UnifRem live F B) : UnifRem live (fun t u => c * F t u) (c * B) := fun k t w => by
  rw [s1_remSum_smul live c F k t w]
  exact mul_le_mul_of_nonneg_left (hF k t w) hc

/-- Monotonicity of the bound in `UnifRem`. -/
theorem rootcost_fixed_unifRem_mono (live : LiveP d) {F : Fn d} {B B' : ℝ} (hB : B ≤ B')
    (hF : UnifRem live F B) : UnifRem live F B' := fun k t w => (hF k t w).trans hB

/-- **Per-family bound at a prefix.** A nonnegative cost of norm `M ≥ 1` whose cumulative sum is
dominated by `z - 1` has its sum over the prefixes `j ≤ t` of a live prefix at most `M z`. -/
theorem rootcost_fixed_prefix_bound {V : Type*} [DecidableEq V] (P : DirectedProblem V d)
    {F : Fn d} (hF : ∀ t w, 0 ≤ F t w) {M : ℝ} (hU : UnifRem P.bareLiveP F M) (hM1 : 1 ≤ M)
    {N : ℕ} (w : Word d N) (t : ℕ) (ht : t ≤ N) (hlive : P.bareLiveP t (SCGreen.wpre w t ht))
    {z : ℝ} (hz1 : 1 ≤ z) (hz : 1 + cumSum P.bareLiveP F N w ≤ z) :
    ∑ j ∈ range (t + 1), SCGreen.preVal F (SCGreen.wpre w t ht) j ≤ M * z := by
  have h1 : ∑ j ∈ range (t + 1), SCGreen.preVal F (SCGreen.wpre w t ht) j =
      ∑ j ∈ range (t + 1), SCGreen.preVal F w j :=
    sum_congr rfl fun j hj => rootcost_fixed_preVal_wpre F w ht (Nat.lt_succ_iff.1 (mem_range.1 hj))
  have h2 := rootcost_fixed_sum_le P.bareLiveP hF hU w t ht (fun j hj hjt => by
    have := rootcost_fixed_live_wpre P (SCGreen.wpre w t ht) hlive j hjt
    rwa [rootcost_fixed_wpre_wpre w ht hjt] at this)
  rw [h1]
  nlinarith [mul_nonneg (sub_nonneg.2 hM1) (sub_nonneg.2 hz1)]

end plumb

/-! ## §2. Finset bookkeeping: reading pairs from the later pivot -/

section book

variable {ι : Type*} [DecidableEq ι]

/-- Every source `i ∈ X` is a current source at its time `k i ≤ t`. -/
theorem rootcost_fixed_single_dom (X : Finset ι) (k : ι → ℕ) (t : ℕ)
    (hk : ∀ i ∈ X, k i < t + 1) (g : ι → ℝ) (A : ℕ → Finset ι) (F : ℕ → ι → ℝ)
    (hF : ∀ j i, 0 ≤ F j i) (h : ∀ i ∈ X, i ∈ A (k i) ∧ g i ≤ F (k i) i) :
    ∑ i ∈ X, g i ≤ ∑ j ∈ range (t + 1), ∑ i ∈ A j, F j i := by
  rw [← sum_fiberwise_of_maps_to (g := k) (t := range (t + 1)) (fun i hi => mem_range.2 (hk i hi))]
  refine sum_le_sum fun j _ => ?_
  calc ∑ i ∈ X.filter (fun i => k i = j), g i ≤ ∑ i ∈ X.filter (fun i => k i = j), F j i :=
        sum_le_sum fun i hi => by
          obtain ⟨hiX, rfl⟩ := mem_filter.1 hi
          exact (h i hiX).2
    _ ≤ ∑ i ∈ A j, F j i := sum_le_sum_of_subset_of_nonneg (fun i hi => by
          obtain ⟨hiX, rfl⟩ := mem_filter.1 hi
          exact (h i hiX).1) (fun i _ _ => hF j i)

/-- Ordered pairs `(i, y)` selected by `Q` are counted at the time `k i` of their first entry. -/
theorem rootcost_fixed_pair_dom (X : Finset ι) (k : ι → ℕ) (t : ℕ)
    (hk : ∀ i ∈ X, k i < t + 1) (Q : ι → ι → Prop) [∀ i, DecidablePred (Q i)] (g : ι → ι → ℝ)
    (A : ℕ → Finset ι) (B : ℕ → ι → Finset ι) (F : ℕ → ι → ι → ℝ) (hF : ∀ j i y, 0 ≤ F j i y)
    (hA : ∀ i ∈ X, i ∈ A (k i))
    (hB : ∀ i ∈ X, ∀ y ∈ X.erase i, Q i y → y ∈ B (k i) i ∧ g i y ≤ F (k i) i y) :
    ∑ i ∈ X, ∑ y ∈ (X.erase i).filter (Q i), g i y ≤
      ∑ j ∈ range (t + 1), ∑ i ∈ A j, ∑ y ∈ B j i, F j i y := by
  refine rootcost_fixed_single_dom X k t hk _ A (fun j i => ∑ y ∈ B j i, F j i y)
    (fun j i => sum_nonneg fun y _ => hF j i y) fun i hi => ⟨hA i hi, ?_⟩
  calc ∑ y ∈ (X.erase i).filter (Q i), g i y ≤ ∑ y ∈ (X.erase i).filter (Q i), F (k i) i y :=
        sum_le_sum fun y hy => (hB i hi y (mem_filter.1 hy).1 (mem_filter.1 hy).2).2
    _ ≤ ∑ y ∈ B (k i) i, F (k i) i y := sum_le_sum_of_subset_of_nonneg
        (fun y hy => (hB i hi y (mem_filter.1 hy).1 (mem_filter.1 hy).2).1)
        fun y _ _ => hF _ i y

/-- Exchange of the two members of the ordered pairs `i ≠ y` of `X`. -/
theorem rootcost_fixed_swap (X : Finset ι) (R : ι → ι → Prop) [DecidableRel R]
    (f : ι → ι → ℝ) :
    ∑ i ∈ X, ∑ y ∈ (X.erase i).filter (fun y => R i y), f i y =
      ∑ y ∈ X, ∑ i ∈ (X.erase y).filter (fun i => R i y), f i y := by
  refine sum_comm' fun i y => ?_
  simp only [mem_filter, mem_erase]
  tauto

/-- **Contact pairs read from the later pivot.** -/
theorem rootcost_fixed_contact_generic (X : Finset ι) (k : ι → ℕ) (t : ℕ)
    (hk : ∀ i ∈ X, k i < t + 1) (g g' : ι → ι → ℝ) (hgg : ∀ i y, g i y = g' y i)
    (A : ℕ → Finset ι) (B : ℕ → ι → Finset ι) (F F' : ℕ → ι → ι → ℝ)
    (hF : ∀ j i y, 0 ≤ F j i y) (hF' : ∀ j i y, 0 ≤ F' j i y) (hA : ∀ i ∈ X, i ∈ A (k i))
    (hB : ∀ i ∈ X, ∀ y ∈ X.erase i, k y ≤ k i →
      y ∈ B (k i) i ∧ g i y ≤ F (k i) i y ∧ g' i y ≤ F' (k i) i y) :
    ∑ i ∈ X, ∑ y ∈ X.erase i, g i y ≤
      ∑ j ∈ range (t + 1), ∑ i ∈ A j, ∑ y ∈ B j i, F j i y +
        ∑ j ∈ range (t + 1), ∑ i ∈ A j, ∑ y ∈ B j i, F' j i y := by
  have hsplit : ∑ i ∈ X, ∑ y ∈ X.erase i, g i y =
      ∑ i ∈ X, ∑ y ∈ (X.erase i).filter (fun y => k y ≤ k i), g i y +
        ∑ i ∈ X, ∑ y ∈ (X.erase i).filter (fun y => ¬ k y ≤ k i), g i y := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ =>
      (sum_filter_add_sum_filter_not (X.erase i) (fun y => k y ≤ k i) (fun y => g i y)).symm
  rw [hsplit]
  refine add_le_add ?_ ?_
  · exact rootcost_fixed_pair_dom X k t hk (fun i y => k y ≤ k i) g A B F hF hA
      fun i hi y hy hQ => ⟨(hB i hi y hy hQ).1, (hB i hi y hy hQ).2.1⟩
  · calc ∑ i ∈ X, ∑ y ∈ (X.erase i).filter (fun y => ¬ k y ≤ k i), g i y
        = ∑ y ∈ X, ∑ i ∈ (X.erase y).filter (fun i => ¬ k y ≤ k i), g i y :=
          rootcost_fixed_swap X (fun i y => ¬ k y ≤ k i) g
      _ = ∑ y ∈ X, ∑ i ∈ (X.erase y).filter (fun i => ¬ k y ≤ k i), g' y i :=
          sum_congr rfl fun y _ => sum_congr rfl fun i _ => hgg i y
      _ ≤ _ := rootcost_fixed_pair_dom X k t hk (fun y i => ¬ k y ≤ k i) g' A B F' hF' hA
          fun y hy i hi hQ => by
            have := hB y hy i hi (by omega)
            exact ⟨this.1, this.2.2⟩

/-- **Lag pairs read from the later pivot.** -/
theorem rootcost_fixed_lag_generic (X : Finset ι) (k : ι → ℕ) (t h : ℕ)
    (hk : ∀ i ∈ X, k i < t + 1) (g : ι → ι → ℝ) (hg : ∀ i y, g i y = g y i)
    (A : ℕ → Finset ι) (B : ℕ → ι → Finset ι) (F : ℕ → ι → ι → ℝ)
    (hF : ∀ j i y, 0 ≤ F j i y) (hA : ∀ i ∈ X, i ∈ A (k i))
    (hB : ∀ i ∈ X, ∀ y ∈ X.erase i, k y ≤ k i → k i - k y = h →
      y ∈ B (k i) i ∧ g i y ≤ F (k i) i y) :
    ∑ i ∈ X, ∑ y ∈ X.erase i, (if k i - k y + (k y - k i) = h then g i y else 0) ≤
      2 * ∑ j ∈ range (t + 1), ∑ i ∈ A j, ∑ y ∈ B j i, F j i y := by
  have hsplit : ∑ i ∈ X, ∑ y ∈ X.erase i, (if k i - k y + (k y - k i) = h then g i y else 0) =
      ∑ i ∈ X, ∑ y ∈ (X.erase i).filter (fun y => k i - k y + (k y - k i) = h ∧ k y ≤ k i),
          g i y +
        ∑ i ∈ X, ∑ y ∈ (X.erase i).filter (fun y => k i - k y + (k y - k i) = h ∧ ¬ k y ≤ k i),
          g i y := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    have e1 : ∑ y ∈ X.erase i, (if k i - k y + (k y - k i) = h then g i y else 0) =
        ∑ y ∈ (X.erase i).filter (fun y => k i - k y + (k y - k i) = h), g i y :=
      (sum_filter _ _).symm
    have e2 := sum_filter_add_sum_filter_not
      ((X.erase i).filter (fun y => k i - k y + (k y - k i) = h)) (fun y => k y ≤ k i)
      (fun y => g i y)
    rw [filter_filter, filter_filter] at e2
    rw [e1, ← e2]
  rw [hsplit, two_mul]
  refine add_le_add ?_ ?_
  · exact rootcost_fixed_pair_dom X k t hk
      (fun i y => k i - k y + (k y - k i) = h ∧ k y ≤ k i) g A B F hF hA
      fun i hi y hy hQ => by
        obtain ⟨h1, h2⟩ := hQ
        exact hB i hi y hy h2 (by omega)
  · calc ∑ i ∈ X, ∑ y ∈ (X.erase i).filter
            (fun y => k i - k y + (k y - k i) = h ∧ ¬ k y ≤ k i), g i y
        = ∑ y ∈ X, ∑ i ∈ (X.erase y).filter
            (fun i => k i - k y + (k y - k i) = h ∧ ¬ k y ≤ k i), g i y :=
          rootcost_fixed_swap X (fun i y => k i - k y + (k y - k i) = h ∧ ¬ k y ≤ k i) g
      _ = ∑ y ∈ X, ∑ i ∈ (X.erase y).filter
            (fun i => k i - k y + (k y - k i) = h ∧ ¬ k y ≤ k i), g y i :=
          sum_congr rfl fun y _ => sum_congr rfl fun i _ => hg i y
      _ ≤ _ := rootcost_fixed_pair_dom X k t hk
          (fun y i => k i - k y + (k y - k i) = h ∧ ¬ k y ≤ k i) (fun y i => g y i) A B F hF hA
          fun y hy i hi hQ => by
            obtain ⟨h1, h2⟩ := hQ
            exact hB y hy i hi (by omega) (by omega)

end book

/-! ## §3. Capping the lengths at `n + 1` (simple paths are finite) -/

section cap

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A walk of positive length in a graph whose edges lie in `S` stays in `S`. -/
theorem rootcost_fixed_walk_mem {G : SimpleGraph V} {S : Finset V}
    (hG : ∀ x y, G.Adj x y → x ∈ S ∧ y ∈ S) {x y : V} (p : G.Walk x y) :
    p.length ≠ 0 → ∀ v ∈ p.support, v ∈ S := by
  induction p with
  | nil => intro hp; exact absurd rfl hp
  | cons hab q ih =>
    intro _ v hv
    rw [Walk.support_cons, List.mem_cons] at hv
    rcases hv with rfl | hv
    · exact (hG _ _ hab).1
    · cases q with
      | nil =>
        rw [Walk.support_nil, List.mem_singleton] at hv
        subst hv
        exact (hG _ _ hab).2
      | cons h' q' => exact ih (by simp) v hv

/-- Simple paths of a graph whose edges lie in `S` have length at most `|S|`. -/
theorem rootcost_fixed_path_len {G : SimpleGraph V} {S : Finset V}
    (hG : ∀ x y, G.Adj x y → x ∈ S ∧ y ∈ S) {x y : V} (p : G.Path x y) : p.1.length ≤ S.card := by
  by_cases h0 : p.1.length = 0
  · omega
  · have hsub : p.1.support.toFinset ⊆ S := fun v hv =>
      rootcost_fixed_walk_mem hG p.1 h0 v (List.mem_toFinset.1 hv)
    have hc := card_le_card hsub
    rw [List.toFinset_card_of_nodup p.2.support_nodup, Walk.length_support] at hc
    omega

/-- `G_{≤a} = G_{≤ min(a, n+1)}` on a graph whose edges lie in `S`, `|S| ≤ n`. -/
theorem rootcost_fixed_greenLe_cap {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V}
    (hG : ∀ x y, G.Adj x y → x ∈ S ∧ y ∈ S) {n : ℕ} (hn : S.card ≤ n) (d a : ℕ) (x y : V) :
    SCGreen.greenLe G d a x y = SCGreen.greenLe G d (min a (n + 1)) x y := by
  unfold SCGreen.greenLe
  refine sum_congr (filter_congr fun p _ => ?_) fun _ _ => rfl
  have := rootcost_fixed_path_len hG p
  constructor
  · intro h; exact le_min h (by omega)
  · intro h; exact h.trans (min_le_left _ _)

/-- A list that is a chain of length `≥ 2` of a graph whose edges lie in `S` lies in `S`. -/
theorem rootcost_fixed_chain_mem {G : SimpleGraph V} {S : Finset V}
    (hG : ∀ x y, G.Adj x y → x ∈ S ∧ y ∈ S) :
    ∀ (l : List V), l.IsChain G.Adj → 2 ≤ l.length → ∀ v ∈ l, v ∈ S
  | [], _, h, _, _ => by simp at h
  | [_], _, h, _, _ => by simp at h
  | a :: b :: rest, hc, _, v, hv => by
    rw [List.isChain_cons_cons] at hc
    rcases List.mem_cons.1 hv with rfl | hv
    · exact (hG _ _ hc.1).1
    rcases List.mem_cons.1 hv with rfl | hv
    · exact (hG _ _ hc.1).2
    · exact rootcost_fixed_chain_mem hG (b :: rest) hc.2
        (by simp only [List.length_cons]; have := List.length_pos_of_mem hv; omega) v
        (List.mem_cons_of_mem _ hv)

/-- `b_h = b_{min(h, n+1)}` on a graph whose edges lie in `S`, `|S| ≤ n` (a display has at most
`max(1, |S|)` vertices). -/
theorem rootcost_fixed_bFail_cap {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V}
    (hG : ∀ x y, G.Adj x y → x ∈ S ∧ y ∈ S) {n : ℕ} (hn : S.card ≤ n) (d h : ℕ) (x : V) :
    bFail G d h x = bFail G d (min h (n + 1)) x := by
  unfold bFail
  refine sum_congr (filter_congr fun l hl => ?_) fun _ _ => rfl
  obtain ⟨-, hnd, hch⟩ := (Walks.mem_liveSet G).1 hl
  have hlen : l.length ≤ n + 1 := by
    by_cases h2 : 2 ≤ l.length
    · have hsub : l.toFinset ⊆ S := fun v hv =>
        rootcost_fixed_chain_mem hG l hch h2 v (List.mem_toFinset.1 hv)
      have := card_le_card hsub
      rw [List.toFinset_card_of_nodup hnd] at this
      omega
    · omega
  constructor
  · intro h'; exact le_min h' hlen
  · intro h'; exact h'.trans (min_le_left _ _)

variable {d : ℕ} (P : DirectedProblem V d)

theorem rootcost_fixed_rootFail_cap {n : ℕ} (hn : P.S.card ≤ n) (l : List V) (a h : ℕ) :
    rootFail P l a h = rootFail P l (min a (n + 1)) (min h (n + 1)) := by
  have hG : ∀ x y, P.GS.Adj x y → x ∈ P.S ∧ y ∈ P.S := fun x y hxy => ⟨hxy.2.1, hxy.2.2⟩
  unfold rootFail
  refine sum_congr rfl fun i _ => sum_congr rfl fun x _ => ?_
  rw [rootcost_fixed_greenLe_cap hG hn d a i x, rootcost_fixed_bFail_cap hG hn d h x]

theorem rootcost_fixed_rootContact_cap {n : ℕ} (hn : P.S.card ≤ n) (l : List V) (a h : ℕ) :
    rootContact P l a h = rootContact P l (min a (n + 1)) (min h (n + 1)) := by
  have hG : ∀ x y, (SCForest.exH P l).Adj x y → x ∈ P.S ∧ y ∈ P.S :=
    fun x y hxy => ⟨hxy.1.2.1, hxy.1.2.2⟩
  unfold rootContact
  refine sum_congr rfl fun i _ => sum_congr rfl fun x _ => ?_
  rw [rootcost_fixed_greenLe_cap hG hn d a i x]
  congr 1
  refine sum_congr rfl fun y _ => ?_
  rw [rootcost_fixed_greenLe_cap hG hn d h x y]

end cap

/-! ## §4. Pivots, current roots, exteriors -/

section piv

/-- **Pivot facts.** For a nodup path `L` of length `t + 1` and `v ∈ L` with chronological index
`k`, the prefix path at time `k` is `L.drop (t - k)`, its head is `v`, and every `v' ∈ L` with
index `k' ≤ k` lies in it at chronological index `k'`. -/
theorem rootcost_fixed_piv_list {V : Type*} [DecidableEq V] {L : List V} {t : ℕ}
    (hlen : L.length = t + 1) {v : V} (hv : v ∈ L) :
    SCForest.pivIdx L v < t + 1 ∧ (L.drop (t - SCForest.pivIdx L v)).head? = some v ∧
    ∀ v' ∈ L, SCForest.pivIdx L v' ≤ SCForest.pivIdx L v →
      v' ∈ L.drop (t - SCForest.pivIdx L v) ∧
      SCForest.pivAt (L.drop (t - SCForest.pivIdx L v)) (SCForest.pivIdx L v') = some v' := by
  have hm : L.idxOf v < L.length := List.idxOf_lt_length_of_mem hv
  have hk : SCForest.pivIdx L v = t - L.idxOf v := by unfold SCForest.pivIdx; omega
  have hdrop : t - SCForest.pivIdx L v = L.idxOf v := by omega
  refine ⟨by omega, ?_, ?_⟩
  · rw [hdrop, List.head?_drop, List.getElem?_eq_getElem hm, List.getElem_idxOf hm]
  · intro v' hv' hle
    have hm' : L.idxOf v' < L.length := List.idxOf_lt_length_of_mem hv'
    have hk' : SCForest.pivIdx L v' = t - L.idxOf v' := by unfold SCForest.pivIdx; omega
    have hmm : L.idxOf v ≤ L.idxOf v' := by omega
    rw [hdrop, hk']
    have hget : (L.drop (L.idxOf v))[L.idxOf v' - L.idxOf v]? = some v' := by
      rw [List.getElem?_drop, show L.idxOf v + (L.idxOf v' - L.idxOf v) = L.idxOf v' by omega,
        List.getElem?_eq_getElem hm', List.getElem_idxOf hm']
    refine ⟨List.mem_of_getElem? hget, ?_⟩
    unfold SCForest.pivAt
    have hlt : t - L.idxOf v' < (L.drop (L.idxOf v)).length := by
      rw [List.length_drop]; omega
    rw [List.getElem?_reverse hlt, List.length_drop,
      show L.length - L.idxOf v - 1 - (t - L.idxOf v') = L.idxOf v' - L.idxOf v by omega]
    exact hget

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)

/-- The bare path of a bare-live history: nodup, of length `t + 1`, inside `S`. -/
theorem rootcost_fixed_path_facts {t : ℕ} (u : Word d t) (hu : P.bareLiveP t u) :
    (SCGreen.barePath P u).Nodup ∧ (SCGreen.barePath P u).length = t + 1 ∧
      ∀ v ∈ SCGreen.barePath P u, v ∈ P.S := by
  obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.1 hu
  obtain ⟨hlive, hlen, -, hvis, -⟩ := SCGreen.bare_path_mass_spec P u bs hbs
  exact ⟨hlive.2.1, hlen, fun v hv => (P.bdc_inv u bs hbs).2 ((hvis v).2 hv)⟩

/-- A root of a longer prefix adjacent to a pivot of a shorter prefix is a root there. -/
theorem rootcost_fixed_mem_exX {L L' : List V} (hsub : L' ⊆ L) {y : V}
    (hy : y ∈ SCForest.exX P L) {v : V} (hv : v ∈ L') (hadj : P.GS.Adj v y) :
    y ∈ SCForest.exX P L' := by
  simp only [SCForest.exX, SCForest.extRoots, mem_filter, mem_univ, true_and,
    List.mem_toFinset] at hy ⊢
  exact ⟨fun h => hy.1 (hsub h), v, hv, hadj⟩

/-- A root adjacent to the head of a shorter prefix is a current root there. -/
theorem rootcost_fixed_mem_cur {L L' : List V} (hsub : L' ⊆ L) {i : V}
    (hi : i ∈ SCForest.exX P L) {v : V} (hhead : L'.head? = some v) (hadj : P.GS.Adj v i) :
    i ∈ curRoots P L' := by
  have hv : v ∈ L' := List.mem_of_mem_head? hhead
  unfold curRoots
  rw [mem_filter]
  exact ⟨rootcost_fixed_mem_exX P hsub hi hv hadj, v, hhead, hadj⟩

/-- The exterior shrinks as the prefix grows. -/
theorem rootcost_fixed_exH_le {L L' : List V} (hsub : L' ⊆ L) :
    SCForest.exH P L ≤ SCForest.exH P L' := by
  intro x y hxy
  exact ⟨hxy.1, fun h => hxy.2.1 (List.mem_toFinset.2 (hsub (List.mem_toFinset.1 h))),
    fun h => hxy.2.2 (List.mem_toFinset.2 (hsub (List.mem_toFinset.1 h)))⟩

end piv

/-! ## §5. The three fixed-exterior sums at a prefix -/

section core

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)

/-- `Σ_x G_{≤a}(i,x) G_{≤h}(x,y)`. -/
def rootcost_fixed_TT (G : SimpleGraph V) [DecidableRel G.Adj] (d a h : ℕ) (i y : V) : ℝ :=
  ∑ x, SCGreen.greenLe G d a i x * SCGreen.greenLe G d h x y

theorem rootcost_fixed_TT_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] (d a h : ℕ) (i y : V) :
    0 ≤ rootcost_fixed_TT G d a h i y :=
  sum_nonneg fun _ _ => mul_nonneg (SCGreen.greenLe_nonneg _ _ _ _ _)
    (SCGreen.greenLe_nonneg _ _ _ _ _)

theorem rootcost_fixed_TT_symm (G : SimpleGraph V) [DecidableRel G.Adj] (d a h : ℕ) (i y : V) :
    rootcost_fixed_TT G d a h i y = rootcost_fixed_TT G d h a y i := by
  unfold rootcost_fixed_TT
  refine sum_congr rfl fun x _ => ?_
  rw [SCGreen.greenLe_symm G d a i x, SCGreen.greenLe_symm G d h x y, mul_comm]

theorem rootcost_fixed_TT_mono {G G' : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel G'.Adj]
    (hGG : G ≤ G') (d a h : ℕ) (i y : V) :
    rootcost_fixed_TT G d a h i y ≤ rootcost_fixed_TT G' d a h i y :=
  sum_le_sum fun x _ => mul_le_mul (SCGreen.greenLe_mono_graph (d := d) hGG a i x)
    (SCGreen.greenLe_mono_graph (d := d) hGG h x y) (SCGreen.greenLe_nonneg _ _ _ _ _)
    (SCGreen.greenLe_nonneg _ _ _ _ _)

theorem rootcost_fixed_mul_sum_comm {β : Type*} (s : Finset β) (f : V → ℝ) (g : V → β → ℝ) :
    ∑ x, f x * ∑ y ∈ s, g x y = ∑ y ∈ s, ∑ x, f x * g x y := by
  simp_rw [mul_sum]
  exact sum_comm

theorem rootcost_fixed_bFail_nonneg (hd : 1 ≤ d) (h : ℕ) (x : V) : 0 ≤ bFail P.GS d h x := by
  unfold bFail
  exact sum_nonneg fun l hl => Walks.disp_nonneg x hd (fun v => P.GS_degree_le v)
    (mem_filter.1 hl).1

/-- (rootfailure) from the current roots. -/
theorem rootcost_fixed_fail_core (hd : 1 ≤ d) {L : List V} {t : ℕ} (hlen : L.length = t + 1)
    (a h : ℕ) :
    rootFail P L a h ≤ ∑ j ∈ range (t + 1), ∑ i ∈ curRoots P (L.drop (t - j)),
      ∑ x, SCGreen.greenLe P.GS d a i x * bFail P.GS d h x := by
  obtain ⟨asg, hasg⟩ := SCForest.exists_assignment P L.toFinset
  unfold rootFail
  refine rootcost_fixed_single_dom (SCForest.exX P L) (fun r => SCForest.pivIdx L (asg r)) t
    (fun i hi => (rootcost_fixed_piv_list hlen (List.mem_toFinset.1 (hasg i hi).1)).1) _
    (fun j => curRoots P (L.drop (t - j)))
    (fun _ i => ∑ x, SCGreen.greenLe P.GS d a i x * bFail P.GS d h x)
    (fun _ i => sum_nonneg fun x _ => mul_nonneg (SCGreen.greenLe_nonneg _ _ _ _ _)
      (rootcost_fixed_bFail_nonneg P hd h x)) fun i hi => ⟨?_, le_rfl⟩
  obtain ⟨hv, hadj⟩ := hasg i hi
  obtain ⟨-, hhead, -⟩ := rootcost_fixed_piv_list hlen (List.mem_toFinset.1 hv)
  exact rootcost_fixed_mem_cur P (List.drop_subset _ _) hi hhead hadj

/-- (rootcontact) from the current roots, pairs read from the later pivot. -/
theorem rootcost_fixed_contact_core {L : List V} {t : ℕ} (hlen : L.length = t + 1) (a h : ℕ) :
    rootContact P L a h ≤
      ∑ j ∈ range (t + 1), ∑ i ∈ curRoots P (L.drop (t - j)),
          ∑ y ∈ (SCForest.exX P (L.drop (t - j))).erase i,
            rootcost_fixed_TT (SCForest.exH P (L.drop (t - j))) d a h i y +
        ∑ j ∈ range (t + 1), ∑ i ∈ curRoots P (L.drop (t - j)),
          ∑ y ∈ (SCForest.exX P (L.drop (t - j))).erase i,
            rootcost_fixed_TT (SCForest.exH P (L.drop (t - j))) d h a i y := by
  obtain ⟨asg, hasg⟩ := SCForest.exists_assignment P L.toFinset
  have e : rootContact P L a h = ∑ i ∈ SCForest.exX P L, ∑ y ∈ (SCForest.exX P L).erase i,
      rootcost_fixed_TT (SCForest.exH P L) d a h i y := by
    unfold rootContact rootcost_fixed_TT
    exact sum_congr rfl fun i _ => rootcost_fixed_mul_sum_comm _ _ _
  rw [e]
  refine rootcost_fixed_contact_generic (SCForest.exX P L) (fun r => SCForest.pivIdx L (asg r)) t
    (fun i hi => (rootcost_fixed_piv_list hlen (List.mem_toFinset.1 (hasg i hi).1)).1)
    (fun i y => rootcost_fixed_TT (SCForest.exH P L) d a h i y)
    (fun i y => rootcost_fixed_TT (SCForest.exH P L) d h a i y)
    (fun i y => rootcost_fixed_TT_symm _ d a h i y)
    (fun j => curRoots P (L.drop (t - j))) (fun j i => (SCForest.exX P (L.drop (t - j))).erase i)
    (fun j i y => rootcost_fixed_TT (SCForest.exH P (L.drop (t - j))) d a h i y)
    (fun j i y => rootcost_fixed_TT (SCForest.exH P (L.drop (t - j))) d h a i y)
    (fun _ _ _ => rootcost_fixed_TT_nonneg _ _ _ _ _ _)
    (fun _ _ _ => rootcost_fixed_TT_nonneg _ _ _ _ _ _) ?_ ?_
  · intro i hi
    obtain ⟨hv, hadj⟩ := hasg i hi
    obtain ⟨-, hhead, -⟩ := rootcost_fixed_piv_list hlen (List.mem_toFinset.1 hv)
    exact rootcost_fixed_mem_cur P (List.drop_subset _ _) hi hhead hadj
  · intro i hi y hy hky
    obtain ⟨hyi, hyX⟩ := mem_erase.1 hy
    obtain ⟨hv, -⟩ := hasg i hi
    obtain ⟨hv', hadj'⟩ := hasg y hyX
    obtain ⟨-, -, hall⟩ := rootcost_fixed_piv_list hlen (List.mem_toFinset.1 hv)
    obtain ⟨hmem, -⟩ := hall (asg y) (List.mem_toFinset.1 hv') hky
    have hle := rootcost_fixed_exH_le P (List.drop_subset (t - SCForest.pivIdx L (asg i)) L)
    exact ⟨mem_erase.2 ⟨hyi, rootcost_fixed_mem_exX P (List.drop_subset _ _) hyX hmem hadj'⟩,
      rootcost_fixed_TT_mono hle d a h i y, rootcost_fixed_TT_mono hle d h a i y⟩

/-- (rootlag) from the current roots, pairs read from the later pivot. -/
theorem rootcost_fixed_lag_core {L : List V} {t : ℕ} (hlen : L.length = t + 1) {asg : V → V}
    (hasg : SCForest.IsAssignment P.GS L.toFinset (SCForest.exX P L) asg) (h : ℕ) :
    rootLag P L asg h ≤ 2 * ∑ j ∈ range (t + 1), ∑ i ∈ curRoots P (L.drop (t - j)),
      ∑ y ∈ ((SCForest.exX P (L.drop (t - j))).erase i).filter
          (fun y => h ≤ j ∧ ∃ v ∈ SCForest.pivAt (L.drop (t - j)) (j - h), P.GS.Adj v y),
        Walks.greenFn (SCForest.exH P (L.drop (t - j))) d i y := by
  unfold rootLag
  refine rootcost_fixed_lag_generic (SCForest.exX P L) (fun r => SCForest.pivIdx L (asg r)) t h
    (fun i hi => (rootcost_fixed_piv_list hlen (List.mem_toFinset.1 (hasg i hi).1)).1)
    (fun i y => Walks.greenFn (SCForest.exH P L) d i y)
    (fun i y => Walks.greenFn_symm _ d i y)
    (fun j => curRoots P (L.drop (t - j)))
    (fun j i => ((SCForest.exX P (L.drop (t - j))).erase i).filter
          (fun y => h ≤ j ∧ ∃ v ∈ SCForest.pivAt (L.drop (t - j)) (j - h), P.GS.Adj v y))
    (fun j i y => Walks.greenFn (SCForest.exH P (L.drop (t - j))) d i y)
    (fun _ _ _ => Walks.greenFn_nonneg _ _ _ _) ?_ ?_
  · intro i hi
    obtain ⟨hv, hadj⟩ := hasg i hi
    obtain ⟨-, hhead, -⟩ := rootcost_fixed_piv_list hlen (List.mem_toFinset.1 hv)
    exact rootcost_fixed_mem_cur P (List.drop_subset _ _) hi hhead hadj
  · intro i hi y hy hky hlag
    obtain ⟨hyi, hyX⟩ := mem_erase.1 hy
    obtain ⟨hv, -⟩ := hasg i hi
    obtain ⟨hv', hadj'⟩ := hasg y hyX
    obtain ⟨-, -, hall⟩ := rootcost_fixed_piv_list hlen (List.mem_toFinset.1 hv)
    obtain ⟨hmem, hpiv⟩ := hall (asg y) (List.mem_toFinset.1 hv') hky
    have hle := rootcost_fixed_exH_le P (List.drop_subset (t - SCForest.pivIdx L (asg i)) L)
    refine ⟨mem_filter.2 ⟨mem_erase.2 ⟨hyi,
      rootcost_fixed_mem_exX P (List.drop_subset _ _) hyX hmem hadj'⟩, by omega, asg y, ?_, hadj'⟩,
      SCGreen.greenFn_mono_graph (d := d) hle i y⟩
    rw [show SCForest.pivIdx L (asg i) - h = SCForest.pivIdx L (asg y) by omega]
    exact hpiv

/-! ### The same sums written with `preVal` on the prefixes -/

theorem rootcost_fixed_fail_le (hd : 1 ≤ d) {t : ℕ} (u : Word d t) (hu : P.bareLiveP t u)
    (a h : ℕ) :
    rootFail P (SCGreen.barePath P u) a h ≤
      ∑ j ∈ range (t + 1), SCGreen.preVal (rootFailCur P a h) u j := by
  obtain ⟨-, hlen, -⟩ := rootcost_fixed_path_facts P u hu
  refine (rootcost_fixed_fail_core P hd hlen a h).trans (le_of_eq ?_)
  refine sum_congr rfl fun j hj => ?_
  have hjt : j ≤ t := Nat.lt_succ_iff.1 (mem_range.1 hj)
  unfold SCGreen.preVal
  rw [dif_pos hjt]
  simp only [rootFailCur]
  rw [SCGreen.barePath_wpre P u hu j hjt]

theorem rootcost_fixed_contact_le {t : ℕ} (u : Word d t) (hu : P.bareLiveP t u) (a h : ℕ) :
    rootContact P (SCGreen.barePath P u) a h ≤
      ∑ j ∈ range (t + 1), SCGreen.preVal (rootContactCur P a h) u j +
        ∑ j ∈ range (t + 1), SCGreen.preVal (rootContactCur P h a) u j := by
  obtain ⟨-, hlen, -⟩ := rootcost_fixed_path_facts P u hu
  have hR : ∀ a h : ℕ, ∑ j ∈ range (t + 1), SCGreen.preVal (rootContactCur P a h) u j =
      ∑ j ∈ range (t + 1), ∑ i ∈ curRoots P ((SCGreen.barePath P u).drop (t - j)),
        ∑ y ∈ (SCForest.exX P ((SCGreen.barePath P u).drop (t - j))).erase i,
          rootcost_fixed_TT (SCForest.exH P ((SCGreen.barePath P u).drop (t - j))) d a h i y := by
    intro a h
    refine sum_congr rfl fun j hj => ?_
    have hjt : j ≤ t := Nat.lt_succ_iff.1 (mem_range.1 hj)
    unfold SCGreen.preVal
    rw [dif_pos hjt]
    simp only [rootContactCur]
    rw [SCGreen.barePath_wpre P u hu j hjt]
    exact sum_congr rfl fun i _ => rootcost_fixed_mul_sum_comm _ _ _
  rw [hR a h, hR h a]
  exact rootcost_fixed_contact_core P hlen a h

theorem rootcost_fixed_lag_le {t : ℕ} (u : Word d t) (hu : P.bareLiveP t u) {asg : V → V}
    (hasg : SCForest.IsAssignment P.GS (SCGreen.barePath P u).toFinset
      (SCForest.exX P (SCGreen.barePath P u)) asg) (h : ℕ) :
    rootLag P (SCGreen.barePath P u) asg h ≤
      2 * ∑ j ∈ range (t + 1), SCGreen.preVal (lagCur P h) u j := by
  obtain ⟨-, hlen, -⟩ := rootcost_fixed_path_facts P u hu
  refine (rootcost_fixed_lag_core P hlen hasg h).trans (le_of_eq ?_)
  congr 1
  refine sum_congr rfl fun j hj => ?_
  have hjt : j ≤ t := Nat.lt_succ_iff.1 (mem_range.1 hj)
  unfold SCGreen.preVal
  rw [dif_pos hjt]
  simp only [lagCur]
  rw [SCGreen.barePath_wpre P u hu j hjt]

/-- No lag `h` is possible at a departure `j < h`. -/
theorem rootcost_fixed_lagCur_zero {h j : ℕ} (hj : j < h) (u : Word d j) : lagCur P h j u = 0 := by
  unfold lagCur
  refine sum_eq_zero fun i _ => sum_eq_zero fun y hy => ?_
  exact absurd (mem_filter.1 hy).2.1 (by omega)

end core

/-! ## §6. The normalised family and the charge -/

section fam

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)

/-- The normalised costs: `c = 0`: `rootFailCur(a,h)/((a+1)(h+1))`; `c = 1`:
`rootContactCur(a,h)/(a+h+2)²`; otherwise `lagCur(a)`. -/
def rootcost_fixed_fam (c a h : ℕ) : Fn d := fun t u =>
  if c = 0 then (((a : ℝ) + 1) * ((h : ℝ) + 1))⁻¹ * rootFailCur P a h t u
  else if c = 1 then (((a : ℝ) + h + 2) ^ 2)⁻¹ * rootContactCur P a h t u
  else lagCur P a t u

theorem rootcost_fixed_fam_nonneg (hd : 1 ≤ d) (c a h t : ℕ) (u : Word d t) :
    0 ≤ rootcost_fixed_fam P c a h t u := by
  unfold rootcost_fixed_fam
  split_ifs
  · refine mul_nonneg (by positivity) ?_
    unfold rootFailCur
    exact sum_nonneg fun i _ => sum_nonneg fun x _ =>
      mul_nonneg (SCGreen.greenLe_nonneg _ _ _ _ _) (rootcost_fixed_bFail_nonneg P hd h x)
  · refine mul_nonneg (by positivity) ?_
    unfold rootContactCur
    exact sum_nonneg fun i _ => sum_nonneg fun x _ =>
      mul_nonneg (SCGreen.greenLe_nonneg _ _ _ _ _)
        (sum_nonneg fun y _ => SCGreen.greenLe_nonneg _ _ _ _ _)
  · unfold lagCur
    exact sum_nonneg fun i _ => sum_nonneg fun y _ => Walks.greenFn_nonneg _ _ _ _

theorem rootcost_fixed_fam_unifRem {Ca Cb Cc : ℝ}
    (ha : ∀ w h : ℕ, UnifRem P.bareLiveP (rootFailCur P w h) (Ca * ((w : ℝ) + 1) * ((h : ℝ) + 1)))
    (hb : ∀ w h : ℕ, UnifRem P.bareLiveP (rootContactCur P w h) (Cb * ((w : ℝ) + h + 2) ^ 2))
    (hc : ∀ h : ℕ, UnifRem P.bareLiveP (lagCur P h) Cc) (hCa : 0 ≤ Ca) (hCb : 0 ≤ Cb)
    (hCc : 0 ≤ Cc) (c a h : ℕ) :
    UnifRem P.bareLiveP (rootcost_fixed_fam P c a h) (Ca + Cb + Cc + 1) := by
  by_cases hc0 : c = 0
  · have e : rootcost_fixed_fam P c a h =
        fun t u => (((a : ℝ) + 1) * ((h : ℝ) + 1))⁻¹ * rootFailCur P a h t u := by
      funext t u; simp [rootcost_fixed_fam, hc0]
    rw [e]
    have hK : (0 : ℝ) < ((a : ℝ) + 1) * ((h : ℝ) + 1) := by positivity
    refine rootcost_fixed_unifRem_mono _ ?_
      (rootcost_fixed_unifRem_smul _ (inv_nonneg.2 hK.le) (ha a h))
    have : (((a : ℝ) + 1) * ((h : ℝ) + 1))⁻¹ * (Ca * ((a : ℝ) + 1) * ((h : ℝ) + 1)) = Ca := by
      field_simp
    rw [this]; linarith
  by_cases hc1 : c = 1
  · have e : rootcost_fixed_fam P c a h =
        fun t u => (((a : ℝ) + h + 2) ^ 2)⁻¹ * rootContactCur P a h t u := by
      funext t u; simp [rootcost_fixed_fam, hc1]
    rw [e]
    have hK : (0 : ℝ) < ((a : ℝ) + h + 2) ^ 2 := by positivity
    refine rootcost_fixed_unifRem_mono _ ?_
      (rootcost_fixed_unifRem_smul _ (inv_nonneg.2 hK.le) (hb a h))
    have : (((a : ℝ) + h + 2) ^ 2)⁻¹ * (Cb * ((a : ℝ) + h + 2) ^ 2) = Cb := by
      field_simp
    rw [this]; linarith
  · have e : rootcost_fixed_fam P c a h = lagCur P a := by
      funext t u; simp [rootcost_fixed_fam, hc0, hc1]
    rw [e]
    exact rootcost_fixed_unifRem_mono _ (by linarith) (hc a)

theorem rootcost_fixed_fam_fail (a h : ℕ) :
    rootFailCur P a h = fun t u => (((a : ℝ) + 1) * ((h : ℝ) + 1)) * rootcost_fixed_fam P 0 a h t u := by
  funext t u
  have hK : (((a : ℝ) + 1) * ((h : ℝ) + 1)) ≠ 0 := by positivity
  have e : rootcost_fixed_fam P 0 a h t u =
      (((a : ℝ) + 1) * ((h : ℝ) + 1))⁻¹ * rootFailCur P a h t u := by
    simp [rootcost_fixed_fam]
  rw [e, mul_inv_cancel_left₀ hK]

theorem rootcost_fixed_fam_contact (a h : ℕ) :
    rootContactCur P a h = fun t u => (((a : ℝ) + h + 2) ^ 2) * rootcost_fixed_fam P 1 a h t u := by
  funext t u
  have hK : (((a : ℝ) + h + 2) ^ 2) ≠ 0 := by positivity
  have e : rootcost_fixed_fam P 1 a h t u =
      (((a : ℝ) + h + 2) ^ 2)⁻¹ * rootContactCur P a h t u := by
    simp [rootcost_fixed_fam]
  rw [e, mul_inv_cancel_left₀ hK]

theorem rootcost_fixed_fam_lag (a : ℕ) : lagCur P a = rootcost_fixed_fam P 2 a 0 := by
  funext t u
  simp [rootcost_fixed_fam]

end fam

/-! ## §7. The node -/

/-- **[C4-FIXED]** (glue; clocks.md (C4): "For fixed exteriors a single `Z` works for all lengths,
by the cost norm bound and a union bound over integer horizons up to the graph size"; exterior.tex
proof of `rootcost`: "Read from the later pivot … Finally all length thresholds and differences may
be capped at `n+1` since simple paths are finite. This gives a common `Z` for all the bounds").
Proved form, under the name requested by the prover task; signature = frozen statement plus the
`may_assume` hypothesis `H_charge_union`. -/
theorem rootcost_fixed_proof {d : ℕ} (hd : 2 ≤ d)
    (h4a : ∃ C : ℝ, 0 ≤ C ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d)
      (w h : ℕ), UnifRem P.bareLiveP (rootFailCur P w h) (C * ((w : ℝ) + 1) * ((h : ℝ) + 1)))
    (h4b : ∃ C : ℝ, 0 ≤ C ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d)
      (w h : ℕ), UnifRem P.bareLiveP (rootContactCur P w h) (C * ((w : ℝ) + h + 2) ^ 2))
    (h4c : ∃ C : ℝ, 0 ≤ C ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d)
      (h : ℕ), UnifRem P.bareLiveP (lagCur P h) C)
    (H_charge_union : ChargeUnionStmt d) :
    RootCostStmt d := by
  obtain ⟨Ca, hCa, h4a⟩ := h4a
  obtain ⟨Cb, hCb, h4b⟩ := h4b
  obtain ⟨Cc, hCc, h4c⟩ := h4c
  have hd1 : 1 ≤ d := by omega
  have hM1 : (1 : ℝ) ≤ Ca + Cb + Cc + 1 := by linarith
  have hM0 : (0 : ℝ) < Ca + Cb + Cc + 1 := by linarith
  refine ⟨1 / (2 * (Ca + Cb + Cc + 1)),
    4 + (1 + 1 / (2 * (Ca + Cb + Cc + 1) * Real.log 2)), 2 * (Ca + Cb + Cc + 1),
    div_pos one_pos (by linarith), by linarith, ?_⟩
  intro V _ _ P n hn N
  have hcard : (Fintype.card (Fin 3 × Fin (n + 2) × Fin (n + 2)) : ℝ) ≤
      (2 * (n : ℝ) + 2) ^ (4 : ℝ) := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    simp only [Fintype.card_prod, Fintype.card_fin]
    push_cast
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith [pow_nonneg hn0 2, pow_nonneg hn0 3, pow_nonneg hn0 4]
  have hnn : ∀ (ι : Fin 3 × Fin (n + 2) × Fin (n + 2)) (t : ℕ) (u : Word d t),
      0 ≤ rootcost_fixed_fam P ι.1 ι.2.1 ι.2.2 t u :=
    fun ι t u => rootcost_fixed_fam_nonneg P hd1 _ _ _ t u
  have hU : ∀ ι : Fin 3 × Fin (n + 2) × Fin (n + 2),
      UnifRem P.bareLiveP (rootcost_fixed_fam P ι.1 ι.2.1 ι.2.2) (Ca + Cb + Cc + 1) :=
    fun ι => rootcost_fixed_fam_unifRem P (h4a V P) (h4b V P) (h4c V P) hCa hCb hCc _ _ _
  obtain ⟨Z, hZ, hZb⟩ := H_charge_union hM0 (by norm_num : (0 : ℝ) ≤ 4) V P n N
    (Fin 3 × Fin (n + 2) × Fin (n + 2)) hcard
    (fun ι => rootcost_fixed_fam P ι.1 ι.2.1 ι.2.2) hnn hU
  refine ⟨Z, hZ, ?_⟩
  intro w t ht hlive
  have hZ1 : 1 ≤ Z w := hZ.1 w
  -- the per-member bound at this prefix
  have hmem : ∀ c a h : ℕ, c < 3 → a < n + 2 → h < n + 2 →
      ∑ j ∈ range (t + 1), SCGreen.preVal (rootcost_fixed_fam P c a h) (SCGreen.wpre w t ht) j ≤
        (Ca + Cb + Cc + 1) * Z w := fun c a h hc ha hh =>
    rootcost_fixed_prefix_bound P (rootcost_fixed_fam_nonneg P hd1 c a h)
      (rootcost_fixed_fam_unifRem P (h4a V P) (h4b V P) (h4c V P) hCa hCb hCc c a h) hM1 w t ht
      hlive hZ1 (hZb (⟨c, hc⟩, ⟨a, ha⟩, ⟨h, hh⟩) w)
  have hsmul : ∀ (K : ℝ) (F : Fn d), ∑ j ∈ range (t + 1),
      SCGreen.preVal (fun t u => K * F t u) (SCGreen.wpre w t ht) j =
        K * ∑ j ∈ range (t + 1), SCGreen.preVal F (SCGreen.wpre w t ht) j := by
    intro K F
    rw [mul_sum]
    exact sum_congr rfl fun j _ => rootcost_fixed_preVal_smul K F _ j
  have hMZ : 0 ≤ (Ca + Cb + Cc + 1) * Z w := mul_nonneg hM0.le (by linarith)
  refine ⟨fun a h => ?_, fun a h => ?_, fun asg hasg h => ?_⟩
  · -- (rootfailure)
    set a' := min a (n + 1) with ha'
    set h' := min h (n + 1) with hh'
    have ha'le : (a' : ℝ) ≤ a := Nat.cast_le.2 (min_le_left _ _)
    have hh'le : (h' : ℝ) ≤ h := Nat.cast_le.2 (min_le_left _ _)
    have h1 := rootcost_fixed_fail_le P hd1 (SCGreen.wpre w t ht) hlive a' h'
    rw [rootcost_fixed_fam_fail P a' h', hsmul] at h1
    have h2 := hmem 0 a' h' (by norm_num) (by omega) (by omega)
    have hK : ((a' : ℝ) + 1) * ((h' : ℝ) + 1) ≤ ((a : ℝ) + 1) * ((h : ℝ) + 1) := by
      exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    unfold preP
    rw [rootcost_fixed_rootFail_cap P hn]
    calc rootFail P (SCGreen.barePath P (SCGreen.wpre w t ht)) a' h'
        ≤ ((a' : ℝ) + 1) * ((h' : ℝ) + 1) * ((Ca + Cb + Cc + 1) * Z w) :=
          h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
      _ ≤ ((a : ℝ) + 1) * ((h : ℝ) + 1) * ((Ca + Cb + Cc + 1) * Z w) :=
          mul_le_mul_of_nonneg_right hK hMZ
      _ ≤ 2 * (Ca + Cb + Cc + 1) * ((a : ℝ) + 1) * ((h : ℝ) + 1) * Z w := by
          have : 0 ≤ ((a : ℝ) + 1) * ((h : ℝ) + 1) * ((Ca + Cb + Cc + 1) * Z w) :=
            mul_nonneg (by positivity) hMZ
          nlinarith
  · -- (rootcontact)
    set a' := min a (n + 1) with ha'
    set h' := min h (n + 1) with hh'
    have ha'le : (a' : ℝ) ≤ a := Nat.cast_le.2 (min_le_left _ _)
    have hh'le : (h' : ℝ) ≤ h := Nat.cast_le.2 (min_le_left _ _)
    have h1 := rootcost_fixed_contact_le P (SCGreen.wpre w t ht) hlive a' h'
    rw [rootcost_fixed_fam_contact P a' h', rootcost_fixed_fam_contact P h' a', hsmul,
      hsmul] at h1
    have h2 := hmem 1 a' h' (by norm_num) (by omega) (by omega)
    have h3 := hmem 1 h' a' (by norm_num) (by omega) (by omega)
    have hsym : ((h' : ℝ) + a' + 2) ^ 2 = ((a' : ℝ) + h' + 2) ^ 2 := by ring
    rw [hsym] at h1
    have hK : ((a' : ℝ) + h' + 2) ^ 2 ≤ ((a : ℝ) + h + 2) ^ 2 := by
      apply pow_le_pow_left₀ (by positivity); linarith
    unfold preP
    rw [rootcost_fixed_rootContact_cap P hn]
    calc rootContact P (SCGreen.barePath P (SCGreen.wpre w t ht)) a' h'
        ≤ ((a' : ℝ) + h' + 2) ^ 2 * ((Ca + Cb + Cc + 1) * Z w) +
            ((a' : ℝ) + h' + 2) ^ 2 * ((Ca + Cb + Cc + 1) * Z w) :=
          h1.trans (add_le_add (mul_le_mul_of_nonneg_left h2 (by positivity))
            (mul_le_mul_of_nonneg_left h3 (by positivity)))
      _ ≤ ((a : ℝ) + h + 2) ^ 2 * ((Ca + Cb + Cc + 1) * Z w) +
            ((a : ℝ) + h + 2) ^ 2 * ((Ca + Cb + Cc + 1) * Z w) :=
          add_le_add (mul_le_mul_of_nonneg_right hK hMZ) (mul_le_mul_of_nonneg_right hK hMZ)
      _ = 2 * (Ca + Cb + Cc + 1) * ((a : ℝ) + h + 2) ^ 2 * Z w := by ring
  · -- (rootlag)
    have h1 := rootcost_fixed_lag_le P (SCGreen.wpre w t ht) hlive hasg h
    obtain ⟨-, hlen, hS⟩ := rootcost_fixed_path_facts P (SCGreen.wpre w t ht) hlive
    unfold preP
    by_cases hh : h < n + 2
    · rw [rootcost_fixed_fam_lag P h] at h1
      have h2 := hmem 2 h 0 (by norm_num) hh (by omega)
      calc rootLag P (SCGreen.barePath P (SCGreen.wpre w t ht)) asg h
          ≤ 2 * ((Ca + Cb + Cc + 1) * Z w) := h1.trans (by linarith)
        _ = 2 * (Ca + Cb + Cc + 1) * Z w := by ring
    · -- `t < |S| ≤ n < h`: no lag `h` occurs
      have htS : t + 1 ≤ P.S.card := by
        have hsub : (SCGreen.barePath P (SCGreen.wpre w t ht)).toFinset ⊆ P.S :=
          fun v hv => hS v (List.mem_toFinset.1 hv)
        have := card_le_card hsub
        rw [List.toFinset_card_of_nodup
          (rootcost_fixed_path_facts P (SCGreen.wpre w t ht) hlive).1, hlen] at this
        exact this
      have h0 : ∑ j ∈ range (t + 1), SCGreen.preVal (lagCur P h) (SCGreen.wpre w t ht) j = 0 := by
        refine sum_eq_zero fun j hj => ?_
        have hjt : j ≤ t := Nat.lt_succ_iff.1 (mem_range.1 hj)
        unfold SCGreen.preVal
        rw [dif_pos hjt]
        exact rootcost_fixed_lagCur_zero P (by omega) _
      rw [h0, mul_zero] at h1
      exact h1.trans (by nlinarith)

/-- **[C4-FIXED]** under its plan name (§11.2); signature verbatim from the frozen template plus
the `may_assume` hypothesis. -/
theorem rootcost_fixed {d : ℕ} (hd : 2 ≤ d)
    (h4a : ∃ C : ℝ, 0 ≤ C ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d)
      (w h : ℕ), UnifRem P.bareLiveP (rootFailCur P w h) (C * ((w : ℝ) + 1) * ((h : ℝ) + 1)))
    (h4b : ∃ C : ℝ, 0 ≤ C ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d)
      (w h : ℕ), UnifRem P.bareLiveP (rootContactCur P w h) (C * ((w : ℝ) + h + 2) ^ 2))
    (h4c : ∃ C : ℝ, 0 ≤ C ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d)
      (h : ℕ), UnifRem P.bareLiveP (lagCur P h) C)
    (H_charge_union : ChargeUnionStmt d) :
    RootCostStmt d :=
  rootcost_fixed_proof hd h4a h4b h4c H_charge_union

end NP
end SCClkRows
end CritFPTAS

#print axioms CritFPTAS.SCClkRows.NP.rootcost_fixed_proof
#print axioms CritFPTAS.SCClkRows.NP.rootcost_fixed
