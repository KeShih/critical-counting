import CritFPTAS.SCForestForeDefs
import CritFPTAS.SCForestN_nsum_le

/-!
# SC-FOREST node [FD-LAST] `fore_last` (obligation `scforest`, round 2, deterministic)

Frozen statement: `ForeLastStmt d` (`lean/CritFPTAS/SCForestForeDefs.lean:557`, sha256
`d25da0ef3b682a083f0a35fbd15b52b1e14af987be391236efb2911d69178f81`); template
`lean/CritFPTAS/SCForestSubNodes.lean:90` (sha256
`ac747d4fbbfc063a11bbe95ee6d9942e58638e28529c6d425ef6a3fedb24cd8b`),
`theorem fore_last {d : ℕ} (hd : 2 ≤ d) : ForeLastStmt d`. Proved here as `N.fore_last` (node-file
convention, report §15.4) and `N.fore_last_proof`, both with the verbatim template type. No
hypotheses (`may_assume` is empty).

Source (forest.md §1): "counting at most `C d^r` descendants at depth `r`" (the ears lost by
reversing at the prefix itself end at the newest pivot; report J-F2).

## Proof

Write `ρ = treeRoot`, `σ(x,y) = (-1/d)^{r(x)+r(y)+1}` (`nsum_le_sig`) and `v_t` for the head of `l`.

1. `fore_last_roots_card`: the roots `i ∈ X` with `asg i = v_t` are `P.GS`-neighbours of `v_t`
   (`IsAssignment`), so there are at most `d+1` of them (`GS_degree_le`); none if `l = []`.
2. `fore_last_edge_wt`: along an edge with rooted ends, `|r(x) - r(y)| ≤ 1`, so
   `r(x)+r(y)+1 ≤ 2 r_e + 2` and `d^{-2 r_e} ≤ d² |σ(x,y)|`.
3. `fore_last_generic`: if every chord of `F` can be written `s(x,y)` with `ρ x ∈ R`, then
   `Σ_{e∈F} d^{-2r_e} ≤ d² Σ_{(x,y)} Σ_{i∈R} rowT_i(x,y) ≤ d² |R| C_r` (fibres of `(x,y) ↦ s(x,y)`
   over `F`, then the row bound `nsum_le_row` per tree).
4. `fore_last`: `R = {i ∈ X : l.head? = some (asg i)}`, `F` the `FdLast` chords; for `u ∈ e` with
   `asg (ρ u) = v_t` write `e = s(u, w)`; `ρ u ∈ X` by `nsum_le_treeRoot_mem`.
   `C₄ = d² (d+1) C_r`, `C_r = nsum_le_Cr (d+1) d` (`q = (d+1) d^{-2} < 1`, `nsum_le_q_lt`).

The constant depends on `d` only (frozen order: `C₄` before `V`, `P`, `l`, `a`). The liveness
hypothesis is not used.

Reused: `SCForestN_nsum_le.lean` (`nsum_le_row`, `nsum_le_rowT`, `nsum_le_sig`, `nsum_le_Cr`,
`nsum_le_Cr_nonneg`, `nsum_le_q_lt`, `nsum_le_exH_deg`, `nsum_le_chord_facts`,
`nsum_le_depth_le_of_adj`, `nsum_le_treeRoot_mem`); root `DirectedProblem.GS_degree_le`
(`ScaleLocal.lean`). Mathlib: `Sym2.mem_iff_exists`, `Finset.sum_fiberwise_of_maps_to`,
`Finset.single_le_sum`, `Finset.sum_le_sum_of_subset_of_nonneg`, `Finset.sum_comm`,
`SimpleGraph.card_neighborFinset_eq_degree`, `pow_le_pow_of_le_one`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace CritFPTAS
namespace SCForest
namespace N

open Finset Walks SimpleGraph SCGreen

section generic

variable {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) (X : Finset V)

/-- `d^{-2 r_e} ≤ d² |σ(x,y)|` along an edge with rooted endpoints (`|r(x) - r(y)| ≤ 1`). -/
lemma fore_last_edge_wt {d : ℕ} (hd : 1 ≤ d) {x y : V} (hxy : H.Adj x y) (hx : Rooted H X x)
    (hy : Rooted H X y) :
    ((d : ℝ)⁻¹) ^ (2 * edgeDepth H X s(x, y)) ≤ (d : ℝ) ^ 2 * |nsum_le_sig H X d (x, y)| := by
  have h1 := nsum_le_depth_le_of_adj H X hxy hy
  have h2 := nsum_le_depth_le_of_adj H X hxy.symm hx
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have hdi0 : (0 : ℝ) ≤ (d : ℝ)⁻¹ := inv_nonneg.2 hdpos.le
  have hdi : (d : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hd)
  have hE : edgeDepth H X s(x, y) = min (depth H X x) (depth H X y) := rfl
  have hS : |nsum_le_sig H X d (x, y)| = ((d : ℝ)⁻¹) ^ (depth H X x + depth H X y + 1) := by
    show |(-(d : ℝ)⁻¹) ^ (depth H X x + depth H X y + 1)| = _
    rw [abs_pow, abs_neg, abs_inv, Nat.abs_cast]
  rw [hE, hS]
  have hle : ((d : ℝ)⁻¹) ^ (2 * min (depth H X x) (depth H X y) + 2) ≤
      ((d : ℝ)⁻¹) ^ (depth H X x + depth H X y + 1) :=
    pow_le_pow_of_le_one hdi0 hdi (by omega)
  have hdd : (d : ℝ) ^ 2 * ((d : ℝ)⁻¹) ^ 2 = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hdpos.ne', one_pow]
  have heq : ((d : ℝ)⁻¹) ^ (2 * min (depth H X x) (depth H X y)) =
      (d : ℝ) ^ 2 * ((d : ℝ)⁻¹) ^ (2 * min (depth H X x) (depth H X y) + 2) := by
    rw [pow_add, mul_comm (((d : ℝ)⁻¹) ^ (2 * min (depth H X x) (depth H X y))), ← mul_assoc, hdd,
      one_mul]
  rw [heq]
  exact mul_le_mul_of_nonneg_left hle (by positivity)

/-- The row terms are nonnegative. -/
lemma fore_last_rowT_nonneg (d : ℕ) (par : V → Option V) (i : V) (xy : V × V) :
    0 ≤ nsum_le_rowT H X d par i xy := by
  unfold nsum_le_rowT; split_ifs <;> positivity

/-- **Chords meeting a set of trees.** If every chord of `F` is `s(x,y)` with the tree root of `x`
in `R`, then `Σ_{e∈F} d^{-2 r_e} ≤ d² |R| C_r` (`C_r` the ordered-chord weight of one tree,
`nsum_le_row`). -/
lemma fore_last_generic {par : V → Option V} (hpar : IsBFSForest H X par) {D d : ℕ} (hd : 1 ≤ d)
    (hdeg : ∀ (x : V) (s : Finset V), (∀ y ∈ s, H.Adj x y) → s.card ≤ D)
    (hq : (D : ℝ) * ((d : ℝ)⁻¹) ^ 2 < 1) (R : Finset V) (F : Finset (Sym2 V))
    (hF : ∀ e ∈ F, e ∈ chords H X par ∧ ∃ x y, e = s(x, y) ∧ treeRoot H X par x ∈ R) :
    ∑ e ∈ F, ((d : ℝ)⁻¹) ^ (2 * edgeDepth H X e) ≤
      (d : ℝ) ^ 2 * ((R.card : ℝ) * nsum_le_Cr D d) := by
  classical
  have hg0 : ∀ xy : V × V, 0 ≤ ∑ i ∈ R, nsum_le_rowT H X d par i xy := fun xy =>
    Finset.sum_nonneg fun i _ => fore_last_rowT_nonneg H X d par i xy
  have hmaps : ∀ xy ∈ (univ : Finset (V × V)).filter (fun xy => s(xy.1, xy.2) ∈ F),
      s(xy.1, xy.2) ∈ F := fun xy hxy => (Finset.mem_filter.1 hxy).2
  have hpt : ∀ e ∈ F, ((d : ℝ)⁻¹) ^ (2 * edgeDepth H X e) ≤
      (d : ℝ) ^ 2 * ∑ xy ∈ ((univ : Finset (V × V)).filter (fun xy => s(xy.1, xy.2) ∈ F)).filter
        (fun xy => s(xy.1, xy.2) = e), ∑ i ∈ R, nsum_le_rowT H X d par i xy := by
    intro e he
    obtain ⟨hc, x, y, hexy, hxR⟩ := hF e he
    subst hexy
    obtain ⟨hadj, hx, hy⟩ := nsum_le_chord_facts H X hc
    have hmem : (x, y) ∈ ((univ : Finset (V × V)).filter (fun xy => s(xy.1, xy.2) ∈ F)).filter
        (fun xy => s(xy.1, xy.2) = s(x, y)) :=
      Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, he⟩, rfl⟩
    have hrow : nsum_le_rowT H X d par (treeRoot H X par x) (x, y) =
        |nsum_le_sig H X d (x, y)| := by
      unfold nsum_le_rowT
      rw [if_pos (And.intro hc rfl)]
    have h1 : |nsum_le_sig H X d (x, y)| ≤ ∑ i ∈ R, nsum_le_rowT H X d par i (x, y) := by
      rw [← hrow]
      exact Finset.single_le_sum (f := fun i => nsum_le_rowT H X d par i (x, y))
        (fun i _ => fore_last_rowT_nonneg H X d par i (x, y)) hxR
    have h2 : ∑ i ∈ R, nsum_le_rowT H X d par i (x, y) ≤
        ∑ xy ∈ ((univ : Finset (V × V)).filter (fun xy => s(xy.1, xy.2) ∈ F)).filter
          (fun xy => s(xy.1, xy.2) = s(x, y)), ∑ i ∈ R, nsum_le_rowT H X d par i xy :=
      Finset.single_le_sum (f := fun xy => ∑ i ∈ R, nsum_le_rowT H X d par i xy)
        (fun xy _ => hg0 xy) hmem
    calc _ ≤ (d : ℝ) ^ 2 * |nsum_le_sig H X d (x, y)| := fore_last_edge_wt H X hd hadj hx hy
      _ ≤ _ := mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
  calc ∑ e ∈ F, ((d : ℝ)⁻¹) ^ (2 * edgeDepth H X e)
      ≤ ∑ e ∈ F, (d : ℝ) ^ 2 * ∑ xy ∈ ((univ : Finset (V × V)).filter
          (fun xy => s(xy.1, xy.2) ∈ F)).filter (fun xy => s(xy.1, xy.2) = e),
            ∑ i ∈ R, nsum_le_rowT H X d par i xy :=
        Finset.sum_le_sum hpt
    _ = (d : ℝ) ^ 2 * ∑ xy ∈ (univ : Finset (V × V)).filter (fun xy => s(xy.1, xy.2) ∈ F),
          ∑ i ∈ R, nsum_le_rowT H X d par i xy := by
        rw [← Finset.mul_sum, Finset.sum_fiberwise_of_maps_to hmaps]
    _ ≤ (d : ℝ) ^ 2 * ∑ xy : V × V, ∑ i ∈ R, nsum_le_rowT H X d par i xy :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun xy _ _ => hg0 xy)) (by positivity)
    _ = (d : ℝ) ^ 2 * ∑ i ∈ R, ∑ xy : V × V, nsum_le_rowT H X d par i xy := by
        rw [Finset.sum_comm]
    _ ≤ (d : ℝ) ^ 2 * ∑ _i ∈ R, nsum_le_Cr D d :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => nsum_le_row H X hpar hd hdeg hq i)
          (by positivity)
    _ = (d : ℝ) ^ 2 * ((R.card : ℝ) * nsum_le_Cr D d) := by
        rw [Finset.sum_const, nsmul_eq_mul]

end generic

/-! ### The node -/

/-- **The roots assigned to the newest pivot** are `P.GS`-neighbours of it, so there are at most
`d+1` of them (`GS_degree_le`); there are none when `l = []`. -/
lemma fore_last_roots_card {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)
    (l : List V) (asg : V → V) (hasg : IsAssignment P.GS l.toFinset (exX P l) asg) :
    ((exX P l).filter (fun i => l.head? = some (asg i))).card ≤ d + 1 := by
  rcases Option.eq_none_or_eq_some l.head? with hh | ⟨v, hh⟩
  · have h0 : (exX P l).filter (fun i => l.head? = some (asg i)) = ∅ :=
      Finset.filter_eq_empty_iff.2 fun i _ h => by rw [hh] at h; exact Option.some_ne_none _ h.symm
    rw [h0, Finset.card_empty]
    exact Nat.zero_le _
  · have hsub : (exX P l).filter (fun i => l.head? = some (asg i)) ⊆ P.GS.neighborFinset v := by
      intro i hi
      obtain ⟨hiX, hiv⟩ := Finset.mem_filter.1 hi
      rw [hh, Option.some_inj] at hiv
      rw [SimpleGraph.mem_neighborFinset, hiv]
      exact (hasg i hiX).2
    calc _ ≤ (P.GS.neighborFinset v).card := Finset.card_le_card hsub
      _ = P.GS.degree v := SimpleGraph.card_neighborFinset_eq_degree _ _
      _ ≤ d + 1 := P.GS_degree_le v

/-- **[FD-LAST] The last pivot** (forest.md §1: "counting at most `C d^r` descendants at depth `r`";
the ears lost by reversing at the prefix itself end at the newest pivot, report J-F2). The chords with
an endpoint in a tree whose root is assigned to the newest pivot `v_t` have total weight at most
`C₄ = d² (d+1) C_r`: at most `d+1` such roots, each tree carries ordered-chord weight at most `C_r`,
and `d^{-2 r_e} ≤ d² |σ(x,y)|`. -/
theorem fore_last {d : ℕ} (hd : 2 ≤ d) : ForeLastStmt d := by
  have hq := nsum_le_q_lt hd
  have hCr0 : 0 ≤ nsum_le_Cr (d + 1) d := nsum_le_Cr_nonneg hq
  refine ⟨(d : ℝ) ^ 2 * (((d + 1 : ℕ) : ℝ) * nsum_le_Cr (d + 1) d), by positivity, ?_⟩
  intro V _ _ P l hl a ha
  classical
  have hR := fore_last_roots_card P l a.2 ha.2
  have hF : ∀ e ∈ (chords (exH P l) (exX P l) a.1).filter (FdLast P l a),
      e ∈ chords (exH P l) (exX P l) a.1 ∧ ∃ x y, e = s(x, y) ∧
        treeRoot (exH P l) (exX P l) a.1 x ∈ (exX P l).filter (fun i => l.head? = some (a.2 i)) := by
    intro e he
    obtain ⟨hc, hlast⟩ := Finset.mem_filter.1 he
    obtain ⟨u, hu, hhead⟩ := hlast
    obtain ⟨w, hw⟩ := Sym2.mem_iff_exists.1 hu
    refine ⟨hc, u, w, hw, Finset.mem_filter.2 ⟨?_, hhead⟩⟩
    rw [hw] at hc
    exact nsum_le_treeRoot_mem (exH P l) (exX P l) ha.1 _ u rfl
      (nsum_le_chord_facts (exH P l) (exX P l) hc).2.1
  have h := fore_last_generic (exH P l) (exX P l) ha.1 (D := d + 1) (d := d) (by omega)
    (nsum_le_exH_deg P l) hq ((exX P l).filter (fun i => l.head? = some (a.2 i)))
    ((chords (exH P l) (exX P l) a.1).filter (FdLast P l a)) hF
  refine h.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ hCr0) (by positivity))
  exact_mod_cast hR

/-- The frozen statement under the name requested by the prover task. -/
theorem fore_last_proof {d : ℕ} (hd : 2 ≤ d) : ForeLastStmt d :=
  fore_last hd

end N
end SCForest
end CritFPTAS
