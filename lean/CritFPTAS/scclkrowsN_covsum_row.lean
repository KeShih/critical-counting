import CritFPTAS.SCClkRowsDefsStmt

/-!
# scclkrows node `covsum_row` (COVSUM-ROW): proof (sorry-free)

Frozen statement: `SCClkRowsNodes.lean` v1, line 323 (`N.covsum_row`), signature copied verbatim
from `frozen/scclkrows/plan/PlanSigs.lean` (node-file convention, design report §11.2), with the one
`may_assume` hypothesis `(H_descMass_ball : DescMassStmt d)` appended after the frozen binders.

Source (exterior.tex Lemma `covsum`, proof): "For a contribution to (covsum) at length at least
two, omit the first and last factors as in (interior). The penultimate vertex lies in `𝓑_{a+1}`.
Sum the bounded number of possible first and last steps and use the claim. Length one costs a
constant."

## Proof

Fix the canonical slot order `ord` of `G[S]` (`SCGen.isSlotOrder_canon`).

1. **Pointwise bound at positive activities** (`covsum_row_pt`). For `x ∈ T`, `y ≠ x`, by `hop`
   (`SCGen.op_cov`) and `b_x b_y N(x,y) = Cov_T(σ_x,σ_y)` (`covsum_row_covf_eq`),
   `b_x b_y |N(x,y)| ≤ V(p_x) Σ_Γ ∏_{h ≤ m} p_h`; since `V(p_x) ≤ p_x ≤ b_x` and the last factor is
   `p_m ≤ b_y` (the last vertex of `Γ` is `y`, `covsum_row_last`), `|N(x,y)| ≤ Σ_Γ I(Γ)` with the
   **interior product** `I(Γ) = ∏_{h<m} p_h` (`covsum_row_Iw`; "omit the first and last factors").
2. **First step** (`covsum_row_F_succ`). Unrolling one level of `opathsN`:
   `Σ_{y∈𝓑_a} Σ_{Γ:(R,i)→y} I(Γ) ≤ Σ_{children p} (1{v_p ∈ 𝓑_a} + p_p F(p))`, the first term being
   the paths of length one ("Length one costs a constant").
3. **Comparison with the uninflated angular mass** (`covsum_row_core`, induction on the fuel): for
   every node `(R,i)` inside `V(H)`, `√p_i · F_n(R,i) ≤ (d+1) Σ_{z∈𝓑_{a+1}} M_n(R,i,z)`, where
   `M_n` is the angular mass `Σ_Γ d^{-|Γ|} ∏ d√(p p')` (`angMass`). The paths of length one at
   `(R,i)` end at a neighbour of `i` in `𝓑_a`, so `i ∈ 𝓑_{a+1}` ("the penultimate vertex lies in
   `𝓑_{a+1}`") and the at most `d+1` last steps are paid by the empty path at `i` ("sum the bounded
   number of possible … last steps"); longer paths use `√p · p' = √(p p') · √p'`.
4. **Assembly** (`covsum_row_pos`). At each of the at most `d+1` children `p` of the root (`p_p ≤
   √p_p`), the claim `H_descMass_ball (a+1)` at the model `(T_p, v_p)` (an induced subset of `T`)
   bounds `Σ_z M(p,z) = Σ_{z∈𝓑_{a+1}} angMass(T_p, v_p, z) ≤ C` (fuel independence of `opathsN`,
   `covsum_row_fuel`). Total: `(d+1)(1 + (d+1)C)`.
5. **Zero activities** (`covsum_row_proof`): `b_s = (1−s)b + sλ_c` is positive for `s ∈ (0,1)`;
   `N` is continuous in `s` (adapted from `row_cont`), so the bound passes to `s → 0⁺`.
   For `x ∉ T` every entry is `0`.

## Reuse (REUSE FIRST)

`SCGen.opathsN`, `opaths`, `kids`, `mem_kids`, `kids_root_mem`, `length_kids`, `occf_self`,
`occf_of_notMem`, `occf_eq_sum`, `sum_pin`, `delN_subset`, `op_mem_indepSets`, `one_le_Zf`,
`sum_map_flatMap`, `isSlotOrder_canon`, `opathW`, `covf`, `varf`, `occ2f` (SCGenOrdPath, frozen
`sngen` v1; the `occ2f` factorisation is the `h2` step of `SCGen.covf_eq_one_step`, the slot-count
bound the pattern of `SCGen.opState_len_le`); `OpCovStmt` (`hop`); `DirectedProblem.GS_degree_le`
(ScaleLocal, root); `lamc_pos` (Basic, root); `SCClock.Zw`, `SCClock.Zw_pos` (SCClockHC, root);
`ncov`, `angMass`, `angProd`, `ballX`, `extV`, `IsModel` (SCClkRowsDefs); the occupancy bounds
adapted from `NP.qs_bddAbove_occf_mem` and the continuity lemmas adapted from
`NP.row_cont_Zw_continuous`, `NP.row_cont_ncov_continuousAt`, `NP.row_cont_proof` (node files of
this obligation; adapted, not imported). Mathlib: `List.flatMap_congr`, `List.sum_le_sum`,
`List.sum_eq_zero`, `List.sum_le_card_nsmul`, `List.sum_map_add`, `List.sum_map_mul_left`,
`List.dropLast_concat`, `Finset.sum_ite_eq`, `Real.sqrt_mul`, `Real.mul_self_sqrt`,
`Real.sqrt_le_one`, `Real.le_sqrt`, `continuous_finsetSum`, `continuous_finsetProd`,
`ContinuousAt.div`, `ContinuousAt.abs`, `tendsto_finsetSum`, `le_of_tendsto`, `Ioo_mem_nhdsGT`.
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace CritFPTAS
namespace SCClkRows
namespace NP

open Finset SimpleGraph Filter Topology

/-! ## Occupancies, the covariance bridge, interior products -/

section occ

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Occupancies at nonnegative activities lie in `[0, 1]` (adapted from `qs_bddAbove_occf_mem`). -/
theorem covsum_row_occ_mem {b : V → ℝ} (hb : ∀ v, 0 ≤ b v) (T : Finset V) (j : V) :
    0 ≤ SCGen.occf G b T j ∧ SCGen.occf G b T j ≤ 1 := by
  have hZ : 1 ≤ SCGen.Zf G b T := SCGen.one_le_Zf (G := G) hb T
  have hnum0 : 0 ≤ ∑ J ∈ (indepSets G T).filter (fun J => j ∈ J), ∏ v ∈ J, b v :=
    sum_nonneg fun J _ => prod_nonneg fun v _ => hb v
  have hnum1 : ∑ J ∈ (indepSets G T).filter (fun J => j ∈ J), ∏ v ∈ J, b v ≤ SCGen.Zf G b T :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun J _ _ => prod_nonneg fun v _ => hb v
  unfold SCGen.occf
  exact ⟨div_nonneg hnum0 (by linarith), (div_le_one (by linarith)).2 hnum1⟩

/-- `Z` is monotone in the vertex set at nonnegative activities. -/
theorem covsum_row_Zf_mono {b : V → ℝ} (hb : ∀ v, 0 ≤ b v) {S T : Finset V} (hST : S ⊆ T) :
    SCGen.Zf G b S ≤ SCGen.Zf G b T := by
  unfold SCGen.Zf
  refine sum_le_sum_of_subset_of_nonneg (fun J hJ => ?_) (fun J _ _ => prod_nonneg fun v _ => hb v)
  rw [SCGen.op_mem_indepSets] at hJ ⊢
  exact ⟨hJ.1.trans hST, hJ.2⟩

/-- `p_v = b_v Z(T−N[v])/Z(T) ≤ b_v`. -/
theorem covsum_row_occ_le {b : V → ℝ} (hb : ∀ v, 0 ≤ b v) (T : Finset V) (v : V) :
    SCGen.occf G b T v ≤ b v := by
  by_cases hv : v ∈ T
  · rw [SCGen.occf_self b hv, mul_div_assoc]
    have hZ : 0 < SCGen.Zf G b T := lt_of_lt_of_le one_pos (SCGen.one_le_Zf (G := G) hb T)
    have hm := covsum_row_Zf_mono G hb (SCGen.delN_subset (G := G) (T := T) (v := v))
    exact mul_le_of_le_one_right (hb v) ((div_le_one hZ).2 hm)
  · rw [SCGen.occf_of_notMem b hv]; exact hb v

/-- `Zw = Zf` (both are `Σ_{J indep ⊆ T} ∏_{v∈J} b_v`). -/
theorem covsum_row_Zw_eq (b : V → ℝ) (T : Finset V) : SCClock.Zw G b T = SCGen.Zf G b T := rfl

/-- **`Cov_T(σ_x, σ_y) = b_x b_y N(x,y)`** for distinct `x, y ∈ T` (the `SCGen` form of
`N.ncov_mul_eq_hcCov`; the factorisation of `occ2f` is the `h2` step of `SCGen.covf_eq_one_step`). -/
theorem covsum_row_covf_eq {b : V → ℝ} (hb : ∀ v, 0 ≤ b v) {T : Finset V} {x y : V}
    (hx : x ∈ T) (hy : y ∈ T) (hxy : x ≠ y) :
    SCGen.covf G b T x y = b x * b y * ncov G b T x y := by
  have hZ : SCGen.Zf G b T ≠ 0 := (lt_of_lt_of_le one_pos (SCGen.one_le_Zf (G := G) hb T)).ne'
  have hZx : SCGen.Zf G b (delN G T x) ≠ 0 :=
    (lt_of_lt_of_le one_pos (SCGen.one_le_Zf (G := G) hb (delN G T x))).ne'
  have h2 : SCGen.occ2f G b T x y = SCGen.occf G b T x * SCGen.occf G b (delN G T x) y := by
    have hp := SCGen.sum_pin (G := G) b hx (fun J => if y ∈ J then (1 : ℝ) else 0)
    have hins : ∀ J : Finset V, (if y ∈ insert x J then (1 : ℝ) else 0) = if y ∈ J then 1 else 0 :=
      fun J => by simp only [mem_insert, Ne.symm hxy, false_or]
    simp only [hins] at hp
    have e1 : SCGen.occ2f G b T x y = (∑ J ∈ (indepSets G T).filter (fun J => x ∈ J),
        (∏ u ∈ J, b u) * (if y ∈ J then (1 : ℝ) else 0)) / SCGen.Zf G b T := by
      unfold SCGen.occ2f; congr 1
      rw [sum_filter, sum_filter]
      exact sum_congr rfl fun J _ => by
        by_cases h1 : x ∈ J <;> by_cases h2 : y ∈ J <;> simp [h1, h2]
    rw [e1, hp, SCGen.occf_self b hx, SCGen.occf_eq_sum b (delN G T x) y]
    field_simp
  unfold SCGen.covf ncov
  rw [if_pos ⟨hx, hy, hxy⟩, h2, SCGen.occf_self b hx, SCGen.occf_self b hy]
  simp only [covsum_row_Zw_eq]
  by_cases ha : G.Adj x y
  · have hyd : y ∉ delN G T x := by simp [delN, ha]
    rw [if_pos ha, SCGen.occf_of_notMem b hyd]
    field_simp
    ring
  · have hyd : y ∈ delN G T x := by simp [delN, hy, Ne.symm hxy, ha]
    rw [if_neg ha, SCGen.occf_self b hyd]
    field_simp

/-- `|(−1)^m ∏ p_h| = ∏ p_h`. -/
theorem covsum_row_abs_opathW {b : V → ℝ} (hb : ∀ v, 0 ≤ b v) (γ : List (Finset V × V)) :
    |SCGen.opathW G b γ| = (γ.map (fun q => SCGen.occf G b q.1 q.2)).prod := by
  induction γ with
  | nil => simp [SCGen.opathW]
  | cons q γ ih =>
    have e : SCGen.opathW G b (q :: γ) = -SCGen.occf G b q.1 q.2 * SCGen.opathW G b γ := by
      simp [SCGen.opathW]
    rw [e, abs_mul, abs_neg, abs_of_nonneg (covsum_row_occ_mem G hb q.1 q.2).1, ih]
    simp

/-- The **interior product** `I(Γ) = ∏_{h<m} p_h` of a nonempty ordered path (first and last
factors omitted, exterior.tex (interior)); `I([]) = 0`. -/
def covsum_row_Iw (G : SimpleGraph V) [DecidableRel G.Adj] (b : V → ℝ) (γ : List (Finset V × V)) :
    ℝ :=
  if γ = [] then 0 else (γ.dropLast.map (fun q => SCGen.occf G b q.1 q.2)).prod

theorem covsum_row_Iw_nonneg {b : V → ℝ} (hb : ∀ v, 0 ≤ b v) (γ : List (Finset V × V)) :
    0 ≤ covsum_row_Iw G b γ := by
  unfold covsum_row_Iw
  split_ifs
  · exact le_rfl
  · refine List.prod_nonneg fun t ht => ?_
    obtain ⟨q, -, rfl⟩ := List.mem_map.1 ht
    exact (covsum_row_occ_mem G hb q.1 q.2).1

theorem covsum_row_Iw_cons (b : V → ℝ) (p : Finset V × V) (γ : List (Finset V × V)) :
    covsum_row_Iw G b (p :: γ) =
      (if γ = [] then 1 else 0) + SCGen.occf G b p.1 p.2 * covsum_row_Iw G b γ := by
  unfold covsum_row_Iw
  rcases γ with _ | ⟨q, γ⟩
  · simp
  · simp [List.dropLast_cons_cons]

theorem covsum_row_Iw_concat (b : V → ℝ) (γ : List (Finset V × V)) (q : Finset V × V) :
    covsum_row_Iw G b (γ ++ [q]) = (γ.map (fun q => SCGen.occf G b q.1 q.2)).prod := by
  unfold covsum_row_Iw
  rw [if_neg (by simp), List.dropLast_concat]

end occ

/-! ## Ordered paths: endpoints, last step, fuel -/

section paths

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {ord : Finset V → V → List V}

theorem covsum_row_opathsN_succ (ord : Finset V → V → List V) (n : ℕ) (R : Finset V) (i j : V) :
    SCGen.opathsN ord (n + 1) R i j = if i = j then [[]] else
      (SCGen.kids (R.erase i) (ord R i)).flatMap
        (fun p => (SCGen.opathsN ord n p.1 p.2 j).map (fun γ => p :: γ)) := rfl

/-- Children of `(R, i)`: inside `R − i`, alive, adjacent to `i`. -/
theorem covsum_row_kid (hord : SCGen.IsSlotOrder G ord) {R : Finset V} {i : V}
    {p : Finset V × V} (hp : p ∈ SCGen.kids (R.erase i) (ord R i)) :
    p.1 ⊆ R.erase i ∧ p.2 ∈ p.1 ∧ G.Adj i p.2 := by
  obtain ⟨h1, h2⟩ := SCGen.mem_kids hp
  have h3 := ((hord R i).2 p.2).1 h2
  refine ⟨h1, SCGen.kids_root_mem (fun x hx => ?_) (hord R i).1 hp, h3.2.2⟩
  have := ((hord R i).2 x).1 hx
  exact mem_erase.2 ⟨this.2.1, this.1⟩

/-- At most `d+1` children (pattern of `SCGen.opState_len_le`). -/
theorem covsum_row_kids_len [Fintype V] (hord : SCGen.IsSlotOrder G ord) {d : ℕ}
    (hdeg : ∀ v, G.degree v ≤ d + 1) (R : Finset V) (i : V) :
    (SCGen.kids (R.erase i) (ord R i)).length ≤ d + 1 := by
  rw [SCGen.length_kids, ← List.toFinset_card_of_nodup (hord R i).1]
  have hs : (ord R i).toFinset ⊆ G.neighborFinset i := by
    intro x hx
    rw [List.mem_toFinset, (hord R i).2 x] at hx
    exact (G.mem_neighborFinset _ _).2 hx.2.2
  have hc := card_le_card hs
  rw [G.card_neighborFinset_eq_degree] at hc
  exact hc.trans (hdeg i)

/-- An ordered path from `(R, i)` ends at `i` or inside `R`. -/
theorem covsum_row_end (hord : SCGen.IsSlotOrder G ord) (y : V) :
    ∀ (n : ℕ) (R : Finset V) (i : V) (γ : List (Finset V × V)),
      γ ∈ SCGen.opathsN ord n R i y → y = i ∨ y ∈ R := by
  intro n
  induction n with
  | zero => intro R i γ h; simp [SCGen.opathsN] at h
  | succ n ih =>
    intro R i γ h
    rw [covsum_row_opathsN_succ] at h
    split_ifs at h with hiy
    · exact Or.inl hiy.symm
    · right
      obtain ⟨p, hp, hγ⟩ := List.mem_flatMap.1 h
      obtain ⟨γ', hγ', -⟩ := List.mem_map.1 hγ
      obtain ⟨h1, h2, -⟩ := covsum_row_kid G hord hp
      rcases ih p.1 p.2 γ' hγ' with h | h
      · rw [h]; exact (mem_erase.1 (h1 h2)).2
      · exact (mem_erase.1 (h1 h)).2

/-- The empty path occurs only from `y` to itself. -/
theorem covsum_row_nil_mem (ord : Finset V → V → List V) (n : ℕ) (R : Finset V) (i y : V)
    (h : [] ∈ SCGen.opathsN ord n R i y) : i = y := by
  cases n with
  | zero => simp [SCGen.opathsN] at h
  | succ n =>
    rw [covsum_row_opathsN_succ] at h
    split_ifs at h with hiy
    · exact hiy
    · obtain ⟨p, -, hγ⟩ := List.mem_flatMap.1 h
      obtain ⟨γ', -, h'⟩ := List.mem_map.1 hγ
      exact absurd h' (List.cons_ne_nil _ _)

/-- From `y` to itself only the empty path. -/
theorem covsum_row_self (ord : Finset V → V → List V) {n : ℕ} {R : Finset V} {i : V}
    {γ : List (Finset V × V)} (h : γ ∈ SCGen.opathsN ord n R i i) : γ = [] := by
  cases n with
  | zero => simp [SCGen.opathsN] at h
  | succ n =>
    rw [covsum_row_opathsN_succ, if_pos rfl] at h
    simpa using h

/-- A path from `(R, i)` to `y ≠ i` is `γ'' ++ [q]` with last vertex `q.2 = y`. -/
theorem covsum_row_last (ord : Finset V → V → List V) (y : V) :
    ∀ (n : ℕ) (R : Finset V) (i : V) (γ : List (Finset V × V)),
      γ ∈ SCGen.opathsN ord n R i y → i ≠ y → ∃ γ'' q, γ = γ'' ++ [q] ∧ q.2 = y := by
  intro n
  induction n with
  | zero => intro R i γ h; simp [SCGen.opathsN] at h
  | succ n ih =>
    intro R i γ h hiy
    rw [covsum_row_opathsN_succ, if_neg hiy] at h
    obtain ⟨p, -, hγ⟩ := List.mem_flatMap.1 h
    obtain ⟨γ', hγ', rfl⟩ := List.mem_map.1 hγ
    by_cases hpy : p.2 = y
    · rw [← hpy] at hγ'
      have := covsum_row_self ord hγ'
      exact ⟨[], p, by rw [this]; rfl, hpy⟩
    · obtain ⟨γ'', q, rfl, hq⟩ := ih p.1 p.2 γ' hγ' hpy
      exact ⟨p :: γ'', q, rfl, hq⟩

/-- **Fuel independence**: from an alive root, any fuel `> |R|` gives the same ordered paths. -/
theorem covsum_row_fuel (hord : SCGen.IsSlotOrder G ord) (j : V) :
    ∀ (n m : ℕ) (R : Finset V) (i : V), i ∈ R → R.card < n → R.card < m →
      SCGen.opathsN ord n R i j = SCGen.opathsN ord m R i j := by
  intro n
  induction n with
  | zero => intro m R i _ h; omega
  | succ k ih =>
    intro m R i hi hn hm
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [covsum_row_opathsN_succ, covsum_row_opathsN_succ]
    split_ifs with hij
    · rfl
    · refine List.flatMap_congr fun p hp => ?_
      obtain ⟨h1, h2, -⟩ := covsum_row_kid G hord hp
      have hc : p.1.card < R.card := by
        have := card_le_card h1
        rw [card_erase_of_mem hi] at this
        have := card_pos.2 ⟨i, hi⟩
        omega
      rw [ih m' p.1 p.2 h2 (by omega) (by omega)]

/-- The number of empty paths in a path list from `(R, i)` to `y` is at most `[i = y]`. -/
theorem covsum_row_count_nil (ord : Finset V → V → List V) (n : ℕ) (R : Finset V) (i y : V) :
    ((SCGen.opathsN ord n R i y).map (fun γ => if γ = [] then (1 : ℝ) else 0)).sum ≤
      if i = y then 1 else 0 := by
  by_cases hiy : i = y
  · cases n with
    | zero => simp [SCGen.opathsN, hiy]
    | succ n => rw [covsum_row_opathsN_succ, if_pos hiy]; simp [hiy]
  · rw [if_neg hiy]
    refine le_of_eq (List.sum_eq_zero fun t ht => ?_)
    obtain ⟨γ, hγ, rfl⟩ := List.mem_map.1 ht
    rw [if_neg]
    rintro rfl
    exact hiy (covsum_row_nil_mem ord n R i y hγ)

end paths

/-! ## List/Finset sum helpers -/

theorem covsum_row_swap {α β : Type*} (L : List α) (s : Finset β) (g : α → β → ℝ) :
    ∑ y ∈ s, (L.map (fun p => g p y)).sum = (L.map (fun p => ∑ y ∈ s, g p y)).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp only [List.map_cons, List.sum_cons, sum_add_distrib, ih]

theorem covsum_row_abs_sum_le {α : Type*} (L : List α) (f : α → ℝ) :
    |(L.map f).sum| ≤ (L.map (fun a => |f a|)).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (abs_add_le _ _).trans (add_le_add le_rfl ih)

/-! ## The interior sums `F` and the angular sums `M`; the comparison -/

section core

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- `F_n(R,i) = Σ_{y∈B} Σ_{Γ:(R,i)→y} I(Γ)` (fuel `n`). -/
def covsum_row_F (G : SimpleGraph V) [DecidableRel G.Adj] (ord : Finset V → V → List V)
    (b : V → ℝ) (B : Finset V) (n : ℕ) (R : Finset V) (i : V) : ℝ :=
  ∑ y ∈ B, ((SCGen.opathsN ord n R i y).map (covsum_row_Iw G b)).sum

/-- `M_n(R,i) = Σ_{z∈B'} Σ_{Γ:(R,i)→z} d^{-|Γ|} ∏ d√(p p')` (the uninflated angular mass of
`angMass`, fuel `n`). -/
def covsum_row_M (G : SimpleGraph V) [DecidableRel G.Adj] (ord : Finset V → V → List V) (d : ℕ)
    (b : V → ℝ) (B' : Finset V) (n : ℕ) (R : Finset V) (i : V) : ℝ :=
  ∑ z ∈ B', ((SCGen.opathsN ord n R i z).map (fun γ =>
    ((d : ℝ)⁻¹) ^ γ.length * angProd G d b (SCGen.occf G b R i) γ)).sum

theorem covsum_row_F_nonneg (ord : Finset V → V → List V) {b : V → ℝ} (hb : ∀ v, 0 ≤ b v)
    (B : Finset V) (n : ℕ) (R : Finset V) (i : V) : 0 ≤ covsum_row_F G ord b B n R i :=
  sum_nonneg fun y _ => List.sum_nonneg fun t ht => by
    obtain ⟨γ, -, rfl⟩ := List.mem_map.1 ht
    exact covsum_row_Iw_nonneg G hb γ

/-- **First step**: unrolling one level of the ordered paths. -/
theorem covsum_row_F_succ (ord : Finset V → V → List V) {b : V → ℝ} (hb : ∀ v, 0 ≤ b v)
    (B : Finset V) (n : ℕ) (R : Finset V) (i : V) :
    covsum_row_F G ord b B (n + 1) R i ≤
      ((SCGen.kids (R.erase i) (ord R i)).map (fun p =>
        (if p.2 ∈ B then (1 : ℝ) else 0) +
          SCGen.occf G b p.1 p.2 * covsum_row_F G ord b B n p.1 p.2)).sum := by
  have hy : ∀ y ∈ B, ((SCGen.opathsN ord (n + 1) R i y).map (covsum_row_Iw G b)).sum ≤
      ((SCGen.kids (R.erase i) (ord R i)).map (fun p =>
        (if p.2 = y then (1 : ℝ) else 0) + SCGen.occf G b p.1 p.2 *
          ((SCGen.opathsN ord n p.1 p.2 y).map (covsum_row_Iw G b)).sum)).sum := by
    intro y _
    rw [covsum_row_opathsN_succ]
    split_ifs with hiy
    · have h0 : covsum_row_Iw G b [] = 0 := by simp [covsum_row_Iw]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h0, add_zero]
      refine List.sum_nonneg fun t ht => ?_
      obtain ⟨p, -, rfl⟩ := List.mem_map.1 ht
      refine add_nonneg (by split_ifs <;> norm_num)
        (mul_nonneg (covsum_row_occ_mem G hb p.1 p.2).1 (List.sum_nonneg fun t ht => ?_))
      obtain ⟨γ, -, rfl⟩ := List.mem_map.1 ht
      exact covsum_row_Iw_nonneg G hb γ
    · rw [SCGen.sum_map_flatMap]
      refine List.sum_le_sum fun p _ => ?_
      rw [List.map_map]
      have e : (covsum_row_Iw G b ∘ fun γ => p :: γ) = fun γ =>
          (if γ = [] then (1 : ℝ) else 0) + SCGen.occf G b p.1 p.2 * covsum_row_Iw G b γ := by
        funext γ; exact covsum_row_Iw_cons G b p γ
      rw [e, List.sum_map_add, List.sum_map_mul_left]
      exact add_le_add (covsum_row_count_nil ord n p.1 p.2 y) le_rfl
  unfold covsum_row_F
  calc ∑ y ∈ B, ((SCGen.opathsN ord (n + 1) R i y).map (covsum_row_Iw G b)).sum
      ≤ ∑ y ∈ B, ((SCGen.kids (R.erase i) (ord R i)).map (fun p =>
          (if p.2 = y then (1 : ℝ) else 0) + SCGen.occf G b p.1 p.2 *
            ((SCGen.opathsN ord n p.1 p.2 y).map (covsum_row_Iw G b)).sum)).sum :=
        sum_le_sum hy
    _ = _ := by
        rw [covsum_row_swap]
        refine congrArg List.sum (List.map_congr_left fun p _ => ?_)
        rw [sum_add_distrib, sum_ite_eq, mul_sum]

/-- **The angular recursion**: `Σ_{z∈B'} M_{n+1}(R,i,z) = [i∈B'] + Σ_p √(p_i p_p) Σ_z M_n(p,z)`. -/
theorem covsum_row_M_succ (ord : Finset V → V → List V) (hord : SCGen.IsSlotOrder G ord)
    {d : ℕ} (hd : 1 ≤ d) (b : V → ℝ) (B' : Finset V) (n : ℕ) (R : Finset V) (i : V) :
    covsum_row_M G ord d b B' (n + 1) R i =
      (if i ∈ B' then 1 else 0) + ((SCGen.kids (R.erase i) (ord R i)).map (fun p =>
        Real.sqrt (SCGen.occf G b R i * SCGen.occf G b p.1 p.2) *
          covsum_row_M G ord d b B' n p.1 p.2)).sum := by
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  set p0 := SCGen.occf G b R i with hp0
  set L := SCGen.kids (R.erase i) (ord R i) with hL
  -- the per-target identity
  have hz : ∀ z : V, ((SCGen.opathsN ord (n + 1) R i z).map (fun γ =>
      ((d : ℝ)⁻¹) ^ γ.length * angProd G d b p0 γ)).sum =
      (if i = z then 1 else 0) + (L.map (fun p =>
        Real.sqrt (p0 * SCGen.occf G b p.1 p.2) *
          ((SCGen.opathsN ord n p.1 p.2 z).map (fun γ =>
            ((d : ℝ)⁻¹) ^ γ.length * angProd G d b (SCGen.occf G b p.1 p.2) γ)).sum)).sum := by
    intro z
    rw [covsum_row_opathsN_succ]
    split_ifs with hiz
    · subst hiz
      have h0 : ∀ p ∈ L, (SCGen.opathsN ord n p.1 p.2 i) = [] := by
        intro p hp
        obtain ⟨h1, -, hadj⟩ := covsum_row_kid G hord hp
        refine List.eq_nil_iff_forall_not_mem.2 fun γ hγ => ?_
        rcases covsum_row_end G hord i n p.1 p.2 γ hγ with h | h
        · exact G.loopless.irrefl i (h ▸ hadj)
        · exact (mem_erase.1 (h1 h)).1 rfl
      have h0' : (L.map (fun p => Real.sqrt (p0 * SCGen.occf G b p.1 p.2) *
          ((SCGen.opathsN ord n p.1 p.2 i).map (fun γ =>
            ((d : ℝ)⁻¹) ^ γ.length * angProd G d b (SCGen.occf G b p.1 p.2) γ)).sum)).sum = 0 :=
        List.sum_eq_zero fun t ht => by
          obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ht
          rw [h0 p hp]; simp
      rw [h0']
      simp [angProd]
    · rw [zero_add, SCGen.sum_map_flatMap]
      refine congrArg List.sum (List.map_congr_left fun p _ => ?_)
      rw [List.map_map, ← List.sum_map_mul_left]
      refine congrArg List.sum (List.map_congr_left fun γ _ => ?_)
      simp only [Function.comp, List.length_cons, angProd]
      rw [pow_succ]
      field_simp
  unfold covsum_row_M
  refine (sum_congr rfl fun z _ => hz z).trans ?_
  rw [sum_add_distrib, sum_ite_eq, covsum_row_swap]
  congr 1
  refine congrArg List.sum (List.map_congr_left fun p _ => ?_)
  rw [mul_sum]

/-- **The comparison** (claim of step 3): `√p_i · F_n(R,i) ≤ (d+1) M_n(R,i)` for every node
`(R, i)` with `i ∈ R ⊆ E`, where an edge of `E` into `B` starts in `B'`. -/
theorem covsum_row_core [Fintype V] {d : ℕ} (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    (ord : Finset V → V → List V) (hord : SCGen.IsSlotOrder G ord) {b : V → ℝ}
    (hb : ∀ v, 0 ≤ b v) (B B' E : Finset V)
    (hE : ∀ w ∈ E, ∀ v ∈ E, G.Adj w v → v ∈ B → w ∈ B') :
    ∀ (n : ℕ) (R : Finset V) (i : V), i ∈ R → R ⊆ E →
      Real.sqrt (SCGen.occf G b R i) * covsum_row_F G ord b B n R i ≤
        ((d : ℝ) + 1) * covsum_row_M G ord d b B' n R i := by
  intro n
  induction n with
  | zero => intro R i _ _; simp [covsum_row_F, covsum_row_M, SCGen.opathsN]
  | succ k ih =>
    intro R i hi hRE
    set p0 := SCGen.occf G b R i with hp0
    set L := SCGen.kids (R.erase i) (ord R i) with hL
    have hp0m := covsum_row_occ_mem G hb R i
    have hsq0 : 0 ≤ Real.sqrt p0 := Real.sqrt_nonneg _
    have hsq1 : Real.sqrt p0 ≤ 1 := Real.sqrt_le_one.mpr hp0m.2
    have hind : (0 : ℝ) ≤ if i ∈ B' then 1 else 0 := by split_ifs <;> norm_num
    have hlen : (L.length : ℝ) ≤ (d : ℝ) + 1 := by
      exact_mod_cast covsum_row_kids_len G hord hdeg R i
    have hF := covsum_row_F_succ G ord hb B k R i
    calc Real.sqrt p0 * covsum_row_F G ord b B (k + 1) R i
        ≤ Real.sqrt p0 * (L.map (fun p => (if p.2 ∈ B then (1 : ℝ) else 0) +
            SCGen.occf G b p.1 p.2 * covsum_row_F G ord b B k p.1 p.2)).sum :=
          mul_le_mul_of_nonneg_left hF hsq0
      _ = (L.map (fun p => Real.sqrt p0 * ((if p.2 ∈ B then (1 : ℝ) else 0) +
            SCGen.occf G b p.1 p.2 * covsum_row_F G ord b B k p.1 p.2))).sum := by
          rw [List.sum_map_mul_left]
      _ ≤ (L.map (fun p => (if i ∈ B' then (1 : ℝ) else 0) + ((d : ℝ) + 1) *
            (Real.sqrt (p0 * SCGen.occf G b p.1 p.2) *
              covsum_row_M G ord d b B' k p.1 p.2))).sum := by
          refine List.sum_le_sum fun p hp => ?_
          obtain ⟨h1, h2, hadj⟩ := covsum_row_kid G hord hp
          have hpE : p.1 ⊆ E := (h1.trans (erase_subset i R)).trans hRE
          have hIH := ih p.1 p.2 h2 hpE
          have hom := covsum_row_occ_mem G hb p.1 p.2
          rw [mul_add]
          refine add_le_add ?_ ?_
          · by_cases hpB : p.2 ∈ B
            · have hiB : i ∈ B' := hE i (hRE hi) p.2 (hpE h2) hadj hpB
              rw [if_pos hpB, if_pos hiB, mul_one]; exact hsq1
            · rw [if_neg hpB, mul_zero]; exact hind
          · have e : Real.sqrt p0 * (SCGen.occf G b p.1 p.2 * covsum_row_F G ord b B k p.1 p.2) =
                Real.sqrt (p0 * SCGen.occf G b p.1 p.2) *
                  (Real.sqrt (SCGen.occf G b p.1 p.2) * covsum_row_F G ord b B k p.1 p.2) := by
              rw [Real.sqrt_mul hp0m.1]
              have := Real.mul_self_sqrt hom.1
              calc Real.sqrt p0 * (SCGen.occf G b p.1 p.2 * covsum_row_F G ord b B k p.1 p.2)
                  = Real.sqrt p0 * ((Real.sqrt (SCGen.occf G b p.1 p.2) *
                      Real.sqrt (SCGen.occf G b p.1 p.2)) *
                        covsum_row_F G ord b B k p.1 p.2) := by rw [this]
                _ = _ := by ring
            rw [e]
            calc Real.sqrt (p0 * SCGen.occf G b p.1 p.2) *
                  (Real.sqrt (SCGen.occf G b p.1 p.2) * covsum_row_F G ord b B k p.1 p.2)
                ≤ Real.sqrt (p0 * SCGen.occf G b p.1 p.2) *
                    (((d : ℝ) + 1) * covsum_row_M G ord d b B' k p.1 p.2) :=
                  mul_le_mul_of_nonneg_left hIH (Real.sqrt_nonneg _)
              _ = _ := by ring
      _ = (L.length : ℝ) * (if i ∈ B' then (1 : ℝ) else 0) + ((d : ℝ) + 1) *
            (L.map (fun p => Real.sqrt (p0 * SCGen.occf G b p.1 p.2) *
              covsum_row_M G ord d b B' k p.1 p.2)).sum := by
          rw [List.sum_map_add, List.map_const', List.sum_replicate, nsmul_eq_mul,
            List.sum_map_mul_left]
      _ ≤ ((d : ℝ) + 1) * (if i ∈ B' then (1 : ℝ) else 0) + ((d : ℝ) + 1) *
            (L.map (fun p => Real.sqrt (p0 * SCGen.occf G b p.1 p.2) *
              covsum_row_M G ord d b B' k p.1 p.2)).sum := by
          gcongr
      _ = ((d : ℝ) + 1) * covsum_row_M G ord d b B' (k + 1) R i := by
          rw [covsum_row_M_succ G ord hord hd b B' k R i]
          ring

end core

/-! ## Continuity in the activities (adapted from `row_cont`) -/

section cont

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem covsum_row_Zw_continuous (f : ℝ → V → ℝ) (hf : ∀ u, Continuous fun s => f s u)
    (S : Finset V) : Continuous fun s => SCClock.Zw G (f s) S := by
  unfold SCClock.Zw
  exact continuous_finsetSum _ fun J _ => continuous_finsetProd _ fun u _ => hf u

theorem covsum_row_ncov_continuousAt (f : ℝ → V → ℝ) (hf : ∀ u, Continuous fun s => f s u)
    (T : Finset V) (x y : V) (s₀ : ℝ) (hZ : SCClock.Zw G (f s₀) T ≠ 0) :
    ContinuousAt (fun s => ncov G (f s) T x y) s₀ := by
  have hZw := fun S => (covsum_row_Zw_continuous G f hf S).continuousAt (x := s₀)
  by_cases h : x ∈ T ∧ y ∈ T ∧ x ≠ y
  · simp only [ncov, if_pos h]
    by_cases ha : G.Adj x y
    · simp only [if_pos ha]
      exact ((continuousAt_const.mul (hZw T)).sub ((hZw _).mul (hZw _))).div ((hZw T).pow 2)
        (pow_ne_zero 2 hZ)
    · simp only [if_neg ha]
      exact (((hZw _).mul (hZw T)).sub ((hZw _).mul (hZw _))).div ((hZw T).pow 2)
        (pow_ne_zero 2 hZ)
  · simp only [ncov, if_neg h]
    exact continuousAt_const

end cont

/-! ## The pointwise bound and the assembly -/

/-- **Pointwise bound at positive activities**: `|N(x,y)| ≤ Σ_Γ I(Γ)` (op_cov, endpoint division). -/
theorem covsum_row_pt (hop : OpCovStmt) {V : Type} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder G ord)
    {b : V → ℝ} (hb : ∀ v, 0 < b v) {T : Finset V} {x y : V} (hx : x ∈ T) (hxy : x ≠ y) :
    |ncov G b T x y| ≤ ((SCGen.opaths ord T x y).map (covsum_row_Iw G b)).sum := by
  have hb0 : ∀ v, 0 ≤ b v := fun v => (hb v).le
  have hS : 0 ≤ ((SCGen.opaths ord T x y).map (covsum_row_Iw G b)).sum :=
    List.sum_nonneg fun t ht => by
      obtain ⟨γ, -, rfl⟩ := List.mem_map.1 ht
      exact covsum_row_Iw_nonneg G hb0 γ
  by_cases hy : y ∈ T
  swap
  · have h0 : ncov G b T x y = 0 := by unfold ncov; rw [if_neg (fun h => hy h.2.1)]
    rw [h0, abs_zero]; exact hS
  have hZ : ∀ R ⊆ T, SCGen.Zf G b R ≠ 0 := fun R _ =>
    (lt_of_lt_of_le one_pos (SCGen.one_le_Zf (G := G) hb0 R)).ne'
  have hc := covsum_row_covf_eq G hb0 hx hy hxy
  rw [hop b hord hx y hZ] at hc
  have hsum : |((SCGen.opaths ord T x y).map (SCGen.opathW G b)).sum| ≤
      b y * ((SCGen.opaths ord T x y).map (covsum_row_Iw G b)).sum := by
    rw [← List.sum_map_mul_left]
    refine (covsum_row_abs_sum_le _ _).trans (List.sum_le_sum fun γ hγ => ?_)
    obtain ⟨γ'', q, rfl, hq⟩ := covsum_row_last ord y _ T x γ hγ hxy
    rw [covsum_row_abs_opathW G hb0, covsum_row_Iw_concat, List.map_append, List.prod_append]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    rw [mul_comm (b y)]
    refine mul_le_mul_of_nonneg_left ?_ (List.prod_nonneg fun t ht => ?_)
    · rw [← hq]; exact covsum_row_occ_le G hb0 q.1 q.2
    · obtain ⟨q', -, rfl⟩ := List.mem_map.1 ht
      exact (covsum_row_occ_mem G hb0 q'.1 q'.2).1
  have hom := covsum_row_occ_mem G hb0 T x
  have hol := covsum_row_occ_le G hb0 T x
  have hv0 : 0 ≤ SCGen.varf G b T x := by
    unfold SCGen.varf; exact mul_nonneg hom.1 (by linarith [hom.2])
  have hv1 : SCGen.varf G b T x ≤ b x := by
    unfold SCGen.varf; nlinarith [hom.1, hom.2]
  have hbxy : 0 < b x * b y := mul_pos (hb x) (hb y)
  have key : b x * b y * |ncov G b T x y| ≤
      b x * b y * ((SCGen.opaths ord T x y).map (covsum_row_Iw G b)).sum := by
    have e : b x * b y * |ncov G b T x y| =
        SCGen.varf G b T x * |((SCGen.opaths ord T x y).map (SCGen.opathW G b)).sum| := by
      rw [← abs_of_nonneg hbxy.le, ← abs_mul, ← hc, abs_mul, abs_of_nonneg hv0]
    rw [e]
    calc SCGen.varf G b T x * |((SCGen.opaths ord T x y).map (SCGen.opathW G b)).sum|
        ≤ b x * (b y * ((SCGen.opaths ord T x y).map (covsum_row_Iw G b)).sum) :=
          mul_le_mul hv1 hsum (abs_nonneg _) (hb0 x)
      _ = _ := by ring
  exact le_of_mul_le_mul_left key hbxy

/-- **Assembly at positive activities** (steps 1–4 of the module docstring). -/
theorem covsum_row_pos {d : ℕ} (hd : 2 ≤ d) (hop : OpCovStmt) (a : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (hDM : ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (t : ℕ)
      (u : Word d t), P.bareLiveP t u → ∀ (T : Finset V) (b : V → ℝ),
        IsModel P (SCGreen.barePath P u) T b →
        ∀ ord : Finset V → V → List V, SCGen.IsSlotOrder P.GS ord → ∀ x ∈ T,
          ∑ z ∈ ballX P (SCGreen.barePath P u) (a + 1), angMass P.GS d b ord T x z ≤ C)
    {V : Type} [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (t : ℕ) (u : Word d t)
    (hlive : P.bareLiveP t u) (T : Finset V) (b : V → ℝ)
    (hM : IsModel P (SCGreen.barePath P u) T b) (hpos : ∀ v, 0 < b v) (x : V) :
    ∑ y ∈ (ballX P (SCGreen.barePath P u) a).erase x, |ncov P.GS b T x y| ≤
      ((d : ℝ) + 1) * (1 + ((d : ℝ) + 1) * C) := by
  set l := SCGreen.barePath P u with hl
  set B := ballX P l a with hB
  set B' := ballX P l (a + 1) with hB'
  set E := extV P l with hEdef
  have hb0 : ∀ v, 0 ≤ b v := fun v => (hM.2 v).1
  have hK : 0 ≤ ((d : ℝ) + 1) * (1 + ((d : ℝ) + 1) * C) := by positivity
  by_cases hx : x ∈ T
  swap
  · have h0 : ∀ y, ncov P.GS b T x y = 0 := fun y => by
      unfold ncov; rw [if_neg (fun h => hx h.1)]
    simp only [h0, abs_zero, sum_const_zero]
    exact hK
  obtain ⟨ord, hord⟩ : ∃ ord : Finset V → V → List V, SCGen.IsSlotOrder P.GS ord :=
    ⟨_, SCGen.isSlotOrder_canon⟩
  have hE : ∀ w ∈ E, ∀ v ∈ E, P.GS.Adj w v → v ∈ B → w ∈ B' := by
    intro w hw v hv hadj hvB
    simp only [hB, hB', ballX, mem_filter, mem_univ, true_and] at hvB ⊢
    obtain ⟨i, hi, p, hp⟩ := hvB
    have hadj' : (SCForest.exH P l).Adj w v :=
      ⟨hadj, (mem_sdiff.1 hw).2, (mem_sdiff.1 hv).2⟩
    exact ⟨i, hi, SimpleGraph.Walk.cons hadj' p, by
      rw [SimpleGraph.Walk.length_cons]; omega⟩
  -- step 1: pointwise bound
  have h1 : ∑ y ∈ B.erase x, |ncov P.GS b T x y| ≤
      covsum_row_F P.GS ord b B (T.card + 1) T x := by
    unfold covsum_row_F
    calc ∑ y ∈ B.erase x, |ncov P.GS b T x y|
        ≤ ∑ y ∈ B.erase x, ((SCGen.opaths ord T x y).map (covsum_row_Iw P.GS b)).sum :=
          sum_le_sum fun y hy => covsum_row_pt hop P.GS hord hpos hx (Ne.symm (ne_of_mem_erase hy))
      _ ≤ ∑ y ∈ B, ((SCGen.opathsN ord (T.card + 1) T x y).map (covsum_row_Iw P.GS b)).sum :=
          sum_le_sum_of_subset_of_nonneg (erase_subset x B) fun y _ _ =>
            List.sum_nonneg fun t ht => by
              obtain ⟨γ, -, rfl⟩ := List.mem_map.1 ht
              exact covsum_row_Iw_nonneg P.GS hb0 γ
  -- step 2: first step
  have h2 := covsum_row_F_succ P.GS ord hb0 B T.card T x
  -- step 3: per child
  have h3 : ∀ p ∈ (SCGen.kids (T.erase x) (ord T x)).map (fun p =>
      (if p.2 ∈ B then (1 : ℝ) else 0) +
        SCGen.occf P.GS b p.1 p.2 * covsum_row_F P.GS ord b B T.card p.1 p.2),
      p ≤ 1 + ((d : ℝ) + 1) * C := by
    intro r hr
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr
    obtain ⟨h1', h2', -⟩ := covsum_row_kid P.GS hord hp
    have hpT : p.1 ⊆ T := h1'.trans (erase_subset x T)
    have hc : p.1.card < T.card := by
      have := card_le_card h1'
      rw [card_erase_of_mem hx] at this
      have := card_pos.2 ⟨x, hx⟩
      omega
    have hcore := covsum_row_core P.GS (by omega) (fun v => P.GS_degree_le v) ord hord hb0
      B B' E hE T.card p.1 p.2 h2' (hpT.trans hM.1)
    have hMeq : covsum_row_M P.GS ord d b B' T.card p.1 p.2 =
        ∑ z ∈ B', angMass P.GS d b ord p.1 p.2 z := by
      unfold covsum_row_M angMass SCGen.opaths
      refine sum_congr rfl fun z _ => ?_
      rw [covsum_row_fuel P.GS hord z T.card (p.1.card + 1) p.1 p.2 h2' hc (by omega)]
    have hDMp := hDM V P t u hlive p.1 b ⟨hpT.trans hM.1, hM.2⟩ ord hord p.2 h2'
    have hocc := covsum_row_occ_mem P.GS hb0 p.1 p.2
    have hFnn := covsum_row_F_nonneg P.GS ord hb0 B T.card p.1 p.2
    have hle : SCGen.occf P.GS b p.1 p.2 ≤ Real.sqrt (SCGen.occf P.GS b p.1 p.2) :=
      (Real.le_sqrt hocc.1 hocc.1).2 (by nlinarith [hocc.1, hocc.2])
    have hd1 : (0 : ℝ) ≤ (d : ℝ) + 1 := by positivity
    calc (if p.2 ∈ B then (1 : ℝ) else 0) +
          SCGen.occf P.GS b p.1 p.2 * covsum_row_F P.GS ord b B T.card p.1 p.2
        ≤ 1 + Real.sqrt (SCGen.occf P.GS b p.1 p.2) *
            covsum_row_F P.GS ord b B T.card p.1 p.2 :=
          add_le_add (by split_ifs <;> norm_num) (mul_le_mul_of_nonneg_right hle hFnn)
      _ ≤ 1 + ((d : ℝ) + 1) * covsum_row_M P.GS ord d b B' T.card p.1 p.2 := by
          linarith [hcore]
      _ ≤ 1 + ((d : ℝ) + 1) * C := by
          rw [hMeq]; exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hDMp hd1)
  have hlen : ((SCGen.kids (T.erase x) (ord T x)).length : ℝ) ≤ (d : ℝ) + 1 := by
    exact_mod_cast covsum_row_kids_len P.GS hord (fun v => P.GS_degree_le v) T x
  calc ∑ y ∈ B.erase x, |ncov P.GS b T x y|
      ≤ covsum_row_F P.GS ord b B (T.card + 1) T x := h1
    _ ≤ _ := h2
    _ ≤ ((SCGen.kids (T.erase x) (ord T x)).map (fun p =>
          (if p.2 ∈ B then (1 : ℝ) else 0) +
            SCGen.occf P.GS b p.1 p.2 * covsum_row_F P.GS ord b B T.card p.1 p.2)).length •
          (1 + ((d : ℝ) + 1) * C) := List.sum_le_card_nsmul _ _ h3
    _ ≤ ((d : ℝ) + 1) * (1 + ((d : ℝ) + 1) * C) := by
        rw [List.length_map, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hlen (by positivity)

/-- **[COVSUM-ROW]** (frozen `N.covsum_row`, `SCClkRowsNodes.lean` v1 l. 323; signature verbatim
from `PlanSigs.lean`, `may_assume` `descMass_ball` as `H_descMass_ball`). -/
theorem covsum_row_proof {d : ℕ} (hd : 2 ≤ d) (hop : OpCovStmt) (a : ℕ)
    (H_descMass_ball : DescMassStmt d) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (t : ℕ) (u : Word d t),
      P.bareLiveP t u → ∀ (T : Finset V) (b : V → ℝ), IsModel P (SCGreen.barePath P u) T b →
        ∀ x : V, ∑ y ∈ (ballX P (SCGreen.barePath P u) a).erase x, |ncov P.GS b T x y| ≤ C := by
  obtain ⟨C, hC, hDM⟩ := H_descMass_ball (a + 1)
  refine ⟨((d : ℝ) + 1) * (1 + ((d : ℝ) + 1) * C), by positivity, ?_⟩
  intro V _ _ P t u hlive T b hM x
  have hb : ∀ v, 0 ≤ b v ∧ b v ≤ lamc d := hM.2
  have hL : 0 < lamc d := lamc_pos hd
  set f : ℝ → V → ℝ := fun s v => (1 - s) * b v + s * lamc d with hfdef
  have hf : ∀ v, Continuous fun s => f s v := fun v => by
    simp only [hfdef]
    exact ((continuous_const.sub continuous_id).mul continuous_const).add
      (continuous_id.mul continuous_const)
  have hf0 : f 0 = b := by
    funext v
    simp [hfdef]
  have hZ : SCClock.Zw P.GS (f 0) T ≠ 0 := by
    rw [hf0]
    exact (SCClock.Zw_pos (G := P.GS) (fun v => (hb v).1) T).ne'
  set U := (ballX P (SCGreen.barePath P u) a).erase x with hU
  have hcont : ContinuousAt (fun s => ∑ y ∈ U, |ncov P.GS (f s) T x y|) 0 :=
    tendsto_finsetSum U fun y _ =>
      ((covsum_row_ncov_continuousAt P.GS f hf T x y 0 hZ).abs).tendsto
  have hlim : Tendsto (fun s => ∑ y ∈ U, |ncov P.GS (f s) T x y|) (𝓝[>] (0 : ℝ))
      (𝓝 (∑ y ∈ U, |ncov P.GS b T x y|)) := by
    have h1 := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa only [hf0] using h1
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with s hs
  obtain ⟨hs0, hs1⟩ := hs
  refine covsum_row_pos hd hop a C hC hDM P t u hlive T (f s) ⟨hM.1, fun v => ?_⟩ (fun v => ?_) x
  · obtain ⟨hb0, hb1⟩ := hb v
    simp only [hfdef]
    constructor
    · have : 0 ≤ (1 - s) * b v := mul_nonneg (by linarith) hb0
      have : 0 ≤ s * lamc d := mul_nonneg hs0.le hL.le
      linarith
    · have : (1 - s) * b v ≤ (1 - s) * lamc d := mul_le_mul_of_nonneg_left hb1 (by linarith)
      linarith
  · simp only [hfdef]
    have : 0 ≤ (1 - s) * b v := mul_nonneg (by linarith) (hb v).1
    have : 0 < s * lamc d := mul_pos hs0 hL
    linarith

/-- **[COVSUM-ROW]** under the plan name (node-file convention §11.2, `NP.covsum_row`); signature
verbatim from the frozen template plus `(H_descMass_ball : DescMassStmt d)`. -/
theorem covsum_row {d : ℕ} (hd : 2 ≤ d) (hop : OpCovStmt) (a : ℕ)
    (H_descMass_ball : DescMassStmt d) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (t : ℕ) (u : Word d t),
      P.bareLiveP t u → ∀ (T : Finset V) (b : V → ℝ), IsModel P (SCGreen.barePath P u) T b →
        ∀ x : V, ∑ y ∈ (ballX P (SCGreen.barePath P u) a).erase x, |ncov P.GS b T x y| ≤ C :=
  covsum_row_proof hd hop a H_descMass_ball

/-- Bridge check: the node discharges the `may_assume` proposition `CovSumRowStmt d`
(`SCClkRowsDefsStmt.lean`) used by `row_disc`. -/
theorem covsum_row_asStmt {d : ℕ} (hd : 2 ≤ d) (hop : OpCovStmt)
    (H_descMass_ball : DescMassStmt d) : CovSumRowStmt d :=
  fun a => covsum_row_proof hd hop a H_descMass_ball

end NP
end SCClkRows
end CritFPTAS

#print axioms CritFPTAS.SCClkRows.NP.covsum_row_proof
#print axioms CritFPTAS.SCClkRows.NP.covsum_row
#print axioms CritFPTAS.SCClkRows.NP.covsum_row_asStmt
