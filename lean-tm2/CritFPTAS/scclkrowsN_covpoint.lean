import CritFPTAS.SCClkRowsDefsStmt

/-!
# scclkrows node `covpoint` (COVPOINT): proof

Frozen statement: `SCClkRowsNodes.lean` v1, line 295 (`N.covpoint`), signature copied verbatim
from `frozen/scclkrows/plan/PlanSigs.lean` (node-file convention, design report §11.2), with the
three `may_assume` hypotheses `H_firstHolder : FirstHolderStmt d`, `H_mrow_allLen :
MrowAllLenStmt d`, `H_row_cont : RowContStmt d` appended after the frozen binders.

Source (exterior.tex (covpath)–(covpoint)): "the contribution of a path of length `l>0` to the
covariance between its endpoints is `p_0(1-p_0)(-1)^l ∏_{j=1}^l p_j` … After dividing by the
endpoint activities its absolute value is bounded by a constant times (interior). In particular,
for positive activities, `|N(x,y)| ≤ C min(1, Gr(x,y)^{1/ρ_-})`, `Σ_{y≠x} |N(x,y)|² ≤ C` … Both
estimates extend to the closed activity range by continuity."

## Proof

Write `λ = λ_c`, `p_0 = P_T(σ_x = 1)` and `A_b(x, z) = Σ_{Γ : x → z} d^{-|Γ|} ∏_h d√(p_{h-1}p_h)`
(the angular weights of the ordered descent from `(T, x)`, uninflated; `A_b(x, ·)` is the
all-length row `Σ_l M_l(x, ·)` at `τ = 0`, and `A_b(x, y)` is the first-hit weight of `{y}`).

1. **Endpoint raise** (`covpoint_raise`). For distinct present `x, y`,
   `N(x,y) = (Z_{T-x-y} Z_{T-N[x]-N[y]} − Z_{T-N[x]-y} Z_{T-x-N[y]}) / Z_T²` has a numerator that
   does not depend on `b_x` (deletion recurrence `Z = Z_{T−x} + b_x Z_{T−N[x]}`), while
   `Z_T` changes by a factor at most `1+λ` when `b_x` is replaced by `λ`. Hence
   `|N_b(x,y)| ≤ (1+λ)² |N_{b[x↦λ]}(x,y)|`, and by symmetry the same at `y`.
2. **Path formula** (`hop` = `SCGen.op_cov`, `covpoint_bridge` = faithfulness of `ncov`):
   `b_x b_y N(x,y) = Cov_T(σ_x,σ_y) = p_0(1−p_0) Σ_Γ (−1)^{|Γ|} ∏_h p_h`.
3. **Pathwise comparison** (`covpoint_path_le`): `√p_0 ∏_{h=1}^m p_h ≤ d^{-m} ∏_h d√(p_{h-1}p_h)`
   (telescoping, `p_m ≤ 1`); with `p_0(1−p_0) ≤ √p_0·√p_0` this gives
   `|Cov| ≤ A_b(x,y)` after both raises, so `|N_b(x,y)| ≤ (1+λ)^4 λ^{-2} A(x,y)`, and
   `H_firstHolder` with `D = {y}`, `τ = 0` bounds `A(x,y) ≤ C min(1, Gr(x,y)^β)`
   (`covpoint_point`). The first-hit filter is vacuous since ordered paths stop at their first
   visit of the target (`covpoint_opathsN_dropLast`).
4. **Row sum** (`covpoint_rowRec`, the "last step is a bounded adjacency operator on the target"):
   after the raise at `x` only (one common configuration for all targets), at positive activities,
   `√p_0 Σ_{Γ : x → y} ∏_h p_h ≤ b_y Σ_{y' ~ y} A(x, y')` (induction along the ordered recursion;
   the last factor `p_m ≤ b_y`, the prefix ends at a neighbour `y'` of `y`, including `y' = x`).
   So `|N(x,y)| ≤ (1+λ)² λ^{-1} Σ_{y'~y} A(x,y')`, and Cauchy–Schwarz on the `≤ d+1` neighbours,
   the column count `≤ d+1` and `H_mrow_allLen` (lengths `< |V|` are all lengths,
   `covpoint_opathsN_length`) give `Σ_{y≠x} N(x,y)² ≤ (1+λ)^4 λ^{-2} (d+1)² C_M`
   (`covpoint_rowsum`).
5. **Zero activities**: the pointwise bound needs no positivity (the raises make both endpoint
   activities `λ > 0`; `Zf ≥ 1` discharges `hZ` of `op_cov`); the row sum is first proved at
   activities positive on `T` and extended by `H_row_cont` with `U = univ.erase x`.

## Reuse

`SCGen.op_mem_indepSets`, `SCGen.occf_self`, `SCGen.occf_of_notMem`, `SCGen.one_le_Zf`,
`SCGen.delN_subset`, `SCGen.mem_kids`, `SCGen.kids_root_mem`, `SCGen.sum_map_flatMap`,
`SCGen.isSlotOrder_canon`, `SCGen.opathsN.eq_1/eq_2` (SCGenOrdPath, sngen v1);
`SCClock.Zw_delete`, `SCClock.Zw_congr`, `SCClock.Zw_pos`, `SCClock.hcE_occ_mul`,
`SCClock.hcOcc_eq`, `SCClock.hcOcc_of_notMem` (SCClockHC, root); `lamc_pos` (Basic, root);
`Walks.greenFn_nonneg` (WalksDefs, root). Adapted copies (the originals live in files this node may
not import): `ncov_symm`, `delN_comm`, `ncov_mul_eq_hcCov` (SCClkRowsNodes, proved there),
`SCGen.covf_eq_hcCov` chain (SCGenAPI), `qs_bddAbove_occf_mem` (scclkrowsN_qs_bddAbove).
Mathlib: `sq_sum_le_card_mul_sum_sq`, `SimpleGraph.neighborFinset_eq_filter`,
`Finset.sum_ite_eq'`, `Finset.sum_comm`, `List.sum_le_sum`, `List.sum_map_mul_left`,
`List.flatMap_eq_nil_iff`, `List.dropLast_cons_of_ne_nil`, `Real.sqrt_mul`, `Real.mul_self_sqrt`,
`Function.update_self`, `Function.update_of_ne`.
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace CritFPTAS
namespace SCClkRows
namespace NP

open Finset SimpleGraph

/-! ## Generic list helpers -/

theorem covpoint_abs_list_sum {α : Type*} (L : List α) (f : α → ℝ) :
    |(L.map f).sum| ≤ (L.map (fun a => |f a|)).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons]
    have := abs_add_le (f a) (L.map f).sum
    linarith

theorem covpoint_list_sum_nonneg {α : Type*} (L : List α) (f : α → ℝ) (hf : ∀ a ∈ L, 0 ≤ f a) :
    0 ≤ (L.map f).sum :=
  List.sum_nonneg (by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    exact hf a ha)

theorem covpoint_finset_list_comm {α β : Type*} (L : List α) (s : Finset β) (f : β → α → ℝ) :
    ∑ y ∈ s, (L.map (f y)).sum = (L.map (fun a => ∑ y ∈ s, f y a)).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp only [List.map_cons, List.sum_cons, sum_add_distrib, ih]

theorem covpoint_list_filter_sum {α : Type*} (L : List α) (P : α → Prop) [DecidablePred P]
    (f : α → ℝ) : ((L.filter (fun a => decide (P a))).map f).sum =
      (L.map (fun a => if P a then f a else 0)).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    by_cases h : P a
    · simp [h, ih]
    · simp [h, ih]

theorem covpoint_sum_range_filter {α : Type*} (N : ℕ) (len : α → ℕ) (f : α → ℝ) (L : List α)
    (hL : ∀ a ∈ L, len a < N) :
    ∑ l ∈ range N, ((L.filter (fun a => decide (len a = l))).map f).sum = (L.map f).sum := by
  simp only [covpoint_list_filter_sum]
  rw [covpoint_finset_list_comm]
  congr 1
  apply List.map_congr_left
  intro a ha
  rw [Finset.sum_ite_eq]
  rw [if_pos (mem_range.2 (hL a ha))]

theorem covpoint_sqrt_le_one {p : ℝ} (h : p ≤ 1) : Real.sqrt p ≤ 1 :=
  calc Real.sqrt p ≤ Real.sqrt 1 := Real.sqrt_le_sqrt h
    _ = 1 := Real.sqrt_one

/-! ## Hard-core algebra -/

section alg

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Occupancies at nonnegative activities lie in `[0, 1]` (copy of `qs_bddAbove_occf_mem`). -/
theorem covpoint_occf_mem {b : V → ℝ} (hb : ∀ v, 0 ≤ b v) (T : Finset V) (j : V) :
    0 ≤ SCGen.occf G b T j ∧ SCGen.occf G b T j ≤ 1 := by
  have hZ : 1 ≤ SCGen.Zf G b T := SCGen.one_le_Zf (G := G) hb T
  have hnum0 : 0 ≤ ∑ J ∈ (indepSets G T).filter (fun J => j ∈ J), ∏ v ∈ J, b v :=
    sum_nonneg fun J _ => prod_nonneg fun v _ => hb v
  have hnum1 : ∑ J ∈ (indepSets G T).filter (fun J => j ∈ J), ∏ v ∈ J, b v ≤ SCGen.Zf G b T :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun J _ _ => prod_nonneg fun v _ => hb v
  unfold SCGen.occf
  exact ⟨div_nonneg hnum0 (by linarith), (div_le_one (by linarith)).2 hnum1⟩

/-- `Z` is monotone in the vertex set at nonnegative activities. -/
theorem covpoint_Zf_mono {b : V → ℝ} (hb : ∀ v, 0 ≤ b v) {S T : Finset V} (hST : S ⊆ T) :
    SCGen.Zf G b S ≤ SCGen.Zf G b T := by
  unfold SCGen.Zf
  refine sum_le_sum_of_subset_of_nonneg (fun J hJ => ?_) (fun J _ _ => prod_nonneg fun v _ => hb v)
  rw [SCGen.op_mem_indepSets] at hJ ⊢
  exact ⟨hJ.1.trans hST, hJ.2⟩

/-- `p_j = b_j Z(T−N[j])/Z(T) ≤ b_j`. -/
theorem covpoint_occf_le {b : V → ℝ} (hb : ∀ v, 0 ≤ b v) (T : Finset V) (j : V) :
    SCGen.occf G b T j ≤ b j := by
  by_cases hj : j ∈ T
  · rw [SCGen.occf_self b hj]
    have hT : 0 < SCGen.Zf G b T := lt_of_lt_of_le one_pos (SCGen.one_le_Zf (G := G) hb T)
    have hle : SCGen.Zf G b (delN G T j) ≤ SCGen.Zf G b T :=
      covpoint_Zf_mono G hb SCGen.delN_subset
    rw [mul_div_assoc]
    calc b j * (SCGen.Zf G b (delN G T j) / SCGen.Zf G b T) ≤ b j * 1 :=
          mul_le_mul_of_nonneg_left ((div_le_one hT).2 hle) (hb j)
      _ = b j := mul_one _
  · rw [SCGen.occf_of_notMem b hj]; exact hb j

/-- (copy of `N.delN_comm`) `T − N[x] − N[y] = T − N[y] − N[x]`. -/
theorem covpoint_delN_comm (T : Finset V) (x y : V) :
    delN G (delN G T x) y = delN G (delN G T y) x := by
  ext u
  simp only [delN, mem_filter, mem_erase]
  tauto

/-- (copy of `N.ncov_symm`) Symmetry of `N`. -/
theorem covpoint_ncov_symm (b : V → ℝ) (T : Finset V) (x y : V) :
    ncov G b T x y = ncov G b T y x := by
  unfold ncov
  by_cases h : x ∈ T ∧ y ∈ T ∧ x ≠ y
  · have h' : y ∈ T ∧ x ∈ T ∧ y ≠ x := ⟨h.2.1, h.1, h.2.2.symm⟩
    rw [if_pos h, if_pos h']
    by_cases ha : G.Adj x y
    · rw [if_pos ha, if_pos ha.symm]
      ring
    · rw [if_neg ha, if_neg (fun h' => ha h'.symm), covpoint_delN_comm G T x y]
      ring
  · have h' : ¬ (y ∈ T ∧ x ∈ T ∧ y ≠ x) := fun h' => h ⟨h'.2.1, h'.1, h'.2.2.symm⟩
    rw [if_neg h, if_neg h']

/-- (adapted from `SCGen.occf_eq_hcOcc`) -/
theorem covpoint_occf_eq (b : V → ℝ) (T : Finset V) (j : V) :
    SCGen.occf G b T j = SCClock.hcOcc G b T j := by
  unfold SCGen.occf SCClock.hcOcc SCClock.hcE SCClock.occ
  rw [sum_filter]
  congr 1
  exact sum_congr rfl fun J _ => by split_ifs <;> simp

/-- (adapted from `SCGen.occ2f_eq_Ef`) -/
theorem covpoint_occ2f_eq (b : V → ℝ) (T : Finset V) (i j : V) :
    SCGen.occ2f G b T i j =
      SCClock.hcE G b T (fun J => SCClock.occ i J * SCClock.occ j J) := by
  unfold SCGen.occ2f SCClock.hcE SCClock.occ
  rw [sum_filter]
  congr 1
  refine sum_congr rfl fun J _ => ?_
  by_cases hi : i ∈ J <;> by_cases hj : j ∈ J <;> simp [hi, hj]

/-- (adapted from `SCGen.covf_eq_hcCov`) -/
theorem covpoint_covf_eq (b : V → ℝ) (T : Finset V) (i j : V) :
    SCGen.covf G b T i j = SCClock.hcCov G b T (SCClock.occ i) (SCClock.occ j) := by
  unfold SCGen.covf SCClock.hcCov
  rw [covpoint_occ2f_eq, covpoint_occf_eq, covpoint_occf_eq]
  rfl

/-- (copy of `N.ncov_mul_eq_hcCov`, composed with `covpoint_covf_eq`) Faithfulness of `N`:
`b_x b_y N(x,y) = Cov_T(σ_x, σ_y)` for distinct present sites. -/
theorem covpoint_bridge {b : V → ℝ} (hb : ∀ v, 0 ≤ b v) {T : Finset V} {x y : V} (hx : x ∈ T)
    (hy : y ∈ T) (hxy : x ≠ y) :
    b x * b y * ncov G b T x y = SCGen.covf G b T x y := by
  rw [covpoint_covf_eq]
  have hZ := (SCClock.Zw_pos (G := G) hb T).ne'
  have hZx := (SCClock.Zw_pos (G := G) hb (delN G T x)).ne'
  have hocc : (fun J => SCClock.occ y (insert x J)) = SCClock.occ y := by
    funext J
    unfold SCClock.occ
    simp [Finset.mem_insert, Ne.symm hxy]
  unfold SCClock.hcCov
  rw [SCClock.hcE_occ_mul (G := G) hb hx (SCClock.occ y), hocc]
  change _ = SCClock.hcOcc G b T x * SCClock.hcOcc G b (delN G T x) y -
    SCClock.hcOcc G b T x * SCClock.hcOcc G b T y
  rw [SCClock.hcOcc_eq (G := G) hb hx, SCClock.hcOcc_eq (G := G) hb hy]
  unfold ncov
  rw [if_pos ⟨hx, hy, hxy⟩]
  by_cases ha : G.Adj x y
  · have hyd : y ∉ delN G T x := by simp [delN, ha]
    rw [if_pos ha, SCClock.hcOcc_of_notMem (G := G) b hyd]
    field_simp
    ring
  · have hyd : y ∈ delN G T x := by simp [delN, hy, Ne.symm hxy, ha]
    rw [if_neg ha, SCClock.hcOcc_eq (G := G) hb hyd]
    field_simp

/-- **Endpoint raise.** The numerator of `N(x,y)` does not depend on `b_x`, and replacing `b_x` by
`c ≥ 0` changes `Z_T` by a factor at most `1 + c`: `|N_b(x,y)| ≤ (1+c)² |N_{b[x↦c]}(x,y)|`. -/
theorem covpoint_raise {b : V → ℝ} (hb : ∀ v, 0 ≤ b v) {c : ℝ} (hc : 0 ≤ c) (T : Finset V)
    (x y : V) :
    |ncov G b T x y| ≤ (1 + c) ^ 2 * |ncov G (Function.update b x c) T x y| := by
  set b' : V → ℝ := Function.update b x c with hb'def
  have hb'x : b' x = c := by rw [hb'def]; exact Function.update_self x c b
  have hb' : ∀ v, 0 ≤ b' v := by
    intro v
    by_cases hv : v = x
    · rw [hv, hb'x]; exact hc
    · rw [hb'def, Function.update_of_ne hv]; exact hb v
  by_cases h : x ∈ T ∧ y ∈ T ∧ x ≠ y
  · obtain ⟨hx, hy, hxy⟩ := h
    have hcong : ∀ S : Finset V, x ∉ S → SCClock.Zw G b S = SCClock.Zw G b' S := by
      intro S hS
      exact SCClock.Zw_congr (fun v hv => by
        have hvx : v ≠ x := by rintro rfl; exact hS hv
        rw [hb'def, Function.update_of_ne hvx])
    have hxN : x ∉ delN G T x := by simp [delN]
    have hxNN : x ∉ delN G (delN G T x) y := by simp [delN]
    have hZT := SCClock.Zw_delete (G := G) b hx
    have hZT' := SCClock.Zw_delete (G := G) b' hx
    rw [hb'x] at hZT'
    have hnum : (if G.Adj x y then 0 else SCClock.Zw G b (delN G (delN G T x) y)) *
          SCClock.Zw G b T - SCClock.Zw G b (delN G T x) * SCClock.Zw G b (delN G T y) =
        (if G.Adj x y then 0 else SCClock.Zw G b' (delN G (delN G T x) y)) *
          SCClock.Zw G b' T - SCClock.Zw G b' (delN G T x) * SCClock.Zw G b' (delN G T y) := by
      by_cases ha : G.Adj x y
      · have hxy' : x ∉ delN G T y := by simp [delN, ha.symm]
        rw [if_pos ha, if_pos ha, hcong _ hxN, hcong _ hxy']
        ring
      · have hxy' : x ∈ delN G T y := by
          simp only [delN, mem_filter, mem_erase]
          exact ⟨⟨hxy, hx⟩, fun h => ha h.symm⟩
        rw [if_neg ha, if_neg ha]
        have e1 := SCClock.Zw_delete (G := G) b hxy'
        have e2 := SCClock.Zw_delete (G := G) b' hxy'
        rw [hb'x] at e2
        rw [← covpoint_delN_comm G T x y] at e1 e2
        rw [hZT, hZT', e1, e2, hcong (T.erase x) (notMem_erase x T), hcong _ hxN, hcong _ hxNN,
          hcong ((delN G T y).erase x) (notMem_erase x _)]
        ring
    have hZ := SCClock.Zw_pos (G := G) hb T
    have hZ' := SCClock.Zw_pos (G := G) hb' T
    -- `Z' ≤ (1 + c) Z`
    have hmono : ∀ S S' : Finset V, S ⊆ S' → SCClock.Zw G b S ≤ SCClock.Zw G b S' :=
      fun S S' h => covpoint_Zf_mono G hb h
    have hA : SCClock.Zw G b (delN G T x) ≤ SCClock.Zw G b (T.erase x) :=
      hmono _ _ (fun u hu => (mem_filter.1 hu).1)
    have hB : 0 ≤ b x * SCClock.Zw G b (delN G T x) :=
      mul_nonneg (hb x) (SCClock.Zw_pos (G := G) hb _).le
    have hZle : SCClock.Zw G b' T ≤ (1 + c) * SCClock.Zw G b T := by
      rw [hZT', ← hcong (T.erase x) (notMem_erase x T), ← hcong _ hxN, hZT]
      nlinarith
    have hc3 : x ∈ T ∧ y ∈ T ∧ x ≠ y := ⟨hx, hy, hxy⟩
    unfold ncov
    rw [if_pos hc3, if_pos hc3, hnum]
    set Nm := (if G.Adj x y then 0 else SCClock.Zw G b' (delN G (delN G T x) y)) *
          SCClock.Zw G b' T - SCClock.Zw G b' (delN G T x) * SCClock.Zw G b' (delN G T y)
    rw [abs_div, abs_div, abs_of_pos (pow_pos hZ 2), abs_of_pos (pow_pos hZ' 2)]
    have hq : (SCClock.Zw G b' T / SCClock.Zw G b T) ^ 2 ≤ (1 + c) ^ 2 := by
      have h1 : SCClock.Zw G b' T / SCClock.Zw G b T ≤ 1 + c := by
        rw [div_le_iff₀ hZ]; exact hZle
      exact pow_le_pow_left₀ (div_nonneg hZ'.le hZ.le) h1 2
    calc |Nm| / SCClock.Zw G b T ^ 2
        = (SCClock.Zw G b' T / SCClock.Zw G b T) ^ 2 * (|Nm| / SCClock.Zw G b' T ^ 2) := by
          field_simp
      _ ≤ (1 + c) ^ 2 * (|Nm| / SCClock.Zw G b' T ^ 2) :=
          mul_le_mul_of_nonneg_right hq (div_nonneg (abs_nonneg _) (pow_pos hZ' 2).le)
  · unfold ncov
    rw [if_neg h, if_neg h]
    simp

end alg

/-! ## Ordered paths -/

section paths

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The uninflated angular weight `d^{-|Γ|} ∏_h d√(p_{h-1}p_h)` of an ordered path from start
occupancy `p0`. -/
def covpoint_ang (d : ℕ) (b : V → ℝ) (p0 : ℝ) (Γ : List (Finset V × V)) : ℝ :=
  ((d : ℝ)⁻¹) ^ Γ.length * angProd G d b p0 Γ

theorem covpoint_angProd_nonneg (d : ℕ) (b : V → ℝ) :
    ∀ (Γ : List (Finset V × V)) (p0 : ℝ), 0 ≤ angProd G d b p0 Γ := by
  intro Γ
  induction Γ with
  | nil => intro p0; simp [angProd]
  | cons q γ ih =>
    intro p0
    simp only [angProd]
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg d) (Real.sqrt_nonneg _)) (ih _)

theorem covpoint_ang_nonneg (d : ℕ) (b : V → ℝ) (p0 : ℝ) (Γ : List (Finset V × V)) :
    0 ≤ covpoint_ang G d b p0 Γ :=
  mul_nonneg (pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg d)) _) (covpoint_angProd_nonneg G d b Γ p0)

theorem covpoint_ang_nil (d : ℕ) (b : V → ℝ) (p0 : ℝ) : covpoint_ang G d b p0 [] = 1 := by
  simp [covpoint_ang, angProd]

theorem covpoint_ang_cons {d : ℕ} (hd : 1 ≤ d) (b : V → ℝ) (p0 : ℝ) (q : Finset V × V)
    (γ : List (Finset V × V)) :
    covpoint_ang G d b p0 (q :: γ) = Real.sqrt (p0 * SCGen.occf G b q.1 q.2) *
      covpoint_ang G d b (SCGen.occf G b q.1 q.2) γ := by
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  unfold covpoint_ang
  simp only [angProd, List.length_cons]
  have hdd : ((d : ℝ)⁻¹) ^ (γ.length + 1) * (d : ℝ) = ((d : ℝ)⁻¹) ^ γ.length := by
    rw [pow_succ, mul_assoc, inv_mul_cancel₀ hdpos.ne', mul_one]
  calc ((d : ℝ)⁻¹) ^ (γ.length + 1) * ((d : ℝ) * Real.sqrt (p0 * SCGen.occf G b q.1 q.2) *
        angProd G d b (SCGen.occf G b q.1 q.2) γ)
      = (((d : ℝ)⁻¹) ^ (γ.length + 1) * (d : ℝ)) * Real.sqrt (p0 * SCGen.occf G b q.1 q.2) *
        angProd G d b (SCGen.occf G b q.1 q.2) γ := by ring
    _ = _ := by rw [hdd]; ring

theorem covpoint_opathW_cons (b : V → ℝ) (q : Finset V × V) (γ : List (Finset V × V)) :
    SCGen.opathW G b (q :: γ) = -SCGen.occf G b q.1 q.2 * SCGen.opathW G b γ := by
  simp only [SCGen.opathW, List.map_cons, List.prod_cons]

theorem covpoint_abs_opathW_cons {b : V → ℝ} (hb : ∀ v, 0 ≤ b v) (q : Finset V × V)
    (γ : List (Finset V × V)) :
    |SCGen.opathW G b (q :: γ)| = SCGen.occf G b q.1 q.2 * |SCGen.opathW G b γ| := by
  rw [covpoint_opathW_cons, abs_mul, abs_neg, abs_of_nonneg (covpoint_occf_mem G hb q.1 q.2).1]

/-- **Pathwise comparison** `√p_0 ∏_h p_h ≤ d^{-m} ∏_h d√(p_{h-1}p_h)` (telescoping; `p_m ≤ 1`). -/
theorem covpoint_path_le {d : ℕ} (hd : 1 ≤ d) {b : V → ℝ} (hb : ∀ v, 0 ≤ b v) :
    ∀ (Γ : List (Finset V × V)) (p0 : ℝ), 0 ≤ p0 → p0 ≤ 1 →
      Real.sqrt p0 * |SCGen.opathW G b Γ| ≤ covpoint_ang G d b p0 Γ := by
  intro Γ
  induction Γ with
  | nil =>
    intro p0 _ h1
    rw [covpoint_ang_nil]
    simp only [SCGen.opathW, List.map_nil, List.prod_nil, abs_one, mul_one]
    exact covpoint_sqrt_le_one h1
  | cons q γ ih =>
    intro p0 h0 h1
    obtain ⟨hq0, hq1⟩ := covpoint_occf_mem G hb q.1 q.2
    have hih := ih (SCGen.occf G b q.1 q.2) hq0 hq1
    rw [covpoint_abs_opathW_cons G hb, covpoint_ang_cons G hd, Real.sqrt_mul h0]
    have hsq := Real.mul_self_sqrt hq0
    calc Real.sqrt p0 * (SCGen.occf G b q.1 q.2 * |SCGen.opathW G b γ|)
        = Real.sqrt p0 * Real.sqrt (SCGen.occf G b q.1 q.2) *
          (Real.sqrt (SCGen.occf G b q.1 q.2) * |SCGen.opathW G b γ|) := by
          linear_combination (-(Real.sqrt p0 * |SCGen.opathW G b γ|)) * hsq
      _ ≤ Real.sqrt p0 * Real.sqrt (SCGen.occf G b q.1 q.2) *
          covpoint_ang G d b (SCGen.occf G b q.1 q.2) γ :=
          mul_le_mul_of_nonneg_left hih (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

/-- Ordered paths into a vertex outside the current set are empty. -/
theorem covpoint_opathsN_nil {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder G ord)
    (j : V) : ∀ (n : ℕ) (R : Finset V) (i : V), j ∉ R → i ≠ j → SCGen.opathsN ord n R i j = [] := by
  intro n
  induction n with
  | zero => intro R i _ _; simp only [SCGen.opathsN]
  | succ n ih =>
    intro R i hj hij
    simp only [SCGen.opathsN, if_neg hij]
    rw [List.flatMap_eq_nil_iff]
    intro p hp
    obtain ⟨hp1, hp2⟩ := SCGen.mem_kids hp
    have h2 := ((hord R i).2 p.2).1 hp2
    have hpj : p.2 ≠ j := fun h => hj (h ▸ h2.1)
    have hj1 : j ∉ p.1 := fun h => hj ((erase_subset i R) (hp1 h))
    rw [ih p.1 p.2 hj1 hpj, List.map_nil]

/-- Ordered paths are simple inside the start set: `|Γ| + 1 ≤ |R|`. -/
theorem covpoint_opathsN_length {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder G ord)
    (j : V) : ∀ (n : ℕ) (R : Finset V) (i : V), i ∈ R →
      ∀ Γ ∈ SCGen.opathsN ord n R i j, Γ.length + 1 ≤ R.card := by
  intro n
  induction n with
  | zero => intro R i _ Γ hΓ; simp [SCGen.opathsN] at hΓ
  | succ n ih =>
    intro R i hi Γ hΓ
    by_cases hij : i = j
    · simp only [SCGen.opathsN, if_pos hij, List.mem_singleton] at hΓ
      subst hΓ
      simpa using card_pos.2 ⟨i, hi⟩
    · simp only [SCGen.opathsN, if_neg hij, List.mem_flatMap] at hΓ
      obtain ⟨p, hp, hΓ⟩ := hΓ
      obtain ⟨γ, hγ, rfl⟩ := List.mem_map.1 hΓ
      obtain ⟨hp1, _⟩ := SCGen.mem_kids hp
      have hroot : p.2 ∈ p.1 := SCGen.kids_root_mem (fun x hx => by
          have := ((hord R i).2 x).1 hx
          exact mem_erase.2 ⟨this.2.1, this.1⟩) (hord R i).1 hp
      have h1 := ih p.1 p.2 hroot γ hγ
      have h2 := card_le_card hp1
      rw [card_erase_of_mem hi] at h2
      have h3 := card_pos.2 ⟨i, hi⟩
      simp only [List.length_cons]
      omega

/-- Ordered paths stop at the first visit of the target. -/
theorem covpoint_opathsN_dropLast {ord : Finset V → V → List V} (j : V) :
    ∀ (n : ℕ) (R : Finset V) (i : V) (Γ : List (Finset V × V)),
      Γ ∈ SCGen.opathsN ord n R i j → ∀ q ∈ Γ.dropLast, q.2 ≠ j := by
  intro n
  induction n with
  | zero => intro R i Γ hΓ; simp [SCGen.opathsN] at hΓ
  | succ n ih =>
    intro R i Γ hΓ q hq
    by_cases hij : i = j
    · simp only [SCGen.opathsN, if_pos hij, List.mem_singleton] at hΓ
      subst hΓ; simp at hq
    · simp only [SCGen.opathsN, if_neg hij, List.mem_flatMap] at hΓ
      obtain ⟨p, _, hΓ⟩ := hΓ
      obtain ⟨γ, hγ, rfl⟩ := List.mem_map.1 hΓ
      by_cases hγn : γ = []
      · subst hγn; simp at hq
      · rw [List.dropLast_cons_of_ne_nil hγn, List.mem_cons] at hq
        rcases hq with rfl | hq
        · intro hpj
          apply hγn
          cases n with
          | zero => simp [SCGen.opathsN] at hγ
          | succ m =>
            simp only [SCGen.opathsN, if_pos hpj, List.mem_singleton] at hγ
            exact hγ
        · exact ih p.1 p.2 γ hγ q hq

/-- Kids with a prescribed root: at most one (duplicate-free slot list). -/
theorem covpoint_kids_ite_sum (z : V) (c : ℝ) : ∀ (l : List V) (R : Finset V), l.Nodup →
    ((SCGen.kids R l).map (fun p => if p.2 = z then c else 0)).sum =
      if z ∈ l then c else 0 := by
  intro l
  induction l with
  | nil => intro R _; simp [SCGen.kids]
  | cons u l ih =>
    intro R hnd
    obtain ⟨hu, hnd'⟩ := List.nodup_cons.1 hnd
    simp only [SCGen.kids, List.map_cons, List.sum_cons]
    rw [ih (R.erase u) hnd']
    by_cases huz : u = z
    · subst huz
      simp [hu]
    · simp [huz, Ne.symm huz]

variable [Fintype V]

/-- **Row recursion** ("taking the last step amounts to a bounded adjacency operator on the
target"): for `v ≠ z`,
`√p_0 Σ_{Γ : v → z} ∏_h p_h ≤ b_z Σ_{y' ~ z} Σ_{Γ' : v → y'} d^{-|Γ'|} ∏ d√(p p')`. -/
theorem covpoint_rowRec {d : ℕ} (hd : 1 ≤ d) {b : V → ℝ} (hb : ∀ v, 0 ≤ b v)
    {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder G ord) (z : V) :
    ∀ (n : ℕ) (R : Finset V) (v : V) (p0 : ℝ), v ≠ z → 0 ≤ p0 → p0 ≤ 1 →
      Real.sqrt p0 * ((SCGen.opathsN ord n R v z).map (fun Γ => |SCGen.opathW G b Γ|)).sum ≤
        b z * ∑ y' ∈ G.neighborFinset z,
          ((SCGen.opathsN ord n R v y').map (covpoint_ang G d b p0)).sum := by
  intro n
  induction n with
  | zero => intro R v p0 _ _ _; simp [SCGen.opathsN]
  | succ n ih =>
    intro R v p0 hvz h0 h1
    have hflat : ∀ w : V, v ≠ w → SCGen.opathsN ord (n + 1) R v w =
        (SCGen.kids (R.erase v) (ord R v)).flatMap
          (fun p => (SCGen.opathsN ord n p.1 p.2 w).map (fun γ => p :: γ)) := by
      intro w hvw
      simp only [SCGen.opathsN, if_neg hvw]
    have hkid : ∀ p ∈ SCGen.kids (R.erase v) (ord R v),
        p.1 ⊆ R.erase v ∧ p.2 ∈ R ∧ p.2 ≠ v ∧ G.Adj v p.2 := by
      intro p hp
      obtain ⟨hp1, hp2⟩ := SCGen.mem_kids hp
      exact ⟨hp1, ((hord R v).2 p.2).1 hp2⟩
    -- the left side as a sum over the kids
    have hLHS : ((SCGen.opathsN ord (n + 1) R v z).map (fun Γ => |SCGen.opathW G b Γ|)).sum =
        ((SCGen.kids (R.erase v) (ord R v)).map (fun p => SCGen.occf G b p.1 p.2 *
          ((SCGen.opathsN ord n p.1 p.2 z).map (fun Γ => |SCGen.opathW G b Γ|)).sum)).sum := by
      rw [hflat z hvz, SCGen.sum_map_flatMap]
      congr 1
      apply List.map_congr_left
      intro p _
      rw [List.map_map, ← List.sum_map_mul_left]
      congr 1
      apply List.map_congr_left
      intro γ _
      simp only [Function.comp_apply]
      exact covpoint_abs_opathW_cons G hb p γ
    -- the right side, target by target
    have hRy : ∀ y' : V, ((SCGen.opathsN ord (n + 1) R v y').map (covpoint_ang G d b p0)).sum =
        (if y' = v then 1 else 0) + ((SCGen.kids (R.erase v) (ord R v)).map (fun p =>
          Real.sqrt (p0 * SCGen.occf G b p.1 p.2) *
            ((SCGen.opathsN ord n p.1 p.2 y').map
              (covpoint_ang G d b (SCGen.occf G b p.1 p.2))).sum)).sum := by
      intro y'
      by_cases hy : y' = v
      · subst hy
        rw [if_pos rfl]
        have e1 : SCGen.opathsN ord (n + 1) R y' y' = [[]] := by simp [SCGen.opathsN]
        have e3 : (SCGen.kids (R.erase y') (ord R y')).map (fun p =>
            Real.sqrt (p0 * SCGen.occf G b p.1 p.2) *
              ((SCGen.opathsN ord n p.1 p.2 y').map
                (covpoint_ang G d b (SCGen.occf G b p.1 p.2))).sum) =
            (SCGen.kids (R.erase y') (ord R y')).map (fun _ => (0 : ℝ)) := by
          apply List.map_congr_left
          intro p hp
          obtain ⟨hp1, -, hpv, -⟩ := hkid p hp
          rw [covpoint_opathsN_nil G hord y' n p.1 p.2
            (fun h => (Finset.notMem_erase y' R) (hp1 h)) hpv]
          simp
        rw [e1, e3]
        simp [covpoint_ang_nil]
      · rw [if_neg hy, zero_add, hflat y' (Ne.symm hy), SCGen.sum_map_flatMap]
        congr 1
        apply List.map_congr_left
        intro p _
        rw [List.map_map, ← List.sum_map_mul_left]
        congr 1
        apply List.map_congr_left
        intro γ _
        simp only [Function.comp_apply]
        exact covpoint_ang_cons G hd b p0 p γ
    -- the per-kid bound
    have hkidb : ∀ p ∈ SCGen.kids (R.erase v) (ord R v),
        Real.sqrt p0 * (SCGen.occf G b p.1 p.2 *
          ((SCGen.opathsN ord n p.1 p.2 z).map (fun Γ => |SCGen.opathW G b Γ|)).sum) ≤
          (if p.2 = z then b z else 0) + b z * (Real.sqrt (p0 * SCGen.occf G b p.1 p.2) *
            ∑ y' ∈ G.neighborFinset z, ((SCGen.opathsN ord n p.1 p.2 y').map
              (covpoint_ang G d b (SCGen.occf G b p.1 p.2))).sum) := by
      intro p _
      obtain ⟨hq0, hq1⟩ := covpoint_occf_mem G hb p.1 p.2
      have hS0 : 0 ≤ ∑ y' ∈ G.neighborFinset z, ((SCGen.opathsN ord n p.1 p.2 y').map
          (covpoint_ang G d b (SCGen.occf G b p.1 p.2))).sum :=
        sum_nonneg fun y' _ => covpoint_list_sum_nonneg _ _ fun Γ _ => covpoint_ang_nonneg G d b _ Γ
      have hW0 : 0 ≤ ((SCGen.opathsN ord n p.1 p.2 z).map (fun Γ => |SCGen.opathW G b Γ|)).sum :=
        covpoint_list_sum_nonneg _ _ fun Γ _ => abs_nonneg _
      by_cases hpz : p.2 = z
      · rw [if_pos hpz]
        have hle1 : ((SCGen.opathsN ord n p.1 p.2 z).map (fun Γ => |SCGen.opathW G b Γ|)).sum ≤ 1 := by
          rw [hpz]
          cases n with
          | zero => simp [SCGen.opathsN]
          | succ m => simp [SCGen.opathsN, SCGen.opathW]
        have hocc : SCGen.occf G b p.1 p.2 ≤ b z := hpz ▸ covpoint_occf_le G hb p.1 p.2
        have hs1 := covpoint_sqrt_le_one h1
        have hT0 : 0 ≤ b z * (Real.sqrt (p0 * SCGen.occf G b p.1 p.2) *
            ∑ y' ∈ G.neighborFinset z, ((SCGen.opathsN ord n p.1 p.2 y').map
              (covpoint_ang G d b (SCGen.occf G b p.1 p.2))).sum) :=
          mul_nonneg (hb z) (mul_nonneg (Real.sqrt_nonneg _) hS0)
        have hm : SCGen.occf G b p.1 p.2 *
            ((SCGen.opathsN ord n p.1 p.2 z).map (fun Γ => |SCGen.opathW G b Γ|)).sum ≤
              SCGen.occf G b p.1 p.2 := by
          calc _ ≤ SCGen.occf G b p.1 p.2 * 1 := mul_le_mul_of_nonneg_left hle1 hq0
            _ = _ := mul_one _
        have hm0 : 0 ≤ SCGen.occf G b p.1 p.2 *
            ((SCGen.opathsN ord n p.1 p.2 z).map (fun Γ => |SCGen.opathW G b Γ|)).sum :=
          mul_nonneg hq0 hW0
        calc Real.sqrt p0 * (SCGen.occf G b p.1 p.2 *
              ((SCGen.opathsN ord n p.1 p.2 z).map (fun Γ => |SCGen.opathW G b Γ|)).sum)
            ≤ 1 * (SCGen.occf G b p.1 p.2 *
              ((SCGen.opathsN ord n p.1 p.2 z).map (fun Γ => |SCGen.opathW G b Γ|)).sum) :=
              mul_le_mul_of_nonneg_right hs1 hm0
          _ ≤ b z := by linarith
          _ ≤ _ := le_add_of_nonneg_right hT0
      · rw [if_neg hpz, zero_add]
        have hih := ih p.1 p.2 (SCGen.occf G b p.1 p.2) hpz hq0 hq1
        rw [Real.sqrt_mul h0]
        have hsq := Real.mul_self_sqrt hq0
        set S := ((SCGen.opathsN ord n p.1 p.2 z).map (fun Γ => |SCGen.opathW G b Γ|)).sum
        set Sg := ∑ y' ∈ G.neighborFinset z, ((SCGen.opathsN ord n p.1 p.2 y').map
              (covpoint_ang G d b (SCGen.occf G b p.1 p.2))).sum
        calc Real.sqrt p0 * (SCGen.occf G b p.1 p.2 * S)
            = Real.sqrt p0 * Real.sqrt (SCGen.occf G b p.1 p.2) *
              (Real.sqrt (SCGen.occf G b p.1 p.2) * S) := by
              linear_combination (-(Real.sqrt p0 * S)) * hsq
          _ ≤ Real.sqrt p0 * Real.sqrt (SCGen.occf G b p.1 p.2) * (b z * Sg) :=
              mul_le_mul_of_nonneg_left hih (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
          _ = b z * (Real.sqrt p0 * Real.sqrt (SCGen.occf G b p.1 p.2) * Sg) := by ring
    -- sum up over the kids
    rw [hLHS, ← List.sum_map_mul_left]
    have hsum := List.sum_le_sum hkidb
    rw [List.sum_map_add] at hsum
    rw [covpoint_kids_ite_sum z (b z) (ord R v) (R.erase v) (hord R v).1,
      List.sum_map_mul_left _ _ (b z)] at hsum
    refine hsum.trans ?_
    simp only [hRy]
    rw [sum_add_distrib, Finset.sum_ite_eq', covpoint_finset_list_comm]
    have hin : (if z ∈ ord R v then b z else 0) ≤
        b z * (if v ∈ G.neighborFinset z then 1 else 0) := by
      by_cases hzo : z ∈ ord R v
      · have hvn : v ∈ G.neighborFinset z :=
          (mem_neighborFinset _ _ _).2 (((hord R v).2 z).1 hzo).2.2.symm
        simp [hzo, hvn]
      · rw [if_neg hzo]
        split_ifs <;> simp [hb z]
    have hmid : ((SCGen.kids (R.erase v) (ord R v)).map (fun p =>
        Real.sqrt (p0 * SCGen.occf G b p.1 p.2) *
          ∑ y' ∈ G.neighborFinset z, ((SCGen.opathsN ord n p.1 p.2 y').map
            (covpoint_ang G d b (SCGen.occf G b p.1 p.2))).sum)).sum =
        ((SCGen.kids (R.erase v) (ord R v)).map (fun p =>
          ∑ y' ∈ G.neighborFinset z, Real.sqrt (p0 * SCGen.occf G b p.1 p.2) *
            ((SCGen.opathsN ord n p.1 p.2 y').map
              (covpoint_ang G d b (SCGen.occf G b p.1 p.2))).sum)).sum := by
      congr 1
      apply List.map_congr_left
      intro p _
      rw [mul_sum]
    rw [hmid, mul_add]
    linarith

end paths

/-! ## The two estimates -/

section main

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem covpoint_bDisc_zero (b : V → ℝ) : bDisc b 0 = b := by
  funext v; simp [bDisc]

/-- **Pointwise estimate** (after both endpoint raises; no positivity needed). -/
theorem covpoint_point (hop : OpCovStmt) {d : ℕ} (hd : 2 ≤ d) {β CF : ℝ} (hCF : 0 ≤ CF)
    {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder G ord)
    (hFH : ∀ (κ : DescCfg V) (x : V), κ.Valid G d x → ∀ D : Finset V,
      firstHitW G d κ.b κ.τ κ.ord κ.T x D ≤
        CF * min 1 ((∑ y ∈ D, Walks.greenFn (restr G κ.T) d x y) ^ β))
    {b : V → ℝ} (hb : ∀ v, 0 ≤ b v ∧ b v ≤ lamc d) (T : Finset V) (x y : V) :
    |ncov G b T x y| ≤
      (1 + lamc d) ^ 4 / lamc d ^ 2 * CF * min 1 (Walks.greenFn (restr G T) d x y ^ β) := by
  have hlam := lamc_pos hd
  have hd1 : 1 ≤ d := by omega
  have hmin0 : 0 ≤ min 1 (Walks.greenFn (restr G T) d x y ^ β) :=
    le_min zero_le_one (Real.rpow_nonneg (Walks.greenFn_nonneg _ _ _ _) _)
  by_cases h : x ∈ T ∧ y ∈ T ∧ x ≠ y
  swap
  · have h0 : ncov G b T x y = 0 := by unfold ncov; rw [if_neg h]
    rw [h0, abs_zero]
    positivity
  obtain ⟨hx, hy, hxy⟩ := h
  set L := lamc d with hL
  have hb0 : ∀ v, 0 ≤ b v := fun v => (hb v).1
  set b1 : V → ℝ := Function.update b x L with hb1def
  set b2 : V → ℝ := Function.update b1 y L with hb2def
  have hupd : ∀ (f : V → ℝ) (w : V), (∀ v, 0 ≤ f v ∧ f v ≤ L) →
      ∀ v, 0 ≤ Function.update f w L v ∧ Function.update f w L v ≤ L := by
    intro f w hf v
    by_cases hv : v = w
    · rw [hv, Function.update_self]; exact ⟨hlam.le, le_rfl⟩
    · rw [Function.update_of_ne hv]; exact hf v
  have hb1 : ∀ v, 0 ≤ b1 v ∧ b1 v ≤ L := hupd b x hb
  have hb2 : ∀ v, 0 ≤ b2 v ∧ b2 v ≤ L := hupd b1 y hb1
  have hb2x : b2 x = L := by
    rw [hb2def, Function.update_of_ne hxy, hb1def, Function.update_self]
  have hb2y : b2 y = L := by rw [hb2def, Function.update_self]
  have r1 : |ncov G b T x y| ≤ (1 + L) ^ 2 * |ncov G b1 T x y| :=
    covpoint_raise G hb0 hlam.le T x y
  have r2 : |ncov G b1 T x y| ≤ (1 + L) ^ 2 * |ncov G b2 T x y| := by
    rw [covpoint_ncov_symm G b1 T x y, covpoint_ncov_symm G b2 T x y]
    exact covpoint_raise G (fun v => (hb1 v).1) hlam.le T y x
  have hb20 : ∀ v, 0 ≤ b2 v := fun v => (hb2 v).1
  have hZ : ∀ R ⊆ T, SCGen.Zf G b2 R ≠ 0 :=
    fun R _ => (lt_of_lt_of_le one_pos (SCGen.one_le_Zf (G := G) hb20 R)).ne'
  have hcov := hop b2 hord hx y hZ
  have hbr := covpoint_bridge G hb20 hx hy hxy
  rw [hb2x, hb2y] at hbr
  set p0 := SCGen.occf G b2 T x with hp0def
  obtain ⟨hp0, hp1⟩ := covpoint_occf_mem G hb20 T x
  have hvar0 : 0 ≤ SCGen.varf G b2 T x := mul_nonneg hp0 (by linarith)
  have hvar1 : SCGen.varf G b2 T x ≤ p0 := by
    show p0 * (1 - p0) ≤ p0
    nlinarith
  have hpath : ∀ Γ, SCGen.varf G b2 T x * |SCGen.opathW G b2 Γ| ≤ covpoint_ang G d b2 p0 Γ := by
    intro Γ
    have h1 := covpoint_path_le G hd1 hb20 Γ p0 hp0 hp1
    have hs1 := covpoint_sqrt_le_one hp1
    have hang0 := covpoint_ang_nonneg G d b2 p0 Γ
    calc SCGen.varf G b2 T x * |SCGen.opathW G b2 Γ| ≤ p0 * |SCGen.opathW G b2 Γ| :=
          mul_le_mul_of_nonneg_right hvar1 (abs_nonneg _)
      _ = Real.sqrt p0 * (Real.sqrt p0 * |SCGen.opathW G b2 Γ|) := by
          rw [← mul_assoc, Real.mul_self_sqrt hp0]
      _ ≤ Real.sqrt p0 * covpoint_ang G d b2 p0 Γ :=
          mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
      _ ≤ 1 * covpoint_ang G d b2 p0 Γ := mul_le_mul_of_nonneg_right hs1 hang0
      _ = covpoint_ang G d b2 p0 Γ := one_mul _
  have hmin0' : min (0 : ℝ) 1 = 0 := min_eq_left zero_le_one
  have hFHeq : firstHitW G d b2 0 ord T x {y} =
      ((SCGen.opaths ord T x y).map (covpoint_ang G d b2 p0)).sum := by
    unfold firstHitW
    rw [sum_singleton, List.filter_eq_self.2]
    · congr 1
      apply List.map_congr_left
      intro Γ _
      rw [covpoint_bDisc_zero, hmin0']
      simp [covpoint_ang, hp0def]
    · intro Γ hΓ
      refine decide_eq_true ⟨Or.inl (by simpa using hxy), fun q hq => ?_⟩
      have := covpoint_opathsN_dropLast (ord := ord) y _ T x Γ hΓ q hq
      simpa using this
  have hcovle : |SCGen.covf G b2 T x y| ≤ firstHitW G d b2 0 ord T x {y} := by
    rw [hcov, hFHeq, abs_mul, abs_of_nonneg hvar0]
    calc SCGen.varf G b2 T x * |((SCGen.opaths ord T x y).map (SCGen.opathW G b2)).sum|
        ≤ SCGen.varf G b2 T x * ((SCGen.opaths ord T x y).map
            (fun Γ => |SCGen.opathW G b2 Γ|)).sum :=
          mul_le_mul_of_nonneg_left (covpoint_abs_list_sum _ _) hvar0
      _ = ((SCGen.opaths ord T x y).map
            (fun Γ => SCGen.varf G b2 T x * |SCGen.opathW G b2 Γ|)).sum :=
          (List.sum_map_mul_left _ _ _).symm
      _ ≤ ((SCGen.opaths ord T x y).map (covpoint_ang G d b2 p0)).sum :=
          List.sum_le_sum (fun Γ _ => hpath Γ)
  have hfh : firstHitW G d b2 0 ord T x {y} ≤
      CF * min 1 ((∑ y' ∈ ({y} : Finset V), Walks.greenFn (restr G T) d x y') ^ β) :=
    hFH ⟨T, b2, 0, ord⟩ x ⟨hx, hb2, le_refl 0, hord⟩ {y}
  rw [sum_singleton] at hfh
  have hn2 : |ncov G b2 T x y| ≤ CF * min 1 (Walks.greenFn (restr G T) d x y ^ β) / L ^ 2 := by
    have e : L ^ 2 * |ncov G b2 T x y| = |SCGen.covf G b2 T x y| := by
      rw [← hbr, abs_mul, abs_mul, abs_of_pos hlam]; ring
    rw [le_div_iff₀ (by positivity)]
    linarith
  calc |ncov G b T x y| ≤ (1 + L) ^ 2 * |ncov G b1 T x y| := r1
    _ ≤ (1 + L) ^ 2 * ((1 + L) ^ 2 * |ncov G b2 T x y|) :=
        mul_le_mul_of_nonneg_left r2 (by positivity)
    _ ≤ (1 + L) ^ 2 * ((1 + L) ^ 2 *
          (CF * min 1 (Walks.greenFn (restr G T) d x y ^ β) / L ^ 2)) := by gcongr
    _ = (1 + L) ^ 4 / L ^ 2 * CF * min 1 (Walks.greenFn (restr G T) d x y ^ β) := by ring

/-- **Row estimate at activities positive on `T`** (after the raise at the source only). -/
theorem covpoint_rowsum (hop : OpCovStmt) {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    {CM : ℝ} {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder G ord)
    (hMA : ∀ (κ : DescCfg V) (x : V), κ.Valid G d x →
        ∑ z, (∑ l ∈ range (Fintype.card V), Mrow G d κ.b κ.τ κ.ord κ.T x l z) ^ 2 ≤ CM)
    {T : Finset V} {b : V → ℝ} (hb : ∀ v, 0 ≤ b v ∧ b v ≤ lamc d) (hpos : ∀ v ∈ T, 0 < b v)
    {x : V} (hx : x ∈ T) :
    ∑ y ∈ univ.erase x, ncov G b T x y ^ 2 ≤
      (1 + lamc d) ^ 4 / lamc d ^ 2 * ((d : ℝ) + 1) ^ 2 * CM := by
  have hlam := lamc_pos hd
  have hd1 : 1 ≤ d := by omega
  set L := lamc d with hL
  have hb0 : ∀ v, 0 ≤ b v := fun v => (hb v).1
  set b1 : V → ℝ := Function.update b x L with hb1def
  have hb1 : ∀ v, 0 ≤ b1 v ∧ b1 v ≤ L := by
    intro v
    by_cases hv : v = x
    · rw [hv, hb1def, Function.update_self]; exact ⟨hlam.le, le_rfl⟩
    · rw [hb1def, Function.update_of_ne hv]; exact hb v
  have hb10 : ∀ v, 0 ≤ b1 v := fun v => (hb1 v).1
  have hb1x : b1 x = L := by rw [hb1def, Function.update_self]
  set p0 := SCGen.occf G b1 T x with hp0def
  obtain ⟨hp0, hp1⟩ := covpoint_occf_mem G hb10 T x
  set A : V → ℝ := fun y' => ((SCGen.opaths ord T x y').map (covpoint_ang G d b1 p0)).sum
    with hAdef
  have hA0 : ∀ y', 0 ≤ A y' := fun y' =>
    covpoint_list_sum_nonneg _ _ fun Γ _ => covpoint_ang_nonneg G d b1 p0 Γ
  -- `A` is the all-length row of `M` at `τ = 0`
  have hmin0' : min (0 : ℝ) 1 = 0 := min_eq_left zero_le_one
  have hconv : ∀ z, ∑ l ∈ range (Fintype.card V), Mrow G d b1 0 ord T x l z = A z := by
    intro z
    have hM : ∀ l, Mrow G d b1 0 ord T x l z =
        (((SCGen.opaths ord T x z).filter (fun Γ => decide (Γ.length = l))).map
          (covpoint_ang G d b1 p0)).sum := by
      intro l
      unfold Mrow
      congr 1
      apply List.map_congr_left
      intro Γ hΓ
      have hl : Γ.length = l := by simpa using (List.mem_filter.1 hΓ).2
      rw [covpoint_bDisc_zero, hmin0']
      simp [covpoint_ang, hp0def, hl]
    simp only [hM]
    refine covpoint_sum_range_filter _ List.length _ _ fun Γ hΓ => ?_
    have h1 := covpoint_opathsN_length G hord z (T.card + 1) T x hx Γ hΓ
    have h2 := card_le_univ T
    omega
  have hAsq : ∑ z, A z ^ 2 ≤ CM := by
    have := hMA ⟨T, b1, 0, ord⟩ x ⟨hx, hb1, le_refl 0, hord⟩
    simp only [hconv] at this
    exact this
  -- the term bound
  have hterm : ∀ y ∈ univ.erase x, ncov G b T x y ^ 2 ≤
      (1 + L) ^ 4 / L ^ 2 * (∑ y' ∈ G.neighborFinset y, A y') ^ 2 := by
    intro y hy
    have hxy : x ≠ y := (Ne.symm (mem_erase.1 hy).1)
    have r1 : |ncov G b T x y| ≤ (1 + L) ^ 2 * |ncov G b1 T x y| :=
      covpoint_raise G hb0 hlam.le T x y
    have hSA0 : 0 ≤ ∑ y' ∈ G.neighborFinset y, A y' := sum_nonneg fun y' _ => hA0 y'
    have hn1 : |ncov G b1 T x y| ≤ (∑ y' ∈ G.neighborFinset y, A y') / L := by
      by_cases hyT : y ∈ T
      · have hby : 0 < b1 y := by rw [hb1def, Function.update_of_ne (Ne.symm hxy)]; exact hpos y hyT
        have hZ : ∀ R ⊆ T, SCGen.Zf G b1 R ≠ 0 :=
          fun R _ => (lt_of_lt_of_le one_pos (SCGen.one_le_Zf (G := G) hb10 R)).ne'
        have hcov := hop b1 hord hx y hZ
        have hbr := covpoint_bridge G hb10 hx hyT hxy
        rw [hb1x] at hbr
        have hvar0 : 0 ≤ SCGen.varf G b1 T x := mul_nonneg hp0 (by linarith)
        have hvar1 : SCGen.varf G b1 T x ≤ p0 := by
          show p0 * (1 - p0) ≤ p0
          nlinarith
        have hrec := covpoint_rowRec G hd1 hb10 hord y (T.card + 1) T x p0 hxy hp0 hp1
        have hs1 := covpoint_sqrt_le_one hp1
        set W := ((SCGen.opaths ord T x y).map (fun Γ => |SCGen.opathW G b1 Γ|)).sum with hWdef
        have hW0 : 0 ≤ W := covpoint_list_sum_nonneg _ _ fun Γ _ => abs_nonneg _
        have hrec' : Real.sqrt p0 * W ≤ b1 y * ∑ y' ∈ G.neighborFinset y, A y' := hrec
        have hcovle : |SCGen.covf G b1 T x y| ≤ b1 y * ∑ y' ∈ G.neighborFinset y, A y' := by
          rw [hcov, abs_mul, abs_of_nonneg hvar0]
          have hsW : 0 ≤ Real.sqrt p0 * W := mul_nonneg (Real.sqrt_nonneg _) hW0
          calc SCGen.varf G b1 T x * |((SCGen.opaths ord T x y).map (SCGen.opathW G b1)).sum|
              ≤ SCGen.varf G b1 T x * W :=
                mul_le_mul_of_nonneg_left (covpoint_abs_list_sum _ _) hvar0
            _ ≤ p0 * W := mul_le_mul_of_nonneg_right hvar1 hW0
            _ = Real.sqrt p0 * (Real.sqrt p0 * W) := by rw [← mul_assoc, Real.mul_self_sqrt hp0]
            _ ≤ 1 * (Real.sqrt p0 * W) := mul_le_mul_of_nonneg_right hs1 hsW
            _ ≤ b1 y * ∑ y' ∈ G.neighborFinset y, A y' := by linarith
        have e : L * b1 y * |ncov G b1 T x y| = |SCGen.covf G b1 T x y| := by
          rw [← hbr, abs_mul, abs_mul, abs_of_pos hlam, abs_of_pos hby]
        rw [le_div_iff₀ hlam]
        have h3 : b1 y * (|ncov G b1 T x y| * L) ≤ b1 y * ∑ y' ∈ G.neighborFinset y, A y' := by
          calc b1 y * (|ncov G b1 T x y| * L) = L * b1 y * |ncov G b1 T x y| := by ring
            _ ≤ _ := e ▸ hcovle
        exact le_of_mul_le_mul_left h3 hby
      · have h0 : ncov G b1 T x y = 0 := by
          unfold ncov; rw [if_neg (fun h => hyT h.2.1)]
        rw [h0, abs_zero]
        exact div_nonneg hSA0 hlam.le
    have habs : |ncov G b T x y| ≤ (1 + L) ^ 2 * ((∑ y' ∈ G.neighborFinset y, A y') / L) :=
      r1.trans (mul_le_mul_of_nonneg_left hn1 (by positivity))
    calc ncov G b T x y ^ 2 = |ncov G b T x y| ^ 2 := (sq_abs _).symm
      _ ≤ ((1 + L) ^ 2 * ((∑ y' ∈ G.neighborFinset y, A y') / L)) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) habs 2
      _ = (1 + L) ^ 4 / L ^ 2 * (∑ y' ∈ G.neighborFinset y, A y') ^ 2 := by
          field_simp
  -- Cauchy–Schwarz on the neighbours and the column count
  have hdeg' : ∀ v, (G.degree v : ℝ) ≤ (d : ℝ) + 1 := fun v => by exact_mod_cast hdeg v
  have hCS : ∀ y, (∑ y' ∈ G.neighborFinset y, A y') ^ 2 ≤
      ((d : ℝ) + 1) * ∑ y' ∈ G.neighborFinset y, A y' ^ 2 := by
    intro y
    have h := sq_sum_le_card_mul_sum_sq (s := G.neighborFinset y) (f := A)
    rw [card_neighborFinset_eq_degree] at h
    exact h.trans (mul_le_mul_of_nonneg_right (hdeg' y) (sum_nonneg fun _ _ => sq_nonneg _))
  have hcol : ∑ y, ∑ y' ∈ G.neighborFinset y, A y' ^ 2 ≤ ((d : ℝ) + 1) * ∑ y', A y' ^ 2 := by
    have e1 : ∑ y, ∑ y' ∈ G.neighborFinset y, A y' ^ 2 =
        ∑ y', (G.degree y' : ℝ) * A y' ^ 2 := by
      calc ∑ y, ∑ y' ∈ G.neighborFinset y, A y' ^ 2
          = ∑ y, ∑ y', (if G.Adj y y' then A y' ^ 2 else 0) := by
            refine sum_congr rfl fun y _ => ?_
            rw [neighborFinset_eq_filter, sum_filter]
        _ = ∑ y', ∑ y, (if G.Adj y y' then A y' ^ 2 else 0) := sum_comm
        _ = ∑ y', ∑ y ∈ G.neighborFinset y', A y' ^ 2 := by
            refine sum_congr rfl fun y' _ => ?_
            rw [neighborFinset_eq_filter, sum_filter]
            refine sum_congr rfl fun y _ => ?_
            by_cases h : G.Adj y y'
            · rw [if_pos h, if_pos h.symm]
            · rw [if_neg h, if_neg (fun h' => h h'.symm)]
        _ = ∑ y', (G.degree y' : ℝ) * A y' ^ 2 := by
            refine sum_congr rfl fun y' _ => ?_
            rw [sum_const, card_neighborFinset_eq_degree, nsmul_eq_mul]
    rw [e1, mul_sum]
    exact sum_le_sum fun y' _ => mul_le_mul_of_nonneg_right (hdeg' y') (sq_nonneg _)
  have hK0 : 0 ≤ (1 + L) ^ 4 / L ^ 2 := by positivity
  calc ∑ y ∈ univ.erase x, ncov G b T x y ^ 2
      ≤ ∑ y ∈ univ.erase x, (1 + L) ^ 4 / L ^ 2 * (∑ y' ∈ G.neighborFinset y, A y') ^ 2 :=
        sum_le_sum hterm
    _ ≤ ∑ y, (1 + L) ^ 4 / L ^ 2 * (∑ y' ∈ G.neighborFinset y, A y') ^ 2 :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun y _ _ =>
          mul_nonneg hK0 (sq_nonneg _)
    _ ≤ ∑ y, (1 + L) ^ 4 / L ^ 2 * (((d : ℝ) + 1) * ∑ y' ∈ G.neighborFinset y, A y' ^ 2) :=
        sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hCS y) hK0
    _ = (1 + L) ^ 4 / L ^ 2 * ((d : ℝ) + 1) * ∑ y, ∑ y' ∈ G.neighborFinset y, A y' ^ 2 := by
        rw [mul_sum]; refine sum_congr rfl fun y _ => by ring
    _ ≤ (1 + L) ^ 4 / L ^ 2 * ((d : ℝ) + 1) * (((d : ℝ) + 1) * ∑ y', A y' ^ 2) :=
        mul_le_mul_of_nonneg_left hcol (by positivity)
    _ ≤ (1 + L) ^ 4 / L ^ 2 * ((d : ℝ) + 1) * (((d : ℝ) + 1) * CM) := by
        gcongr
    _ = (1 + L) ^ 4 / L ^ 2 * ((d : ℝ) + 1) ^ 2 * CM := by ring

end main

/-! ## The node -/

/-- **[COVPOINT]** (proof; frozen statement `N.covpoint`, `SCClkRowsNodes.lean` v1 line 295, with the
`may_assume` hypotheses `firstHolder`, `mrow_allLen`, `row_cont` appended). -/
theorem covpoint_proof {d : ℕ} (hd : 2 ≤ d) (hop : OpCovStmt)
    (H_firstHolder : FirstHolderStmt d)
    (H_mrow_allLen : MrowAllLenStmt d)
    (H_row_cont : RowContStmt d) : ∃ β C : ℝ, 1 / 2 < β ∧ β ≤ 1 ∧ 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ (b : V → ℝ), (∀ v, 0 ≤ b v ∧ b v ≤ lamc d) →
        ∀ T : Finset V,
          (∀ x y : V, |ncov G b T x y| ≤ C * min 1 (Walks.greenFn (restr G T) d x y ^ β)) ∧
          (∀ x : V, ∑ y ∈ univ.erase x, ncov G b T x y ^ 2 ≤ C) := by
  obtain ⟨β, CF, hβ1, hβ2, hCF, hFH⟩ := H_firstHolder
  obtain ⟨CM, hCM, hMA⟩ := H_mrow_allLen
  have hlam := lamc_pos hd
  have hK0 : 0 ≤ (1 + lamc d) ^ 4 / lamc d ^ 2 := by positivity
  have hD0 : 0 ≤ ((d : ℝ) + 1) ^ 2 * CM := by positivity
  refine ⟨β, (1 + lamc d) ^ 4 / lamc d ^ 2 * (CF + ((d : ℝ) + 1) ^ 2 * CM), hβ1, hβ2,
    by positivity, ?_⟩
  intro V _ _ G _ hdeg b hb T
  have hord := SCGen.isSlotOrder_canon (G := G)
  refine ⟨fun x y => ?_, fun x => ?_⟩
  · have hp := covpoint_point G hop hd hCF hord (hFH V G hdeg) hb T x y
    have hmin0 : 0 ≤ min 1 (Walks.greenFn (restr G T) d x y ^ β) :=
      le_min zero_le_one (Real.rpow_nonneg (Walks.greenFn_nonneg _ _ _ _) _)
    refine hp.trans ?_
    have : (1 + lamc d) ^ 4 / lamc d ^ 2 * CF ≤
        (1 + lamc d) ^ 4 / lamc d ^ 2 * (CF + ((d : ℝ) + 1) ^ 2 * CM) :=
      mul_le_mul_of_nonneg_left (by linarith) hK0
    exact mul_le_mul_of_nonneg_right this hmin0
  · have hbound : (1 + lamc d) ^ 4 / lamc d ^ 2 * ((d : ℝ) + 1) ^ 2 * CM ≤
        (1 + lamc d) ^ 4 / lamc d ^ 2 * (CF + ((d : ℝ) + 1) ^ 2 * CM) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (by linarith) hK0
    by_cases hx : x ∈ T
    · refine H_row_cont G T (univ.erase x) x _ hb (fun b' hb' hpos' => ?_)
      exact (covpoint_rowsum G hop hd hdeg hord (hMA V G hdeg) hb' hpos' hx).trans hbound
    · have h0 : ∀ y, ncov G b T x y = 0 := fun y => by
        unfold ncov; rw [if_neg (fun h => hx h.1)]
      simp only [h0]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sum_const_zero]
      positivity

/-- The frozen node statement verbatim (`N.covpoint` with the `may_assume` hypotheses). -/
theorem covpoint {d : ℕ} (hd : 2 ≤ d) (hop : OpCovStmt)
    (H_firstHolder : FirstHolderStmt d)
    (H_mrow_allLen : MrowAllLenStmt d)
    (H_row_cont : RowContStmt d) : ∃ β C : ℝ, 1 / 2 < β ∧ β ≤ 1 ∧ 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ (b : V → ℝ), (∀ v, 0 ≤ b v ∧ b v ≤ lamc d) →
        ∀ T : Finset V,
          (∀ x y : V, |ncov G b T x y| ≤ C * min 1 (Walks.greenFn (restr G T) d x y ^ β)) ∧
          (∀ x : V, ∑ y ∈ univ.erase x, ncov G b T x y ^ 2 ≤ C) :=
  covpoint_proof hd hop H_firstHolder H_mrow_allLen H_row_cont

end NP
end SCClkRows
end CritFPTAS
